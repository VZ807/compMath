module 2008IMOP5 where

open import Data.Bool using (Bool; true; false; not)
open import Data.Fin using (Fin; zero; suc; toℕ)
open import Data.Nat using (ℕ; zero; suc; _+_; _≤?_)
open import Data.Vec using (Vec; []; _∷_; _++_)
open import Data.List using (List)
  renaming ([] to nil; _∷_ to cons)
open import Relation.Nullary using (does)

------------------------------------------------------------------------
-- 1. Lamp states
------------------------------------------------------------------------

LampState : ℕ → Set
LampState n = Vec Bool (n + n)

falses : (m : ℕ) → Vec Bool m
falses zero    = []
falses (suc m) = false ∷ falses m

trues : (m : ℕ) → Vec Bool m
trues zero    = []
trues (suc m) = true ∷ trues m

initState : (n : ℕ) → LampState n
initState n = falses (n + n)

targetState : (n : ℕ) → LampState n
targetState n = trues n ++ falses n

------------------------------------------------------------------------
-- 2. Switching
------------------------------------------------------------------------

flipAt : ∀ {m} → Fin m → (Bool → Bool) → Vec Bool m → Vec Bool m
flipAt zero    f (x ∷ xs) = f x ∷ xs
flipAt (suc i) f (x ∷ xs) = x ∷ flipAt i f xs

toggleLamp : ∀ {n} → Fin (n + n) → LampState n → LampState n
toggleLamp {n} i s =
  flipAt {m = n + n} i not s

StepSeq : ℕ → ℕ → Set
StepSeq n k = Vec (Fin (n + n)) k

runSeq : ∀ {n k} → LampState n → StepSeq n k → LampState n
runSeq {n} {zero} s [] = s
runSeq {n} {suc k} s (i ∷ is) =
  runSeq {n = n} {k = k}
    (toggleLamp {n = n} i s)
    is

------------------------------------------------------------------------
-- 3. Sequence validity
------------------------------------------------------------------------

isSecondHalf : ∀ {n} → Fin (n + n) → Bool
isSecondHalf {n} i = does (n ≤? toℕ i)

andB : Bool → Bool → Bool
andB true  b = b
andB false b = false

eqBool : Bool → Bool → Bool
eqBool true  true  = true
eqBool false false = true
eqBool _     _     = false

eqVec : ∀ {m} → Vec Bool m → Vec Bool m → Bool
eqVec []       []       = true
eqVec (x ∷ xs) (y ∷ ys) =
  andB (eqBool x y) (eqVec xs ys)

onlyFirstB : ∀ {n k} → StepSeq n k → Bool
onlyFirstB {n} {zero} [] = true
onlyFirstB {n} {suc k} (i ∷ is) =
  andB
    (not (isSecondHalf {n = n} i))
    (onlyFirstB {n = n} {k = k} is)

validN : ∀ {n k} → StepSeq n k → Bool
validN {n} {k} is =
  eqVec
    (runSeq {n = n} {k = k} (initState n) is)
    (targetState n)

validM : ∀ {n k} → StepSeq n k → Bool
validM {n} {k} is =
  andB
    (validN {n = n} {k = k} is)
    (onlyFirstB {n = n} {k = k} is)

------------------------------------------------------------------------
-- 4. List utilities
------------------------------------------------------------------------

mapL : ∀ {A B : Set} → (A → B) → List A → List B
mapL f nil = nil
mapL f (cons x xs) = cons (f x) (mapL f xs)

appendL : ∀ {A : Set} → List A → List A → List A
appendL nil ys = ys
appendL (cons x xs) ys = cons x (appendL xs ys)

concatMapL : ∀ {A B : Set} → (A → List B) → List A → List B
concatMapL f nil = nil
concatMapL f (cons x xs) =
  appendL (f x) (concatMapL f xs)

------------------------------------------------------------------------
-- 5. Enumerate Fin and all sequences
------------------------------------------------------------------------

allFin : (m : ℕ) → List (Fin m)
allFin zero = nil
allFin (suc m) =
  cons zero (mapL suc (allFin m))

allSeq : (n k : ℕ) → List (StepSeq n k)
allSeq n zero = cons [] nil
allSeq n (suc k) =
  concatMapL
    (λ (i : Fin (n + n)) →
      mapL
        (λ (is : StepSeq n k) → i ∷ is)
        (allSeq n k))
    (allFin (n + n))

------------------------------------------------------------------------
-- 6. Count valid sequences
------------------------------------------------------------------------

countBy : ∀ {A : Set} → (A → Bool) → List A → ℕ
countBy p nil = zero
countBy p (cons x xs) with p x
... | true  = suc (countBy p xs)
... | false = countBy p xs

N-count : ℕ → ℕ → ℕ
N-count n k =
  countBy
    (validN {n = n} {k = k})
    (allSeq n k)

M-count : ℕ → ℕ → ℕ
M-count n k =
  countBy
    (validM {n = n} {k = k})
    (allSeq n k)

------------------------------------------------------------------------
-- 7. Parity
------------------------------------------------------------------------

data Even : ℕ → Set where
  evenZ : Even zero
  evenS : ∀ {m} → Even m → Even (suc (suc m))

even+even : ∀ {a b} → Even a → Even b → Even (a + b)
even+even evenZ eb = eb
even+even (evenS ea) eb =
  evenS (even+even ea eb)

------------------------------------------------------------------------
-- 8. Counting theorem — completed proof via the ψ preimage argument
------------------------------------------------------------------------

open import Data.Bool using (if_then_else_; _xor_)
open import Data.Bool.Properties using (not-involutive)
open import Data.Empty using (⊥-elim)
open import Data.Fin using (_↑ˡ_; _↑ʳ_; splitAt; join)
open import Data.Fin.Properties using (toℕ-↑ˡ; toℕ-↑ʳ; toℕ<n; splitAt-↑ˡ; splitAt-↑ʳ; join-splitAt)
open import Data.Nat using (_*_; _∸_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using
  ( +-identityʳ; +-suc; +-assoc; +-comm
  ; *-zeroʳ; *-identityʳ; *-distribˡ-+; *-assoc
  ; ≤-refl; ≤-trans; m≤n⇒m≤1+n; m≤m+n; m≤n+m; +-monoˡ-≤
  ; <⇒≱; ≰⇒>; +-∸-assoc
  )
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Vec using (map; lookup; tabulate) renaming (allFin to allFinV)
open import Function using (id; const)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)
open ≡-Reasoning

------------------------------------------------------------------------
-- 8.1 Basic Bool, ℕ, and Dec helpers
------------------------------------------------------------------------

-- Truth-table and inversion lemmas for our custom Bool connectives (andB, eqBool).
andB-trueʳ : ∀ b → andB b true ≡ b
andB-trueʳ true  = refl
andB-trueʳ false = refl

andB-falseʳ : ∀ b → andB b false ≡ false
andB-falseʳ true  = refl
andB-falseʳ false = refl

andB-assoc : ∀ a b c → andB a (andB b c) ≡ andB (andB a b) c
andB-assoc true  _ _ = refl
andB-assoc false _ _ = refl

andB-eq-true₁ : ∀ {a b} → andB a b ≡ true → a ≡ true
andB-eq-true₁ {true}  refl = refl
andB-eq-true₁ {false} ()

andB-eq-true₂ : ∀ {a b} → andB a b ≡ true → b ≡ true
andB-eq-true₂ {true}  eq = eq
andB-eq-true₂ {false} ()

eqBool-refl : ∀ b → eqBool b b ≡ true
eqBool-refl true  = refl
eqBool-refl false = refl

eqBool-true : ∀ {a b} → eqBool a b ≡ true → a ≡ b
eqBool-true {true}  {true}  refl = refl
eqBool-true {true}  {false} ()
eqBool-true {false} {true}  ()
eqBool-true {false} {false} refl = refl

-- Positivity and powers of 2: pow2 m = 2^m, always strictly positive, and 2^(a+b) = 2^a * 2^b.
*-pos : ∀ {a b} → 0 < a → 0 < b → 0 < a * b
*-pos {suc _} {suc _} _ _ = s≤s z≤n

pow2 : ℕ → ℕ
pow2 zero    = 1
pow2 (suc m) = 2 * pow2 m

pow2-suc : ∀ m → 0 < pow2 m
pow2-suc zero    = s≤s z≤n
pow2-suc (suc m) with pow2 m | pow2-suc m
... | zero  | ()
... | suc _ | _  = s≤s z≤n

pow2-+ : ∀ a b → pow2 (a + b) ≡ pow2 a * pow2 b
pow2-+ zero    b = sym (+-identityʳ (pow2 b))
pow2-+ (suc a) b = trans (cong (2 *_) (pow2-+ a b)) (sym (*-assoc 2 (pow2 a) (pow2 b)))

-- Truncated subtraction identities used when converting between k and n + (k ∸ n).
k∸n+n≡k : ∀ {n k} → n ≤ k → (k ∸ n) + n ≡ k
k∸n+n≡k z≤n       = +-identityʳ _
k∸n+n≡k (s≤s n≤k) = trans (+-suc _ _) (cong suc (k∸n+n≡k n≤k))

+-∸-cancel : ∀ n d → (n + d) ∸ n ≡ d
+-∸-cancel zero    zero    = refl
+-∸-cancel zero    (suc _) = refl
+-∸-cancel (suc n) d       = +-∸-cancel n d

-- Bridge decidable ≤? proofs (Dec) to the boolean `does` used in `isSecondHalf`.
does-false : ∀ {P : Set} (d : Dec P) → ¬ P → does d ≡ false
does-false (yes p) ¬p = ⊥-elim (¬p p)
does-false (no  _) _  = refl

does-true : ∀ {P : Set} (d : Dec P) → P → does d ≡ true
does-true (yes _) _  = refl
does-true (no ¬p) p  = ⊥-elim (¬p p)

<→does-≤?-false : ∀ {a b} → a < b → does (b ≤? a) ≡ false
<→does-≤?-false {a} {b} a<b = does-false (b ≤? a) (<⇒≱ a<b)

≤→does-≤?-true : ∀ {a b} → a ≤ b → does (a ≤? b) ≡ true
≤→does-≤?-true {a} {b} a≤b = does-true (a ≤? b) a≤b

------------------------------------------------------------------------
-- 8.2 Splitting Fin (n + n) and defining ψ
------------------------------------------------------------------------

-- First-half indices (j ↑ˡ n = j) have toℕ < n, so isSecondHalf is false.
-- Second-half indices (n ↑ʳ j = n + j) have n ≤ toℕ, so isSecondHalf is true.
isSecondHalf-↑ˡ : ∀ {n} (j : Fin n) → isSecondHalf {n} (j ↑ˡ n) ≡ false
isSecondHalf-↑ˡ {n} j = trans (cong (λ x → does (n ≤? x)) (toℕ-↑ˡ j n)) (<→does-≤?-false (toℕ<n j))

isSecondHalf-↑ʳ : ∀ {n} (j : Fin n) → isSecondHalf {n} (n ↑ʳ j) ≡ true
isSecondHalf-↑ʳ {n} j = trans (cong (λ x → does (n ≤? x)) (toℕ-↑ʳ n j)) (≤→does-≤?-true (m≤m+n n (toℕ j)))

-- Decompose any lamp index i : Fin (n + n) into:
--   halfIdx i : Fin n  (which lamp modulo n)
--   flagIdx i : Bool   (false = first half 0..n-1, true = second half n..2n-1)
halfIdx : ∀ {n} → Fin (n + n) → Fin n
halfIdx {n} i = [ id , id ]′ (splitAt n i)

flagIdx : ∀ {n} → Fin (n + n) → Bool
flagIdx {n} i = [ const false , const true ]′ (splitAt n i)

foldIdx : ∀ {n} → Fin (n + n) → Fin (n + n)
foldIdx {n} i = halfIdx {n} i ↑ˡ n

-- ψ folds every second-half switch (n + j) to the first-half switch j.
ψ : ∀ {n k} → StepSeq n k → StepSeq n k
ψ {n} = map (foldIdx {n})

-- Inverse of (halfIdx, flagIdx): liftSeq τ bs builds the 2n-lamp sequence
-- whose i-th step flips lamp (τ[i]) if bs[i]=false, or (n + τ[i]) if bs[i]=true.
liftStep : ∀ {n} → Fin n → Bool → Fin (n + n)
liftStep {n} j false = j ↑ˡ n
liftStep {n} j true  = n ↑ʳ j

liftSeq : ∀ {n k} → Vec (Fin n) k → Vec Bool k → StepSeq n k
liftSeq []          []       = []
liftSeq {n} (j ∷ τ) (b ∷ bs) = liftStep {n} j b ∷ liftSeq τ bs

halfSeq : ∀ {n k} → StepSeq n k → Vec (Fin n) k
halfSeq {n} = map (halfIdx {n})

flagSeq : ∀ {n k} → StepSeq n k → Vec Bool k
flagSeq {n} = map (flagIdx {n})

-- Round-trip laws: every StepSeq is uniquely determined by (halfSeq, flagSeq),
-- and ψ collapses any liftSeq τ bs to liftSeq τ (falses k).
liftStep-half : ∀ {n} (i : Fin (n + n)) → liftStep {n} (halfIdx {n} i) (flagIdx {n} i) ≡ i
liftStep-half {n} i = trans (step-join (splitAt n i)) (join-splitAt n n i)
  where
    step-join : ∀ (h : Fin n ⊎ Fin n) → liftStep {n} ([ id , id ]′ h) ([ const false , const true ]′ h) ≡ join n n h
    step-join (inj₁ _) = refl
    step-join (inj₂ _) = refl

lift-reconstruct : ∀ {n k} (is : StepSeq n k) → liftSeq (halfSeq {n} is) (flagSeq {n} is) ≡ is
lift-reconstruct []           = refl
lift-reconstruct {n} (i ∷ is) = cong₂ _∷_ (liftStep-half {n} i) (lift-reconstruct is)

ψ-lift : ∀ {n k} (τ : Vec (Fin n) k) (bs : Vec Bool k) → ψ {n} (liftSeq τ bs) ≡ liftSeq τ (falses k)
ψ-lift []          []           = refl
ψ-lift {n} (j ∷ τ) (false ∷ bs) = cong₂ _∷_ (cong (λ h → [ id , id ]′ h ↑ˡ n) (splitAt-↑ˡ n j n)) (ψ-lift τ bs)
ψ-lift {n} (j ∷ τ) (true  ∷ bs) = cong₂ _∷_ (cong (λ h → [ id , id ]′ h ↑ˡ n) (splitAt-↑ʳ n n j)) (ψ-lift τ bs)

ψ-reconstruct : ∀ {n k} (is : StepSeq n k) → ψ {n} is ≡ liftSeq (halfSeq {n} is) (falses k)
ψ-reconstruct {n} is =
  trans (cong (ψ {n}) (sym (lift-reconstruct {n} is)))
        (ψ-lift (halfSeq {n} is) (flagSeq {n} is))

------------------------------------------------------------------------
-- 8.3 Sums over lists
------------------------------------------------------------------------

-- Natural-number sum over a list, plus algebraic laws (append, map, concatMap, +, *)
-- so we can replace Boolean `countBy` with arithmetic sums.
sumN : ∀ {A : Set} → (A → ℕ) → List A → ℕ
sumN _ nil         = 0
sumN f (cons x xs) = f x + sumN f xs

sumN-cong : ∀ {A : Set} {f g : A → ℕ} → (∀ x → f x ≡ g x) → (xs : List A) → sumN f xs ≡ sumN g xs
sumN-cong _  nil         = refl
sumN-cong eq (cons x xs) = cong₂ _+_ (eq x) (sumN-cong eq xs)

sumN-zero : ∀ {A : Set} (xs : List A) → sumN (λ _ → 0) xs ≡ 0
sumN-zero nil         = refl
sumN-zero (cons _ xs) = sumN-zero xs

sumN-append : ∀ {A : Set} (f : A → ℕ) xs ys → sumN f (appendL xs ys) ≡ sumN f xs + sumN f ys
sumN-append _ nil         _  = refl
sumN-append f (cons x xs) ys = trans (cong (f x +_) (sumN-append f xs ys)) (sym (+-assoc (f x) (sumN f xs) (sumN f ys)))

sumN-map : ∀ {A B : Set} (f : B → ℕ) (g : A → B) xs → sumN f (mapL g xs) ≡ sumN (λ x → f (g x)) xs
sumN-map _ _ nil         = refl
sumN-map f g (cons x xs) = cong (f (g x) +_) (sumN-map f g xs)

sumN-concatMap : ∀ {A B : Set} (f : B → ℕ) (g : A → List B) xs → sumN f (concatMapL g xs) ≡ sumN (λ x → sumN f (g x)) xs
sumN-concatMap _ _ nil         = refl
sumN-concatMap f g (cons x xs) = trans (sumN-append f (g x) (concatMapL g xs)) (cong (sumN f (g x) +_) (sumN-concatMap f g xs))

sumN-+ : ∀ {A : Set} (f g : A → ℕ) xs → sumN (λ x → f x + g x) xs ≡ sumN f xs + sumN g xs
sumN-+ _ _ nil         = refl
sumN-+ f g (cons x xs) = trans (cong ((f x + g x) +_) (sumN-+ f g xs)) (+4-mid (f x) (g x) (sumN f xs) (sumN g xs))
  where
    +4-mid : ∀ p q r s → (p + q) + (r + s) ≡ (p + r) + (q + s)
    +4-mid p q r s =
      trans (+-assoc p q (r + s))
        (trans (cong (p +_) (sym (+-assoc q r s)))
          (trans (cong (λ u → p + (u + s)) (+-comm q r))
            (trans (cong (p +_) (+-assoc r q s)) (sym (+-assoc p r (q + s))))))

sumN-*ˡ : ∀ {A : Set} c (f : A → ℕ) xs → sumN (λ x → c * f x) xs ≡ c * sumN f xs
sumN-*ˡ c _ nil         = sym (*-zeroʳ c)
sumN-*ˡ c f (cons x xs) = trans (cong (c * f x +_) (sumN-*ˡ c f xs)) (sym (*-distribˡ-+ c (f x) (sumN f xs)))

sumN-countBy : ∀ {A : Set} (p : A → Bool) (xs : List A) → sumN (λ x → if p x then 1 else 0) xs ≡ countBy p xs
sumN-countBy _ nil         = refl
sumN-countBy p (cons x xs) with p x
... | true  = cong suc (sumN-countBy p xs)
... | false = sumN-countBy p xs

-- Splitting a sum over Fin (m + r) into the left Fin m block and right Fin r block.
sumN-allFin-+ :
  ∀ m r (f : Fin (m + r) → ℕ) →
  sumN f (allFin (m + r)) ≡ sumN (λ j → f (j ↑ˡ r)) (allFin m) + sumN (λ j → f (m ↑ʳ j)) (allFin r)
sumN-allFin-+ zero    _ _ = refl
sumN-allFin-+ (suc m) r f =
  trans (cong (f zero +_) (trans (sumN-map f suc (allFin (m + r))) (sumN-allFin-+ m r (λ i → f (suc i)))))
    (trans (sym (+-assoc (f zero)
                          (sumN (λ j → f (suc (j ↑ˡ r))) (allFin m))
                          (sumN (λ j → f (suc (m ↑ʳ j))) (allFin r))))
           (cong (_+ sumN (λ j → f (suc m ↑ʳ j)) (allFin r))
                 (cong (f zero +_) (sym (sumN-map (λ j → f (j ↑ˡ r)) suc (allFin m))))))

sumN-allFin2 : ∀ n (f : Fin (n + n) → ℕ) → sumN f (allFin (n + n)) ≡ sumN (λ j → f (j ↑ˡ n) + f (n ↑ʳ j)) (allFin n)
sumN-allFin2 n f = trans (sumN-allFin-+ n n f) (sym (sumN-+ (λ j → f (j ↑ˡ n)) (λ j → f (n ↑ʳ j)) (allFin n)))

------------------------------------------------------------------------
-- 8.4 Switching on split states & the XOR invariant
------------------------------------------------------------------------

-- Flipping in the first half only modifies xs; flipping in the second half only modifies ys.
flipAt-↑ˡ : ∀ {m r} (j : Fin m) f (xs : Vec Bool m) (ys : Vec Bool r) → flipAt (j ↑ˡ r) f (xs ++ ys) ≡ flipAt j f xs ++ ys
flipAt-↑ˡ {zero}  ()
flipAt-↑ˡ zero    _ (_ ∷ _)  _  = refl
flipAt-↑ˡ (suc j) f (x ∷ xs) ys = cong (x ∷_) (flipAt-↑ˡ j f xs ys)

flipAt-↑ʳ : ∀ {m r} (j : Fin r) f (xs : Vec Bool m) (ys : Vec Bool r) → flipAt (m ↑ʳ j) f (xs ++ ys) ≡ xs ++ flipAt j f ys
flipAt-↑ʳ _ _ []       _  = refl
flipAt-↑ʳ j f (x ∷ xs) ys = cong (x ∷_) (flipAt-↑ʳ j f xs ys)

eqVec-refl : ∀ {m} (xs : Vec Bool m) → eqVec xs xs ≡ true
eqVec-refl []       = refl
eqVec-refl (x ∷ xs) = cong₂ andB (eqBool-refl x) (eqVec-refl xs)

eqVec-true : ∀ {m} {xs ys : Vec Bool m} → eqVec xs ys ≡ true → xs ≡ ys
eqVec-true {xs = []}    {[]}    _  = refl
eqVec-true {xs = _ ∷ _} {_ ∷ _} eq = cong₂ _∷_ (eqBool-true (andB-eq-true₁ eq)) (eqVec-true (andB-eq-true₂ eq))

eqVec-++ : ∀ {m k} (xs₁ : Vec Bool m) (ys₁ : Vec Bool k) (xs₂ : Vec Bool m) (ys₂ : Vec Bool k) →
           eqVec (xs₁ ++ ys₁) (xs₂ ++ ys₂) ≡ andB (eqVec xs₁ xs₂) (eqVec ys₁ ys₂)
eqVec-++ []         _   []         _   = refl
eqVec-++ (x₁ ∷ xs₁) ys₁ (x₂ ∷ xs₂) ys₂ =
  trans (cong (andB (eqBool x₁ x₂)) (eqVec-++ xs₁ ys₁ xs₂ ys₂))
        (andB-assoc (eqBool x₁ x₂) (eqVec xs₁ xs₂) (eqVec ys₁ ys₂))

falses-+ : ∀ m r → falses (m + r) ≡ falses m ++ falses r
falses-+ zero    _ = refl
falses-+ (suc m) r = cong (false ∷_) (falses-+ m r)

-- runFlip runs a sequence of switches on an n-lamp vector unconditionally.
-- runCond flag runs only those steps whose flag matches `flag` (false = 1st half, true = 2nd half).
runFlip : ∀ {m k} → Vec Bool m → Vec (Fin m) k → Vec Bool m
runFlip s []      = s
runFlip s (j ∷ τ) = runFlip (flipAt j not s) τ

runCond : ∀ {m k} → Bool → Vec Bool m → Vec (Fin m) k → Vec Bool k → Vec Bool m
runCond _    s []      []       = s
runCond flag s (j ∷ τ) (b ∷ bs) with eqBool b flag
... | true  = runCond flag (flipAt j not s) τ bs
... | false = runCond flag s τ bs

runCond-falses : ∀ {n k} (s : Vec Bool n) (τ : Vec (Fin n) k) → runCond true s τ (falses k) ≡ s
runCond-falses s []      = refl
runCond-falses s (_ ∷ τ) = runCond-falses s τ

-- Running liftSeq τ bs on split state (s₁ ++ s₂) splits cleanly into
-- s₁ updated by the false-flagged steps and s₂ updated by the true-flagged steps.
runSeq-lift :
  ∀ {n k} (s₁ s₂ : Vec Bool n) (τ : Vec (Fin n) k) (bs : Vec Bool k) →
  runSeq {n} (s₁ ++ s₂) (liftSeq τ bs) ≡ runCond false s₁ τ bs ++ runCond true s₂ τ bs
runSeq-lift     _  _  []      []           = refl
runSeq-lift {n} s₁ s₂ (j ∷ τ) (false ∷ bs) =
  trans (cong (λ s → runSeq {n} s (liftSeq τ bs)) (flipAt-↑ˡ j not s₁ s₂))
        (runSeq-lift (flipAt j not s₁) s₂ τ bs)
runSeq-lift {n} s₁ s₂ (j ∷ τ) (true  ∷ bs) =
  trans (cong (λ s → runSeq {n} s (liftSeq τ bs)) (flipAt-↑ʳ j not s₁ s₂))
        (runSeq-lift s₁ (flipAt j not s₂) τ bs)

-- Key XOR invariant: at every index j < n, every step in τ flips either
-- the first-half lamp (s₁[j]) OR the second-half lamp (s₂[j]), never both.
-- Hence their bitwise XOR is independent of bs: (s₁_final XOR s₂_final) ≡ runFlip (s₁ XOR s₂) τ.
xorVec : ∀ {m} → Vec Bool m → Vec Bool m → Vec Bool m
xorVec []       []       = []
xorVec (x ∷ xs) (y ∷ ys) = (x xor y) ∷ xorVec xs ys

xorVec-falsesʳ : ∀ {m} (xs : Vec Bool m) → xorVec xs (falses m) ≡ xs
xorVec-falsesʳ []           = refl
xorVec-falsesʳ (false ∷ xs) = cong (false ∷_) (xorVec-falsesʳ xs)
xorVec-falsesʳ (true  ∷ xs) = cong (true  ∷_) (xorVec-falsesʳ xs)

xorVec-falsesˡ : ∀ m → xorVec (falses m) (falses m) ≡ falses m
xorVec-falsesˡ zero    = refl
xorVec-falsesˡ (suc m) = cong (false ∷_) (xorVec-falsesˡ m)

xorVec-flipAtˡ : ∀ {m} (j : Fin m) (xs ys : Vec Bool m) → xorVec (flipAt j not xs) ys ≡ flipAt j not (xorVec xs ys)
xorVec-flipAtˡ {zero}  ()
xorVec-flipAtˡ zero    (false ∷ _)  (_ ∷ _)  = refl
xorVec-flipAtˡ zero    (true  ∷ xs) (y ∷ ys) = cong (_∷ xorVec xs ys) (sym (not-involutive y))
xorVec-flipAtˡ (suc j) (x     ∷ xs) (y ∷ ys) = cong ((x xor y) ∷_) (xorVec-flipAtˡ j xs ys)

xorVec-flipAtʳ : ∀ {m} (j : Fin m) (xs ys : Vec Bool m) → xorVec xs (flipAt j not ys) ≡ flipAt j not (xorVec xs ys)
xorVec-flipAtʳ {zero}  ()
xorVec-flipAtʳ zero    (false ∷ _)  (_ ∷ _)  = refl
xorVec-flipAtʳ zero    (true  ∷ _)  (_ ∷ _)  = refl
xorVec-flipAtʳ (suc j) (x     ∷ xs) (y ∷ ys) = cong ((x xor y) ∷_) (xorVec-flipAtʳ j xs ys)

xorVec-runCond :
  ∀ {n k} (s₁ s₂ : Vec Bool n) (τ : Vec (Fin n) k) (bs : Vec Bool k) →
  xorVec (runCond false s₁ τ bs) (runCond true s₂ τ bs) ≡ runFlip (xorVec s₁ s₂) τ
xorVec-runCond _  _  []      []           = refl
xorVec-runCond s₁ s₂ (j ∷ τ) (false ∷ bs) =
  trans (xorVec-runCond (flipAt j not s₁) s₂ τ bs) (cong (λ u → runFlip u τ) (xorVec-flipAtˡ j s₁ s₂))
xorVec-runCond s₁ s₂ (j ∷ τ) (true  ∷ bs) =
  trans (xorVec-runCond s₁ (flipAt j not s₂) τ bs) (cong (λ u → runFlip u τ) (xorVec-flipAtʳ j s₁ s₂))

-- Consequence for N-validity of (liftSeq τ bs):
-- Since targetState n = trues n ++ falses n, the second half must end all false (s₂ = falses n).
-- Whenever s₂ = falses n, the XOR invariant forces s₁ = s₁ XOR falses n = runFlip (falses n) τ.
-- Thus validN (liftSeq τ bs) holds iff:
--   (1) runFlip (falses n) τ ≡ trues n   (τ itself is an M-solution), AND
--   (2) runCond true (falses n) τ bs ≡ falses n  (every 2nd-half lamp is toggled evenly often).
validN-lift :
  ∀ {n k} (τ : Vec (Fin n) k) (bs : Vec Bool k) →
  validN {n} (liftSeq τ bs)
  ≡ andB (eqVec (runFlip (falses n) τ) (trues n))
         (eqVec (runCond true (falses n) τ bs) (falses n))
validN-lift {n} τ bs = begin
  eqVec (runSeq {n} (falses (n + n)) (liftSeq τ bs)) (targetState n)
    ≡⟨ cong (λ s → eqVec (runSeq {n} s (liftSeq τ bs)) (targetState n)) (falses-+ n n) ⟩
  eqVec (runSeq {n} (falses n ++ falses n) (liftSeq τ bs)) (targetState n)
    ≡⟨ cong (λ s → eqVec s (targetState n)) (runSeq-lift {n} (falses n) (falses n) τ bs) ⟩
  eqVec (s₁ ++ s₂) (trues n ++ falses n)
    ≡⟨ eqVec-++ s₁ s₂ (trues n) (falses n) ⟩
  andB (eqVec s₁ (trues n)) (eqVec s₂ (falses n))
    ≡⟨ aux (eqVec s₂ (falses n)) refl ⟩
  andB (eqVec (runFlip (falses n) τ) (trues n)) (eqVec s₂ (falses n)) ∎
  where
    s₁ = runCond false (falses n) τ bs
    s₂ = runCond true  (falses n) τ bs

    s₁-when-s₂ : s₂ ≡ falses n → s₁ ≡ runFlip (falses n) τ
    s₁-when-s₂ eq = begin
      s₁
        ≡⟨ sym (xorVec-falsesʳ s₁) ⟩
      xorVec s₁ (falses n)
        ≡⟨ cong (xorVec s₁) (sym eq) ⟩
      xorVec s₁ s₂
        ≡⟨ xorVec-runCond (falses n) (falses n) τ bs ⟩
      runFlip (xorVec (falses n) (falses n)) τ
        ≡⟨ cong (λ u → runFlip u τ) (xorVec-falsesˡ n) ⟩
      runFlip (falses n) τ ∎

    aux : ∀ b → eqVec s₂ (falses n) ≡ b →
          andB (eqVec s₁ (trues n)) (eqVec s₂ (falses n))
          ≡ andB (eqVec (runFlip (falses n) τ) (trues n)) (eqVec s₂ (falses n))
    aux false eq =
      trans (cong (andB (eqVec s₁ (trues n))) eq)
        (trans (andB-falseʳ (eqVec s₁ (trues n)))
          (sym (trans (cong (andB (eqVec (runFlip (falses n) τ) (trues n))) eq)
                      (andB-falseʳ (eqVec (runFlip (falses n) τ) (trues n))))))
    aux true eq =
      cong (λ u → andB (eqVec u (trues n)) (eqVec s₂ (falses n))) (s₁-when-s₂ (eqVec-true eq))

-- When bs = falses k (no second-half switches), condition (2) holds trivially.
validN-lift-falses : ∀ {n k} (τ : Vec (Fin n) k) → validN {n} (liftSeq τ (falses k)) ≡ eqVec (runFlip (falses n) τ) (trues n)
validN-lift-falses {n} {k} τ = begin
  validN {n} (liftSeq τ (falses k))
    ≡⟨ validN-lift {n} τ (falses k) ⟩
  andB (eqVec (runFlip (falses n) τ) (trues n)) (eqVec (runCond true (falses n) τ (falses k)) (falses n))
    ≡⟨ cong (λ u → andB (eqVec (runFlip (falses n) τ) (trues n)) (eqVec u (falses n))) (runCond-falses (falses n) τ) ⟩
  andB (eqVec (runFlip (falses n) τ) (trues n)) (eqVec (falses n) (falses n))
    ≡⟨ cong (andB (eqVec (runFlip (falses n) τ) (trues n))) (eqVec-refl (falses n)) ⟩
  andB (eqVec (runFlip (falses n) τ) (trues n)) true
    ≡⟨ andB-trueʳ (eqVec (runFlip (falses n) τ) (trues n)) ⟩
  eqVec (runFlip (falses n) τ) (trues n) ∎

allFalseB : ∀ {k} → Vec Bool k → Bool
allFalseB []           = true
allFalseB (false ∷ bs) = allFalseB bs
allFalseB (true  ∷ _)  = false

allFalseB-falses : ∀ k → allFalseB (falses k) ≡ true
allFalseB-falses zero    = refl
allFalseB-falses (suc k) = allFalseB-falses k

onlyFirstB-lift : ∀ {n k} (τ : Vec (Fin n) k) (bs : Vec Bool k) → onlyFirstB {n} (liftSeq τ bs) ≡ allFalseB bs
onlyFirstB-lift     []      []           = refl
onlyFirstB-lift {n} (j ∷ τ) (false ∷ bs) =
  trans (cong (λ b → andB (not b) (onlyFirstB {n} (liftSeq τ bs))) (isSecondHalf-↑ˡ j))
        (onlyFirstB-lift τ bs)
onlyFirstB-lift {n} (j ∷ τ) (true  ∷ bs) =
  cong (λ b → andB (not b) (onlyFirstB {n} (liftSeq τ bs))) (isSecondHalf-↑ʳ j)

-- Every valid N-sequence maps under ψ to a valid M-sequence.
ψ-valid : ∀ {n k} (is : StepSeq n k) → validN {n} is ≡ true → validM {n} (ψ {n} is) ≡ true
ψ-valid {n} {k} is eq = begin
  validM {n} (ψ {n} is)
    ≡⟨ cong (validM {n}) (ψ-reconstruct {n} is) ⟩
  andB (validN {n} (liftSeq (halfSeq {n} is) (falses k))) (onlyFirstB {n} (liftSeq (halfSeq {n} is) (falses k)))
    ≡⟨ cong₂ andB step1 (trans (onlyFirstB-lift {n} (halfSeq {n} is) (falses k)) (allFalseB-falses k)) ⟩
  true ∎
  where
    step0 = trans (cong (validN {n}) (lift-reconstruct {n} is)) eq
    step1 = trans (validN-lift-falses {n} (halfSeq {n} is))
                  (andB-eq-true₁ (trans (sym (validN-lift {n} (halfSeq {n} is) (flagSeq {n} is))) step0))

------------------------------------------------------------------------
-- 8.5 Fiber decomposition and M-count
------------------------------------------------------------------------

allFirstSeq : (n k : ℕ) → List (Vec (Fin n) k)
allFirstSeq _ zero    = cons [] nil
allFirstSeq n (suc k) = concatMapL (λ j → mapL (j ∷_) (allFirstSeq n k)) (allFin n)

allBools : (k : ℕ) → List (Vec Bool k)
allBools zero    = cons [] nil
allBools (suc k) = appendL (mapL (false ∷_) (allBools k)) (mapL (true ∷_) (allBools k))

-- Re-index the sum over allSeq n k by the fiber decomposition (τ, bs) ∈ allFirstSeq n k × allBools k.
sumN-allSeq-ψ :
  ∀ n k (P : StepSeq n k → ℕ) →
  sumN P (allSeq n k)
  ≡ sumN (λ τ → sumN (λ bs → P (liftSeq τ bs)) (allBools k)) (allFirstSeq n k)
sumN-allSeq-ψ _ zero P = sym (+-identityʳ (P [] + 0))
sumN-allSeq-ψ n (suc k) P = trans lhs-eq (sym rhs-eq)
  where
    lhs-eq =
      trans (sumN-concatMap P (λ i → mapL (i ∷_) (allSeq n k)) (allFin (n + n)))
        (trans (sumN-cong (λ i → sumN-map P (i ∷_) (allSeq n k)) (allFin (n + n)))
          (trans (sumN-allFin2 n (λ i → sumN (λ is → P (i ∷ is)) (allSeq n k)))
                 (sumN-cong (λ j → cong₂ _+_ (sumN-allSeq-ψ n k (λ is → P ((j ↑ˡ n) ∷ is)))
                                             (sumN-allSeq-ψ n k (λ is → P ((n ↑ʳ j) ∷ is)))) (allFin n))))

    rhs-eq =
      trans (sumN-concatMap (λ τ → sumN (λ bs → P (liftSeq τ bs)) (allBools (suc k)))
                            (λ j → mapL (j ∷_) (allFirstSeq n k)) (allFin n))
        (sumN-cong (λ j →
          trans (sumN-map (λ τ → sumN (λ bs → P (liftSeq τ bs)) (allBools (suc k))) (j ∷_) (allFirstSeq n k))
            (trans (sumN-cong (λ τ →
                      trans (sumN-append (λ bs → P (liftSeq (j ∷ τ) bs))
                                         (mapL (false ∷_) (allBools k)) (mapL (true ∷_) (allBools k)))
                            (cong₂ _+_ (sumN-map (λ bs → P (liftSeq (j ∷ τ) bs)) (false ∷_) (allBools k))
                                       (sumN-map (λ bs → P (liftSeq (j ∷ τ) bs)) (true  ∷_) (allBools k))))
                              (allFirstSeq n k))
                   (sumN-+ (λ τ → sumN (λ bs → P ((j ↑ˡ n) ∷ liftSeq τ bs)) (allBools k))
                           (λ τ → sumN (λ bs → P ((n ↑ʳ j) ∷ liftSeq τ bs)) (allBools k))
                           (allFirstSeq n k)))) (allFin n))

sumN-allFalseB : ∀ k (f : Vec Bool k → ℕ) → sumN (λ bs → if allFalseB bs then f bs else 0) (allBools k) ≡ f (falses k)
sumN-allFalseB zero    f = +-identityʳ (f [])
sumN-allFalseB (suc k) f =
  trans (sumN-append (λ bs → if allFalseB bs then f bs else 0)
                     (mapL (false ∷_) (allBools k)) (mapL (true ∷_) (allBools k)))
    (trans (cong₂ _+_
             (trans (sumN-map (λ bs → if allFalseB bs then f bs else 0) (false ∷_) (allBools k))
                    (sumN-allFalseB k (λ bs → f (false ∷ bs))))
             (trans (sumN-map (λ bs → if allFalseB bs then f bs else 0) (true  ∷_) (allBools k))
                    (sumN-zero (allBools k))))
           (+-identityʳ (f (false ∷ falses k))))

-- M-count counts precisely those first-half sequences τ ∈ allFirstSeq n k
-- such that runFlip (falses n) τ ≡ trues n (since allFalseB selects only bs = falses k).
M-count-eq : ∀ n k → M-count n k ≡ sumN (λ τ → if eqVec (runFlip (falses n) τ) (trues n) then 1 else 0) (allFirstSeq n k)
M-count-eq n k =
  trans (sym (sumN-countBy (validM {n} {k}) (allSeq n k)))
    (trans (sumN-allSeq-ψ n k (λ is → if validM {n} {k} is then 1 else 0))
           (sumN-cong (λ τ →
             trans (sumN-cong (inner-rew τ) (allBools k))
               (trans (sumN-allFalseB k (λ bs → if validN {n} (liftSeq τ bs) then 1 else 0))
                      (cong (λ b → if b then 1 else 0) (validN-lift-falses {n} τ))))
             (allFirstSeq n k)))
  where
    if-and : ∀ a b → (if andB a b then 1 else 0) ≡ (if b then (if a then 1 else 0) else 0)
    if-and true  true  = refl
    if-and true  false = refl
    if-and false true  = refl
    if-and false false = refl

    inner-rew : ∀ τ bs → (if validM {n} (liftSeq τ bs) then 1 else 0) ≡ (if allFalseB bs then (if validN {n} (liftSeq τ bs) then 1 else 0) else 0)
    inner-rew τ bs = trans (cong (λ c → if andB (validN {n} (liftSeq τ bs)) c then 1 else 0) (onlyFirstB-lift {n} τ bs))
                           (if-and (validN {n} (liftSeq τ bs)) (allFalseB bs))

------------------------------------------------------------------------
-- 8.6 Counting the preimages of each τ under ψ
------------------------------------------------------------------------

lookup-trues : ∀ {n} (i : Fin n) → lookup (trues n) i ≡ true
lookup-trues zero    = refl
lookup-trues (suc i) = lookup-trues i

lookup-falses : ∀ {n} (i : Fin n) → lookup (falses n) i ≡ false
lookup-falses zero    = refl
lookup-falses (suc i) = lookup-falses i

lookup-trues→eq : ∀ {n} (v : Vec Bool n) → (∀ i → lookup v i ≡ true) → v ≡ trues n
lookup-trues→eq []       _ = refl
lookup-trues→eq (_ ∷ xs) h = cong₂ _∷_ (h zero) (lookup-trues→eq xs (λ i → h (suc i)))

setTrueAt : ∀ {m} → Fin m → Vec Bool m → Vec Bool m
setTrueAt i = flipAt i (λ _ → true)

-- supp τ : Bool-vector marking which of the n lamps appear at least once in τ.
-- subset s v : true iff every lamp currently ON in s belongs to the support v.
supp : ∀ {n k} → Vec (Fin n) k → Vec Bool n
supp {n} []      = falses n
supp     (j ∷ τ) = setTrueAt j (supp τ)

subset : ∀ {m} → Vec Bool m → Vec Bool m → Bool
subset []           []           = true
subset (false ∷ xs) (_     ∷ ys) = subset xs ys
subset (true  ∷ _)  (false ∷ _)  = false
subset (true  ∷ xs) (true  ∷ ys) = subset xs ys

countTrues : ∀ {m} → Vec Bool m → ℕ
countTrues []           = 0
countTrues (true  ∷ xs) = suc (countTrues xs)
countTrues (false ∷ xs) = countTrues xs

countTrues-falses : ∀ m → countTrues (falses m) ≡ 0
countTrues-falses zero    = refl
countTrues-falses (suc m) = countTrues-falses m

countTrues-trues : ∀ m → countTrues (trues m) ≡ m
countTrues-trues zero    = refl
countTrues-trues (suc m) = cong suc (countTrues-trues m)

subset-falses : ∀ {m} (ys : Vec Bool m) → subset (falses m) ys ≡ true
subset-falses []       = refl
subset-falses (_ ∷ ys) = subset-falses ys

subset-eqVec-falses : ∀ {m} (xs : Vec Bool m) → subset xs (falses m) ≡ eqVec xs (falses m)
subset-eqVec-falses []           = refl
subset-eqVec-falses (false ∷ xs) = subset-eqVec-falses xs
subset-eqVec-falses (true  ∷ _)  = refl

lookup-flipAt : ∀ {m} (j : Fin m) f (v : Vec Bool m) → lookup (flipAt j f v) j ≡ f (lookup v j)
lookup-flipAt {zero}  ()
lookup-flipAt zero    _ (_ ∷ _)  = refl
lookup-flipAt (suc j) f (_ ∷ xs) = lookup-flipAt j f xs

lookup-setTrueAt-other : ∀ {m} (j i : Fin m) (v : Vec Bool m) → lookup (setTrueAt j v) i ≡ false → lookup v i ≡ false
lookup-setTrueAt-other {zero}  ()
lookup-setTrueAt-other zero    zero    (_ ∷ _)  ()
lookup-setTrueAt-other zero    (suc _) (_ ∷ _)  eq = eq
lookup-setTrueAt-other (suc _) zero    (_ ∷ _)  eq = eq
lookup-setTrueAt-other (suc j) (suc i) (_ ∷ xs) eq = lookup-setTrueAt-other j i xs eq

lookup-flipAt-other : ∀ {m} (j i : Fin m) f (u s : Vec Bool m) → lookup (setTrueAt j u) i ≡ false → lookup (flipAt j f s) i ≡ lookup s i
lookup-flipAt-other {zero}  ()
lookup-flipAt-other zero    zero    _ (_ ∷ _)  (_ ∷ _)  ()
lookup-flipAt-other zero    (suc _) _ (_ ∷ _)  (_ ∷ _)  _  = refl
lookup-flipAt-other (suc _) zero    _ (_ ∷ _)  (_ ∷ _)  _  = refl
lookup-flipAt-other (suc j) (suc i) f (_ ∷ us) (_ ∷ ss) eq = lookup-flipAt-other j i f us ss eq

runFlip-untouched : ∀ {n k} (s : Vec Bool n) (τ : Vec (Fin n) k) (i : Fin n) → lookup (supp τ) i ≡ false → lookup (runFlip s τ) i ≡ lookup s i
runFlip-untouched _ []      _ _  = refl
runFlip-untouched s (j ∷ τ) i eq =
  trans (runFlip-untouched (flipAt j not s) τ i (lookup-setTrueAt-other j i (supp τ) eq))
        (lookup-flipAt-other j i not (supp τ) s eq)

-- Any lamp never touched in τ stays false, so if runFlip (falses n) τ ≡ trues n,
-- every lamp 0..n-1 must appear at least once: supp τ ≡ trues n (so countTrues (supp τ) = n).
runFlip-trues→supp : ∀ {n k} (τ : Vec (Fin n) k) → runFlip (falses n) τ ≡ trues n → supp τ ≡ trues n
runFlip-trues→supp τ eq = lookup-trues→eq (supp τ) (λ i → aux i (lookup (supp τ) i) refl)
  where
    aux : ∀ i b → lookup (supp τ) i ≡ b → lookup (supp τ) i ≡ true
    aux _ true  eb = eb
    aux i false eb with trans (sym (lookup-trues i))
                              (trans (cong (λ v → lookup v i) (sym eq))
                                     (trans (runFlip-untouched (falses _) τ i eb) (lookup-falses i)))
    ... | ()

setTrueAt-id : ∀ {m} (j : Fin m) (v : Vec Bool m) → lookup v j ≡ true → setTrueAt j v ≡ v
setTrueAt-id {zero}  ()
setTrueAt-id zero    (true  ∷ _)  _  = refl
setTrueAt-id zero    (false ∷ _)  ()
setTrueAt-id (suc j) (x     ∷ xs) eq = cong (x ∷_) (setTrueAt-id j xs eq)

countTrues-setTrueAt-false : ∀ {m} (j : Fin m) (v : Vec Bool m) → lookup v j ≡ false → countTrues (setTrueAt j v) ≡ suc (countTrues v)
countTrues-setTrueAt-false {zero}  ()
countTrues-setTrueAt-false zero    (false ∷ _)  _  = refl
countTrues-setTrueAt-false zero    (true  ∷ _)  ()
countTrues-setTrueAt-false (suc j) (false ∷ xs) eq = countTrues-setTrueAt-false j xs eq
countTrues-setTrueAt-false (suc j) (true  ∷ xs) eq = cong suc (countTrues-setTrueAt-false j xs eq)

countTrues-setTrueAt≤ : ∀ {m} (j : Fin m) (v : Vec Bool m) → countTrues (setTrueAt j v) ≤ suc (countTrues v)
countTrues-setTrueAt≤ {zero}  ()
countTrues-setTrueAt≤ zero    (false ∷ _)  = ≤-refl
countTrues-setTrueAt≤ zero    (true  ∷ _)  = m≤n⇒m≤1+n ≤-refl
countTrues-setTrueAt≤ (suc j) (false ∷ xs) = countTrues-setTrueAt≤ j xs
countTrues-setTrueAt≤ (suc j) (true  ∷ xs) = s≤s (countTrues-setTrueAt≤ j xs)

countTrues-supp≤k : ∀ {n k} (τ : Vec (Fin n) k) → countTrues (supp τ) ≤ k
countTrues-supp≤k {n} []      = subst (_≤ 0) (sym (countTrues-falses n)) z≤n
countTrues-supp≤k     (j ∷ τ) = ≤-trans (countTrues-setTrueAt≤ j (supp τ)) (s≤s (countTrues-supp≤k τ))

subset-flipAt-true : ∀ {m} (j : Fin m) (s v : Vec Bool m) → lookup v j ≡ true → subset (flipAt j not s) v ≡ subset s v
subset-flipAt-true {zero}  ()
subset-flipAt-true zero    (false ∷ _)  (true  ∷ _)  _  = refl
subset-flipAt-true zero    (true  ∷ _)  (true  ∷ _)  _  = refl
subset-flipAt-true zero    (_     ∷ _)  (false ∷ _)  ()
subset-flipAt-true (suc j) (false ∷ xs) (_     ∷ ys) eq = subset-flipAt-true j xs ys eq
subset-flipAt-true (suc _) (true  ∷ _)  (false ∷ _)  _  = refl
subset-flipAt-true (suc j) (true  ∷ xs) (true  ∷ ys) eq = subset-flipAt-true j xs ys eq

subset-false-T : ∀ {m} (j : Fin m) (s v : Vec Bool m) → lookup s j ≡ true → lookup v j ≡ false → subset s v ≡ false
subset-false-T {zero}  ()
subset-false-T zero    (true  ∷ _)  (false ∷ _)  _  _  = refl
subset-false-T zero    (false ∷ _)  (_     ∷ _)  () _
subset-false-T zero    (_     ∷ _)  (true  ∷ _)  _  ()
subset-false-T (suc j) (false ∷ xs) (_     ∷ ys) es ev = subset-false-T j xs ys es ev
subset-false-T (suc _) (true  ∷ _)  (false ∷ _)  _  _  = refl
subset-false-T (suc j) (true  ∷ xs) (true  ∷ ys) es ev = subset-false-T j xs ys es ev

subset-flipAt-false-F : ∀ {m} (j : Fin m) (s v : Vec Bool m) → lookup s j ≡ false → lookup v j ≡ false → subset (flipAt j not s) v ≡ false
subset-flipAt-false-F j s v es ev = subset-false-T j (flipAt j not s) v (trans (lookup-flipAt j not s) (cong not es)) ev

subset-setTrueAt-F : ∀ {m} (j : Fin m) (s v : Vec Bool m) → lookup s j ≡ false → subset s (setTrueAt j v) ≡ subset s v
subset-setTrueAt-F {zero}  ()
subset-setTrueAt-F zero    (false ∷ _)  (_     ∷ _)  _  = refl
subset-setTrueAt-F zero    (true  ∷ _)  (_     ∷ _)  ()
subset-setTrueAt-F (suc j) (false ∷ xs) (_     ∷ ys) es = subset-setTrueAt-F j xs ys es
subset-setTrueAt-F (suc _) (true  ∷ _)  (false ∷ _)  _  = refl
subset-setTrueAt-F (suc j) (true  ∷ xs) (true  ∷ ys) es = subset-setTrueAt-F j xs ys es

subset-flipAt-setTrueAt-T : ∀ {m} (j : Fin m) (s v : Vec Bool m) → lookup s j ≡ true → subset (flipAt j not s) v ≡ subset s (setTrueAt j v)
subset-flipAt-setTrueAt-T {zero}  ()
subset-flipAt-setTrueAt-T zero    (true  ∷ _)  (_     ∷ _)  _  = refl
subset-flipAt-setTrueAt-T zero    (false ∷ _)  (_     ∷ _)  ()
subset-flipAt-setTrueAt-T (suc j) (false ∷ xs) (_     ∷ ys) es = subset-flipAt-setTrueAt-T j xs ys es
subset-flipAt-setTrueAt-T (suc _) (true  ∷ _)  (false ∷ _)  _  = refl
subset-flipAt-setTrueAt-T (suc j) (true  ∷ xs) (true  ∷ ys) es = subset-flipAt-setTrueAt-T j xs ys es

countBy-allBools-suc :
  ∀ {k} (p : Vec Bool (suc k) → Bool) →
  countBy p (allBools (suc k))
  ≡ countBy (λ bs → p (false ∷ bs)) (allBools k) + countBy (λ bs → p (true ∷ bs)) (allBools k)
countBy-allBools-suc {k} p =
  trans (sym (sumN-countBy p (allBools (suc k))))
    (trans (sumN-append (λ bs → if p bs then 1 else 0) (mapL (false ∷_) (allBools k)) (mapL (true ∷_) (allBools k)))
      (cong₂ _+_
        (trans (sumN-map (λ bs → if p bs then 1 else 0) (false ∷_) (allBools k))
               (sumN-countBy (λ bs → p (false ∷ bs)) (allBools k)))
        (trans (sumN-map (λ bs → if p bs then 1 else 0) (true  ∷_) (allBools k))
               (sumN-countBy (λ bs → p (true  ∷ bs)) (allBools k)))))

-- Core fiber-counting lemma (proved by induction on τ from right to left):
-- Starting from state s in the second half, the number of flag vectors bs ∈ allBools k
-- that drive s to (falses n) is:
--   2^(k ∸ |supp τ|)  if s ⊆ supp τ  (each lamp outside supp τ is never flipped again, so must already be false),
--   0                  otherwise.
-- Why? Processing step j from the front:
--   - If j already appears in the tail τ (lookup (supp τ) j = true), both choices b=false and b=true
--     reach a state still ⊆ supp τ, doubling the count (1 + 1 = 2×).
--   - If j is the LAST occurrence of lamp j (lookup (supp τ) j = false), then depending on s[j]
--     (false vs true), EXACTLY ONE of b=false or b=true leaves lamp j false for the rest of the tail,
--     so the count stays 2^(k' ∸ c) = 2^((1+k') ∸ (1+c)).
count-lift :
  ∀ {n k} (τ : Vec (Fin n) k) (s : Vec Bool n) →
  countBy (λ bs → eqVec (runCond true s τ bs) (falses n)) (allBools k)
  ≡ (if subset s (supp τ) then pow2 (k ∸ countTrues (supp τ)) else 0)
count-lift {n} [] s =
  trans (sym (sumN-countBy (λ bs → eqVec (runCond true s [] bs) (falses n)) (allBools 0)))
    (trans (+-identityʳ (if eqVec s (falses n) then 1 else 0))
      (trans (cong (λ b → if b then 1 else 0) (sym (subset-eqVec-falses s)))
             (aux (subset s (falses n)))))
  where
    aux : ∀ b → (if b then 1 else 0) ≡ (if b then pow2 (0 ∸ countTrues (falses n)) else 0)
    aux true  = sym (cong (λ u → pow2 (0 ∸ u)) (countTrues-falses n))
    aux false = refl
count-lift {n} {suc k'} (j ∷ τ) s = trans split-step (case-v (lookup v j) refl)
  where
    v = supp τ
    c = countTrues v

    split-step =
      trans (countBy-allBools-suc (λ bs → eqVec (runCond true s (j ∷ τ) bs) (falses n)))
            (cong₂ _+_ (count-lift τ s) (count-lift τ (flipAt j not s)))

    dbl-pow : ∀ b → ((if b then pow2 (k' ∸ c) else 0) + (if b then pow2 (k' ∸ c) else 0))
                  ≡ (if b then pow2 (suc k' ∸ c) else 0)
    dbl-pow false = refl
    dbl-pow true  =
      trans (cong (pow2 (k' ∸ c) +_) (sym (+-identityʳ (pow2 (k' ∸ c)))))
            (sym (cong pow2 (+-∸-assoc 1 (countTrues-supp≤k τ))))

    case-v : ∀ bv → lookup v j ≡ bv →
             ((if subset s v then pow2 (k' ∸ c) else 0) + (if subset (flipAt j not s) v then pow2 (k' ∸ c) else 0))
             ≡ (if subset s (setTrueAt j v) then pow2 (suc k' ∸ countTrues (setTrueAt j v)) else 0)
    case-v true ev =
      trans (cong (λ b → (if subset s v then pow2 (k' ∸ c) else 0) + (if b then pow2 (k' ∸ c) else 0))
                  (subset-flipAt-true j s v ev))
        (trans (dbl-pow (subset s v))
               (sym (cong (λ u → if subset s u then pow2 (suc k' ∸ countTrues u) else 0) (setTrueAt-id j v ev))))
    case-v false ev =
      trans (sub-s (lookup s j) refl)
            (cong (λ u → if subset s (setTrueAt j v) then pow2 u else 0)
                  (sym (cong (suc k' ∸_) (countTrues-setTrueAt-false j v ev))))
      where
        sub-s : ∀ bs → lookup s j ≡ bs →
                ((if subset s v then pow2 (k' ∸ c) else 0) + (if subset (flipAt j not s) v then pow2 (k' ∸ c) else 0))
                ≡ (if subset s (setTrueAt j v) then pow2 (k' ∸ c) else 0)
        sub-s false es =
          trans (cong ((if subset s v then pow2 (k' ∸ c) else 0) +_)
                      (cong (λ b → if b then pow2 (k' ∸ c) else 0) (subset-flipAt-false-F j s v es ev)))
            (trans (+-identityʳ (if subset s v then pow2 (k' ∸ c) else 0))
                   (sym (cong (λ b → if b then pow2 (k' ∸ c) else 0) (subset-setTrueAt-F j s v es))))
        sub-s true es =
          cong₂ (λ a b → (if a then pow2 (k' ∸ c) else 0) + (if b then pow2 (k' ∸ c) else 0))
                (subset-false-T j s v es ev) (subset-flipAt-setTrueAt-T j s v es)

-- Summing N-validity over the 2^k flag vectors bs in the fiber of τ:
-- gives 2^(k ∸ n) when runFlip (falses n) τ ≡ trues n (since supp τ = trues n has size n),
-- and 0 otherwise.
N-fiber-count :
  ∀ {n k} (τ : Vec (Fin n) k) →
  sumN (λ bs → if validN {n} (liftSeq τ bs) then 1 else 0) (allBools k)
  ≡ (if eqVec (runFlip (falses n) τ) (trues n) then pow2 (k ∸ n) else 0)
N-fiber-count {n} {k} τ =
  trans (sumN-cong (λ bs → cong (λ b → if b then 1 else 0) (validN-lift {n} τ bs)) (allBools k))
        (aux (eqVec (runFlip (falses n) τ) (trues n)) refl)
  where
    aux : ∀ b → eqVec (runFlip (falses n) τ) (trues n) ≡ b →
          sumN (λ bs → if andB (eqVec (runFlip (falses n) τ) (trues n))
                               (eqVec (runCond true (falses n) τ bs) (falses n))
                       then 1 else 0) (allBools k)
          ≡ (if b then pow2 (k ∸ n) else 0)
    aux false eq =
      trans (sumN-cong (λ bs → cong (λ c → if andB c (eqVec (runCond true (falses n) τ bs) (falses n)) then 1 else 0) eq) (allBools k))
            (sumN-zero (allBools k))
    aux true eq =
      trans (sumN-cong (λ bs → cong (λ c → if andB c (eqVec (runCond true (falses n) τ bs) (falses n)) then 1 else 0) eq) (allBools k))
        (trans (sumN-countBy (λ bs → eqVec (runCond true (falses n) τ bs) (falses n)) (allBools k))
          (trans (count-lift τ (falses n))
            (trans (cong (λ b → if b then pow2 (k ∸ countTrues (supp τ)) else 0) (subset-falses (supp τ)))
                   (cong (λ u → pow2 (k ∸ u))
                         (trans (cong countTrues (runFlip-trues→supp τ (eqVec-true eq))) (countTrues-trues n))))))

------------------------------------------------------------------------
-- 8.7 Main counting theorems, vanishing, and positivity
------------------------------------------------------------------------

-- Main identity: summing N-fiber-count over all τ and factoring out 2^(k ∸ n) gives N = 2^(k ∸ n) * M.
count-relation : ∀ n k → N-count n k ≡ pow2 (k ∸ n) * M-count n k
count-relation n k =
  trans N-eq (sym (trans (cong (pow2 (k ∸ n) *_) (M-count-eq n k))
                         (trans (sym (sumN-*ˡ (pow2 (k ∸ n)) (λ τ → if eqVec (runFlip (falses n) τ) (trues n) then 1 else 0) (allFirstSeq n k)))
                                (sumN-cong (λ τ → aux (eqVec (runFlip (falses n) τ) (trues n))) (allFirstSeq n k)))))
  where
    N-eq = trans (sym (sumN-countBy (validN {n} {k}) (allSeq n k)))
                 (trans (sumN-allSeq-ψ n k (λ is → if validN {n} {k} is then 1 else 0))
                        (sumN-cong (N-fiber-count {n}) (allFirstSeq n k)))

    aux : ∀ b → pow2 (k ∸ n) * (if b then 1 else 0) ≡ (if b then pow2 (k ∸ n) else 0)
    aux true  = *-identityʳ (pow2 (k ∸ n))
    aux false = *-zeroʳ (pow2 (k ∸ n))

countTrues-flipAt : ∀ {m} (j : Fin m) (s : Vec Bool m) → countTrues (flipAt j not s) ≤ suc (countTrues s)
countTrues-flipAt {zero}  ()
countTrues-flipAt zero    (false ∷ _)  = ≤-refl
countTrues-flipAt zero    (true  ∷ _)  = m≤n⇒m≤1+n (m≤n⇒m≤1+n ≤-refl)
countTrues-flipAt (suc j) (false ∷ xs) = countTrues-flipAt j xs
countTrues-flipAt (suc j) (true  ∷ xs) = s≤s (countTrues-flipAt j xs)

countTrues-runFlip : ∀ {m k} (s : Vec Bool m) (τ : Vec (Fin m) k) → countTrues (runFlip s τ) ≤ countTrues s + k
countTrues-runFlip s [] = subst (countTrues s ≤_) (sym (+-identityʳ (countTrues s))) ≤-refl
countTrues-runFlip {k = suc k} s (j ∷ τ) =
  ≤-trans (countTrues-runFlip (flipAt j not s) τ)
    (subst (countTrues (flipAt j not s) + k ≤_) (sym (+-suc (countTrues s) k)) (+-monoˡ-≤ k (countTrues-flipAt j s)))

even-double : ∀ n → Even (n + n)
even-double zero    = evenZ
even-double (suc n) = subst Even (cong suc (sym (+-suc n n))) (evenS (even-double n))

even-cancelˡ : ∀ {a b} → Even (a + b) → Even a → Even b
even-cancelˡ e         evenZ      = e
even-cancelˡ (evenS e) (evenS ea) = even-cancelˡ e ea

toggle-parity : ∀ {m} (j : Fin m) (s : Vec Bool m) a → Even (a + countTrues s) → Even (suc a + countTrues (flipAt j not s))
toggle-parity {zero}  ()
toggle-parity zero    (false ∷ xs) a e = subst Even (sym (cong suc (+-suc a (countTrues xs)))) (evenS e)
toggle-parity zero    (true  ∷ xs) a e = subst Even (+-suc a (countTrues xs)) e
toggle-parity (suc j) (false ∷ xs) a e = toggle-parity j xs a e
toggle-parity (suc j) (true  ∷ xs) a e =
  subst Even (sym (+-suc (suc a) (countTrues (flipAt j not xs))))
    (toggle-parity j xs (suc a) (subst Even (+-suc a (countTrues xs)) e))

runFlip-parity : ∀ {m k} a (s : Vec Bool m) (τ : Vec (Fin m) k) → Even (a + countTrues s) → Even ((a + k) + countTrues (runFlip s τ))
runFlip-parity a s [] e = subst (λ u → Even (u + countTrues s)) (sym (+-identityʳ a)) e
runFlip-parity {k = suc k} a s (j ∷ τ) e =
  subst (λ u → Even (u + countTrues (runFlip (flipAt j not s) τ)))
        (sym (+-suc a k))
        (runFlip-parity (suc a) (flipAt j not s) τ (toggle-parity j s a e))

-- Vanishing lemmas: if runFlip (falses n) τ ≡ trues n, then at least n steps are needed (n ≤ k)
-- and each toggle changes (step_count + on_lamps) by an even amount, so k ∸ n must be even.
τ-n≤k : ∀ {n k} (τ : Vec (Fin n) k) → eqVec (runFlip (falses n) τ) (trues n) ≡ true → n ≤ k
τ-n≤k {n} {k} τ eq =
  subst (_≤ k) (countTrues-trues n)
    (subst (_≤ k) (cong countTrues (eqVec-true {xs = runFlip (falses n) τ} {ys = trues n} eq))
      (subst (countTrues (runFlip (falses n) τ) ≤_) (cong (_+ k) (countTrues-falses n))
        (countTrues-runFlip (falses n) τ)))

τ-even : ∀ {n k} (τ : Vec (Fin n) k) → eqVec (runFlip (falses n) τ) (trues n) ≡ true → Even (k ∸ n)
τ-even {n} {k} τ eq = even-cancelˡ e₄ (even-double n)
  where
    e₀ = subst (λ u → Even (0 + u)) (sym (countTrues-falses n)) evenZ
    e₁ = runFlip-parity 0 (falses n) τ e₀
    e₂ = subst (λ u → Even (k + u)) (countTrues-trues n)
               (subst (λ v → Even (k + countTrues v)) (eqVec-true {xs = runFlip (falses n) τ} {ys = trues n} eq) e₁)
    eq-kn = begin
      k + n             ≡⟨ cong (_+ n) (sym (k∸n+n≡k (τ-n≤k τ eq))) ⟩
      ((k ∸ n) + n) + n ≡⟨ +-assoc (k ∸ n) n n ⟩
      (k ∸ n) + (n + n) ≡⟨ +-comm (k ∸ n) (n + n) ⟩
      (n + n) + (k ∸ n) ∎
    e₄ = subst Even eq-kn e₂

M-count-zero-below : ∀ n k → k < n → M-count n k ≡ 0
M-count-zero-below n k k<n =
  trans (M-count-eq n k)
    (trans (sumN-cong (λ τ → aux τ (eqVec (runFlip (falses n) τ) (trues n)) refl) (allFirstSeq n k))
           (sumN-zero (allFirstSeq n k)))
  where
    aux : ∀ τ b → eqVec (runFlip (falses n) τ) (trues n) ≡ b → (if b then 1 else 0) ≡ 0
    aux _ false _  = refl
    aux τ true  eq = ⊥-elim (<⇒≱ k<n (τ-n≤k τ eq))

M-count-zero-odd : ∀ n k → ¬ Even (k ∸ n) → M-count n k ≡ 0
M-count-zero-odd n k ¬even =
  trans (M-count-eq n k)
    (trans (sumN-cong (λ τ → aux τ (eqVec (runFlip (falses n) τ) (trues n)) refl) (allFirstSeq n k))
           (sumN-zero (allFirstSeq n k)))
  where
    aux : ∀ τ b → eqVec (runFlip (falses n) τ) (trues n) ≡ b → (if b then 1 else 0) ≡ 0
    aux _ false _  = refl
    aux τ true  eq = ⊥-elim (¬even (τ-even {n} {k} τ eq))

N-count-zero-below : ∀ n k → k < n → N-count n k ≡ 0
N-count-zero-below n k k<n =
  trans (count-relation n k) (trans (cong (pow2 (k ∸ n) *_) (M-count-zero-below n k k<n)) (*-zeroʳ (pow2 (k ∸ n))))

N-count-zero-odd : ∀ n k → ¬ Even (k ∸ n) → N-count n k ≡ 0
N-count-zero-odd n k ¬even =
  trans (count-relation n k) (trans (cong (pow2 (k ∸ n) *_) (M-count-zero-odd n k ¬even)) (*-zeroʳ (pow2 (k ∸ n))))

count-relation-exact : ∀ n k → pow2 n * N-count n k ≡ pow2 k * M-count n k
count-relation-exact n k with n ≤? k
... | yes n≤k =
  trans (cong (pow2 n *_) (count-relation n k))
    (trans (sym (*-assoc (pow2 n) (pow2 (k ∸ n)) (M-count n k)))
      (trans (cong (_* M-count n k) (sym (pow2-+ n (k ∸ n))))
             (cong (λ e → pow2 e * M-count n k) (trans (+-comm n (k ∸ n)) (k∸n+n≡k n≤k)))))
... | no ¬n≤k =
  trans (cong (pow2 n *_) (N-count-zero-below n k (≰⇒> ¬n≤k)))
    (trans (*-zeroʳ (pow2 n))
      (sym (trans (cong (pow2 k *_) (M-count-zero-below n k (≰⇒> ¬n≤k))) (*-zeroʳ (pow2 k)))))

-- Official IMO 2008 Problem 5 statements (for k ≥ n with k - n even, and for k = n + d with d even).
imo-2008-p5 : ∀ n k → n ≤ k → Even (k ∸ n) → N-count n k ≡ pow2 (k ∸ n) * M-count n k
imo-2008-p5 n k _ _ = count-relation n k

imo-2008-p5-+ : ∀ n d → Even d → N-count n (n + d) ≡ pow2 d * M-count n (n + d)
imo-2008-p5-+ n d _ = subst (λ r → N-count n (n + d) ≡ pow2 r * M-count n (n + d)) (+-∸-cancel n d) (count-relation n (n + d))

------------------------------------------------------------------------
-- 8.8 Explicit witness for positivity (0 < M-count, 0 < N-count)
------------------------------------------------------------------------

-- Minimal monomorphic list membership relation used solely to exhibit an explicit witness in M-count-pos.
data _∈_ {A : Set} (x : A) : List A → Set where
  here  : ∀ {xs} → x ∈ cons x xs
  there : ∀ {y xs} → x ∈ xs → x ∈ cons y xs

∈-mapL : ∀ {A B : Set} (f : A → B) {x xs} → x ∈ xs → f x ∈ mapL f xs
∈-mapL f here      = here
∈-mapL f (there m) = there (∈-mapL f m)

∈-appendLˡ : ∀ {A : Set} {x} xs ys → x ∈ xs → x ∈ appendL xs ys
∈-appendLˡ nil         _  ()
∈-appendLˡ {A = A} (cons _ xs) ys here =
  here {xs = appendL {A = A} xs ys}
∈-appendLˡ {A = A} {x = x} (cons y xs) ys (there m) =
  there {y = y} {xs = appendL {A = A} xs ys}
    (∈-appendLˡ {A = A} {x = x} xs ys m)

∈-appendLʳ : ∀ {A : Set} {x} xs ys → x ∈ ys → x ∈ appendL xs ys
∈-appendLʳ nil         _  m = m
∈-appendLʳ {A = A} {x = x} (cons y xs) ys m =
  there {y = y} {xs = appendL {A = A} xs ys}
    (∈-appendLʳ {A = A} {x = x} xs ys m)

∈-concatMapL : ∀ {A B : Set} (g : A → List B) xs {x y} → x ∈ xs → y ∈ g x → y ∈ concatMapL g xs
∈-concatMapL _ nil          ()        _
∈-concatMapL {A = A} {B = B} g (cons _ xs) {x = x} {y = y} here ygx =
  ∈-appendLˡ {A = B} {x = y} (g x) (concatMapL {A = A} {B = B} g xs) ygx
∈-concatMapL {A = A} {B = B} g (cons x' xs) {x = x} {y = y} (there m) ygx =
  ∈-appendLʳ {A = B} {x = y} (g x') (concatMapL {A = A} {B = B} g xs)
    (∈-concatMapL {A = A} {B = B} g xs {x = x} {y = y} m ygx)

-- Completeness of allFin and allFirstSeq: every index / first-half sequence appears in the enumeration.
allFin-complete : ∀ {m} (i : Fin m) → i ∈ allFin m
allFin-complete zero    = here
allFin-complete (suc i) = there (∈-mapL suc (allFin-complete i))

allFirstSeq-complete : ∀ {n k} (τ : Vec (Fin n) k) → τ ∈ allFirstSeq n k
allFirstSeq-complete []      = here
allFirstSeq-complete {n} {suc k} (j ∷ τ) =
  ∈-concatMapL (λ i → mapL (i ∷_) (allFirstSeq n k)) (allFin n)
    (allFin-complete j) (∈-mapL (j ∷_) (allFirstSeq-complete τ))

∈-sumN-pos : ∀ {A : Set} (f : A → ℕ) {x xs} → x ∈ xs → 0 < f x → 0 < sumN f xs
∈-sumN-pos f {x} here      fx>0 = ≤-trans fx>0 (m≤m+n (f x) _)
∈-sumN-pos f     (there m) fx>0 = ≤-trans (∈-sumN-pos f m fx>0) (m≤n+m _ _)

-- Explicit M-solution witness for n = suc n' and k = n + d (with Even d):
--   ex = allFinV (suc n') ++ repeatZ d
-- First flip every lamp 0..n' once (turning all n lamps ON), then flip lamp 0 an even number d of times.
repeatZ : ∀ {m} d → Vec (Fin (suc m)) d
repeatZ zero    = []
repeatZ (suc d) = zero ∷ repeatZ d

runFlip-++ : ∀ {m k₁ k₂} (s : Vec Bool m) (τ₁ : Vec (Fin m) k₁) (τ₂ : Vec (Fin m) k₂) →
             runFlip s (τ₁ ++ τ₂) ≡ runFlip (runFlip s τ₁) τ₂
runFlip-++ s []      _  = refl
runFlip-++ s (j ∷ τ) τ₂ = runFlip-++ (flipAt j not s) τ τ₂

runFlip-tabulate : ∀ {m k} b (s : Vec Bool m) (f : Fin k → Fin m) →
                   runFlip (b ∷ s) (tabulate (λ i → suc (f i))) ≡ b ∷ runFlip s (tabulate f)
runFlip-tabulate {_} {zero}  _ _ _ = refl
runFlip-tabulate {_} {suc _} b s f = runFlip-tabulate b (flipAt (f zero) not s) (λ i → f (suc i))

runFlip-allFinV : ∀ m → runFlip (falses m) (allFinV m) ≡ trues m
runFlip-allFinV zero    = refl
runFlip-allFinV (suc m) = trans (runFlip-tabulate true (falses m) id) (cong (true ∷_) (runFlip-allFinV m))

runFlip-repeatZ : ∀ {m} b (s : Vec Bool m) {d} → Even d → runFlip (b ∷ s) (repeatZ d) ≡ b ∷ s
runFlip-repeatZ _ _ evenZ          = refl
runFlip-repeatZ b s (evenS {d} ed) = trans (cong (λ x → runFlip (x ∷ s) (repeatZ d)) (not-involutive b)) (runFlip-repeatZ b s ed)

-- Non-degeneracy: M > 0 and N > 0 whenever n > 0 and d is even, so the ratio N / M = 2^d is well-defined.
M-count-pos : ∀ n d → 0 < n → Even d → 0 < M-count n (n + d)
M-count-pos zero     _ () _
M-count-pos (suc n') d _ ed =
  subst (0 <_) (sym (M-count-eq (suc n') (suc n' + d)))
        (∈-sumN-pos (λ τ → if eqVec (runFlip (falses (suc n')) τ) (trues (suc n')) then 1 else 0)
                    (allFirstSeq-complete ex)
                    (subst (λ b → 0 < (if b then 1 else 0)) (sym ex-ok) (s≤s z≤n)))
  where
    ex : Vec (Fin (suc n')) (suc n' + d)
    ex = allFinV (suc n') ++ repeatZ d

    ex-run = trans (runFlip-++ (falses (suc n')) (allFinV (suc n')) (repeatZ d))
               (trans (cong (λ s → runFlip s (repeatZ d)) (runFlip-allFinV (suc n')))
                      (runFlip-repeatZ true (trues n') ed))

    ex-ok = trans (cong (λ s → eqVec s (trues (suc n'))) ex-run) (eqVec-refl (trues (suc n')))

N-count-pos : ∀ n d → 0 < n → Even d → 0 < N-count n (n + d)
N-count-pos n d 0<n ed =
  subst (0 <_) (sym (imo-2008-p5-+ n d ed)) (*-pos (pow2-suc d) (M-count-pos n d 0<n ed))