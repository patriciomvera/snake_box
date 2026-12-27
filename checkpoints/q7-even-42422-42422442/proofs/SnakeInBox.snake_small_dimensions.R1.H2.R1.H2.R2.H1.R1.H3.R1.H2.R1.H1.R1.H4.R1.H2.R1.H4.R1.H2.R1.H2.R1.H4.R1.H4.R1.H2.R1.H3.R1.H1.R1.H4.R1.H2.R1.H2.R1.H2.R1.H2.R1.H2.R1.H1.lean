import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit012347
namespace Q7.Orbit012347
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit012347
namespace Cert012347
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert012347
namespace Q7.Orbit012347
open Cert012347
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s36406 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 855787295239290930) (lf 57349)) (node (lf 59926403964965) (lf 1080950780309930014) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893214411) (lf 122604673400840) (lf 13893214411) (lf 13893214411)) (node (lf 15906726091) (lf 140753863868428) (lf 15906726091) (lf 15906726091))) (node (node (lf 109962438189188) (lf 107212987695134) (lf 8707800059272789360708) (lf 109962438189188)) (node (lf 1387172460260261908) (lf 7600878308063751618604) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 62128917192777) (lf 116011094655026) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419347177) (lf 7674647256766074994708) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1261056275651919880) (lf 927843788759089210) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1564735) (lf 7527172402059630149686) (lf 1564735) (lf 1564735)) (node (lf 14564368585) (lf 7231862342004387381256) (lf 14564368585) (lf 14564368585)) (node (lf 17114816699) (lf 936849888300892216) (lf 17114816699) (lf 17114816699))) (node (node (lf 3020201989) (lf 8322285603) (lf 3020201989) (lf 3020201989)) (node (lf 1613893) (lf 9371864829330008408128) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 140747420631052) (lf 1990819) (lf 1990819)) (node (lf 3490079) (lf 8707908128071660404772) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597579) (lf 3309923) (lf 1062952878501363768) (lf 1597579)) (node (lf 1564843) (lf 7527091329569755938856) (lf 1564843) (lf 1564843)) (node (lf 114912724082885) (lf 116011630624780) (lf 114912724082885) (lf 114912724082885)) (node (lf 110016824868412175078228012) (lf 7674611224670521081870) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 2080497675) (lf 107213658783784) (lf 2080497675) (lf 2080497675)) (node (lf 135802102669479) (lf 7527136367765052981292) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728707) (lf 17181696188) (lf 1728707) (lf 1728707)) (node (lf 8389566579) (lf 1153025968144105492) (lf 8389566579) (lf 8389566579))) (node (node (lf 10671579283) (lf 918841539252813888) (lf 10671579283) (lf 10671579283)) (node (lf 12953575607) (lf 1144014369366736950) (lf 12953575607) (lf 12953575607)) (node (lf 2056415) (lf 8560090965708674318344) (lf 2056415) (lf 2056415)) (node (lf 115457101795695841518534718) (lf 1071971071261786192) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 100616656707719) (lf 7379454321087469649950) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412670170696942895236) (lf 7822338331533634011208) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 103365099159564) (lf 15638241477) (lf 15638241477)) (node (lf 3309867) (lf 855787294433984550) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 1153055657374416952) (lf 11074084997)) (node (lf 1581225) (lf 7527136365566029725736) (lf 1581225) (lf 1581225)) (node (lf 100949364644900102929465414) (lf 140751649538068) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203907735787) (lf 8707800029585975410702) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1225023080049508360) (lf 954870334929666092) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 466985) (lf 918828890305691692) (lf 466985) (lf 466985)) (node (lf 729159) (lf 103363219914760) (lf 729159) (lf 729159)) (node (lf 2023607) (lf 936838893184614436) (lf 2023607) (lf 2023607))) (node (node (lf 120958896783508) (lf 109962102308936) (lf 120958896783508) (lf 120958896783508)) (node (lf 9371810785588751548574) (lf 900822188377571386) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 14832804045) (lf 9002866866674037407752) (lf 14832804045) (lf 14832804045)) (node (lf 3187075) (lf 846770199440212004) (lf 3187075) (lf 3187075))) (node (node (lf 57728185999369) (lf 774706005648179230) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933166948361) (lf 1144024264971616328) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 1098971775351734284) (lf 16040911047) (lf 16040911047)) (node (lf 3211583) (lf 1153055656166457382) (lf 3211583) (lf 3211583)))) (node (node (node (lf 11208417415) (lf 3441023) (lf 1098992670905106512) (lf 11208417415)) (node (lf 1089971177395601554) (lf 8855355982071061905448) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 44535523156041) (lf 1004403882979688484) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856946257) (lf 6567779561946705330196) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14295408787) (lf 927848737836482614) (lf 14295408787) (lf 14295408787)) (node (lf 138001394393267) (lf 7084387493895012302902) (lf 138001394393267) (lf 138001394393267)) (node (lf 2023635) (lf 7674512142180183867400) (lf 2023635) (lf 2023635)) (node (lf 17248886969) (lf 882798996190953514) (lf 17248886969) (lf 17248886969))) (node (node (lf 8191210140627843104910) (lf 1080977171206242382) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953559225) (lf 1144016568389992506) (lf 12953559225) (lf 12953559225)) (node (lf 876645) (lf 738668406630367244) (lf 876645) (lf 876645)) (node (lf 3440913) (lf 9002839860469435924516) (lf 3440913) (lf 3440913))) (node (node (lf 15637749897) (lf 8855301933377975222302) (lf 15637749897) (lf 15637749897)) (node (lf 128107668906181) (lf 113258019946574) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257865) (lf 114361826410508) (lf 15638257865) (lf 15638257865)) (node (lf 3490121) (lf 1098981674580869162) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 1062952878098710578) (lf 77978150488493595035746308)) (node (lf 11068532857727317475340) (lf 7084324435803647606824) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13893197963) (lf 116011094310920) (lf 13893197963) (lf 13893197963)) (node (lf 16846250155) (lf 103364831592462) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885804043) (lf 107212987924510) (lf 1153052359644790852) (lf 2885804043)) (node (lf 31339772796967) (lf 819749698503360556) (lf 31339772796967) (lf 31339772796967)) (node (lf 114912858317001) (lf 140751649783858) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175177937) (lf 846777894947979284) (lf 16175177937) (lf 16175177937))) (node (node (lf 1261056277933621256) (lf 102265520914490) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 35738356211743) (lf 9371846809433940754486) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007709) (lf 1153011673687425032) (lf 1007709) (lf 1007709)) (node (lf 68727732084845) (lf 140749837697080) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1026915284316102818) (lf 139648916504672) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 97926681115943859833552900) (lf 927847084676726848) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 97867272699916) (lf 7315726437) (lf 7315726437)) (node (lf 3227941) (lf 1153051257985663012) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3228009) (lf 1153025970560024632) (lf 1089541)) (node (lf 1368207) (lf 819747499480105000) (lf 1368207) (lf 1368207)) (node (lf 130306155323589) (lf 134154579509260) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057627309) (lf 846777894545326094) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 113810124955787) (lf 819749701120606252) (lf 113810124955787) (lf 113810124955787)) (node (lf 9076653869361651925142) (lf 8855301941074556616748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327135043605) (lf 1062965524495695952) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662549) (lf 1153049057888632852) (lf 16443662549) (lf 16443662549))) (node (node (lf 12550627467) (lf 105564055797824) (lf 12550627467) (lf 12550627467)) (node (lf 17114341567) (lf 7379562422871689527354) (lf 17114341567) (lf 17114341567)) (node (lf 1728667) (lf 7674674271766769500168) (lf 1728667) (lf 1728667)) (node (lf 141304358887615) (lf 140753058922600) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 127005875298439) (lf 756691605259616286) (lf 127005875298439) (lf 127005875298439)) (node (lf 6912811079) (lf 927851480844189768) (lf 6912811079) (lf 6912811079)) (node (lf 15906676901) (lf 1062939679260966924) (lf 15906676901) (lf 15906676901)) (node (lf 3277107) (lf 1062952877293404198) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 1062953978281427006) (lf 13221798021)) (node (lf 16174653609) (lf 8855301938875533361192) (lf 16174653609) (lf 16174653609)) (node (lf 100949364644899552838074382) (lf 122606553661476) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192058063) (lf 1153051256509267982) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1204243) (lf 1080971124496269356) (lf 1204243) (lf 1204243)) (node (lf 12416639145) (lf 927836089560449068) (lf 12416639145) (lf 12416639145)) (node (lf 974931) (lf 140746615259144) (lf 974931) (lf 974931)) (node (lf 17114783927) (lf 1098968479770247204) (lf 17114783927) (lf 17114783927))) (node (node (lf 10551960982613777399830) (lf 1144024269602144328) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 175926223028280) (lf 918836586887086138) (lf 175926223028280) (lf 175926223028280)) (node (lf 778319) (lf 8560226073697495678984) (lf 778319) (lf 778319)) (node (lf 3260675) (lf 1153014974101405732) (lf 3260675) (lf 3260675))) (node (node (lf 12416524455) (lf 8855256897381701435422) (lf 12416524455) (lf 12416524455)) (node (lf 99135164195684672269221896) (lf 954875277631717452) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9076870068535266164902) (lf 1062947375842476044) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440961) (lf 1153019372550635562) (lf 3440961) (lf 3440961)))) (node (node (node (lf 73735) (lf 10939531331) (lf 1099005865044639848) (lf 73735)) (node (lf 3825623061) (lf 954855486422417448) (lf 3825623061) (lf 3825623061)) (node (lf 53331750412361) (lf 140752454975524) (lf 53331750412361) (lf 53331750412361)) (node (lf 1657386792662171728) (lf 7674584206371291693076) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 253975) (lf 100062001127478) (lf 253975) (lf 253975)) (node (lf 138001260109995) (lf 837769592691966006) (lf 138001260109995) (lf 138001260109995)) (node (lf 1826967) (lf 801728703729385480) (lf 1826967) (lf 1826967)) (node (lf 1153056760913526968) (lf 1098971778305130538) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 12886220958) (lf 1144027568137027662) (lf 12886220958) (lf 12886220958)) (node (lf 17248559293) (lf 7527172407557188288576) (lf 17248559293) (lf 17248559293)) (node (lf 1892581) (lf 103363622584332) (lf 1892581) (lf 1892581)) (node (lf 3358995) (lf 936852087592583204) (lf 3358995) (lf 3358995))) (node (node (lf 10994736881380184383522) (lf 900806793335734302) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 119311039013001) (lf 1144027563506499662) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638241449) (lf 134153036005388) (lf 15638241449) (lf 15638241449)) (node (lf 3391821) (lf 1153035865225297962) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 1153035865762168882) (lf 1335429)) (node (lf 103915460059301) (lf 7822194198753371848744) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928820162629) (lf 1062965519663857672) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930667) (lf 6789140487533087719438) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624500363) (lf 837761900606865448) (lf 1153055658985029712) (lf 13624500363)) (node (lf 93696104730989123407855654) (lf 7527109346167288709164) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1080978823360118984) (lf 1062965522885083192) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 9445818464107210014928) (lf 1153022669609173012) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 3959676955) (lf 1080971125435793466) (lf 3959676955) (lf 3959676955)) (node (lf 69823216705591) (lf 927841585239539766) (lf 69823216705591) (lf 69823216705591)) (node (lf 614427) (lf 8781397851398063046664) (lf 614427) (lf 614427)) (node (lf 1711436586065690716) (lf 134153036365940) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1368103) (lf 1144046255204073507) (lf 1368103) (lf 1368103)) (node (lf 125908377215173) (lf 954868682440998976) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852630117) (lf 114359947362316) (lf 7852630117) (lf 7852630117)) (node (lf 3211559) (lf 846770199574429734) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630585349) (lf 3244397) (lf 9002947957855609290808) (lf 4630585349)) (node (lf 1958031) (lf 7527109343968265453608) (lf 1958031) (lf 1958031)) (node (lf 990906280989769924) (lf 140751649488910) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8855504637150434525356) (lf 936852086116188174) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13892706439) (lf 864785690750451747) (lf 13892706439) (lf 13892706439)) (node (lf 1515577) (lf 7600959372857044434988) (lf 1515577) (lf 1515577)) (node (lf 134704738771141) (lf 1099008065611399276) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523800691) (lf 1153055654958497812) (lf 8523800691) (lf 8523800691))) (node (node (lf 12684894357) (lf 105564056027200) (lf 12684894357) (lf 12684894357)) (node (lf 140200551866551) (lf 864793389479493690) (lf 140200551866551) (lf 140200551866551)) (node (lf 9224371956932425629850) (lf 882808890184990728) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099197104318) (lf 140753864228980) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 22542605918217) (lf 6862963501421172195358) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512007) (lf 8855392028460266979400) (lf 13490512007) (lf 13490512007)) (node (lf 7449944167) (lf 103365233393676) (lf 7449944167) (lf 7449944167)) (node (lf 3506485) (lf 1153029267886997542) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2617319431) (lf 3416479) (lf 1044942878306795588) (lf 2617319431)) (node (lf 3959873587) (lf 7822320299542938452008) (lf 3959873587) (lf 3959873587)) (node (lf 131405532717199) (lf 116012436684880) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194319) (lf 801728704534691860) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013723795) (lf 1144008874291871788) (lf 12013723795) (lf 12013723795)) (node (lf 34638576115755) (lf 954857687324721196) (lf 34638576115755) (lf 34638576115755)) (node (lf 974871) (lf 6789041405042750504968) (lf 974871) (lf 974871)) (node (lf 17249001705) (lf 828753601639153702) (lf 17249001705) (lf 17249001705))) (node (node (lf 88521357615247) (lf 112161125564492) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953575613) (lf 8855364999165921312826) (lf 12953575613) (lf 12953575613)) (node (lf 2089183) (lf 1153035862943596552) (lf 2089183) (lf 2089183)) (node (lf 3350935) (lf 7674647265562168016932) (lf 3350935) (lf 3350935))) (node (node (lf 12416524453) (lf 837756398552432670) (lf 12416524453) (lf 12416524453)) (node (lf 128106595147973) (lf 1080976068271931468) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 936849882931986444) (lf 62129453998121) (lf 62129453998121)) (node (lf 3547567) (lf 8707691958588081111082) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4899282953) (lf 878304192522305566) (lf 140753327587436) (lf 4899282953)) (node (lf 7852154901) (lf 1080956277062631464) (lf 7852154901) (lf 7852154901)) (node (lf 6510223439) (lf 950360687853895722) (lf 6510223439) (lf 6510223439)) (node (lf 141303419363565) (lf 8560036929110215540756) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12282159251) (lf 1144014371850010678) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150619963546) (lf 7379562420672666271798) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9076798002143725928598) (lf 882793497022201864) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1153055660596461752) (lf 855781796473192498) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 352291) (lf 116561319559252) (lf 352291) (lf 352291)) (node (lf 141300197695649) (lf 8855337980866691924032) (lf 141300197695649) (lf 141300197695649)) (node (lf 1876131) (lf 1071934784021839884) (lf 1876131) (lf 1876131)) (node (lf 3473689) (lf 1098981674178215972) (lf 3473689) (lf 3473689))) (node (node (lf 12550774955) (lf 7822338308443889827870) (lf 12550774955) (lf 12550774955)) (node (lf 7969930299079227113608) (lf 1080980467123880020) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638012073) (lf 1044949469739221004) (lf 15638012073) (lf 15638012073)) (node (lf 3539277) (lf 1153052357899960362) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 855787295641944120) (lf 1335431)) (node (lf 15906349229) (lf 9371720700947792756776) (lf 15906349229) (lf 15906349229)) (node (lf 100344827939109294114947140) (lf 116009617113100) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722466349) (lf 846767998940528654) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5167489029) (lf 900827139132686376) (lf 1153055660864077932) (lf 5167489029)) (node (lf 101717107957911) (lf 8855274919476792344620) (lf 101717107957911) (lf 101717107957911)) (node (lf 131955422757064) (lf 129756533588076) (lf 131955422757064) (lf 131955422757064)) (node (lf 16577880243) (lf 1044938477575929876) (lf 16577880243) (lf 16577880243))) (node (node (lf 1302683) (lf 1144021520219095098) (lf 1302683) (lf 1302683)) (node (lf 106115691405495) (lf 8855392018564662329398) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810643) (lf 7674611221371986198536) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902529118) (lf 1062957274937262148) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88859811120682653817520134) (lf 139651063988348) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111747289221) (lf 1144019866924875840) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564517) (lf 134151156957196) (lf 7852564517) (lf 7852564517)) (node (lf 3424553) (lf 846777896155938854) (lf 3424553) (lf 3424553)))) (node (node (node (lf 2483200005) (lf 3342703) (lf 8781713129760258621496) (lf 2483200005)) (node (lf 1071961176328683662) (lf 8855274917277769089064) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1062970472298815684) (lf 950367283447365652) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1957999) (lf 140750105985038) (lf 1957999) (lf 1957999))) (node (node (lf 5435940877) (lf 900827139401121836) (lf 5435940877) (lf 5435940877)) (node (lf 4362543159) (lf 900814491796176940) (lf 4362543159) (lf 4362543159)) (node (lf 8117540287063797563540) (lf 87970057125896) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986798647) (lf 828752502127525924) (lf 7986798647) (lf 7986798647))) (node (node (lf 103364831690900) (lf 918844288233209928) (lf 103364831690900) (lf 103364831690900)) (node (lf 12819292319) (lf 7600959380553625829434) (lf 12819292319) (lf 12819292319)) (node (lf 8389402717) (lf 1071960074534895624) (lf 8389402717) (lf 8389402717)) (node (lf 17249067201) (lf 8781397866791225835556) (lf 17249067201) (lf 17249067201))) (node (node (lf 57727112241161) (lf 7600833264370896437278) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486430125394151096454) (lf 109959485063240) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577798375) (lf 828755793682972684) (lf 16577798375) (lf 16577798375)) (node (lf 3522871) (lf 8781695105466144456742) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11208302727) (lf 3539325) (lf 140750643232836) (lf 11208302727)) (node (lf 133602945163411) (lf 9371846801737359360040) (lf 133602945163411) (lf 133602945163411)) (node (lf 8781650092566125297806) (lf 17181696160) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718415) (lf 1062937482922655764) (lf 17114718415) (lf 17114718415))) (node (node (lf 172051) (lf 878307492667850806) (lf 172051) (lf 172051)) (node (lf 105016045559987) (lf 1144008871808598060) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777863) (lf 1152999579059339272) (lf 1777863) (lf 1777863)) (node (lf 17248985273) (lf 140748629737510) (lf 17248985273) (lf 17248985273))) (node (node (lf 87421577519247) (lf 1144026468625399884) (lf 87421577519247) (lf 87421577519247)) (node (lf 141300197744825) (lf 8855392020763685584954) (lf 141300197744825) (lf 141300197744825)) (node (lf 1585320401457348696) (lf 1153051256106614792) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293453) (lf 846777896021721124) (lf 3293453) (lf 3293453))) (node (node (lf 128105521160357) (lf 7379562407478526738462) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595147913) (lf 8855392031758801862734) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282128667113555558440) (lf 1098979471933243404) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3293509) (lf 936852087995236394) (lf 3293509) (lf 3293509)))) (node (node (node (lf 92368171745412) (lf 918841536971112478) (lf 1153049060707205182) (lf 92368171745412)) (node (lf 7852040213) (lf 6863008545114027376684) (lf 7852040213) (lf 7852040213)) (node (lf 5436448841) (lf 1098994318964588586) (lf 5436448841) (lf 5436448841)) (node (lf 16175194345) (lf 8707628896098669903892) (lf 16175194345) (lf 16175194345))) (node (node (lf 819742003734659206) (lf 900822184887795747) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559227) (lf 864791190456238134) (lf 12953559227) (lf 12953559227)) (node (lf 729173) (lf 1098966279136378888) (lf 729173) (lf 729173)) (node (lf 8389615675) (lf 140749435043890) (lf 8389615675) (lf 8389615675))) (node (node (lf 1400995) (lf 131948912312355) (lf 1400995) (lf 1400995)) (node (lf 614467) (lf 7822338327135587500096) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 765693303332175884) (lf 1990891) (lf 1990891)) (node (lf 3359007) (lf 8560226089090658467876) (lf 3359007) (lf 3359007))) (node (node (lf 15772115115) (lf 8855392005370522796062) (lf 15772115115) (lf 15772115115)) (node (lf 8560262142083443753096) (lf 1144046255204073568) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315742763) (lf 140753058463756) (lf 7315742763) (lf 7315742763)) (node (lf 3539279) (lf 7674674294856513683506) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 90117) (lf 3424599) (lf 882808893003563058) (lf 90117)) (node (lf 59926403964941) (lf 9372026940224896368670) (lf 59926403964941) (lf 59926403964941)) (node (lf 15772262603) (lf 950340894362599432) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 6789068429939049660430) (lf 15906726059) (lf 15906726059))) (node (node (lf 1006739467) (lf 1080953531370700830) (lf 1153035866970128452) (lf 1006739467)) (node (lf 1387172460662915092) (lf 7822239236948668891180) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 6510223433) (lf 950373882530496562) (lf 6510223433) (lf 6510223433)) (node (lf 16175177961) (lf 8707664924895688933396) (lf 16175177961) (lf 16175177961))) (node (node (lf 1261056277933637652) (lf 927848738104918074) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 35738356244535) (lf 900819987475267638) (lf 35738356244535) (lf 35738356244535)) (node (lf 1777877) (lf 7674584199774221926408) (lf 1777877) (lf 1777877)) (node (lf 16846315707) (lf 1044936279357980728) (lf 16846315707) (lf 16846315707))) (node (node (lf 6778363941) (lf 10939760736) (lf 6778363941) (lf 6778363941)) (node (lf 46734412161093) (lf 7822347334334842257472) (lf 46734412161093) (lf 46734412161093)) (node (lf 1597603) (lf 90170691190796) (lf 1597603) (lf 1597603)) (node (lf 3522847) (lf 8781695104366632828964) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335443) (lf 3342691) (lf 1071960077756121144) (lf 1335443)) (node (lf 1400975) (lf 7822239234749645635624) (lf 1400975) (lf 1400975)) (node (lf 130306155323595) (lf 116012436029452) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057873101) (lf 1153014972625010702) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5301854223) (lf 1080971124227833896) (lf 5301854223) (lf 5301854223)) (node (lf 100617327796375) (lf 7600923344060025405484) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990867) (lf 950373883738456132) (lf 1990867) (lf 1990867)) (node (lf 7852679253) (lf 9002893894868871446548) (lf 7852679253) (lf 7852679253))) (node (node (lf 10671579275) (lf 927848738507571264) (lf 10671579275) (lf 10671579275)) (node (lf 106115691372703) (lf 1080963974449463350) (lf 106115691372703) (lf 106115691372703)) (node (lf 1826971) (lf 1153019370268934152) (lf 1826971) (lf 1826971)) (node (lf 141304358985975) (lf 1098992669026058320) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 12282290311) (lf 7527028273677414498334) (lf 12282290311) (lf 12282290311)) (node (lf 8412670172895966150788) (lf 918844281589432392) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241445) (lf 882795691481792524) (lf 15638241445) (lf 15638241445)) (node (lf 3326251) (lf 882808892198256678) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221568645) (lf 3506545) (lf 882809993186279486) (lf 13221568645)) (node (lf 1974441) (lf 7600923341861002149928) (lf 1974441) (lf 1974441)) (node (lf 100948774286038799349235726) (lf 140752454844436) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192090831) (lf 8781587005880947834894) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 149538950201356) (lf 94568939520044) (lf 149538950201356) (lf 149538950201356)) (node (lf 4362543145) (lf 9371864818334892130348) (lf 4362543145) (lf 4362543145)) (node (lf 974937) (lf 855758700151930888) (lf 974937) (lf 974937)) (node (lf 17114783987) (lf 1044925284241702948) (lf 17114783987) (lf 17114783987))) (node (node (lf 120958896832660) (lf 109964249792584) (lf 120958896832660) (lf 120958896832660)) (node (lf 1581121) (lf 9371846811632964010042) (lf 1581121) (lf 1581121)) (node (lf 1810645) (lf 1153025967338799112) (lf 1810645) (lf 1810645)) (node (lf 3195139) (lf 7674611236765148987428) (lf 3195139) (lf 3195139))) (node (node (lf 10920940896786378424328) (lf 9371720695450234617886) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57729259970569) (lf 7822347340931912024140) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 140748897206284) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 6789203553321033809962) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3473791) (lf 140751448539216) (lf 13356032135)) (node (lf 1089973376418857106) (lf 7822347321140702724136) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53331750412365) (lf 116011094540324) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856913489) (lf 6789140490831622602772) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14295408773) (lf 954870335600754742) (lf 14295408773) (lf 14295408773)) (node (lf 103916399583387) (lf 7379535399074901999670) (lf 103916399583387) (lf 103916399583387)) (node (lf 1728663) (lf 1153002877594271752) (lf 1728663) (lf 1728663)) (node (lf 17248755897) (lf 936842191719497770) (lf 17248755897) (lf 17248755897))) (node (node (lf 8191210140627843072142) (lf 1080977173353726030) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115557171361) (lf 1080966173472718906) (lf 106115557171361) (lf 106115557171361)) (node (lf 876647) (lf 747675606019325964) (lf 876647) (lf 876647)) (node (lf 3457297) (lf 1153022670682914852) (lf 3457297) (lf 3457297))) (node (node (lf 8560118005452542083208) (lf 9371810767442782191646) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119310502109321) (lf 1144027563506270286) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257833) (lf 127555966140428) (lf 15638257833) (lf 15638257833)) (node (lf 3539273) (lf 140750106214442) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1098981675117740082) (lf 1106053)) (node (lf 11611234469) (lf 7379472340983537303592) (lf 11611234469) (lf 11611234469)) (node (lf 8634004080183119200394) (lf 122608164077576) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772246187) (lf 936836692953399310) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476787339) (lf 1144021518340046878) (lf 1153049061915164752) (lf 11476787339)) (node (lf 34638441930791) (lf 9371765739143089799212) (lf 34638441930791) (lf 34638441930791)) (node (lf 132505178595533) (lf 140752455090226) (lf 132505178595533) (lf 132505178595533)) (node (lf 17248952553) (lf 7674674278363839266836) (lf 17248952553) (lf 17248952553))) (node (node (lf 1269787) (lf 102261024383034) (lf 1269787) (lf 1269787)) (node (lf 69823350956087) (lf 7822338321638029361206) (lf 69823350956087) (lf 69823350956087)) (node (lf 761883) (lf 6567788562548890320904) (lf 761883) (lf 761883)) (node (lf 14020088513050675347548) (lf 104466222415934) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8412490009117514285188) (lf 139651063988320) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111747322053) (lf 9371873836529263165504) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 101165807632396) (lf 7852597349) (lf 7852597349)) (node (lf 3309861) (lf 1153052357497307172) (lf 3309861) (lf 3309861)))) (node (node (node (lf 872488965) (lf 3309929) (lf 8707746009480191049784) (lf 872488965)) (node (lf 1958055) (lf 9371765736944066543656) (lf 1958055) (lf 1958055)) (node (lf 130306960662733) (lf 17181597708) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307497500845) (lf 8707691943194918322190) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13892706443) (lf 878301994438541356) (lf 13892706443) (lf 13892706443)) (node (lf 9076626847213796245654) (lf 864785694777147436) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400632900) (lf 1098994321514725456) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443547861) (lf 9003074038853966594068) (lf 16443547861) (lf 16443547861))) (node (node (lf 10805797013) (lf 107215269396544) (lf 10805797013) (lf 10805797013)) (node (lf 140200686117023) (lf 7527136375461634375738) (lf 140200686117023) (lf 140200686117023)) (node (lf 2056395) (lf 8707691939896383438856) (lf 2056395) (lf 2056395)) (node (lf 140204578824383) (lf 1071986464424575084) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8486322021408760414342) (lf 756691607138664478) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6912860231) (lf 8855365006862502707272) (lf 6912860231) (lf 6912860231)) (node (lf 16443547845) (lf 1098968476816801804) (lf 16443547845) (lf 16443547845)) (node (lf 3375413) (lf 1071960076548161574) (lf 3375413) (lf 3375413)))) (node (node (node (lf 882795696851320965) (lf 3219847) (lf 1098982775300456510) (lf 882795696851320965)) (node (lf 16174817449) (lf 864783495753891880) (lf 16174817449) (lf 16174817449)) (node (lf 114912858267791) (lf 116009886548010) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194343) (lf 1153052356020912142) (lf 16175194343) (lf 16175194343))) (node (node (lf 82814444134824463330082835) (lf 94568939749420) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12953526441) (lf 9371873825534146887724) (lf 12953526441) (lf 12953526441)) (node (lf 778263) (lf 720654014831771656) (lf 778263) (lf 778263)) (node (lf 16577781943) (lf 140748495519780) (lf 16577781943) (lf 16577781943))) (node (node (lf 10551960982613777399822) (lf 927853686511222860) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 21475369022) (lf 9371864826031473524794) (lf 21475369022) (lf 21475369022)) (node (lf 1040479) (lf 8707800026287440527368) (lf 1040479) (lf 1040479)) (node (lf 3285391) (lf 6789203550022498926628) (lf 3285391) (lf 3285391))) (node (node (lf 11342766217) (lf 9371765731446508404766) (lf 11342766217) (lf 11342766217)) (node (lf 99135754527527676485877768) (lf 8855392030659290234956) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 140749434142732) (lf 1908841) (lf 1908841)) (node (lf 3473729) (lf 846777896424374314) (lf 3473729) (lf 3473729)))) (node (node (node (lf 73733) (lf 756694358199435294) (lf 140753059151976) (lf 73733)) (node (lf 7852204083) (lf 8855392010868080934952) (lf 7852204083) (lf 7852204083)) (node (lf 62127843434569) (lf 950352991003951142) (lf 62127843434569) (lf 62127843434569)) (node (lf 1657386792662138960) (lf 8707601874500905631764) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 450583) (lf 107214598307894) (lf 450583) (lf 450583)) (node (lf 7010609527555859234970) (lf 8855274924974350483510) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2023623) (lf 828750301493657608) (lf 2023623) (lf 2023623)) (node (lf 1153056760913395896) (lf 140748898172970) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 1335331) (lf 116554675683363) (lf 1335331) (lf 1335331)) (node (lf 141300197728417) (lf 7600959383852160712768) (lf 141300197728417) (lf 141300197728417)) (node (lf 1925349) (lf 855761998686830604) (lf 1925349) (lf 1925349)) (node (lf 3375385) (lf 1044938478649671716) (lf 3375385) (lf 3375385))) (node (node (lf 10994736873683535806474) (lf 8855337962174994251806) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128107132035209) (lf 1080980466318442580) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175145161) (lf 17181409292) (lf 16175145161) (lf 16175145161)) (node (lf 3440973) (lf 1153049059365027882) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 9003074055346641010738) (lf 1597573)) (node (lf 130304812884139) (lf 774711501327269928) (lf 130304812884139) (lf 130304812884139)) (node (lf 44535388872717) (lf 140751649439752) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792478797) (lf 846766899428884494) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 909820593553129611) (lf 878304193193394216) (lf 1153051262549065832) (lf 909820593553129611)) (node (lf 93696104730989123407855638) (lf 7600896322462261133356) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912791199944) (lf 1098994319904112696) (lf 114912791199944) (lf 114912791199944)) (node (lf 1990771) (lf 855787293226024980) (lf 1990771) (lf 1990771))) (node (node (lf 3959644179) (lf 102265521143866) (lf 3959644179) (lf 3959644179)) (node (lf 69823216705567) (lf 8855364996966898057270) (lf 69823216705567) (lf 69823216705567)) (node (lf 1007643) (lf 1153012773199069192) (lf 1007643) (lf 1007643)) (node (lf 14020088513050675347548) (lf 17181409440) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10846928731713944436742) (lf 1144046257687216240) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 117111478853765) (lf 9371900858127027437632) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 127554087092236) (lf 7315693637) (lf 7315693637)) (node (lf 3227943) (lf 1153014974235623462) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409392645) (lf 3309933) (lf 1153035866164822072) (lf 1409392645)) (node (lf 11476983951) (lf 7600896320263237877800) (lf 11476983951) (lf 11476983951)) (node (lf 1062963875027697860) (lf 116009215361044) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1080994218401956012) (lf 1044938477173276686) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 13892837519) (lf 864785697394393132) (lf 13892837519) (lf 13892837519)) (node (lf 4362543159) (lf 7822320301741961707564) (lf 4362543159) (lf 4362543159)) (node (lf 134704738771093) (lf 140753327775852) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986896951) (lf 747687708834709540) (lf 7986896951) (lf 7986896951))) (node (node (lf 14832378005) (lf 107215269625920) (lf 14832378005) (lf 14832378005)) (node (lf 12819325087) (lf 8855301948771138011194) (lf 12819325087) (lf 12819325087)) (node (lf 1810525) (lf 936852085713534984) (lf 1810525) (lf 1810525)) (node (lf 9445881518900173848766) (lf 6272640672762163413028) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 57727112241189) (lf 7084324430306089467934) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503843527) (lf 954873080487510088) (lf 15503843527) (lf 15503843527)) (node (lf 7047274535) (lf 936839987327189004) (lf 7047274535) (lf 7047274535)) (node (lf 3359031) (lf 8560226090190170095654) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617368583) (lf 3441021) (lf 1062957276816310340) (lf 2617368583)) (node (lf 92487031319406406267060242) (lf 900812290893873192) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 131405532684431) (lf 122609506451536) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114718443) (lf 828750302298963988) (lf 17114718443) (lf 17114718443))) (node (node (lf 12013756563) (lf 1144021519279570988) (lf 12013756563) (lf 12013756563)) (node (lf 11584834533905444192282) (lf 9371900847131911159852) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 103367511432038938879508502) (lf 846754804398145544) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17249001657) (lf 936839992696242214) (lf 17249001657) (lf 17249001657))) (node (node (lf 88521357582479) (lf 112163273048140) (lf 88521357582479) (lf 88521357582479)) (node (lf 141300197744829) (lf 927843786141843514) (lf 141300197744829) (lf 141300197744829)) (node (lf 1826975) (lf 8707908112678497615880) (lf 1826975) (lf 1826975)) (node (lf 3547567) (lf 8707664933691781955620) (lf 3547567) (lf 3547567))) (node (node (lf 11342749833) (lf 8855274911780210950174) (lf 11342749833) (lf 11342749833)) (node (lf 110514274869385) (lf 112158508318796) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282160193960349040712) (lf 1044936275599491084) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3178821) (lf 1153022671085568042) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4899282953) (lf 864780749256523806) (lf 140753461805166) (lf 4899282953)) (node (lf 3825508373) (lf 92367299018792) (lf 3825508373) (lf 3825508373)) (node (lf 7583965263) (lf 116011094589482) (lf 7583965263) (lf 7583965263)) (node (lf 132507192107217) (lf 1153012774004375572) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10671546503) (lf 1144021519950659638) (lf 10671546503) (lf 10671546503)) (node (lf 9224218816401005428890) (lf 7527136373262611120182) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1777753) (lf 936836692550746120) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 936846589766008882) (lf 2056315) (lf 2056315))) (node (node (lf 417827) (lf 1080980471888609364) (lf 417827) (lf 417827)) (node (lf 17248559265) (lf 900825486912454720) (lf 17248559265) (lf 17248559265)) (node (lf 1925351) (lf 140747017928716) (lf 1925351) (lf 1925351)) (node (lf 3490073) (lf 140750106165284) (lf 3490073) (lf 3490073))) (node (node (lf 11611234443) (lf 918821191845249054) (lf 11611234443) (lf 11611234443)) (node (lf 8560226109437932765320) (lf 9372026969911710318676) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8855486620552901755048) (lf 1062963868517138444) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3359055) (lf 1153055656434892842) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597575) (lf 3162467) (lf 882808893406216248) (lf 1597575)) (node (lf 130304812884133) (lf 6863008542915004121128) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344237589254090412032012) (lf 116010422517772) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792429645) (lf 7674593210272011567118) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 5167751181) (lf 918841537642201128) (lf 5167751181) (lf 5167751181)) (node (lf 135802102669491) (lf 837764097012875308) (lf 135802102669491) (lf 135802102669491)) (node (lf 696403) (lf 129757338894444) (lf 696403) (lf 696403)) (node (lf 16846315699) (lf 1062952876085444628) (lf 16846315699) (lf 16846315699))) (node (node (lf 1269907) (lf 900825489529700416) (lf 1269907) (lf 1269907)) (node (lf 12953575611) (lf 954863184882860086) (lf 12953575611) (lf 12953575611)) (node (lf 1810635) (lf 1153014972222357512) (lf 1810635) (lf 1810635)) (node (lf 14093884496544902398014) (lf 140750643003460) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10847144912192639614982) (lf 6346436652957855711262) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412670172896167502018) (lf 1080969472007602240) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778560549) (lf 17181179916) (lf 6778560549) (lf 6778560549)) (node (lf 3162411) (lf 7674674288259443916838) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3375473) (lf 9003074058645175894072) (lf 4630683653)) (node (lf 1417385) (lf 837761897989619752) (lf 1417385) (lf 1417385)) (node (lf 1695823) (lf 950373880517230612) (lf 1695823) (lf 1695823)) (node (lf 69826572574799) (lf 7674701296663068655630) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5435940873) (lf 918841537910636588) (lf 5435940873) (lf 5435940873)) (node (lf 3825655849) (lf 9371846803936382615596) (lf 3825655849) (lf 3825655849)) (node (lf 9003002018649834406036) (lf 738665108095467528) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023667) (lf 103365100175396) (lf 2023667) (lf 2023667))) (node (node (lf 120957017735316) (lf 927851485340483656) (lf 120957017735316) (lf 120957017735316)) (node (lf 17114325175) (lf 7822320309438543102010) (lf 17114325175) (lf 17114325175)) (node (lf 6241820749) (lf 1098981672299167752) (lf 6241820749) (lf 6241820749)) (node (lf 141304358904001) (lf 1153012775078117412) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 31338833158153) (lf 7822194193255813709854) (lf 31338833158153) (lf 31338833158153)) (node (lf 1646665) (lf 1144024264971386952) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 103365501861900) (lf 15638257863) (lf 15638257863)) (node (lf 3359035) (lf 1153049059096592422) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355786375) (lf 3359103) (lf 1044949475376562256) (lf 13355786375)) (node (lf 133603213598867) (lf 7600977385056530694184) (lf 133603213598867) (lf 133603213598867)) (node (lf 8781650092566125265038) (lf 950352990869733412) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372026984762366017742) (lf 1098966279941685268) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5704425491) (lf 900827140072210486) (lf 5704425491) (lf 5704425491)) (node (lf 105016045559979) (lf 1080958476891324460) (lf 105016045559979) (lf 105016045559979)) (node (lf 2023641) (lf 720657313366704136) (lf 2023641) (lf 2023641)) (node (lf 16443580601) (lf 801734202898137130) (lf 16443580601) (lf 16443580601))) (node (node (lf 105014031999119) (lf 954876383787122766) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575585) (lf 9371900854828492554298) (lf 12953575585) (lf 12953575585)) (node (lf 1585320401457348688) (lf 1153052355618258952) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326221) (lf 7010591500505180471332) (lf 3326221) (lf 3326221))) (node (node (lf 128104447385737) (lf 7527136360068471586846) (lf 128104447385737) (lf 128104447385737)) (node (lf 119311039013061) (lf 954876379022393422) (lf 119311039013061) (lf 119311039013061)) (node (lf 13282160193960348811304) (lf 140749836845068) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3342661) (lf 1044938479052324906) (lf 3342661) (lf 3342661)))) (node (node (node (lf 109960357789828) (lf 927848736225869854) (lf 1153051259730493502) (lf 109960357789828)) (node (lf 1387139474911428628) (lf 7084369473998944649260) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 62128917192781) (lf 140751649718314) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363537) (lf 1153014973027663892) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3825393673) (lf 900822184887869498) (lf 3825393673) (lf 3825393673)) (node (lf 12685107373) (lf 8855301946572114755638) (lf 12685107373) (lf 12685107373)) (node (lf 6510288969) (lf 140748226887688) (lf 6510288969) (lf 6510288969)) (node (lf 8523833403) (lf 103366442352696) (lf 8523833403) (lf 8523833403))) (node (node (lf 1466531) (lf 131952334995552) (lf 1466531) (lf 1466531)) (node (lf 1614019) (lf 918839883542921280) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 828743699054886924) (lf 1925315) (lf 1925315)) (node (lf 3408159) (lf 8707800041680603316260) (lf 3408159) (lf 3408159))) (node (node (lf 8633913990596238000266) (lf 1080950779504492574) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1663051) (lf 139646433460320) (lf 1663051) (lf 1663051)) (node (lf 7449960491) (lf 1099008059235991564) (lf 7449960491) (lf 7449960491)) (node (lf 3391829) (lf 8707691962986127622194) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 90119) (lf 3490135) (lf 936852088532107314) (lf 90119)) (node (lf 59926403915789) (lf 6715389554328785485864) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 87970057707528) (lf 13758980235) (lf 13758980235)) (node (lf 16846282987) (lf 1153002877996924942) (lf 16846282987) (lf 16846282987))) (node (node (lf 2885787659) (lf 1080971123556745246) (lf 9003074065242245660740) (lf 2885787659)) (node (lf 1499191) (lf 819749696624312364) (lf 1499191) (lf 1499191)) (node (lf 7583965257) (lf 1062965522482430002) (lf 7583965257) (lf 7583965257)) (node (lf 141303419347153) (lf 9002812830075578630164) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10330573028832359645192) (lf 954870335869190202) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 35738356244511) (lf 8855337975369133785142) (lf 35738356244511) (lf 35738356244511)) (node (lf 1777865) (lf 8707601867903835865096) (lf 1777865) (lf 1777865)) (node (lf 16846250171) (lf 1062950677867495480) (lf 16846250171) (lf 16846250171))) (node (node (lf 88255274378863047984037892) (lf 8322285635) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 927847082797678656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 91270202834956) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178789) (lf 1153049058962374692) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597587) (lf 3178857) (lf 1098981675520393272) (lf 1597587)) (node (lf 1958059) (lf 819747497601056808) (lf 1958059) (lf 1958059)) (node (lf 130305886871749) (lf 127557509644300) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307900154029) (lf 6789203537927871021070) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9961593097067773902854) (lf 107213659013160) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 7010591510958326464662) (lf 7822284272944942678060) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728659) (lf 1062965523690389572) (lf 1728659) (lf 1728659)) (node (lf 8389566565) (lf 9002947938064399990804) (lf 8389566565) (lf 8389566565))) (node (node (lf 12550660251) (lf 954868685058244672) (lf 12550660251) (lf 12550660251)) (node (lf 140200686117047) (lf 9372026953419035902006) (lf 140200686117047) (lf 140200686117047)) (node (lf 1728715) (lf 846777894142672904) (lf 1728715) (lf 1728715)) (node (lf 141304358985967) (lf 140751448309840) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 15503646887) (lf 7600815249972386922526) (lf 15503646887) (lf 15503646887)) (node (lf 1630279) (lf 8855355999663247949896) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 936838887815544844) (lf 16443613413) (lf 16443613413)) (node (lf 3391789) (lf 936852087726800934) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 936853188714823742) (lf 11074183301)) (node (lf 1974465) (lf 7822284270745919422504) (lf 1974465) (lf 1974465)) (node (lf 100949364644900102929465358) (lf 90170691575844) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194347) (lf 1153035863346249742) (lf 16175194347) (lf 16175194347))) (node (node (lf 149538950201352) (lf 107213927219244) (lf 149538950201352) (lf 149538950201352)) (node (lf 106115288719529) (lf 7822347323339725979692) (lf 106115288719529) (lf 106115288719529)) (node (lf 729111) (lf 882780298318807048) (lf 729111) (lf 729111)) (node (lf 16577880247) (lf 1062939682751217700) (lf 16577880247) (lf 16577880247))) (node (node (lf 1302559) (lf 1080973874818842696) (lf 1302559) (lf 1302559)) (node (lf 175926223028280) (lf 7822338323837052616762) (lf 175926223028280) (lf 175926223028280)) (node (lf 1810637) (lf 7674728314962298044424) (lf 1810637) (lf 1810637)) (node (lf 3227907) (lf 8560054952304818077732) (lf 3227907) (lf 3227907))) (node (node (lf 11342766245) (lf 6863008537417445982238) (lf 11342766245) (lf 11342766245)) (node (lf 57729796874249) (lf 927853679867445324) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 828760191729549324) (lf 16577781927) (lf 16577781927)) (node (lf 3375425) (lf 846774597889441834) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7305658333200028598407) (lf 3506559) (lf 1062977068025610344) (lf 7305658333200028598407)) (node (lf 8929061901273685835922) (lf 927833888658145320) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62127843434573) (lf 1098994318561935396) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722695761) (lf 846766899831537684) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 116558232961156) (lf 100062001020963) (lf 116558232961156) (lf 116558232961156)) (node (lf 138001394393259) (lf 7527109351664846848054) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827015) (lf 738678308946083848) (lf 1827015) (lf 1827015)) (node (lf 15638143161) (lf 1044928582776586282) (lf 15638143161) (lf 15638143161))) (node (node (lf 8191210140077751713934) (lf 113260637421646) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197728441) (lf 9372026955618059157562) (lf 141300197728441) (lf 141300197728441)) (node (lf 876611) (lf 765690004797243404) (lf 876611) (lf 876611)) (node (lf 3490065) (lf 855787294299766820) (lf 3490065) (lf 3490065))) (node (node (lf 1400875) (lf 7527172388865490616350) (lf 1400875) (lf 1400875)) (node (lf 128106595131529) (lf 1080977168588996686) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145189) (lf 129754989428748) (lf 16175145189) (lf 16175145189)) (node (lf 3244363) (lf 1153029268155433002) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 140750106279986) (lf 1138821)) (node (lf 12684992683) (lf 7527046293573482151976) (lf 12684992683) (lf 12684992683)) (node (lf 1679437) (lf 950373879711924232) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 1062937482520002574) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624270987) (lf 774711505823563816) (lf 1153051260938453072) (lf 13624270987)) (node (lf 34638307680295) (lf 7084387488397454164012) (lf 34638307680295) (lf 34638307680295)) (node (lf 132505178595529) (lf 116011094704184) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175145169) (lf 8707691946493453205524) (lf 16175145169) (lf 16175145169))) (node (node (lf 2080595987) (lf 107214866743354) (lf 2080595987) (lf 2080595987)) (node (lf 69823350956063) (lf 918834385984782390) (lf 69823350956063) (lf 69823350956063)) (node (lf 680011) (lf 846767998537875464) (lf 680011) (lf 680011)) (node (lf 1711436586065756268) (lf 114361827065936) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1026913085091496068) (lf 131952335093872) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 125907840344261) (lf 954868680561950784) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 12617777164) (lf 7047258181) (lf 7047258181)) (node (lf 3326245) (lf 1153055656032239652) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409359877) (lf 3342697) (lf 8560226100085774745656) (lf 1409359877)) (node (lf 1564815) (lf 7084387486198430908456) (lf 1564815) (lf 1564815)) (node (lf 130306960629957) (lf 17181696012) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080994218402152652) (lf 1153022669206519822) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10671480967) (lf 837764099630121004) (lf 10671480967) (lf 10671480967)) (node (lf 9076653869361651826838) (lf 9371810775139363586092) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762089264516544363790356) (lf 140752455336016) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 134706416615636) (lf 1153051256911921172) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 12684894363) (lf 1080969474624847936) (lf 12684894363) (lf 12684894363)) (node (lf 12819325111) (lf 7600923351756606799930) (lf 12819325111) (lf 12819325111)) (node (lf 1663131) (lf 1153022668803866632) (lf 1663131) (lf 1663131)) (node (lf 9445881521099734106334) (lf 1099008062188847212) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1384489) (lf 9371702681051725103134) (lf 1384489) (lf 1384489)) (node (lf 13893181639) (lf 927851482723237960) (lf 13893181639) (lf 13893181639)) (node (lf 16443547813) (lf 140748494503948) (lf 16443547813) (lf 16443547813)) (node (lf 3391797) (lf 140750106181670) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1105927) (lf 3375485) (lf 140750240579646) (lf 1105927)) (node (lf 131954281644200) (lf 9371810772940340330536) (lf 131954281644200) (lf 131954281644200)) (node (lf 131405666967695) (lf 116010423418930) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735759) (lf 738678309751390228) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10134659219) (lf 107213927448620) (lf 10134659219) (lf 10134659219)) (node (lf 105565532897448) (lf 954857685445673004) (lf 105565532897448) (lf 105565532897448)) (node (lf 974919) (lf 6051171642093026263048) (lf 974919) (lf 974919)) (node (lf 17249001717) (lf 765703206855852070) (lf 17249001717) (lf 17249001717))) (node (node (lf 10551960982613777367054) (lf 954875282128011340) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 175926223028280) (lf 7822347331036307374138) (lf 175926223028280) (lf 175926223028280)) (node (lf 778271) (lf 8781587002582412951560) (lf 778271) (lf 778271)) (node (lf 3293443) (lf 846774597486788644) (lf 3293443) (lf 3293443))) (node (node (lf 15637749927) (lf 7084387480700872769566) (lf 15637749927) (lf 15637749927)) (node (lf 99135754527527676485861384) (lf 954875279510765644) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129454227529) (lf 103366441500684) (lf 62129454227529) (lf 62129454227529)) (node (lf 3506497) (lf 7231952432688632627242) (lf 3506497) (lf 3506497)))) (node (node (node (lf 335881) (lf 878296495940796446) (lf 1071986466303623276) (lf 335881)) (node (lf 3422855189) (lf 954855488301465640) (lf 3422855189) (lf 3422855189)) (node (lf 5436465225) (lf 1062965521677123622) (lf 5436465225) (lf 5436465225)) (node (lf 1657386792527921232) (lf 9002749779680795328532) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 3691241495) (lf 100066497888310) (lf 3691241495) (lf 3691241495)) (node (lf 9224227824150620029098) (lf 837769594571014198) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1630359) (lf 103364831543304) (lf 1630359) (lf 1630359)) (node (lf 1108019664322756792) (lf 828760198708920370) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 303139) (lf 116559172075604) (lf 303139) (lf 303139)) (node (lf 12953526433) (lf 7822320312737077985344) (lf 12953526433) (lf 12953526433)) (node (lf 1990885) (lf 936826793187459084) (lf 1990885) (lf 1990885)) (node (lf 3408153) (lf 1062952877159186468) (lf 3408153) (lf 3408153))) (node (node (lf 90068884532266470469812234) (lf 900806795214782494) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128107668906121) (lf 116556554829908) (lf 128107668906121) (lf 128107668906121)) (node (lf 16175145129) (lf 936853181466918924) (lf 16175145129) (lf 16175145129)) (node (lf 3457357) (lf 9003074050948594499626) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 1153051258925187122) (lf 1138823)) (node (lf 12684992677) (lf 8855211866882985787432) (lf 12684992677) (lf 12684992677)) (node (lf 59928820162573) (lf 140752454746120) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930637) (lf 8707601871202370748430) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3020005387) (lf 864783498371137576) (lf 1153052362060709992) (lf 3020005387)) (node (lf 105015777091763) (lf 7822257251347178405932) (lf 105015777091763) (lf 105015777091763)) (node (lf 131955422773452) (lf 140752455139384) (lf 131955422773452) (lf 131955422773452)) (node (lf 7852679219) (lf 882808890990297108) (lf 7852679219) (lf 7852679219))) (node (node (lf 3959644171) (lf 107214866972730) (lf 3959644171) (lf 3959644171)) (node (lf 69823216672799) (lf 927841587118587958) (lf 69823216672799) (lf 69823216672799)) (node (lf 104576584825608356753915930) (lf 6789167505832317108232) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1711436585663037532) (lf 1098982773421408318) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10847144912192706764834) (lf 1144046255204073539) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 125907571875973) (lf 1080969471202164800) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693605) (lf 129753110380556) (lf 7315693605) (lf 7315693605)) (node (lf 3309863) (lf 8560090982201348735014) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483134469) (lf 3342701) (lf 8707908139066776682552) (lf 2483134469)) (node (lf 16040419471) (lf 7822257249148155150376) (lf 16040419471) (lf 16040419471)) (node (lf 1062970472298815690) (lf 950352989795991572) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1067481769849749676) (lf 1062952875682791438) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 927828394254614662) (lf 864785690951942188) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 466999) (lf 900814489917128748) (lf 466999) (lf 466999)) (node (lf 134704470204565) (lf 140753864646772) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523800679) (lf 765702107344224292) (lf 8523800679) (lf 8523800679))) (node (node (lf 14832607393) (lf 1144019869408149568) (lf 14832607393) (lf 14832607393)) (node (lf 17114325179) (lf 864793391358541882) (lf 17114325179) (lf 17114325179)) (node (lf 6510321749) (lf 1044938476770623496) (lf 6510321749) (lf 6510321749)) (node (lf 9408965512754617893054) (lf 846768000416923684) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 31338833174537) (lf 7379472335485979164702) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893165191) (lf 9371900862525073948744) (lf 13893165191) (lf 13893165191)) (node (lf 7449927719) (lf 140748628738060) (lf 7449927719) (lf 7449927719)) (node (lf 3408183) (lf 1153035864956862502) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9597689991) (lf 3473789) (lf 1071964476071067716) (lf 9597689991)) (node (lf 102816619585683) (lf 8855337967672552390696) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092566125297862) (lf 129757338665068) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718439) (lf 103364831641620) (lf 17114718439) (lf 17114718439))) (node (node (lf 7748434236364146507923) (lf 878304194132918326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957909034) (lf 1080958476085887020) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1777875) (lf 7010402333927667777544) (lf 1777875) (lf 1777875)) (node (lf 17248985321) (lf 1044926383753330726) (lf 17248985321) (lf 17248985321))) (node (node (lf 105014166282391) (lf 1080976073842098252) (lf 105014166282391) (lf 105014166282391)) (node (lf 12953575609) (lf 9371873833230728282170) (lf 12953575609) (lf 12953575609)) (node (lf 12986944728738600517712) (lf 8781695088973470040072) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178765) (lf 9002812838871671652388) (lf 3178765) (lf 3178765))) (node (node (lf 15637749925) (lf 837756400431480862) (lf 15637749925) (lf 15637749925)) (node (lf 128107132035271) (lf 1144026463994642508) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282160193960349040680) (lf 1062950674377408524) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195205) (lf 855787294702420010) (lf 3195205) (lf 3195205)))) (node (node (node (lf 110512261111943) (lf 878307491057238046) (lf 140753864458356) (lf 110512261111943)) (node (lf 7852204069) (lf 1144006672785342504) (lf 7852204069) (lf 7852204069)) (node (lf 53331750395977) (lf 950367284923760682) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194349) (lf 6789167512429386874900) (lf 16175194349) (lf 16175194349))) (node (node (lf 12282224791) (lf 864793393975787578) (lf 12282224791) (lf 12282224791)) (node (lf 9224227823600260169882) (lf 7600923349557583544374) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510288981) (lf 1044923083607834632) (lf 6510288981) (lf 6510288981)) (node (lf 8523849851) (lf 1062947379332612146) (lf 8523849851) (lf 8523849851))) (node (node (lf 1351843) (lf 116561319788628) (lf 1351843) (lf 1351843)) (node (lf 9445602264933595545760) (lf 9371846814931498893376) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1990887) (lf 87970862497804) (lf 1990887) (lf 1990887)) (node (lf 3522841) (lf 1153025969217847332) (lf 3522841) (lf 3522841))) (node (node (lf 15772000427) (lf 8855355976573503766558) (lf 15772000427) (lf 15772000427)) (node (lf 8560262138234951729288) (lf 1144030862041382996) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925227) (lf 1071971067906097164) (lf 1925227) (lf 1925227)) (node (lf 3440975) (lf 846777896961245234) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1204363) (lf 3195235) (lf 936852088934760504) (lf 1204363)) (node (lf 1062952877763674276) (lf 7084369471799921393704) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939109294114947084) (lf 14161510412) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792233005) (lf 6789167509130851991566) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9887797121270128132100) (lf 927848736896958504) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105015777091751) (lf 9371783753541599313964) (lf 105015777091751) (lf 105015777091751)) (node (lf 679955) (lf 134154580099188) (lf 679955) (lf 679955)) (node (lf 9224480056519836713138) (lf 1098981673104474132) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269899) (lf 900827140743299136) (lf 1269899) (lf 1269899)) (node (lf 106115691405471) (lf 1080963973644025910) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056413) (lf 846774595607740424) (lf 2056413) (lf 2056413)) (node (lf 14093884496544365527102) (lf 1044949473497514064) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12282306727) (lf 6862945487022662680606) (lf 12282306727) (lf 12282306727)) (node (lf 7822338331541218279556) (lf 9372026958916594040896) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906709733) (lf 801730896981164044) (lf 15906709733) (lf 15906709733)) (node (lf 3195179) (lf 8707691956389057855526) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630814725) (lf 3408241) (lf 1153051259327840312) (lf 4630814725)) (node (lf 1581229) (lf 9371783751342576058408) (lf 1581229) (lf 1581229)) (node (lf 61028331806735) (lf 1044951121959649300) (lf 61028331806735) (lf 61028331806735)) (node (lf 13503521126143666995278) (lf 1153025967741452302) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 5435924489) (lf 927848737165393964) (lf 5435924489) (lf 5435924489)) (node (lf 4362543145) (lf 7822338316140471222316) (lf 4362543145) (lf 4362543145)) (node (lf 9002984002601856041108) (lf 747672307484426248) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2089207) (lf 855774099891798052) (lf 2089207) (lf 2089207))) (node (node (lf 990895282853200020) (lf 927851487487967304) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 140200551833759) (lf 900822186498523194) (lf 140200551833759) (lf 140200551833759)) (node (lf 8389369941) (lf 140750105935880) (lf 8389369941) (lf 8389369941)) (node (lf 17248952513) (lf 6567806592340562624548) (lf 17248952513) (lf 17248952513))) (node (node (lf 57728185999397) (lf 774706003769131038) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874309) (lf 1080973870054113352) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 936842186350477324) (lf 15638257831) (lf 15638257831)) (node (lf 3391803) (lf 1153051258119880742) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10134610055) (lf 3383707) (lf 1062963873886077008) (lf 10134610055)) (node (lf 837769598262853778) (lf 7822338313941447966760) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8781650092016033906830) (lf 950357388916310052) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 140748226986004) (lf 1974385) (lf 1974385))) (node (node (lf 172037) (lf 918841538581725238) (lf 172037) (lf 172037)) (node (lf 103916399648939) (lf 9372026947921477763116) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777815) (lf 6124985639985762959368) (lf 1777815) (lf 1777815)) (node (lf 16443449529) (lf 828755800662409258) (lf 16443449529) (lf 16443449529))) (node (node (lf 8191075032088930599054) (lf 113260637192270) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17248559295) (lf 1080966172667281466) (lf 17248559295) (lf 17248559295)) (node (lf 1585320401457315920) (lf 1153055654153191432) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293455) (lf 7674674287159932289060) (lf 3293455) (lf 3293455))) (node (node (lf 12416524425) (lf 7822284265248361283614) (lf 12416524425) (lf 12416524425)) (node (lf 128107132035269) (lf 9371900865823608832078) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282160193960214593576) (lf 104466221613068) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3375433) (lf 1062952877561839658) (lf 3375433) (lf 3375433)))) (node (node (node (lf 900812293645844612) (lf 954870333990141982) (lf 1153052359242137662) (lf 900812293645844612)) (node (lf 1387172460663029796) (lf 7379517379178834346028) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 6510223437) (lf 140752455024682) (lf 6510223437) (lf 6510223437)) (node (lf 17248952559) (lf 6789203541226405904404) (lf 17248952559) (lf 17248952559))) (node (node (lf 3825377289) (lf 900827140340645946) (lf 3825377289) (lf 3825377289)) (node (lf 12953559213) (lf 864791192335286326) (lf 12953559213) (lf 12953559213)) (node (lf 794713) (lf 6789140484234552836104) (lf 794713) (lf 794713)) (node (lf 17114816755) (lf 855785095008075832) (lf 17114816755) (lf 17114816755))) (node (node (lf 1351717) (lf 131948912312387) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 8855355995265201438784) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 103364025286668) (lf 1925283) (lf 1925283)) (node (lf 3440927) (lf 9002947946860493013028) (lf 3440927) (lf 3440927))) (node (node (lf 1417261) (lf 86869740879902) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 1144046255204171888) (lf 5302231115) (lf 5302231115)) (node (lf 16040960235) (lf 140753326931980) (lf 16040960235) (lf 16040960235)) (node (lf 3424597) (lf 9002839868166017318962) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 548883) (lf 3359067) (lf 1044938479589195826) (lf 548883)) (node (lf 1351139264859291684) (lf 6862963506918730334248) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 15772278987) (lf 950352988990685192) (lf 15772278987) (lf 15772278987)) (node (lf 16040943819) (lf 738678309348737038) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033271307) (lf 89620801880094) (lf 1153051260133146692) (lf 5033271307)) (node (lf 34638441930803) (lf 8855256905078282829868) (lf 34638441930803) (lf 34638441930803)) (node (lf 7584096337) (lf 1098994319501459506) (lf 7584096337) (lf 7584096337)) (node (lf 17248952557) (lf 1153019371074240532) (lf 17248952557) (lf 17248952557))) (node (node (lf 1261056277933637640) (lf 102261024309283) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 69823350956091) (lf 900819989354315830) (lf 69823350956091) (lf 69823350956091)) (node (lf 761931) (lf 8781388844198808289288) (lf 761931) (lf 761931)) (node (lf 1144052310303654074) (lf 1098979474886524984) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 774711505958748292) (lf 13087244384) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 97926681115941660810297348) (lf 8855365002464456196160) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 93469226123276) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 9003074047650059616292) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3211625) (lf 140750106329144) (lf 7158066364012550996100)) (node (lf 1564839) (lf 8855256902879259574312) (lf 1564839) (lf 1564839)) (node (lf 121510062301381) (lf 129756532932620) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057823949) (lf 1153019370671587342) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10671480971) (lf 1144021519011135528) (lf 10671480971) (lf 10671480971)) (node (lf 9076653869361651925158) (lf 864785692898099244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1744981) (lf 140751649931332) (lf 1744981) (lf 1744981)) (node (lf 8389566549) (lf 1153035863748902932) (lf 8389566549) (lf 8389566549))) (node (node (lf 12550627475) (lf 954870336271843392) (lf 12550627475) (lf 12550627475)) (node (lf 12953575583) (lf 1144014369366966326) (lf 12953575583) (lf 12953575583)) (node (lf 2056403) (lf 7010591485112017682440) (lf 2056403) (lf 2056403)) (node (lf 141304358985919) (lf 1062977066146562152) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 15503515783) (lf 7822176178857304195102) (lf 15503515783) (lf 15503515783)) (node (lf 5302198343) (lf 7822347338732888768584) (lf 5302198343) (lf 5302198343)) (node (lf 15906676933) (lf 1044925280483049484) (lf 15906676933) (lf 15906676933)) (node (lf 3227955) (lf 1044938478783889446) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 1044939579771912254) (lf 13221666949)) (node (lf 12953428137) (lf 864783493874843688) (lf 12953428137) (lf 12953428137)) (node (lf 100949364644900102929432590) (lf 116009483894820) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735783) (lf 1153049057485979662) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 149538950184968) (lf 1080958479508570156) (lf 149538950184968) (lf 149538950184968)) (node (lf 12953526455) (lf 927836087681400876) (lf 12953526455) (lf 12953526455)) (node (lf 680007) (lf 936823494652559368) (lf 680007) (lf 680007)) (node (lf 17114783975) (lf 1071946882005975076) (lf 17114783975) (lf 17114783975))) (node (node (lf 10551960965571011592206) (lf 109964250021960) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 175926223028280) (lf 918836585008037946) (lf 175926223028280) (lf 175926223028280)) (node (lf 794719) (lf 1153029265873731592) (lf 794719) (lf 794719)) (node (lf 3252619) (lf 9002776810074652622884) (lf 3252619) (lf 3252619))) (node (node (lf 128104447402149) (lf 7084369466302363254814) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754527527676485877828) (lf 8855365009061525962828) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15503777959) (lf 103366038798348) (lf 15503777959) (lf 15503777959)) (node (lf 3408193) (lf 8707664936990316838954) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122313) (lf 3539327) (lf 1071984267280367720) (lf 1122313)) (node (lf 3825623077) (lf 9371873823335123632168) (lf 3825623077) (lf 3825623077)) (node (lf 5436465229) (lf 140751649669156) (lf 5436465229) (lf 5436465229)) (node (lf 13577312605488510992464) (lf 7010501419716539875348) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1237015) (lf 100066497658934) (lf 1237015) (lf 1237015)) (node (lf 102816351084699) (lf 7600896327959819272246) (lf 102816351084699) (lf 102816351084699)) (node (lf 2023647) (lf 765699906710355976) (lf 2023647) (lf 2023647)) (node (lf 1153056760913527000) (lf 1062942981286101034) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 12953329823) (lf 113262784905294) (lf 12953329823) (lf 12953329823)) (node (lf 12953559201) (lf 1144016568390221882) (lf 12953559201) (lf 12953559201)) (node (lf 106994141370981130044981282) (lf 828740400519954444) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522833) (lf 882808892064038948) (lf 3522833) (lf 3522833))) (node (node (lf 10994520700901422022666) (lf 7822320294045380313118) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 128107668971721) (lf 9372026966613175435342) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241481) (lf 130854501072908) (lf 15638241481) (lf 15638241481)) (node (lf 3375437) (lf 8707800044979138199594) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 1153025970157371442) (lf 1204357)) (node (lf 15906218155) (lf 7600833269868454576168) (lf 15906218155) (lf 15906218155)) (node (lf 59928551710789) (lf 1004417075240370184) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 1071944681774759950) (lf 1941613) (lf 1941613))) (node (node (lf 11476885643) (lf 878296496611885096) (lf 1153052360450097232) (lf 11476885643)) (node (lf 93694038668630720082395158) (lf 7379535393577343860780) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 132505178579145) (lf 950373882933149752) (lf 132505178579145) (lf 132505178579145)) (node (lf 17248952529) (lf 9002839851673342902292) (lf 17248952529) (lf 17248952529))) (node (node (lf 2080595979) (lf 1080966176089964602) (lf 2080595979) (lf 2080595979)) (node (lf 34638576148511) (lf 8855355989767643299894) (lf 34638576148511) (lf 34638576148511)) (node (lf 1007691) (lf 7674593206973476683784) (lf 1007691) (lf 1007691)) (node (lf 1711436586065756252) (lf 129754989854828) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1026915284114751620) (lf 131954482577520) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713432342661) (lf 8855392024062220468288) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 107762877497356) (lf 7047258149) (lf 7047258149)) (node (lf 3162407) (lf 6789167522324991524902) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483101701) (lf 3178861) (lf 8707800052675719594040) (lf 2483101701)) (node (lf 1958079) (lf 7379535391378320605224) (lf 1958079) (lf 1958079)) (node (lf 8707854109071898132676) (lf 122606285078542) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080994218402152620) (lf 882808890587643918) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 113810124955783) (lf 878304193461829676) (lf 113810124955783) (lf 113810124955783)) (node (lf 9076653868811560468630) (lf 7527172396562072010796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974726248130400632852) (lf 1062977069569114216) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 1153052356423565332) (lf 2023543) (lf 2023543))) (node (node (lf 12684845205) (lf 1080971125838446656) (lf 12684845205) (lf 12684845205)) (node (lf 105015911309471) (lf 7822284280641524072506) (lf 105015911309471) (lf 105015911309471)) (node (lf 2056347) (lf 855787292420718600) (lf 2056347) (lf 2056347)) (node (lf 9445881521099733975230) (lf 140753327358060) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 31338833174565) (lf 6715389548831227346974) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503794375) (lf 954873078608461896) (lf 15503794375) (lf 15503794375)) (node (lf 15369543845) (lf 828753594659684364) (lf 15369543845) (lf 15369543845)) (node (lf 3424565) (lf 1153025969352065062) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1006706695) (lf 3391869) (lf 936856487249707076) (lf 1006706695)) (node (lf 1466419) (lf 7600959370658021179432) (lf 1466419) (lf 1466419)) (node (lf 113813078204559) (lf 14161510560) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114734831) (lf 765699907515662356) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013707411) (lf 1144008871808172067) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 8855392013067104190508) (lf 1531963) (lf 1531963)) (node (lf 581655) (lf 6124958618387998687240) (lf 581655) (lf 581655)) (node (lf 16577896633) (lf 801732003874881574) (lf 16577896633) (lf 16577896633))) (node (node (lf 86441664369572064459407374) (lf 954875284275494988) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 21475369016) (lf 927843784262795322) (lf 21475369016) (lf 21475369016)) (node (lf 1827023) (lf 9002947931467330224136) (lf 1827023) (lf 1827023)) (node (lf 3326211) (lf 7010564478907416199204) (lf 3326211) (lf 3326211))) (node (node (lf 101716168335497) (lf 7379535385880762466334) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912455614661) (lf 9371900864724097204300) (lf 114912455614661) (lf 114912455614661)) (node (lf 57731139051561) (lf 882806686598234124) (lf 57731139051561) (lf 57731139051561)) (node (lf 3522881) (lf 8560118005998136262698) (lf 3522881) (lf 3522881)))) (node (node (node (lf 598025) (lf 819744752982736926) (lf 1099008064067895404) (lf 598025)) (node (lf 7852154917) (lf 9371900844932887904296) (lf 7852154917) (lf 7852154917)) (node (lf 62128917192783) (lf 140752454991910) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192107241) (lf 1153011674492731412) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671546515) (lf 107214598537270) (lf 10671546515) (lf 10671546515)) (node (lf 9224227824150620029082) (lf 9371783759039157452854) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2023575) (lf 855771899257929736) (lf 2023575) (lf 2023575)) (node (lf 1153056760108089528) (lf 103366039699506) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 319523) (lf 116554675683395) (lf 319523) (lf 319523)) (node (lf 17248559289) (lf 900825485033406528) (lf 17248559289) (lf 17248559289)) (node (lf 1876163) (lf 1062927584632881164) (lf 1876163) (lf 1876163)) (node (lf 3424537) (lf 1071960076413943844) (lf 3424537) (lf 3424537))) (node (node (lf 10994736881380117200906) (lf 9371846796239801221150) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8560262142083443769540) (lf 1144030862041153620) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789159081) (lf 140750642249740) (lf 132506789159081) (lf 132506789159081)) (node (lf 3490125) (lf 1153051258388316202) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1153055656971763762) (lf 1204359)) (node (lf 15906218149) (lf 774711503206318120) (lf 15906218149) (lf 15906218149)) (node (lf 59928551661581) (lf 116008409006092) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930605) (lf 1153011674090078222) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5167489035) (lf 878307491728326696) (lf 1153055660595642472) (lf 5167489035)) (node (lf 101717107957927) (lf 837764095133827116) (lf 101717107957927) (lf 101717107957927)) (node (lf 131955422773448) (lf 116012436914256) (lf 131955422773448) (lf 131955422773448)) (node (lf 16443662515) (lf 936852086518841364) (lf 16443662515) (lf 16443662515))) (node (node (lf 10404224882845061103626) (lf 1144016570873266234) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 11732696719620923932726) (lf 954863183003811894) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1827037) (lf 846770197561163784) (lf 1827037) (lf 1827037)) (node (lf 2089087) (lf 140750240350270) (lf 2089087) (lf 2089087))) (node (node (lf 10847144904496058220550) (lf 139648916504700) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 125908377247941) (lf 105561438552128) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 130852622024716) (lf 7852564549) (lf 7852564549)) (node (lf 3326247) (lf 1153019372282200102) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630618117) (lf 3162479) (lf 1153049060304551992) (lf 4630618117)) (node (lf 16040386703) (lf 837761896110571560) (lf 16040386703) (lf 16040386703)) (node (lf 1062970472097464516) (lf 950360686377500692) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1080994217999302828) (lf 1071960074937548814) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1006739465) (lf 878307491996762156) (lf 1006739465) (lf 1006739465)) (node (lf 35737953558569) (lf 8855337969871575646252) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002018649834406084) (lf 140753864745076) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523800631) (lf 801730904363253796) (lf 8523800631) (lf 8523800631))) (node (node (lf 14832607381) (lf 1144021520621748288) (lf 14832607381) (lf 14832607381)) (node (lf 140200551866527) (lf 9371810782835944980538) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510321741) (lf 1062952875280138248) (lf 6510321741) (lf 6510321741)) (node (lf 17249067249) (lf 7674593222366639472676) (lf 17249067249) (lf 17249067249))) (node (node (lf 57728185999399) (lf 7527046288075924013086) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503777927) (lf 1080973869248675912) (lf 15503777927) (lf 15503777927)) (node (lf 16040927463) (lf 801734195516096524) (lf 16040927463) (lf 16040927463)) (node (lf 3424567) (lf 8707908129171172032550) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134560903) (lf 3506557) (lf 1098986073835339844) (lf 10134560903)) (node (lf 133603213631667) (lf 900812292772921384) (lf 133603213631667) (lf 133603213631667)) (node (lf 8191291231262545068174) (lf 17181597856) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911055) (lf 936836693356052500) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220629) (lf 864791194952532022) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909018) (lf 94566322274348) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1827033) (lf 7674485120582419595272) (lf 1827033) (lf 1827033)) (node (lf 17248985305) (lf 1062940782262845478) (lf 17248985305) (lf 17248985305))) (node (node (lf 105014166282383) (lf 112163273277516) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115691389089) (lf 954865382027067450) (lf 106115691389089) (lf 106115691389089)) (node (lf 12986944728738600517712) (lf 1153049057083326472) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244301) (lf 1153019372147982372) (lf 3244301) (lf 3244301))) (node (node (lf 101716168319113) (lf 9371783745845017919518) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455614601) (lf 954876377143345230) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807456308923179341512744) (lf 1071957873766367244) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227973) (lf 882808892466692138) (lf 3227973) (lf 3227973)))) (node (node (node (lf 110512261111941) (lf 900827138461597726) (lf 1153035866567475262) (lf 110512261111941)) (node (lf 7852204053) (lf 1144006672785571880) (lf 7852204053) (lf 7852204053)) (node (lf 62127843418185) (lf 1044951123436044330) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192074449) (lf 846770198366470164) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12282159239) (lf 878307492936286266) (lf 12282159239) (lf 12282159239)) (node (lf 106115557187757) (lf 7822284278442500816950) (lf 106115557187757) (lf 106115557187757)) (node (lf 5973385289) (lf 1062937482117349384) (lf 5973385289) (lf 5973385289)) (node (lf 8389615731) (lf 1098976176351641650) (lf 8389615731) (lf 8389615731))) (node (node (lf 1368227) (lf 1144030866671910996) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 7600977398250670227520) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 738671705165299724) (lf 1892547) (lf 1892547)) (node (lf 3244315) (lf 1153029267752779812) (lf 3244315) (lf 3244315))) (node (node (lf 12550758539) (lf 927828391100006430) (lf 12550758539) (lf 12550758539)) (node (lf 8560262142083443769480) (lf 131949717749856) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449976939) (lf 140751447654412) (lf 7449976939) (lf 7449976939)) (node (lf 3457359) (lf 7010591508201761865778) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335435) (lf 3228003) (lf 1044938479991849016) (lf 1335435)) (node (lf 1400999) (lf 7379517376979811090472) (lf 1400999) (lf 1400999)) (node (lf 100344827939109294114897932) (lf 14966816780) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 110016382146554406048989228) (lf 846770197963816974) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1171471) (lf 954870334661230632) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 7379562415175108132908) (lf 101717107859607) (lf 101717107859607)) (node (lf 1745107) (lf 17181597884) (lf 1745107) (lf 1745107)) (node (lf 2007157) (lf 140750106034196) (lf 2007157) (lf 2007157))) (node (node (lf 1532059) (lf 918839888039215168) (lf 1532059) (lf 1532059)) (node (lf 140200686117051) (lf 100063880413238) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810587) (lf 7674647250169005228040) (lf 1810587) (lf 1810587)) (node (lf 14093884494345342271550) (lf 1062963872007028816) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 15503532199) (lf 7084306415907579953182) (lf 15503532199) (lf 15503532199)) (node (lf 8412634141899923931268) (lf 1144019866925105216) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 828752495148040204) (lf 16443580645) (lf 16443580645)) (node (lf 3244331) (lf 1153022670817132582) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000343173) (lf 3457393) (lf 1153052358839484472) (lf 10000343173)) (node (lf 1974445) (lf 7379562412976084877352) (lf 1974445) (lf 1974445)) (node (lf 61028197556295) (lf 1062965520469164052) (lf 61028197556295) (lf 61028197556295)) (node (lf 13503584176538450182222) (lf 8560226076996030562318) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 149534520999944) (lf 954857689941966892) (lf 149534520999944) (lf 149534520999944)) (node (lf 532537) (lf 918828888426643500) (lf 532537) (lf 532537)) (node (lf 9003002017000365523092) (lf 828737101985054728) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023655) (lf 882795697656070180) (lf 2023655) (lf 2023655))) (node (node (lf 120958896832666) (lf 954873085252239432) (lf 120958896832666) (lf 120958896832666)) (node (lf 17114325151) (lf 8855337977568157040698) (lf 17114325151) (lf 17114325151)) (node (lf 8389369933) (lf 7674701293364533772296) (lf 8389369933) (lf 8389369933)) (node (lf 141304291786944) (lf 6789167521225479897124) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 57727112224777) (lf 8855211861385427648542) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120437257) (lf 9372026963314640552008) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 1044928579017981964) (lf 16577847527) (lf 16577847527)) (node (lf 3506491) (lf 1153052357631524902) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355835527) (lf 3408255) (lf 1071971073140834384) (lf 13355835527)) (node (lf 1089973376620322978) (lf 918826689403387944) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1712209) (lf 950360687451242532) (lf 1712209) (lf 1712209)) (node (lf 62129856946281) (lf 6272631656766815633428) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 696341) (lf 927841589735833654) (lf 696341) (lf 696341)) (node (lf 103916399648923) (lf 1144008871808827436) (lf 103916399648923) (lf 103916399648923)) (node (lf 1728711) (lf 846758102933078024) (lf 1728711) (lf 1728711)) (node (lf 17248887001) (lf 103365502828586) (lf 17248887001) (lf 17248887001))) (node (node (lf 8191210140627843104918) (lf 113262784675918) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197744801) (lf 102262903668794) (lf 141300197744801) (lf 141300197744801)) (node (lf 843877) (lf 87970459795468) (lf 843877) (lf 843877)) (node (lf 3375377) (lf 8707691955289546227748) (lf 3375377) (lf 3375377))) (node (node (lf 15637881001) (lf 864777996316704798) (lf 15637881001) (lf 15637881001)) (node (lf 114912455598217) (lf 1080977167783559246) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175145191) (lf 107764756545548) (lf 16175145191) (lf 16175145191)) (node (lf 3424585) (lf 1071960076816597034) (lf 3424585) (lf 3424585)))) (node (node (node (lf 109962438189190) (lf 89620801650718) (lf 1153055657777070142) (lf 109962438189190)) (node (lf 1387172460663029780) (lf 7527091331768779194412) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 7583965261) (lf 950360688390766642) (lf 7583965261) (lf 7583965261)) (node (lf 16175194321) (lf 7010564470111323176980) (lf 16175194321) (lf 16175194321))) (node (node (lf 1261038683465875464) (lf 918841538850160698) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 105565801365676) (lf 9371810780636921724982) (lf 105565801365676) (lf 105565801365676)) (node (lf 729161) (lf 846766899026231304) (lf 729161) (lf 729161)) (node (lf 17114816747) (lf 882806692772347960) (lf 17114816747) (lf 17114816747))) (node (node (lf 3020234789) (lf 131954482479200) (lf 3020234789) (lf 3020234789)) (node (lf 1663171) (lf 918839885421969472) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 1062930883167813644) (lf 1990851) (lf 1990851)) (node (lf 3473695) (lf 1153035864822644772) (lf 3473695) (lf 3473695))) (node (node (lf 24741897609229) (lf 1144001175227203614) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291179273090748661770) (lf 116007603634184) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846266603) (lf 140753461166092) (lf 16846266603) (lf 16846266603)) (node (lf 3490133) (lf 1153022671622438962) (lf 3490133) (lf 3490133)))))))
set_option maxRecDepth 524288 in
private def p36406 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x449612d817b04c215b42bc91250c61096e88c81871a06096c69982dd22b1096e69981871a06033c67080392232096c06982cf02da3034607911305ba0b8468c82791a9e45346a591110f3e21143c48185035a1b6c36e8d49227a06cc687514d8432169435686dd0a8612e429887750c0218d28a1c1c9035544668ab81871a0605b48a78285052e343c8a691431a92163c2d981b3030a44643c2516184f234cc8afcce1026233ca8aec68b1aa1456e2d985d8a2b334640ff8cc6a2af07f4699836105fd45561d88026a2a7021404e515186ee12a41c3514f82f6061c681825f04ba1a5c0678d4f04f23382889c1871a0616646a781871a06163c889514d830e340c01a8cc6a28b1974316406180c2343c3c281871a0600d48a48d4b0b2a34040d781b31a5235248a1c6e11aa144ee28084f080c31f4c3c281e5030e340c01a8c0d181e05dc89d8d490b7a450c68f91451a0206b48a68d45229e352c8a88d4f04ea09e46948ce1052e06ac6d1806100c61a6437284f0a2a335140d686970d0616741bb85f307760e1c25386aca29f0ddc0c38d030f0a00d468081ad105e1f4c2fc8741082e164432e83851a9e0eec2cf85f2a29b05dc0c38d03229208748a68d4f0db634a41398ce1019e0bec880514d8b4216f40bb81871a063034607827504f234a467082970356368c11f80610d32452e1f085f2a293086469951478cde17ca8a2c1871a06161c2cc859b1a9e351434b86ad0db612d4694827319c1450e89d8d49030e340c133826f1a521b6c6a7513b905e1e140c38d03006a163c68081ad037a34a4699821906c2352c89d865f0456353289dc5f90c3e1d042068d452276347c8a0c297059944fe03181aaa27b0a5c0bb86970d9e098400b80d10356171c278513b830e340c136826f19c2353c86cc04721b11bc634b825e8dd31ba426d86f09053211441441278252049c01351398f3e1d1c87547438e86002289bc3770b2e12a41c4509b82ea426a3bac42d084a14c23a9c1070ea61dd289ac52b086906360ba85a3031944ce0ba818ca263017c27843a386f60e8a897c06309e11d062fc81710e8144b63cd88490fa544ae2d6818982ea06223a0c085082e1d02878c17521e118de0ba8636906b033c88047418c3e20bc3a0879b03d51d463a888348f1f21243c751138db63522310c175009216bc0c645918b220ddc01b841707121a9c3104793881a0272338c6711aa1063e0c7878e8e8f1d1c3c948238ace1d44411445386fa017c22985c1077143d687a8d18a22317e40f450ff8c5a43be2ff86010a6117d609b85308353161401381a90b0a009c365819581ee0ab20c7c741104a17520c3c175222243fc694911319c209a48778277030e347c68c8d4f035a07140ea869702e216b46878d49031e16cc007910104c2331c1678285032a17d440dc7910f3b212c3ce4187a22243ec6a281750312206c0c345f5810a07bc2fa85fb0bf235346a586750c5d1ea6343862e8e971d2c3d45129823e0bba893c175031d44963438d50a247090c1228a08a24344543aa511f86f601242d7839ea23b0dec02485af0741446e0b78194a2331d043c78194a22f05d42d18188a22b21243cd5113808a444487f8d2902ea063c0c3856d0b4616b40e28d4f1a6609ac68f80cf1b46098c36082d90dda10e626e82ac886710e428d8432a2230854699510fa1aa0502886c62122170274419875990161d62884c501220f150c25d51058eae1f5e42287d6a2031a5c13150ff83a205d487d8d4521fe062440dc04519c2331c014800f06ee05d42b685870b4616a42d68d491a96353c20b84a907121f4c3eb87410e8e1e3c40d875722023464881c08504060272880c2250446087c6a68cd71a1e17dc2d8805302de159c0cd8695050a098468f50ff83a243f60ba8186a1f705d402485af031543e641890f7908a1e22879c60b012207ea877d0ef19c243cc69481d10312061c2b585ad001a353c0fd82711a3e43d616e8d32a1e709a413b8d331a3e353c16e90f18b5a1a5c131800f031d43be0228187031e07442b685ad1a52353c1358d331a3e0b740678262903f1d1c40f85668c6f097412f800f0ada063a319c6330ad618da876c2190c5d43ae0b88053032d43a642e8778a1cf05ec08d811f04c5439602885b3032d438e0488530a1c30234298415d8232057286fc54f218d3cce0b7816d02e23cca1f0c3e107a213c286ec6070cb5436e38287030b090fe685881650247048c01343f387f213641f950d986f612d42d583a2a1af05d42d7818e8c0f181c3028530a1ab046c08e80268bbb203c2edc8510ff5157e2ee855f0bb5434e0918092a1a32144407441b87fa106a867c40908b943362a884f10e4614c2865c333067e28f2265c4d109961c6a864c54f075a10042448456a18f0eb422d50c58e021cc2861c401085d43062a886c90e021cd485fc23505e142f6380869b04c542ee08390b98ef221743b550b78e361e0440b8864a16b182c29842ed85c6023c0fd42eb85da14bc17550b38b6217ec31e50b181de04840b250af824a057a856c25104fd42ae18490a2a153198c3309064a14f151c27a85350ab1429608c815ea14703b40a450a18a8e121c27e855ca13f14dc2a3847d213b13f42aa509b808a063a6d1c0cf04c134060b68184998b340401a802f198934066d1802b1a01) (ReplayFast.packedGroup 6 0x14e450b435b89fa151c2ac8815102e1f341ad518d8936466a1adc35b1412132615f834e86b713248c68a190d7a154439c91c306b61cca8e1c4c92386059c4cd51c3a31a286418f8a070a9a284c074918f0ef2217440690a1142a19345078a1708e214e484e518f822215340a380a30cb2283a855c535093603a427e854d231d1bc6377859f0d591326509918d14321af42a884c90a8e1bc418090ab1336470c50483050612281c5028701229e1cd439b86390cb2285c50a8a0f0a7211bc2ad880d10ba1de43f991c5014638228e2c09f2182111c08584cf028d470e855899b0de20c048c68a1909921ce418f8375140e0b1c1878a04a1571bc4180918d14321af42a890ab14121ce439787330a5e08c40b050ab89923c4c1a1918d14321cdc12646f1a31a286426490ab13363c2c446833d066e28143788a06a3831be438750aba31a28648558a09063e1324503888d1e160c9450286f184a21bc477750ab942e470437c8a07231a28642648f0b21560cc450251c18d3e285c29c870f109e21443e3834aa37f19043238584a37b0ad414951b98a9646e28ddc85d101945e62a591788647154c19180f502bd46e62ac880d10ba45e63bc885b22f11fee15f87faa2fb13e424d917c8f731f443dc51b7a14e46d61a491b3902a205c3e647fb893613e407480df02061dac3b6885d10a21de43fd81490a1612ba8d8c5050bd61bba8d7c6f5214e467c8d6c80d2357217442d51a98a961adc185871aa34f035c09e518d942e284c37a854b0d3e46328cfc54b0d6e0c5438d519d83f216128c6c5390e1e213c428880f1fed460619780f5215d13262648a128aab142c38744c989fa1324096918d1422150c50b85390a8e1aa434f888d111e1564407881510a2205c42787cd0e1e1bcc37a86f91432281c2a886bd05f2282415f834906024672264ca170d3e13242a984e90aa2139c4cd8a13143214e437a85550e1e2824426885d0f760be45038111062645fc16b8a05049e0b1c19082a89fef13f42ac44c99fee266c2648a09230228148cf8a12a34b1c6c8d1c85b10ba46863e28348a33f42ac50b5181a31a284426482ff023e3fdc4cd8543142e1aa434f888d111e1b048c08a190e020cc48ced1a30e6946065048a130aab0c342a6853922c6460442784c310a2203c2ac44c99fee266c2a6918d1422150c50b869f111a223c17c8a0714261be4088853922fe28148ce8a1906261c3c427884d10a221743bd880f10be201c38e871b0c72134426184c9029e155428a809f087a117c1fd8459141d467616386c10d52140c39c83250dde1cbc39985b70a5e45c28bfc1110df215340768251061e0b5c3de88510ef605227fbd18d1422150c50b86a90d3e223408c919f09de03bc07a8261140a0ad48d0919d14120be45038a1304a245fc8d28a190622403c1b28ff6a34b1aa4446888f0e721ccc8d1c65522e1467608c8a170686467417f8161234628643808735046a0bd28d1c6b7061646028d0c5391425467e34f90a5142645fe1808a170a8e14e48ce8a0905f20c8c1958a07140a286437c86b722fd46761808a1706860bfc19b832f1432281435b9180a337037c257519981ae04ea8cbc3ad07ed4656868870ea3272144427518389f2126c29a9182a323153418281110291463e25787fb10a21dec3b6880f028e040405d8556a31b285c29e849b0d3e284c27a918381be460a8c5ca1309ea1be429e849b01be12bc8c4c7ff102e215c387518784a20b5a3fec8470ff9461624d84f5230712bc2ee90a6a303152c37a917fa2c61c6c427885110bd45f6257810322f71fec428876ca2f30524268871aa2ef0cd4397431f8e021af42a88739063e1cba868d0d1109d45d635e85510bbe161437f86410e5945ce05180c4a2e3127c35586070b0942ae29c869f061242ac8b7c2b3069142ae2a687c50f8e21744288779109e42ac289870ea2db205c3c0516b80ce03128b4c34922cf1de48b2c85d0f89458e37a870ea2bf140c3754185807a06128aec5010a8612e28acc541071612e22e2c5c70b8a13c28a7c701227f1b24397511982ee171c89f51138af215f406982628ee7205c3b950f58b3a18c26a5cd3300c2347c0c38d0304da457a030c06119c334a46998cf3030e340c1398ce09a3315e43174ce18262338241ac17b1069343e2fd8cd7811207aa663c6c1181b14142f886ec8f3703943c4c543027d01860308d3284b70ddc20b838880c3096c14b8d0f22320b3c88982dd1a32303466b8d4b198e061c681816d1a1e44443cf88450f121e6c4248361006a02140308185036635248ae914e99af0d840c38d0302da0864663803519ae079c3cf88450f1206140d98d490d06453a606d11922b2331a12dd119030e340c6068d4b04b6080487a425b981a352c0c38d0304b645246a7859922320b3c0b68cc7006a34cc16e83611a3217e404281ed0f3e21143c48185035a0b32892d1150f09303688c9125023e30328a4c17b0d2e0982892c25b181f05ec34d8260981b44640c38d03181a303c892840d0eea3514663803d19ae45648a447d990161f628acc1871a0607fc87a5149859e061c681816d013a1d54424879b1a660b740f38d1899af02140418d190446335a892d1492249455e3c78784a29f061c681816d049a06b40ef8d4903ce163c3cf90f7030944f60bd856d04c1)) (q (ReplayFast.packedGroup 6 0x1e0450585e70bc2285686d919c8f031e041ad87fb142e14e48f38a09133603a427e873d142a121c40888470ede0eec037807f0202352c8eb8498a2f309dc0804d418a8a04fa507c313022245e2504c7810ff6285c29c91e7101a217442d84b714321bd439e8a1502ce283c502832382320c8a3fdc4b71432152c50492130a06284450b8d4113360c3435387fa9a83484c2818a11214e20643e887670a0a282c26e84d70232120c0378d41060205948f9c09f018935069098505141601bc241807f096e286450b86f50a0628448538811108e1dbc3ef880f10a2213c406885d10b614d427991f3140a152c1ad84cb0e36040426683c9095247046a0832f140d486615f8348a42f128c298519d865a0bbc1788257233948562de85f2a42712dc8ff835b23e6281436086ed0f024846345873ea41f120c8fec06f1a9547ce8fe8a08a3a7029c0134781a3fe0d6c37485cb23e6284c9078167133613f40748781140a1b0437585030a0a474c5088a0b00fe20440378483108e35743ef876f079a12a40804781a3e6483c0b38780a41f47fc1ad8f31241e281436086eb0a0628443538a16a41f483c3c0c99b142612dc3c08a18a41f47cc8ff81190646281415a8f08a3e7284c5048a1723e628141ad91ff0d821bac2828a0b00fe01bc15f8d2ca41b1b04375520b8dea467a904c06f0201283e2a9854b0d6e1c6c38c8301062218ec5038a0f024a02cc0b051cb8aa6472a273c4e709de472e18e90ae8ef31f143e6885d102e1de440a91cb02913fde7fb80e9103205243c1c7d10f05481e77d8f1104ea3aea8ffc4b71432152c8ff82c7140a1adc509920706e21cf41ac8a15142e1bd429c91e7101a217442d919f0e32266c31d8553023205840598a0ea40f47fc50982c7140a12dc50c920702ce266c3c0c3150f01481e8ff8a1309fa0b1c50280eb05620d6c7988c57142e14e435391e71422204428185430976211c06b876f02051ede42387b6a40b040c901c8112403211c3b7518b8d7e1aec2c24781896e28642a5918b233e216c432885d102e20343c091e70a16428a8ffca09096e28648ff899b061a0ac450b86f506921f143e6885d102e45e440a850b23ce284a8ffca090562284c8fe8a0501ea285c25b8a190232154c1ad888d111e1bd429c91e7101e20544288817109e1f3438783490d4e0c045088165093e140c2a184bb01c6029c05680e1004d47f650b91f3896e286437a8539235246b48f35169a2d205228e3c851109e1c428c7c7c50f9a217440b8779102a05242858558a31712dc50c854b0a26142485191bb23cd28361858a0ca2cb459442d455b8aa6156a506d1a32351156e19990ae896f0d6c2a886bd0ab6282439c831f140e12dc506918b0dd6136426e85030a0a28445098a0b0a6a151c8fe91c7213a203442e877902ce266c08880e90292463c1808732a38f151c8f991c7133604440748149237642728fec55108be12042348a15141e10048fcc64d08a9471e8f9899b0aa20c041878733238e28128f9c5510656057c297872ea317156c504831f140e1ce435e855106b6223415882c7140a09448c586e709ba140c5088a1301be47cc4cd832b0e5e14bc37e815f142e097c1b191f8a3e703ac8f951f98d4e402a8c5c35b096e28342ad8a090dca475c1638a0501d60ac418f8a072316284c4cd91f3861e47e28ebc0d701be47ca8c5c55b14120c7c50387390d7a0d6c446888f0656475c5088a170d4e462a8fdc551065642928ddd1bb0ef147e627e8547022242e40a444b78ab6282450985370e721af42a8835b111a223c19484b70e5e1ccc50586550a0a47dc2f386e6a3ef1bfc37e8584a3eb128c37e869c896f156c50487390d7a15441ad83290e5e1ccc28e85270c72193c32c8a17142a283c30a84770a920ff41d384410fe621743f3841907020e0c5088503096d47ce8f78a10a3e3154438083370e6947be24f8541097547b63539182a3d7127c25d51e9871612da8f3c5471fed47962ce862ea3c7185438a51e1893e12da8efc81710294776067825ca3af127c2a8872f0e66147437f86fd0b6e12dc2d08584a17342e408151c981d246422add1c913361af42a8835b23ae1cdc50b8a15142614e42a384870ab6205440c88170fa21f34421876723ba477c39a86390cd6172c8f086ed05620d3a8f0c4dd0a0a282c03780c5013e04640b251dfa392266c8eb8a170e6e285450984870a8e14e42ad8815102e1f348ee880f10a2213c35e855106b62234447851d0a4e1bcc295852f0e021bfc37e8a07069e0d2c38882b10606183c30a8a05141a03d41568165034602cc8ef8505092e10d28efc6bd0dda43342de85850bce0ee28eec3010695475e8e4899b0d7a475c8edc551067e47663278732a3af0d0c126408181e60ec4278407f80fe002c04051d58e020bfa8e9c5030a0a28445098a0b0a8e14d48e6c4832139472607491c90e02281c8bac30523a246422f2c5e522e94726074854d0d7a15448e98737142a284c8508487101a21743bc87f323224734503830123921cd40a386390cb214442228a0ea3a703a435e85510e5e0c048e691d18ef221748e7c7c50695451e2db859d228d47362a69191029a472450351cb898a15628e4c5510146283c19a86590e69471e11582aca38b094480651c38d521aac8cdc6530caa16121adca1306b6) (q (ReplayFast.packedGroup 6 0x5bc0cd41eb82e207aa0f3c17103cd07b60b881ec83d305c40f441ef82e207ba1c2c37707090e1e1bb838687130ddc1c444438a92110a257c49b095d12ae24d84aa8e37152c38d414f8a9a053a0a3c54d028d05362a6814c8e3b152c38e47198a961c62390c54b0e4111262a48448888f152422344418a921102222c54908891d3e40b874e8ecb205c3b247e1902e1f823a2c8450e891dde42587768e87212c3a147d590961f523c3c84b0f0d1fb642087ec8ec721043b144d3908e134a3ccc8470f311ebe42387ae8ed321443b447e990a21fa23d6c8510f591e9642887a48a2b217428a40cb90ba032a3ddc85d0f751f0e3e1883890071f0c41647db8f861f6a3aec80b0eb91f9642488368acf20842b34777903a159a28ac8070a291da6404851489a7200c269474f900a134a1ffc7e507fd045e3bb811681971da406540098e9e00223a4c74900111d163a28008a2cb1bec0889164833305bc0cc527381da05262a68148a4af13f42abc5470aad48d634b80d1053209828f4c5010a8247a238fc54b0e3d47ee2469234a3eb059c8fd51dd82f647728aec49f22b944de01d91369a1f05c46874cc78592331a0aec55302b944060bd9100a18b154486250cf8a9e433a85ec17b21790e6e1bd839a87430dec1d0469d89461a72176c17905d9035625280d4831705d40c541ab82ee06aa25fc49f097d12e624f84b8897b127c25e440b86fe102a1cec37b07390e7e1bd839e88af153c22b43b986fa0ee20fdc17903f511662a7845888ab153c22a445b8a9e116a22ec54f08b91cd62a887348e5b154439647318aa21cc2681c1871a05347e0308d1e84c705ec131426582f60992130c17b04c109760bd825c84bf05ec12f4da382f6368a0b1c55302c542962a990a482bf154c0af41618aa60582397c5510e5d1cce2a88732a2130cbc884432382ce0c8a879c6c323e942c60bc90f2909f154c85847df871e10c23e8c75f018912ee93a86ee846712ec1ad82c104651dbe08c876781ea173e19c81658aa605922acc09f0aa215644d98119067a03d40b245598aa2027c0518aa306760eb432c845d0a561cd2119c35b00da2a9c27e8547049a08cc696807f0a0a17ac37786c114f603ac939810684672a9c126865d06b601b427e85470e6e2aac55685390ab2203c408881910a2211c3e8884f0fbe1dbc3b3810701ce133c26880e901d60a9c4d98a7b0602154c08c86c102ca0ab404f9257153e01fc24183cb1a520f2406085cf0d0a34ac3a082331a29495e3608aab0e6e2ab455385390a0a495a93ac6c114f549ce3b788471022156429c8aaaa3b3154418091d8a49f493c081527181d2037c0815261875e13c292ec383079145662a2813a89772a9c9308aab0a720ac427e854706b6156440888470fbe1dbc16686c124ba2a9424f854309762a7c03980ff020e035c26784b90702120c1e444bb8a86127c55384fd155614e42a385591022211c3b7926105620d6c03680ff020e035c07380e9097645648ae89b30db22a841c98553010211f42788079079e3542937c47b0c2a4232936c1470a22110a935c3fd083149a600b80e4a4cf29ec932c0eb213b13f42a3810724064272931c401086949862818aa506b60ac492e525f8ea6206292ed0a701be2044423876f24b701b407f52598a9e0eb427852578e2e1bd439f870f0bd61a7c37652558b960f32929c27704f23d62928c6f5155945de2a886bd22ed493e0758a7a8fdf215c40b87eea49b1ffc42b524b8d3e1ba2924c5a30be5491e35e87370aa245de3809176a48b151c2ac52438a9a03a40a45241a402041a91fc8470fbd48f690180fea4770b34813523989fe041a91bc76f108e1f241a452358ca2431a42dc85d0a96216c38d47a7908a1e9a919c6fb0a960c4435b871aa37346e426284c3215d44fe2a9833d227d431e2a980b3218d12b624d84aca463487c1a7522f8a4a13c2916c3a707950ade15b834ca4571bbc2dd84f0a4531af43755227a1922a8a3a6c00910161d327fbc54d1fed48960748102a44701b408350a38a9a0c548514a138aa2284a8fcc3ad23f11ffe40b87fea443031c688c7d10ecd1d8690087609a0f355468381b31a211fce42e87f2821300fc03c40ff8212131407f45e58dce47d42f2521f8206487690087c8a43711c456251e9893e47a2909c49f22b147fe40c87cf069d20fe420883ea3af137427786eaa34b1afc2ef86e6a33b13c437385eb0771464624690dea2d315348b45167860a03a41a49167232146068c987c6a1830cc409290c12211459618990af8a9642ba8a7c54b234944262a980f5024a0592883c4ed09d60aa285bc4010a61205640b881521411fee1eb84f0854f151c29c86f50ff50a9615284ef054d42be85b81489433147428f82ee942f154c8c04a138662453a508d16506951ed608887b4941f127c88447b585260b5c3da87bd90a21ef23d9c85d0f65282e3298a0694130e9c400c85d1002134a503c6c30d8e1612502c49f220d266e289919e8f9f1f443e7488f90c61fde42087f6911b01bc08347fb8e3646b42ac47818aa60cdc857435b9426285c29c91e71022211c3b78a09133613f4074835b0a0614145088a0b00de12de06f810086b712dc50c87fb142e1bd41ad853923ce203442e885b1412266c5078a0705f2047c8cf8a050d8247fc446888f0dda) (ReplayFast.packedGroup 6 0x212496fcaa709fa117c2478aa10a6e155c40882330bde4b7495bc0df256d4b76424868f0b9d4b6e28086ab0722478296cc253101e176c96bc0df0d4e12ba96ac6c9067a1cd2960c09f02c94ae62f885e9073d4ade27c92010ffa493c92584aea533044494c528f81d220e60518838951b0cfc3a6c7010e5d1b363fb877e8b9f05a455488491556173c24a8aa10c66126430a8a8d0d9a02cc6ac83eb07d22a9c29c8169023213f4424845f24ce1bbc277874d25711b361d68aa709fa212422f85390aae203c8c987e90d994a0e37a8710951b2aac55485cf154218544248499092a0eb455384fd08be14e42ab880f23261fa40b482330e7e14142f886bd0d9a499c376869f0e161be4546865923e11b3611985f10a0a185403383f5070247e22e7c84915561b3424b884908be05a455384fd0a72155c54f806f016620449008119257e4a0c2e78a7a916f1bd438c46cd8a8a2a9c27e884908be2aac29c85571022480411988b7154a140490991e90716035c36685f1249e22cc37780670d824b02459c2330be2493c55683f48d9b140424f8aa709fa212422f8aab0a72155c4089201101a1fcc0b481190aa62aa4119873f0d9a17c435588b309e20fd40339282916f2a9c27e884908be2aac29c8557101e176c11988b701be12bc34f928f0be21ba2556c4eb0ddd22de55384fd1092117c55585390aae203c2ed82330e7e141494785f1256d22ce45988b7075e47dc55652d3808610ca8bdd17b01fd068619c81a0a5a3143c38c52cf8a261c6a851d0e92356266e4cd90a2a44f027c0519226a59b1614321c4070c861152965c2e90a614b260928164a58f00fc03d52b38cb211623fac77d0fea20e28cfc3152566467a962c4cf07914b0e04f85ce88a3181c228840a955b154c27683a509be0eb42988aa307f61104221863b013e4af455652c194f64afe07582b5020d4ae635786bd257149d6119806724ea0fdc1c083a5075a2a8c1fe841b016e110a95cc2a715594206202843090934204424526784660ac41649266a4f301bc0625111874e110a840c233035a448a424caa7155614e40b4855309fa2aa42438557101a1fcc4248aa10c6618548468ca90e7e1af48408aa50a06463c8888e4102a613c492c83a5252e2a8a8c7c543154e2aac29c84fd1552121c2ab8811240220348d58a9f00de463c6a551118a7213f42438557102248042ac8a7b01d60ad493681030702035c8ae50818d7a2a9c554848715421854654853909fa155c40791930bb620343f981690aa608cc94790810be2141488886ed013e054c34f84f124b21c2c1d28aa30a1e110a840c4a715422a7c03783831a964204021839ca2231af445988b70be2141437680810d3e12ac385838124f21be41f78077151a13b419b83f890932a9c555853909fa2aa424385571022480440691ab02d215144248a9f00de352c8888aa5231f463c54f806f0232140c941816500aa43b403d528381ce03d408391f3856a29ea888c849153e01bc5538aab0a7213f455484870aae206468891f302d22a9c5558aa90a7213f42438557101a46ac8c78119222213740b2518f867e0ce41998aad14f648cc5465111a5722a9c5548487251e212454f806f155614e427e8557102248fc40691ab02d204648c78aad0dea44441e585cb0dde13bc357928302c94ae65538aa9090e212454f806f155614e427e8557103234440b481190e7e463c26e833f23e605928c7c6bd154e2aa4243928f0a8a2aac29c84fd0aae203c2ed8233231e4ae295ec33f02c94ae62188433080618bc2f485a50dd9212695c884915494aee2d2862ea5732a9c555853909fa2aa42438557101e176c11985f10a0a4a3c95c873f0dde1ba4275869f07de0e0425552b98a0a4ade35e86ed231b1a7c8c652b5880614c2428c0f710a14ace432916d02994ac608f8a8ca55f194422c52ada14e177425551ada35a4912955c4ad0bb6203c2ab52a981de009a953c6f50e354a9630a8668a54713f412952858a0a17c494283f4a543039c074815d13654a7e2d5839ea53b100422a529b813e0e9c22352998df60c3c857529787fa110a94ac51108854a4e2c78d00a52303bc06a528f89fa14d406f85572406493a3a6c30102c9159e3a68566a51b16841cf528ba2f604020d0c19d055906560d08194a5134a2408350d78092435a944d2011022094a943c3fd08814a1627586eca5070c0415352818dda0e042e583c6a49f08cc15882c9249d49fe023839ea4fb0e2c93a527b833a0a9293cc381070649d454f5277884614c293ac5f107e549b629b9257101e464c3f4861523f310642878710a31f0e048c751cd8d821bb28c7c0df095946161d683eea2e3016c03c514385764992888c3a5099a0e9c38c8aa30c72116a876c03f008612e2872c0f719af016c278485d872e478225ec0450979214607880269097140c36a83e523c121262a08847871647a421984310b4a100c317484588ca185420c84410fcf1fcc3f348418d5245c241cc54924d920de2a3918e8ef3151c3bc43f98aa60fe2416c53523091d06101874090430acc856481d891a47e240bc547239906162cd81848103154c040480b82de335a12dc59304b520260bb9142900f17fc8764805837243922aec1712221052e2a6814a832705bc0c942538a8e15720b9c17304a5065e0b781968337)))) (q (q (ReplayFast.packedGroup 6 0x19b424c84970702183c2a28401086d266e0358167260e26ec54190a1101a43a48d5899b14f60c7c54a530780d6059c97e90a7101e176c98392fd111e4c72994c0e910724ca453c8a810222490c1809324a65329ec549932786524c9632c8732a64716dc8fb532189de05928c6c88f25fa463298fc2c725ff1cbc39992ff0dde1bfc37e85b70b3e16128c6c06b02ce463498f8ad113762acc5698539090e4284074806f101e204484e91932402040413b9162a63f01ac0b390a7101e176c983931da14e4c6e40785db10224804074931981be184c080931780de2ae2983c61313814636035918d064a1b2439c82c70dde1bac397859f0dfa1ab28c6c06b02ce0c7c24390a1101a203c87485db231a26ec5418a7b1529463635e87390a6a4bd48c686eaa5eb0ac4165930706b5482e0ce920a911f1414447520b85820d6a8dcc11106261bec8dc499b95a62a0c4cd89ba911f01ac1b6888f15a22b3429c90a102ce121c406880f137646ac8c9920b23824bd454a83731426458c569531584824c46036835aa417059c4dd869f25fe2b4c9058a830d820dcc37552ff8e7248a297acad115064bd4905835b25fe2b4a447c06b25fa0db49888ad70a6a429c0b3880f102227042ed920101d2037c257810302021a7c160888f06b54c4603592fd06da4c42989c54502814c4629e806b25f6059c35380df137a03a48be82c1056a0d6c54286c10be20dcc37752ff8be24bfa987c70105dd4c3607a8165046e0ab2459c0a311661112985c5f10ddd4c260a3810b02814c1e036909d228603a4982c167135d4c0e0fc82f0a50b028c0a3488f80ce03f44479284a603151429845ef822217ba97fc6bd0e721bba97ec4f909fa2b3297dc6f7214d4be60369142a5ef1f6c3c652f595a22a0c56692f380da14e48a152f18bda1ba2977c5a7073d4bb61dc84f0a53303b494c51118146444228ac6f90a292a7e54f8146a5d7101421b52e9a3be4912973cd1110b1382e0518e0aa5cb1c0439a52b7875a1152958c50f0839489e30a922708314abe42b92a1a3be495a93ec6bb0d3949d62968434a4db028c0a55267874e4a1a92ac53509ea11d41c192aaa4a30594927c0a7015a009a8f1c48b08024aba41cc3a71071430e24590c2a31f1af43964ed384ae1a7262ac0b302c92aae35b92a6955317a42c24aa788021172552c5af07452a8e78e8ed303663b02550c7f710252a7e267844294f70c3c0889272936718ec45ac447088a133c459c511028d22c61d68494911f0e0425648498bfa18c23fac30103291d3e275845c8e8b0cf40af45ef8626490a2acc69b1b45152e926870a8467152c07586b70e9e219438c406b80d608cc5548aa708be120c23e8471153e2a8455183ad0802194422a4233890e2a9a035c06b09fa2a9a08bc441111e1c62035caab10922a940358117154e14e42ab88112402203c8c982330bda140c93392bf14f61b0437686ef0d3e1cdc928870e822f2aac4248aa500de2a7c0358aa70a72155c407881124021fa440687f30a0208cc2f78067022e035c9278559154249d434788b3096a1ba22acc48f24f901ae555806b0a722a9a20fc0e90146040490087f4822f150c08b813b0286047c17f406b883e01ac5548849154a150c24f8aab022e2a9c2ab88111032480468892bf14f6140c2ac8a9f0e8a0e0425c80d7020203a495089b3231e02cc24b47458aae204491f880f23260f241d3926d15462a84387854f08021bcc37c92b10a6115662808aa7046617c493386c10dde1cfc2ac80c4883f01ac4248aa50a861a7c62a8a9f0a0647841c08aa70aae499c40892b7247e4952035caab154e14e40378a9f18aa21245558aa70aae206468888112402203c8c987e9101a43a4554806f153e019c55282330be201ac4d98119046617c42a192db1552045c20f80d701c6493c89381e30452089c0b0441f8a02484c8f18aa080d72a940378a9f0a0201ac03488b5116203a420f81470a260434087870b0e8a18543ab809d018531564248aa50a022aa42a1849f1556045c119869f23d647848f480d701c60e041c88aa10c66331c893853f0c2a29ec7628c5501d60ad413781031e1e3bd43b6812f05fe0b843f4853107f61062971c4ef02bd4b8608c92df81ea0ce40af528ba51612ba96ec0e925b3037c9458612a5af48fc1e452b78dd21bb435e873ea44f143c385484990922a9a8f9c04702752126555853d25b11bde407861b8bb6184e29e92d6883f019c0519227016e2a8c55083ad0c2a0fd41c0841e8b9f03d4364833d0551045e5558117154d151e1c080d70971045e2a38aa50a72045a25dc4cf020d045e08b8a9f09fe212422f85571022480403792dd0b9e08cc2f685030975151e55385cf046617b429e8117153e13fc96e884908be155c95b8810883714ac21b41178b9e212408b854325be2a9208bcaab0b9e212455384fd08be123c55085370aae2044900880f0fd220340b48119028a151c2468aa3046617bc96e88b5116214149708aa50dee019c08b924f11661ba437790d90d8247cc748411780d60ff406b80d922ba0e0420d8419012e186c3098141022e0b3c17f46f78a0a173c4248aa709fa117c2478aa10a6e155c4089201046617bc96e84bba57e499c25d43ab8d821bba08bc7f300d202dc3a280090886045c26383ab0a2a1bdc41152e18b9e) (ReplayFast.packedGroup 6 0x4ebe022804909714eb62a191e0955f2abc9225349a692203a996c50126594eae2a19368a75314e42ab53a7823e04fa287c50f0881058e0b1852d09da11729cac25f0d361a6439751d3a7064e54852811902c2038c07991d2a74b147428f82f0833f067c2e453a3875a11341fb53a1892e484c24a539f909e4e7c0b283f90a5a0ed422b539f89da03cc22b8409004d4e7622d845909da14b40b252138a02484a9cdc6010815050e2a180e302854e6608c813e8ab30bc42ac82ea8f1343543c44123a706058c0b080f302454e5e5038732a72b150c08c813a827304e428f8142a72747dc505c72f14161cc29a8c48326a1456608c9158a723175c9c7c8030f194e360928160a717137427683f4a713163c6809157032d4e1e8dd9256a70b1a9c4165291a5ee0e12090c1212521472e07791caa70703bc85244e78e02139c3975381889a12529bfc3fd088945f606f917ca6fb07c4175537b8a561cc2954c0f325514de603780fea6ef147c28e832b25c64dd6195872ea6671f741e44a098a92282217bc2f726654dce30a86f90e214dc60598160a6df019c1f8518d81be4632905c40b0a61053e905814ea6db18e49b5c3290e6504f608d813ca6d3047c17c813ca2fb14f48be441f874e107a8c4d189095d4d9e0fd823526cb1bfc39a47ff895e1ffc13f5363a1ee1d5a9b0c4f90a7a1a9c30987fd8ffa214c8e0535f8c3a1c429aec7ff21594d6e06680f8a4d3002c9345359808a4d5e2d69126a6ab003400e80e4a6334c6408150b981d242e49215353808e0e8a9a8c06f2139107e037841ea69f1424922534d87ce0f5427845bb8b7616e4278534b8a6a12ba9a4c7e908394d1e2448430a68b41d4806826f1ee54cd699a8f10a6871adc42dc85b0aad4d06902909ea67f03ac081533d819e0392256c383095949369269162a6771a646d153398d2e368a389c8530e25463629e918ca66f02240f353359dde09bc75d533386364cc60f882f08f731ee443347ff8ffe1ec2997c77302054cb61d6848d07ed4cae2439256a6530c240769325906e0d2298ec11f261d45761c980e322b94c6e16386c10c35216e42d880ca633480440890a6a60f14142f583eea31b03ac353918ca60b003403d520d858e483297ec06d01890ffe40f83fea5f718e420092f581661172956c6110acd4a2e36486f6a4171b3422351af8c9e1cc28c6c2b522f9448e080810704d20b5a68fc0df156f0ad40814aafa146203254cc48b08b129f623e8483155d26e66d1814090730dfc29846f78c9e1cca269c071018910fe035816725fa10fc26989bd137627044da85350dee205a269c83900d6134c463c245159d134e035883925fa10fc12284d2911f2064378cd110189134e0748adb24162ada21fc6f100d6059c97e8839087e0b1c360861b159e2b5426989be8c371cf48d844d38d820b1c29a84d3111e46c430d488f8e7a186e56e91b91531134e36082c70a0a0be408f84d30dde46c42f385e1118e232450a44d38e7a429c37b8ada887f01ac0b392fd087e26f44dd92fb138110fe37892fd087e2b445668a8315a61adc18a82a6887f03a42a685050de201ac97e8839093626e456a8ad7150a2b6439e85eb0a7a1bd435b83150c36223c54b91b10dd217bc08884eb0d3e1dec3be916d0bb61da4269886509561c841c0843f07de1234563461b95ae14f407492fd1a3e123456380a30c3605324dcc0e90a0a20e4035853513721cf42f58a7d08be347c44791b10dd213ac34f83ef07024ab268fc5eb0e7a141417c811f06da46c437484eb0d3e0fbc1fb85ab0086019c1d1928b0a8a035c0a04a7d8bd601ac39e85350a0a4bd496e91b10dd2203c40c84eb0d3e176c8c98d1109560e041fa83ef00ce12342478a7d15122a2c5408a7f0dea028c3858417018129f68a1912293732b7456d91af150d1bc6035816725fa20e435e873913720c9439986f114fa193c4df4a7d8d7a1ce43998a7d0c9e2b3a53ec0e90d7a1ce43998d1f231a120c2388a7ca31b4c6c96e4d1f95ae482c55a4a7d956e193455846f18d7a1ce4192872f0dfa141437849b980d6059c97e8839137229f44dd89c1260a26d4075920a94fb01ac18f8a7d15a22b345598a83152a14e468f8a7a94fb03a48c68a8914fa482e03792d8a31b03a40358739063e1af48c6930724154636074918d260f29ec3bd877d0bb6480498c52dd8a6a155a90dc64d08a9482e5478483152d46365478a97214e203487487f32651347e874880d102d223e07482cb111e0d6c8c68a888c37186c3bd49b98e721af40b392fd2416347c4de89bf0a6a46c497a835708e21ccc32689b8a4171ce435e8ad1159a2b3c29c91b125ea0d5c90d864d0e65347e07487390d7a347c5438a8923620b2c1ad918d80da4b6268fc0e90a0a1ce418f86bd111e46c43778a990be229ec1ad877d00da0aec920488f81d20ac4165835b00da041c3b590e914f64b6454d4839907201ac97e8acd15ae223c55a806f02ce4b744de46f18e720b1c36486f12451266e35391c0907301ac0b3888f231a137426d92fd13360b1c68f8ad113762acc29c8487214203a4037880d213a43a43f98839158a4c1c56985ef152a0c6490582aca60f1ce419293249a3f0b1c0b384dd09b619748538811102648fc41f8487263a26d40378321055a0aa40ce824f06b601fc2e88d1f079a)) (q (ReplayFast.packedGroup 6 0xbc2a67c5a70c0218b2a66c5730c59532e02280e4a993187456e44db89b6137415454c78146110aa62c05500f1530e7828e5901fa33daa60c2170c6552fe0ce94bd854a0ab40788262a977068c15654b981d24a127a9cf531d1a39ac1338e82a96f1b2439944d789ae14c2a5ad101140952ce2d285a7097d52c62b685790c5914562a68514a95f16a489354ad8b5a44caa44ca0f291152ae1da845c86af0d5c78954a98a8614c2a53c0b1004d52962968456a9472f042f78b40a94301bc583549f80de2b8a4dfd0d12381123624689bea93b1be49af443989b610e2a4dc3290ded526603680c6a5170c9439d928aa92f187404d841ca92b03ac9a048b187ea22c41f95493828e524604f845ca443206423e9220a91f196439a852b291b116422e83ad09314d969f093650c59438e2a8870121c60bc2a45c61d0e19522688f84bea90f11f49da530981d2035c9845485a44a520e90191e6a903136c26e8aa8a2cb047c17d813e93af03a48b249cb86120c1457749c5938a272c4eb547f87fa028c0a386cd088551f618691690a26453aa3dc111060a45a2958c509256151e613182aea8ef03840718026a8eb18543865473866a1c04a38c11f05f64cc2a37c11d027d51b68248fdd05a24022a35c1fb0ad6449aa34c37d094213c2a33c6190cd1519611582270e69518e700826f1b95069e0d381aaa89b1474297813a88130474204809293970c144e5451582221452a1ec0ab219d4dce4438889004d26fe32890de8a77185430e89be895b14ec25649cb86060c1c4e550f9840a43e28bec6a722f94d9e29f93728117022c9b352d989f24b628cfc0ed233d5026301943c834f05dc0d34e8586165022148c2770521139e1338e84893b0cdc27340cb893a032a16ac5ab05a94f7637a91a8a6b7015c9ad52ab88124f726dbc0411b6d42062a290808e8b03d43a2461389f2184a40ec551103906160b6818484b700dc12d485f89ea14d4955450f8c76143c38e47bf85ae1efc3de916d10be5132a30c83f0cd944ee24f913a88a314c40468450908b0ff429f8844a8bf1af4278545d89fa13e44b8545ba04241bc13a8f6ca8b3515446689570c32263a8c4c6a723111ff629a84f5095f1a9c3fe84aea8af140c9d65455a8aa185430e88c8a8ab255430b88baa8a71514a274f398a8a10da6aac8bd11a618ec4644d079aaa341c0dc81bf1e7151463838530a89f0dec1bf84369f73398474782671cd93e0e0e9818a9aab35547dc81b11f054f1e9e38fd8a89b0444a25c31328931c6ca23c4d102914276036909ca4db0c4c936521b86fe0df490d530786f60df498354458a06510e2a184b8a883140c25c543f81ea0ab2a1ec20f0c6150ee728826f1c99091e8938247226550e64908383124d50de4ac8949070625daa1ac737231d152e29e854b095d4a9623f92a4a30b12348c24aa9833a0cb415642d5896a0e82169c2d50a260b4a38ac5e3155118162db86050b091c3638685090e2950ce30b8668a86314242898ff6a85f2dec325c47916dd191632586450b0950b610f85c8900b05ec0bc82f282df05bc402542b80b201e2a14c17903f615ec013542782d23162a12d1ff214d31f663e81ff185907a62fd81e8a847455c0c954218222490aa0fc5ed0e7d50762a886870e7d506e341824ca8330ff437a93d2834f15dc0d38026985f028c6175405a80a278aa0bc31315c150563a3819a8e83164c3a054138bf207aaa08c5f70c3d42ce21e90b2a5331adc94c540f89f62db2a06c53923712716186830b060e2712a05c5510e7d502618a83111399501e02893f6a80b0c3c59b4ff98bf23fe2a01c28b2235500604481eaa7ff01440cc53fd8f0a1e3c88d53fb8bf607aa9fcc05327ef16d40cb53f58cba4f829f9c6250b094fc602985b3032d4fbe92b82530a0e130422152dd89ea4b729f6c19727d7175c9f4c8030f2d449689281ea852309cc7b8428f85221344147407d8a0a01f29f3c02f1a0143e62ca93e521f2187a9c8c5b10b1e4e449f2c0351a014f8e1ef911e9ff302140f54f5181664422740ce811d163d741368ff89d034f8c74082731ea14f8e13382691cd13d4e9f1827304d23d4a9f1cf5f04da3fea9f0c5fd0c59192632483b308a94f7e2a084010916189c1cb842ea7bb02a486953db8b3a169437353d989f611a42ab53d789f64ea29eac4fb04a546ee26084cf0aae46ec0a453d388de18ec9e88719098613342ab8aa108814f4643188650fee477c22084c10aad4f3e2a1813a8bd317a43764f95808616841f2839e9a4320fc4094cf599ea3b540d88ec29a1734840df81b31a1534867ca81b11a414f3601f807ca7973d347e281ff1b8d4f267aa8f72a78f3da40ff8de09e97033c1324dbba78e3d2c6dd82011b413d2e1018f4aa78f37947b681ff1fb94f16101905ca78741247ea82031bb94f0600c801b140d3ff682382d11fb53f1e68888189eab37ac0ff8fe29e9708147a04f3d84de3ac277ec2d11dd539f61338eca9b933bf41338ebc9b6f074c87e4d9d9b6e367410081ff1b9136767a982031b3936de7e38f3d040a36da730ce7d1d0a3d5413b8e609d0b09d41398e849cfb3ff473e82791e954efe2d48188a77b0494175822302c14e660b39398a77711149dcc5070aad4ede39887330d8e47da9dac5370aad4ece29b847b0aad4ec605780a9004d) (q (ReplayFast.packedGroup 6 0x1c2609880d701d2047c2a283730e121f042958705062d1f0640287c08e13140c8f4920d0e122c8a3e0c2b10a06127c25a86ab0d52328441c853108064aec2c295990d7e1784377470989fa5284ac78397a406040218bc4b52b7d0a0606f8bf484130b6415641818b4a1ab2065c4fd2512567a050c14502d213f4a8e880f0bb6184cae995d501ae5214160823d014210fc065824114dd032e0a2816909fa547440785db0c26464c29c86f50e22185c1208a6a814314e427e951d101e464c0a2816905f2575406b9485047a574c18d82c1072e575c27e9485056a03a4a8e88112402040440791930f5a1e9440690e90a72047c16793df0a261bcca18814705de0bc418b804f049e07943e080cb04121c2430b8281132226540c080a10e8508263868275016e08229efc70f0e221a7c30b91e927bd0e5e11e80e305f20e5aa98c37f2a610e5e8b1869f04ea515c1cb912706e63dcaaebc24106b557560a2816905f2047c9895179a2f2041aae9c1452ba309140b455cf894a128c130450f8e3e133428755cd8e6e1af491486e70bda0b32ae5c4fd05724ca2ae2c76b240243a440895c4ab9343241189570ab8f1004a5555bd80da56f28d7c73b235d45b68ef916d2b8b479c2859242a15f13f407483150d6e2abca18850b215d570e36085ed29021bb28f7c50323dd570627e9484a5434a8443255bfa57610daadec2bb020d4c260748811240220348749308ab77028cadcc4fd01d22044900880d21d201b498452958fe643a4051814d0296133c94a55b781d20532adac4fd2a3956ce23795aeab631b2419d955b2a5156be8d98252ab5b13b415655aba8e201aaad4c4050125569e2a2862b086a10dcad2c38d092d20e62508838ab47429c129848717e156862438252ab3f121c5de559d88e22daaacdc483090e2dc2accc4370866100424b55979e923e241018dacab2b14e48b1559388e2110aac8c40108b1544608f9510ab1f5474ab38b06ab1b14e4a8e958ba1a21c42a92c4012a4a1172ac4c6f90c2e1c42861c48708e22c4a54cc4011531192624f854f0802122c32490c2a16f153c85b5587891e0fcaac2c2411471560e31c83a5154d4f66200848927b14a26241806f251126ce05189b2ab03484c41a91e894db090453654a78156529aabcc6390cd128d651a85ef14dd22ceabc88b2aaff175c1c2957d8faa209a459c471116522d605188b4aaf721441565579899e111a984d309020155de30b866caaeb1964ab8557380e20f2aab8c40109124adaa82c11114f652e458953df80de2efa9dcc77f21d21fdc40693b90885485e23885370aae203487487f329e1430e9ef95048c87122c20086490a9e0eb432192170c4e0e3486152178b0a436c90b556f8a16155aa9ec6c9064a1ccaa78c3fd153f028c54f53d98a8a54f29ddc0a325af051c7d9c77f21d21fdc40693ba903b100440e4255a9e210c206ac25501a93de623492d727b135266a48f7903623ecaab6c3b309e155ae9009224aad3080476f44bfa1fa188407184be85ab011c16a55678902094aab2c7c30f2d558e97487ccaac3011487e555f99f63b2c0d88ed8aabb03b4184814caab705ec0bb82aeaab308c4a3f49cb861a272aaabcd210cd555560bd817905d5554e02294aca567027c9594461874e11841e455518b4e16948f047f98ff21e0c0a3554f861e3fdaaa6c5730c5d552eaa5848108d22d42aa5cb3908de2cfa5d8cbb1090211a45ec4bb1976211bc5d355498c060bb2aa3c52d027d55162be862eaa8701cc55a554181d242ec0a3553f89ba549a8c4c53d231154f61c584309fef14e47fb553b8d0e18caa42c5392909489e29f9226aa730c24a9bc0ed22d1546e380951aa9931854a6455358f9e0d2aa99c11124d9487690e834eaa630dec3178436aa570e64a95552f8c2e1c32a96c3932a5743b49d7804a829347440a4526788c2499aa94d19b28fd549e0ce86c906760ab2a92c4df0a61548e1c583f2a63b0cd498e5521a366547296bd2d7102118362c28623080607e4306551f8c5210d2a8ec5392489546e327947eaa331fcc45955178cb251fa958c61d01364ac49af51f98a7e47e294bc463252d505e18a9416aa030ff4a805507aa0e14c2a8ac64f0cb22f7aa89c6cb24c1544617d8140aa1f1b2419892e4aa1b0cb4a38550ba2aa0fd29afc53f26bd542629f91c09d43403c750826d1ee91fc623f809b0fe21072a83c70121c60bc4305c60b0815541686d8530aa0718e4972516b813e45aaa80c4670885444623c83fd222145561be91548fe3030c68887f0a9ff026c6fe547f8d920cec39a46f78d920cec37b441d88fe026c30c841c898f15341fe80a308ce51fc0a384c70ed31da43bd54fd90a21b24a6d518981be4622a7dc6c906761ccaa7cc6f50df22cdaa7bc53f293953d61868309164153ae28e94eaa9e70d248b491c78f8e144c8e354f18a5a0502997c11d0a611ec699787b0a9df53bc598830d16c153be1828313173153b639a86fd297953ae2978140a9d3149422e54cd8ad25332a28c57f0af60dfca2854e788ba19ec22b54e5841e18ca645cc69188609b46454aa580922a92a71c06f19f553860229132a9bf03f467c54af808a52baa6ec0cf04c5536e1d8913aa9b342c429854d78c0607eaa6ac2fd0c655186a308854a51b0f7494654d38b5e426aa68c11f0e02) (ReplayFast.packedGroup 6 0x13f405083cd12020ca449d4901814611c49b68fb291bf2d3414086bd028a05a439c80e901422ac42828901022229eca1081470602028c399872f0dfa2c5446f84872186258c4b08ae6962b141435e873912ca259c58a8ae7a3360b1c2f386ee91bf05140b482810e721af45a680a115621414480942106021ccc0748111028e028c39786fd0a5614e492b880f2326237c16386bd0e721ccc39786fd146b08aca5e48df8a7229ec140814502d20d0c2a288e12a0a237c8cd958925b6569c21f49018d7a1ce451a8ae716a614e492b8813107e0ca45a88903120228d435e873909fa1ccc39786390a5614bc37e943315260bf4ad393130c0a035c37782b129092ac65a682810d7a05140b4873901d2028459c81112842051c18080a312771ccc397893b147b121c2418baa9277125c32a893b147a2eb249dc4970a72495c4079193127628f60378a3c927714e42958bab127624f4ac491f72b4e2ac259cca3515ce0ca45a98b511202240c399872f0a7218e432a852b24ae47dc40995a7107e50cc54943cda1d2203459c85570a722d4c1e68b40969b05140b4828115df1af439c949a95cf03a40518147029a142c18092570e66203431c95188e9f1d3c3994a8f8582427251ec241146701fc6a54a1b86260444051847124da46ec9dc47218716457490985012102035c070915526de040225bc4cd0e410f3624180a32ba90a06ae983cd050212dc08880e9143628cc850880d21d2051c04f80a321922fa4ae983cd050212dc08880e9143628cc850880d21d2051c051809f21922f7429a880f2326266a519cbf3214e20348748147013e028c8648be6943713f4074811127b247a434f8a1b2142203440790e92326051c0518a3317d1286e5fe89bf8a7226fca8e44b7a3721bec189944b0a722034366916d2142219438e86392ae22f92140c14502d2574c1e684b7147a286c07484fd04a6203487488112402203c2ed80a1151e040414095d3079a12dc51e80e909fa094c4089201101e464caf14a8f80de528c3098bb4947b121c2418bbe943713f4129880d21d22044900880f23260284a10830114f613f40748a1b020e040415880d723de1aa451e8b270d8252f4160819d14ed28f634f8a338a72470250dc06f00da090452c44b7a89620349ea91b90a7242845de43cdaba602841e684b716ca4284243880f0bb6286c5ad861316cd286e4089201101a1fcc87484fd01d21414050854527b20e2c9098b5501ae04c494795bb02020e9451e8067122f17c41fa47df8d2e1ab225bca33028a05a40508545215e12dc22f8487146a24444878aeb16b210048649571058e1b048538639101a29b418080ab046e0ab43ef8850896f42bc27e80e9146605140b480a104a6203487491ab096e4324ab8809f0c72051c28987190d5e0d9c40690e901d2432404f814d060212241d6957109fa14142a293092b72019c1f883f706f60e3c2f88a1b11220b1c05582372af512de27e8253101e464c40687f321d242bc28280a115ce12dc1b5920d0d3e56545b189b316a512de27e8253101a204490087f321d203a42a28a8f13662d3425b806d122d2a3e5a895bb2b0928ce0a2816901424f6490980d7146628d6243847116a128ce27e80e904a6203440890e90fe64804080806d2b0a26cc48bc24114651fd60368a2e879b0284ae995eb2546204490087f5101e176caf2814502d220348748813107e48fc12080e909fa01bc08080a12bd6037c037854516b228d42e883cd2bba19b23fac0a12ba657ac95188112402203c8c9814502d215145478919122e2d945a180e909fa01bc9448101257e45e415882c116ce035c577952f147a14e4a2086c1153a1c3c1cc82fd28621fd48874a8f814257ac951880d214605140b480e9151e527aaf5c48709062cfa547c6c1058e13f40748811240248fc28180a10a8a0dcc90686ef0d3e172c547806f079a04041c080d728812a3e4079193167e2d04a97823d151d57a629c958aa93f13f44089201101e464ca4f91792b2a2bb2573c7f321d22bac4d98ae6abcf0b049114aad89b22ab2af2cb3b0c262d02af1c53922f24702acfc50b22c52ce623884831671512e08891ab21d21beca2554c7901e176c30946cd814611c4acf82530a16141c260814b0d9a531a3fcc4c50ff1578628592568ff3028c3fc8444abbf1af49ef55dd8702183cacc55db8d7a576632c93de9167028c238959f24ae0c04406873521d21fcc31c88b2aa6b54d440c55d5874e4ee2ae1c14b029a144c26553d589064f52adfc4712529568e15e834eab3f11c492b92951019563e08f82fb2625528615f82b515f9511e28184f0a7bf0cd4972534f88de50ca9a5c64f286902860508145063e05a2050c145014229be1a1816894db43a48d5871d0e3e144ca234a6b8d2e28362d686ac906f0c343e287cd106e46ac8ef934f0995265637a899185662832423c2c90dd9201616495c28f83477c9954247804a004c07240cb819e532a050d5d501ae0284ae9814502d2032c27e8bfd2142204490092250582090453b40cbabaa0284ae980cb028a05a409880d709fa568c40788110bb6480491282b105821f04536934b0d3e09d43748f730b46011412347c1828a0dcc0b4470980de2942065c14502d208f4857814502d2035c27e80e90a8a1c2408192011022094c22f88470195))))) (q (q (q (ReplayFast.packedGroup 6 0x179635e85e4a93b46cc84f5499aa420d2a9ccc6bd0e994dee0928530a5970b9c965536987020f2296bc6bd15191d3e9bd874ea17301ec6a550258be258e27e3c6390e392c9626892a69647119ca784b1d9f8e495a589c51909e111861c1846095f70afc06f90b882032c8c58e810115f62c3e15f8aeba3fe56d2543c0e9058640924e4c0e70602494218dc7650f99040658e8b2302020c0458289c91fee044418d8aea944f04447fb410182022c9435e87390e6619645894101960a27240808b1d079a2c3c84f847d103234445434101963a2c144e480e909fa2c8c29c951d2372204440c8aeb2402344496b8b0f0a8a4da406b810100da090451352d788fa2a1e11e8241150e289c04d9498a18714143774b13960a272458980a301d20c7caf98b1d15d618e427e90c302224b5a58cc5690b6e1ab43734b0596462c149cc8b1923da2c729ccc54327312c1658e8b230a720be457586f905fa2a1c0b38327214a039c27e9245101e20442ed91932402184c387949d16321a7c8bc8b0f23d22c12b1dc50524b12c160378b04ac7314141fb56378a8a4592b1ac5452a8e10dab19d3a5274d58c60bd8177054946762c6919caba70494380833705e1202e2da85fb2ba5158e3c7911521d6158c405562f83be17ca6a4d62f1e6e06e46a4562f82fa06fc6a4418f831e065a662c031198958b62a0838b085d54962a785452a4958ae19f80b30e6a14ac297845d09da0592b14d15f283e1bb291ed23d2489589e2fc9607010a4492b0ec5510e02587429856258bf244e2b11c0352c4317e4042809d2c3f44840f5561d866a1c0427095cf25ca089417a561b82f605e417a56198946098ab0bc22d08b91d1608c8744ac2b01649e656138a7e525a882d105013955362b4954ca17713fc99f45b98b7216ec1f090a98a060e8282fd05f2152416c32f905ca0bf417c833866520d9409603684f921765082744d0251d113fd67fa826b04ea3d327facf5904de3fd2929c291204b494c812561183aa445a0a7c3a708da028c0a7560f88e622d2abed57d0bb14ffe01793ff22ae3402af1c1d12bc5583610a8db6ac1700fc0ee94c4ac130b7413156078b2a08149f256058c7611cc37a92a510764a1e3f991ab250e133438c42a9858e1b04154560389fa0a9a3dfc6fb02220c4c3df52ff8e724bfab00d56306954ba626192e8abff0c1c1a455bb8592549a95ad2b50b09474629c84fd2ac656ea11bc237221120de8e88a7a8ef31f1441b877923564b3e26192ceab4f0ce4ad355fda0e23dcc1008fe2abf70afc27e95af069157e606680e4a6434c8439a55f78a4a10d2a9bc2b32a6d189e31385849ef313ec1d38f78abeb16743745139a272202aaf9c6bd0e6557c672a8f1104ee3bea384c06d0e1150062fc9400abdf07f431855ed84da09c476455eb9e160b4476f55e5aade3b2aaf1c215031107b604285f903d9506e10c941aabc32dbc2368b84abbb00540068078abab1984a0855d3832e00140f555c381ea2c54adfc52f02c956ee15c8bfca67f0ae499f55b981da0532446c4ff11194dc61939370895f14f425755a781ea02ccac2c11902c945ee06f917b0c253bf678b8efd1df155eeabd827304da3ffaabdce9104ce3a1aab7ce5d04da3be2a96d5192a3f22c424c55198a0a1262a83c03d0f0e1f540c286190709101e203845ca1f3105c87c55058c764c7a9a4c3fd08c618549a49256a99f11f404d909f1f8f3f1c06141e783ce206c88d54a390ae477c96e549f8d2e097aa4dc5450802122ca8f54938b1a05bc1c287d50f2152160ee8078a8d711c455844cf8e021544a8343cb898a133c1e550bf824a1c0485f91f081f713fc26780fb07954f6e280952ca7b318240fd500ba0163dc41339024947b11c451e53b98aa6046441c536fab9e3222554c6c105922aa298fc7f323561112984c2bf22f94bb619286c90e72140c98f52d1a8821ab28d7c21105ba46bc131801d28d549e6020818c9cc7398c1388f60953f04640b045c58b8a4bb2283c7f321d22a7a220c83b10861fcc8ef925704a6141c26084409d633ac482082731f1949b624f84a30d5948662419278a377046417c813e962b1b2439a4445888e111426692d08ff311c445a880d2bc21fe2573c4712b7e2b9c4068b148e5b1c04396409786ee1e443ea8743012e0e128d7c00f001a0b7410881fb0af2098a8d2c02b0b12105c8cec3c307093eceacd8b6f090a2e52769ca1127b92ff6181834897e747fc9954be9861a48620a5c111060a052a5a6c30d16992f9e07384ed29252f7605895c6976b1ce435e9326975714e45c192dd101e464c4cd8b8896b747dca944b558bce17848fb4b4da35643a4ae14b39966e18ec5994b15829a052c262956e916b1fcc87488b495cf1dfc7d987f70982111a3fcd25704a6141c3fc4ab18a72495a4e5c4710d9b4a5440686cc879b0a040a281690e721af499383cc90bb1aac281885c938b0afc8b349b9939627124b2c329235d25863628ed2884b1094a6744ad89ee12b2480d1a52339237e87389b88f13050c3c443cd850205140b484fd0a8a2d3446f90e9101a0f3448085050d7a1ce42a883290e661cbc32a852b0a5e1bf44b2845f090e258c4b0919b071a4f6c21749658aae4b7429c8bdb12ca259c49dc84123d1240635e873912010f3646f8b4d05021af40a281690e72) (ReplayFast.packedGroup 6 0xad407595c500d6059c27e864315b6121c129880d0f6646f41498a9b049e0c7417c8a192375190e15a80eb2b8a01ac0b3811909fa1c7c56f864304a620343d991ab237a0a4c38d8a9b049e1bcc18e82f905dd1c7e195873b1e2d190e15a80eb023213f446688cb251211f42388ab915822b242a295710c8618e454d871f0f7246f2ae2d5c515be0c2cb4255c5ad0a0c0c54d84fd119a232c23a86bd15b647c485088112402571499f568588ea2b6c24395faad07019c45851bd81d609448de56818d7a4b928ecc54302812a663b5888c88eb2b5c15f84750d7a1cdc8ec922323b6270237bc7370ded11d656f8ad7057e57fc54490af13820c2cafd8471159247ec32880b315722a6423a8ac0abff2b7c56b84fd2d02270407a811906720594ad3809f159211c412988190f9e3444aff8a9b15524c4698880c4ad032b5c1869222acff0c2c851967ca2af455ca03567d8f8a45ba287d1ab0fe618ec239850eacf703a427e88cd11961af49ef864f0cb22b6c564846f04a6204490081032b8b037cb3d91c315a1488e911835b264a0904035532589fa03a4992522389fa03a4ae29222acf7035c06f8ad1275f140c50253579b923bc28abd15727cd068607a86c1034149c615f9270a41313fc90452cda75e4d5a897c4eb0d764b322e2d12f0b8942d685a82f49dab3b540de8eb28bbf1afc2ef86eeacf30ad477646c38d86097a8cec031233959de00d802501f251a29aec6a701be184c15a935caceb140c3775673857259c691b888c96ab1af42828b550ddd59be15f917aa6471af4af993230e5d48e60399238acdb0cec19482ccacd700fc072566981d62232b33c4fd2b7b03acade566195120c4454d5659959619262a08648a5c7059c19391d292cb0cac4b291db0a5e4b8ab26c47d25f155060889540897f44ac25f4afb89f22bea3dac2510f69365e06b933e9b1f480c99f466f8b3a19bc3174ce785b2097a3d3c5fd0cea4aea003c17103de1e7c3d3881f000e05ca318c5fd0cea18c22e9d6590ba6365a51ad4b70d9228d20c7c5b3036e063a2e9c5d319ce080c7278d8eaafb03f467840698b62175c03488248ba759646cb85d319ce080c6c994c383fa58426cbcce70406360a3f2c7e50c7932e616782648ba755f467382032cb2174c1e18d832c1a32e26bac2771d91174e673957d2c9a59842c982030c1e07f4a6190fd2c1a36640228cb91aea00ec3e987d90f1e20ac0b78d850456365c32f85b10ba5598667382032cb2360a770c7d91dc1594e00b8262a7d706e49f5564d99ce080cb2c964d0062360c10181d319715936b2685b319ce080cb3396592c9a16cc2d89660ac9b593467382032ca6599e0e28d84aca75964b29964d1c0e08a47595653835a594c67382032cb243ac6c281c51b055986759822b1d8d594e2c987912ca61e5ab26c1ad27d6339c10196591972074c6c15647905617629f5c5b3078600c42c9949302de18649f5557d8c1e591a8a8c1fd21f93b8641585d2807700ec8a84e4f83fa435a673d6591d6a07f467390d71dc1339e30796591d6a598472781d119ce0e04a618ee92c9a55f46c34e4facb23ad40fe8e4f2c223b92727d6591d6a07f4ab0966119ce596475a81fd21f63b847278d87234a1f4c3c790fd001e44ac0c48ee90ada59341388edb04c20a1414b8ecd2ccb01442d981b903315936b268e4eacc707f402090fcacc3596475a965f83fa36dab2ec05700f14fb60d985b300a64fb2b2dc5b3031f014c0c75659840208146c35215839a4852b24c2e105fd530e0fe912b26b24d5c020965b2cb20744a6182032c91596e6ba8cb903a203f46c556538faa200c1c286190bad591eb238d8caad312a478d553baad23c3a87ac68321e952262d9818e801307f4004965303fe5222004c00903fa54ec6db965999ee080c673553b801207f42d48f832a7633ea7c1c0411f05594e75a81fd0406594ab2bd4dd21ce04eab2ac04325dd593e2bc85a505fe1ab42a1811f21dd00260fe80092c9e080c0ff96539d8a54ec765565189d61b9ab27c00903fa3ad4a44c2051dce54ec7754f198dce1b0435d82609dbf0d840ef941a90133b7c0ff8eba801307f40049647295e04e4004c80929122a940fe957d001216a4af18f192a7658443744f198b5218d42bc86ac8013080c03380090b5a578ca614009840639645528f1900123cb2abec1fd2af92026a448aa503fa2024abed09b0b0e16a4abe48099012592676e80fd1c9d2026b249489154a3b8401581fd03a2578c87e85690b0e168c2d485ad2afa002c7728ee71dd2393c1e18417292609c47668edb052e2022b24d64703fa52bc09c40d9a7d21762034c78f02dd00261bb808502e200ac04d91370fb601a406c8008aafb07f4b08802b008a43f40d681c52afa080c7938f192c923b5c2d985d9104e1f5404d8384aafb3b9c7728ee11d9a46941e185b32af9593613b8edca91352242d681fd0a06449c2a193aeac97074437456499e4e0f0c78c548983fa150ca44909b0b5e515ab23cf0f04063b7a258d09b26ae1ab496884b1275d59161dd807aac87493c1fc564189f2462257dc30502222bea536c30d14d911163c188670efe1fdc051863b088958fe28286c105924c2ab1ec59b070e4bde97b8184a58f4b1c09d5521a55213c28e7c30d2896473aa78c3a708da111aa4bc3fd292d)) (q (ReplayFast.packedGroup 6 0x252c704497789fa11c400980250042006c92b8a1b101a4dcc3d98323138223ba4b4c98b133211c4167857b0afe14e43839257101a203c87485db0c2625dc2a193b91116259e08894b885fb0bf4730826b04de398a4b1c53f130d1eae189873d23721eac4bf495f8e2e0b3c25088ef28a214e44cd854311c5256e35e873926d5252e1bf84a10beb04bc2fa493d8d5a1ba2491d2a1246522f639c95f290b709cc776485380260094010801b26e5131e117872e896f044437c853f01d2131a223c78310ce1dfc3fb863b062612dc2234469a242504a221c4690886216c45e8307124604447fb885292470c1c44088e189fa526245ec9c51115216e2bf8469059e15ec221870704fe4ee429985430a8a517442d898b12ee25648e8951d08c623cc40c87131a22141445e8949286e46dc92a80fd1ef1216e234857f059e15ec22187072772150c2a286f906f60c1c42d897112a6264447587130a0a250c1c1833925c204d4821485b860e15fc167857b0e0e4ee42a1945d2931110e13f8469059e15ec2bf89c511c21bec18388890e0e04649dc85330a861514a2e898712ea255c853846307fa20349a1885b0fe623bc2668339088603d496049038a0a1c4a470c469133122f608c8301060623cc07a871302ca141404f894909a6229c44ec2c903411eae37d863b0e3911a64e284690f562274440489f816e34f244ec6f906f613f429c951d101e464c8e0869f28ae590443e4853938a22023d5c469138a2222234c6bd04fe004c00d87ab08d2261c47791a10a0a01ec3d7894708e2208603787b1892e352a234c27f26c211a2217c37b06fe151421747af8d7a1eba3d5c27f08d24d843d547af8e6e476a3d5c303057209fc23491b7130d11a63d787ab12ea25c4a2e86bd23a25474471880d01ea468489f833d0fe6141429794b7127e059431c846925351ebe3d586bd12ea25c4a2e91d12a3a238c40c91a10f9e1b8c0d095a3113d1eae2a886bd0a0651a407391a1113a035c1bd834306fe128408c94570a8614c434f86f30f5652844c388ef104213f43d847ab8f5623ac27e82bf240a54723d5c2b9060642b412887ab0f5e1eec42985558aaa0b5a44ec37b288521ee28186c128d109fe44e896912ce09fc491895f09fa547440691ab27ba238440c87cf101e176c3098be912b621ec2818712913b257c44e896710f603a449e89030e02154413f8923023e20e42a1930912b522764af893d12061c0435e889d151a0cdc8f8873712ce18e44b184fd0a664914409883f28e2151445e894b08f650ca49ec6bd04fe248c27e893d10f6259c37c91d111c24684281918912b524f613f89c5124522762a9812510710bf67308fb904d209b47b0427f84fe091c17e44e783b649e217ed31711c215bc2bf827f0d5a257c4ad89670d4e0b1c1bd801301be3a3c75182c1113a331c49e83831296139c736912706460bf4989887b021642aa273d31711c20b1c13f895b12ce1a9c2b7857f0d5a037c747802509ce3a7417c8262a62f09fc4ad918d12cd488e06f80eb056a4c62891d53b1d7528d618e8167277909fe4af896704fe240c18f89690dea14e4122896323ce57a430b823d117909fe4af89670a0609fc4b4940d10f61edc47087138d82468213fc0250afe0b3c131827f0e721c4c8e288e08e271ce42bf82c7064a28d213fc95f12ce140c13f88e10d82468443d82f9120650344b491232516258a13fc27f05f2240a13fc25106f6259c37c82cf004a15fc142826112be14e4009857b004215bc17e854328ae22f40fd912728821a7c15a80d704fe36743d7860f0e2546862a980f528d1448e4af853923ce203c17e82f9232622f4ac489029dfb149c29084f096ab06741264adf9b3e36e41008dd495b70c145b24ad7842a44aa3e1c7c30f452b462c583c300752b261058f829583075ca56463f8bf618fa55cc5392946266a54dc0d707ff03ac55b43a9874e0ea41ff4a99a95a1b9a544d1df15612866a8e84c3254d218631d92868997142426547b7a46621843db89c186221adc8de48cd81d659ca0f3c5b303cd143e185850f2341232e07490a305722a623dec3f707e60e3c8aa477ba1ca43b403c46f18166478a24ec6c10bda0b24377447595ae022e24e806b0ef60d6c161808b151257fc23a89c101d251ecb3d8a9a88eb1dec24e806b08ea2b6c0458a8906b60b0caff84fd01ea0464243833d04a6059440c806d013e1bc23bdc77b15361274035808b15120b240d089c513811dee24e806b01162a2415f95ff05920684b3d89c0893b022c5448323138203a424e8a9b048a2b6c243877b158214dc3dcca8f2bad1dee17c8643823e02846a0449d81162a2446688cb093a2b7c3218ab90e3f0c9436482c70e722d54397464381162a2424e8adf0d920c8c4e0811101d213f49458adb2ace2034874928515921ce4993449d81162a2419189c1022203a427e88cb2372512c2f786fb062614dc29a876b101a1dec5608ad104a61ef422f8721262e448a045c49d15ae022c4e082b52445127604589c115ae42bc56f830f06122a6c18f806a81172b5c15a8285119a232c27e95c500d6059c321808b15be59848dd92e30a8a2b4456080df2929022e08c95c500d6059c321830102be13bc54f82850e7212749ca8a9b01163bf2321d5c500d6059c32186b715be0cac39c8f168c87) (q (ReplayFast.packedGroup 6 0x1fa42308921292e08fc035446184fe03e412284610a7211c444b9257101a199c408920123560dec1be880509fa201c47980eb057259344468107114e252403385ed112714141fa480788e214e492b880f0fd2525c40691ab27ba08fc455480592b24f7446e466784fe11c4009857f0ade006c38985030a0a1ab4249807b100a199c6a5446191fe23dc4ad880d102246ac91f9201100e241427a889311aa1c4c28288fd00de1182449d3dd0f5e2462403c37b0a06150c389944111aa13f46cb48018a6e50622a4c83b2865042e13f847102160dec01284fd100e224c2a2882127721bcc2a4850323c22264389914901ae228c129880d100246ac4a488db23522472451c2f91469200634f86f3101e20448c99201241203ac47785390e1d1526403810b09fa09fc23888a30a92442404f82531032344490c454984fe0e9c08588070a924f5440785db1042151427e88d9100223bc30988e290032044900880d01d6223440082b90936249a400c0eb0572200435b893691b3049417c8167027d228e238893f128e531c96e48938216201c28289170e26224c27e827f08e215ec2b785451042059c12988111026480441f88a32b1e54c2451c54506f60dfc06b84370c1e228c46c863b0cd12366080933f125d228e479933f126d224e48b810b0af615bc2a296372a61201e00d8021016a09fc238810b00262084449807b114658dc46c84971c16201a46cc47111b2028c66582430ccd236643b806f19e61a3c67d48a38026006c03d810b104209fc23880a102d221dc17c806f11461cf469e48a3911609fc2bd85770cb6125c442863b1a99224e085882104fe11c448b8893014205a444588850c76110441080a1111618ec2388969286608f443648938af6042c41089170a8a047c00d8021016a09fc1bf84a10ade58dc40380a30ff230bc6aa85310c5e38342e982e51c11201e238888b110a21b431d84412866222227dc2bf01fd042e07c827f06f60dfc250856f08e213ec488873b11fa228c406881121d21fcc900889310e21fe407489b311b24a1448c8169021615442a28531086e201c6a0489389fa14141bd837d0e262354b3388930be20fd403392be92cb18ec35b871891472ac448a473b84fe0eec24b83bb08e2004c00d806f217113ee07c827f0026128400d891711fa151427d88f700f601bc45185530232059c39d9450914703e413f8021003602d443880a3079a332a27dc91711fa228c4ad880d0fe643a41d38471251e13ec08c887092b751ac48a44fb89f611c420f8871102220649008d1124124cfc90c80e725862352451c37b1145245e247930691b318e431d895b1231228e06b889901be2412450c5d1245922662a094408f6307c419a87010afe00943d848978d7a1cdc54648218e0215441bf84a1023e4c023d8c26105e91cee39d89648c371ecc8de44478de65902221d3b31542499a143cf891bfa07fc7f741a181ea56120a7c33d2b8503e62218447029e03e44998539050e09fc2389257101a43a40d088d914f621d43d7827f0886111c07c814f126614e42389257101a43a414381a10026006c30d850500f6208448e461b8a72495c408920109fa186c1bd837d00ce01bc48b891c8c374afc46c41a18592549c0d080e710ea0444942428784fe11c492b88191a22004c00d8079112e01b48a188d91a961bdc24b8505018a1c4c051887481f3186c009801b01f201ec223873904fe053c23882cf0afe009444c82cb15de0ca4a9387b1092e099403788db20ee40cc14390109133004c00d807b04fe11c43d8866780de01b444c461b888e03e435e87390c36137437782410aee15bc57785f28c37039c07c827f029e11c422382b10596186c009801b00f609fc23885390f561ec230dd09d26a2226207cc4470e721af42a8850528d2186c012801b2a7a1ccc19580f88c37111c35e85510a0a51a439c861b06fa0dec00d80130efe01e41f8849507ea172c13f814f0c720ca4397851d01ce11c433388a1110a110433548a189fa11c408893ba8ccf11c41bd837f0e26199c4c788a325e60402333c4410cce183c21b477f8a0a27020a7c4470d7a110c167827f002615fc012801b12561ce40a7832b26ea57cc297877f04ca25dc28288a100f22706165930a91431414475837b06fa15dc00d83f50be222840d5806d1a26350c1468d228c3714141bd801306fa186c2f582cb2cba0fd24bbc447088624ac13f8013003601ec4a1846d00de1ec657787b08eff0b1c986414f8e721af42a8936d110203a408880a3028e1dfc41f87f7029e0b1ca7889430a0a4c6c377897f0b9611cc335414f910203a408888eb2cee0c3c282814f128525a6140888892bf0c8c58247ab80de251a3bec27f0af615dc32e863b0cb61254847444784fe110c4b486fb059e0dec2bd857f12ee1c1c4af892b0f5614cc29e93b912e2220428184b901d2028c8bf953301ae23ac3be92012412250c98d897f08e6111a3d5c44312561eac19187b711d51eae221892b04fe008400d80b511020c4c051917f2a6623ac3c1886706421eac71e495f86f611c429c91b924ae248c407919312be2ae48e0887d0d3e515a4afd3b90a8604642a98ab912be0c8c4934977930e0b3c2bf827f088625a41bd857b0042006c499870712ee14cc29b85352772255c4ba80b510a60a04a2080a3185e) (ReplayFast.packedGroup 6 0x312c62d8d6f0a52146410a81409adf010424f84a501c935962c781b30b66175a6aac3bb00fd31ee2d885d8989731ec13c8c4a9a9b127c252966a92230f0c4884c7b98f631e26a2c5290a32050263dcd4518e21b6463d4d4584e6312e6258c7299cf128c25282d904c5312e61a81311895135e26a84d6999716d49fc8cc5aaca18f2651cd65017636f22a5c4f90a9530be3478498969b105c6514b058b4a49b2577c41519492b9e241848717492b0624f94a895433f0484b81b91ab92a365a6880c946b11fc2438ba29437286c6f79083082a421a227c54f09be113c2984a1b943642342098dfc9437104420b8df6938311e46a249b388f2584a148ce890522399413a8e9c93372dcc1c18b9092ef3fd48054969ab3212624b1c5b527fd206e1dd92ee8abb064c40d855c92c317eca03881b03d5256eaf4825292b30494987493787860e1a48cc17f14e1245e33f93808ef30c343bc4915866e42fa488c031292524162cd9506920713fc94442df807a0b7a108c2110fd91d3629f874c821713fc08549018a6e593247fc03d2c79222e2cd888a91ef14dc4b1466f8bfa19ba479c29519cd238e0338cc48077165c01d460b80822b02109c2132a910246048860a90bb150442e48dda436022a46ac08b120106a6b1881a8919311cc4d948bb89fa4d0245cc4fd292904a609490e2915714f44cd48a789fa4892451c30d282d222e01e8388911315a42ba86bf0bc659d435647c1aa720d3428587c10f9922160d282ac90f71c0c4b048718a8a150c1d142df8b364a440c24003800a000ca118d0081a70b7c069910090db09b41388f8c90b71504a95483d9a5a06c47b148218aa614c4271815e900f3cf473748058af215ac35647ed831243f42b5800d03f51ec6756826d20291df62ca93e68e9b119ca4b473b886a125c1c784368e4709b442d46f78f0213bc8f846cd8cb258aa2bbc33f0cb202cc3a7962b0e464c8220fc46f08824d3a18bd38304ba3bc217bc541062d09fe845908d0cbe423a085c46d083d03e619688ea8117022c07c890d0216262c19a808b01f22434085898b0d7a09fc9cc92e50e6e18e44bf89870e0215441bf84a1023e2084a38853112a623142a1846512e2519c41e91930d4e522a085c08b0216220413f857b004215dc00d87170d9a24ac17b86f70cb6028c05a8e4b06e6383a37bc08b0d9a091449542f781161b3449582f704fd1b36045810b1102261c1bd846112e2150ca20866781ae03a415f8be928fa1f24261956a88c31bd4b20444588e61112085c10b011603e4486898708c2225c4c586f50cce265447546678aa61c4c07a887b09e646244b844618116042c1a1827f0af615dc4bf84730cce262c39f865b0c76118484788eb1206125a333c08b04fe25fc23980f9121a261c2bd856f1042254c24a862d28e61854462850f813637ca230c2b90a1d042e045892b02ce022c07c890d063e262c13f810b05ef18ec17b410b863a04940b0809f063e262c11e88c502160bde122897e821711cc98f883b2866261a045c10b01f209fc010801b011602d417b84610cce18e436687f910e11b3631c827f08e21b3435e87370e9a0c04573887911124dfc550946a8d9b18e413f84710ff221e4444888b0dea110a333c4710cce222448a872d13320914499830d0d99199e33386f710e2222c396c6bd0e6e1cb237bc73b0a7211c44e58ab1101e1fa437b473b91fe491c4ac46f7a92e091439d83090efa235437b89188efb491c11f88d28e7723dc0359473126d199e29c846108e21bd433386cd1562467c186880d101e1fcc3f4873b047e4444a4b88b911564c6c035473b88e21b3418682451241199e2bd856f10f208fc43686350c3a026c6b7446188e2028c43c88711112491c29b888b0dea08fc43694970fda21549af44438a6e0ff49e892870e322034261855685ef110c24a801b004202d413f847101f215ec2b7862d05ee118435e87010cce390439d888512aa14dc459473b88e21cec36687f90602540a39dc8790c2a2222333c471014621e4442888927be18e422092a488c315bc2bd862d092a006c01080b504fe11c4402877d0e7e49bc72280a31109110e24a801b004202d413f847101f20bdc18f8443014621e4442888b10022222221c56f0af618b42388e41047a516217bc56f0af618b447f891510e2244405186151c81022e085827f08c21cec09284430f62199c238899912ae263c1fe85370c764f4c22094670de60bdc045466788c2255c39d84610a6e199c477964d048222923d8c10b08c224cc08584430e76118413f84711332255c29b925710321f3c3be866711de0c2c15b824311491df64cc873f0efa263a221c73b08c209fc238837b06fa1af444b91f1092a263c4ab863909fa110c220866b128e172c28283ee8e77118407c891488c303e41bd801306fa006c23084950f621cec47e850507e20fbc2f880788f6315bc2bd84610c5a125413f8471100e285c78f9455047a1ec439f8f248f6304943d8480782ce201c230853904fe24844978801269224dc04d8701067e56aa403c57b08c2125413f84710aee0d0ca35880f10261fa48c9883f100e4ac4451865b0e7e423c6aa82fb20c5228e35e91f128e618e495288c8900f255440286bd23e251cc31c9433117520164aa873f0efa2562230c24504fe14e42389257101e)))) (q (q (ReplayFast.packedGroup 6 0x31255ec89d00fd2a262db86ee94db22745344a5d8a721be473649f1860609441a38c7105ad253ea9a932a929b14742958430906f0cf4751913e86e30dc4785462788e22f62311c6230c4d170e22e808a8a672a2442b44db88de4c7a248c6bd0e69110618584fd06570d24220899080c32af40308bcf09222d1426d89f106462c2c18886b706562f2226dc491168a01845e78bc9281a2f32248c4db16f22f24248883713e2285c5858061179e0c2c35b832a89b712440308bcf1792047c26d89f1142e46ec5858533179a13f435b86f5248a20348d5824526e21c6494d8bca89b72f241228bcb090e03a45e682410a722a3c52e449194da2de426d82c10921136e5e48a6d16f2059c4f884fd01d209145e590a110224804083806d0923090452e44418a12558a195d6031799018619589f108822de4030831f1689018619589f108822de439c86bd179a0b3c5e4894f129a45fc58583250e3e0b1ca9e872f17421bf4a5e85c323ee37dc26d90bd002e003c94582c5264e297403e8bb1092201cc030432b94da2de419586bd0e721cbc37e852f0a3a22f44a7894d23ea059c26e813f163247dc1b08e60957b2de4536cbcd179245e45e7883713e214e43d78bcb17e60ae416192a1161520de2209179179d11065e68abd16160c2422088371689110635e8bc914da2f2c22093de957b2f245368bcb255e2d14a8784418c7219645e1846f08824d3ca398abca55f2f24948c305144d29b65e484fd14da43a4406951d179929b68e48a6ca2f34a445e64a6da48e2d122b3c0e9061a1bd45f486a10d4a0afc3e287c70f92453c8b490e914da464c90084c30d6a043408795b7250645e491285f7009e00b42b352a1913a297294dc63b17854a4694d8301060e0c2c1869291168a2c2c4f88bc301ea4b2404f8bc908e251ac40c8d11018a01b45548a5ca53728645e45291860e0c2c1868b4516163d444f85241858601b4286c34b229e1f2426884c3248108ce8328f6b040a378a08bc1170a1a08ca450c4ff00e62282947c2e505c602442985289a5ee222a93cc55304c20974ae7869b26f549b60d98f98a4cf35f474d82031ced495669e8f73037e41aa91ecdeb20e2080c7f14d2b840634aa87ec33321f948b615f82b5143943f6328939c9ebf13f491e4adfa1fa3f4456f81ff1ebd20e6045854f1071444628f82f29fff44447ff8f5704ea405a90dcecb1df2527c8ee92059e6209e472e5111a2223d8c1379040a3b70df41bf8455011546fe1289678a36f1364b2846c58ca2022c322469d8b021b1401382590d3915d62ba86cb28f146a6b1888f0a347174c7824eb18ba63b9a154d2cd23c1071e15481c7054a43c475842a98d821ba437790f109ba0aa2758c6c123ae0ab2747d57b1d1e39ba748c6c1055931761358c5c9cff3ac4733ce6704ea09dc7374e679d2209e47b14e0f9cce383c73f4e6784ce09a473341c7838e445a8d0c25f04ba15e400e81faa187047c17846c78caa1b1c9ef4f118d7a430a76acf111daa3b42788cf111e0606bc7614f11836606dc75c4eef890e223c8504e55890e19b2607cc0f1caa481c41a91a29cab4684607cefb1dde099c13582691e223aecaa98e5483cf0bac60782f08007000c0f351a39df63aec1398e5494c3121c23e8a60a343412caf89101001e52b2825c04529ba15b48994e93a0323d948d0827504e6412c41a8e92a34340647b28267200115ce2b48573272d467e2a0850323c1462629c936708f64aba8a1c70105e928661a587c50f9a46ac8ef8a18a243372c7ab81ff1f914446133826b1f190bb617694d8a1fb2b7c10182051e7d438e09890a4a17f11440b250b98d2e23ca25dc0f5067249421e4c4ff247e480425d83c892b30cdc4ac50ad8cbe5042855c593006e0e1284dc58f037e3402631c1ff18c5421e04281b103fe2582805c5d31b2a3b9c0ff8ec4a00f150485b4ffd8b4607542f94ff78a0a0fc27f3cfe71be607fc7bd4ff581164e4c32d421b8b52086c84d4fb99a5e345c1688d1c9ef31bf437f919b272d0d8e1b18f169ec33dd4133900e9e9f0a44a6e89769e7b57ac7774e9da09a3a748064ea38dfa1bfc8df93969d3b0b447f14e8f9ec609a47ab4c75aaa631d2635cc6b1a193a2630a8b949c97140c72586ab0dcd39b6ac58556858b0b14a5f4363a0520d8c8264e638222553a6fbc2c71bee4832730c4dd1bee475a725c5a10b3e4782707c2731e9d382e24381009bef167c3774c6b98d63e9a6cbc585034a52f26b7d1c30db252da63ccffd200d31de36c900c98eb18842d692d098e701140c6419d833a0b24a5e4c718f761f12635c1bf1e69316e25296189897468c5554c358c2a51849b345c58b8a0ab25a6c6fb060e0d248a792e90f992bbe5778b4d1951301e61f8cb109523292577c41315dd209633993e08acb15940f547098082075c03c41d983b206320cccc4b18b6066410a8c728333312c62d8199225635bc6038c4b18b606649ac8c3503a203f463841999ade312c62d8c790e12365c0d681c503a207546358c7118ee162ca698c770b66301c0288c7507861764412878f056a06626cbcc4b2ac2316a384cc4b18b614a428c8d9718e21c2463b85a32bc60502384cc351896316c6cb8c7103a243ec63a84a909be13546b785cb07ea301c24f87089b2f35bc60380fd186935be6258c5b1b6e) (ReplayFast.packedGroup 6 0x4a7c03f81dd25e150660e9807ea1f337ac87c81ad00fd504622f91a50d2202e41188e38a34b078403f4ee18fca37ac001849920c64fb457347e59bd650443f290711a7a1a249f947e58cba34f405e90630d1a19fc83987e50876124a3f2c5f720d616c469e8ee120b2447c7b99255040a1df43f287849dc316c42c483c31dc24692a0bc1fd0c654ef604280832779505605e8d3ca82334f46f5849927e702f483153ed882a104c838965520b14ef68bc8e38a72f105420b906325830f7c82c52a184523eb2843c22920e6421c7d6523b846a38e2804cf73040a37aa05fc5a124fe0502001d397201202fc08f923b065e03d488495550d8a090c9f6823f2aaa0a141678c9f194208a41118fad1fc61b042f585050dce41aca89912b142a3dcc2c385a503664a84001523ba72e0914121923b048a090c9605397a01202fc9cb8f5127794f462d99330a72f02fc80493d1277a047c19980b303e2213c0f3527189f249c291dcaf9148e0aec91d53958ace458c8c08be88e5b0104a62464d8c9a1cb2399d4f517320c5457c461b867e193c39940bfa012186c9ca93f30672413412280f5023205949cb809f048608fca088307168e2a5c05f8a36a8232f5453a8ad9017f026c05f5397847e4e5a9f9d3f30c354ffe37a86fb16bd4fce11f8243048a4e5c960d2c124754fb603f8d3d27c301b49f0539796f601ac04d8deaa72b40243d7861aa68307f412650c7a0b24d046f5461ba77a40249ca92f70c362e545ae8bf9060e413419c8b5d17f21bec5ca89910201186e30d9063272e569c8635397a7e64e5a863d2f7272a186c83193ed243a413411790c6a7e711dc51a53ed88fe2dea30dd2f7272a327c24c95a727da5464789921d209a055492c861b16c22ba4508c99516bd186e357861b0df6284438d461b8d5e2c841a5861b0f89487690e8b6106062c829f6d5a716622be43db8b98a77b125483193bd17a2119c5ef53bd892a418c23f93bca72b059c7895009a72a091480453e180de294a9e9c22b1f59444e8898530a7a318cc5d09070a77b12545e2847320c54e5e24c8ba3090a418a941c53f25052b6e7f182031bd5280e50193bd15b62e725a5d39717020c145a54a0393c2280c18389d2a77b0c341898b32a777014ca0a879ea73316cc0d99624a72f0c341898b2aa0134e54804823d0c65402680493948ed304443b45009a0e208f45d0d00917ee2e845e9539582d23c4a744ce8916f54e4e2c49488a013402456a8615157d34662b68d18a703182438352c58ba63caa943c465250d485603784ff247e48049624f0f9b9a3d640ff8fca9d773c3c90a8ebaa6f737347ac8205204145861608f58a013185c30e8bd09fbf554491b48858d962212464cd831b32402c13782dd1b1122de7b682672011218e43186170c322dfa431cb9b0c3a2df23fbcf6f1bce07fc7ef435f8c3a37f21acc17d04f50d5e1af837106b20d5a1afcefb204e0d7c80c4445888a18ec94288c909a21fdc43188b69a9f01bc0368a3e9a07340c8b08d4e96732ce45965373880258b21b8c37120994db644e8a72893b1cf424e536b913a0d6a9a8c36f06da3c4a962d2c52411045e2358116a55b1a94956411789fe1adc31d83a7022d058e19393710166058a9a7c4e71a7942fe2a990bea693028ca8a44db8c76136a9a1cceb1da206c475c5341882e41c2221c46308854cc60d893fea1fb02cc87e50ad8b1242b28a6c2012c4d24de2c68936a167198c85946c586fa1b125e7c701179d426e017909aa157105c8554e6189de3982320c6470c82193404585848f6b1464afb40978056025a1d4cb0522990de61bc83a88b730c3c3da45698ad216e297fc6bd25fd01a60dc8068a25f1afc89745e58e6e1792258c5ad096135262c793ec950f019c6a44645860a2a1a306d0db0c8a1832995c43d19954c9e19d927aa5df4aa4977531f9a92352a98cc4ff02054c5e36486cca1cb153c365956c9ef3112c27846c58ade15fc36245c386fa0dfc2e14a0b9ef2282a85ad0e500f53c5686d90b50b093bc678a8ebd04de3bc2987c2bf114d4c360368cea8f830c243e0530b857e2fca983c0e902914c065e593de8ef7127c3bd52f78d7a1b328fec48523f94bd603682c3020d4bbe092833325dd4bce3269434a5df586c92852e9893e21742a092b5a1b64ad2957c48f255d4b9685b870521b6462cab6493b8a8224ea968c6c10a060b24b1445c58d82140c24f82c9198e171290fd14f06921344261921ea59b127caa890fea587115c04544bda1ae12f2960c2b9058628923f1c6150fc54abe2f59522a5430804838529b86061d4a92dd1e90be548de877862ea43b0c2c1838ae88d8b1b141bf92f5011548561028d8ca37714a40b2519b89ba13bc37351858bd614148c250dd8b824372220c2b9088146560928333266145e61118fe2a27f167490a4ea38c564fca736c2b9243a4cfa6fbc2bf23fd31c6427826097b31b2419e943e8e671ccc39884ef2b7d2f3e19b812505e92f368ca951c97971964045919a93e30acc4f84bc9861254da07dd209090a03ea5e1d54b16ba552c59e954b08d62d3a450c5050dcd1f8e23d86688ea70ae491b933e88db01bc23680c4863703a4a3e40bf858601b41a7831b017d01ce45080730ea61f8a5d0c61908e92de6160925a968b523424a4b198dd21aec3564b0b890a)) (q (ReplayFast.packedGroup 6 0x49a403c483182360392405c5f726551f9602e80b48fb71364373475b82ae05a22d7d115101511a615a8100873f16c42da8fa6830b0eec1cf403d8b6a3314a03400388d200f491d8d3d000637ac4828003081a1f94234803d042e48ec69e961120d608ac4188fac807b1f942348003081a3dcc0c281ad0b5e34f41158fad036641ac8a383bb07ca4164419803d0b360e147f187db0eb637ac40fc1ff15cd16be7b981b127a506167b984690fca000c20685af1a7a20cc7f18deb006a07fc573875721ee34040c2858f20b241ac0f083e5228d16be2d79063017a37aa2d7cf7308d2000c206842920b237ac2cd88331fc607fc573936327cd11a6001840d20e211a483585891bd6227c77081ad1a9234f471c9063086619942d790fb159253840fe881f1fc538e63f28d491a7a3b840d6800320e237ac2068231044a38e47f180830406504c3d08759220600dc960807e9dc31f94838846920d637ac1158fad0b6608ac7d682311c7208947f18db78bf2080c89c4d499bd64bc411887e49063244482c4469a0e21f9400186790b6e37ac44f8ffd10621f941128fe304060214001840d005611a244fc0031bd641c42068f73040a20ccb118fe2906708943f248319a7a076c1f284328fcb000c20687e5106248ec69e883320d6227c7d68deb12224164482c42927e5227e3f28831247634f487c8dea90671f9441882172c2120c67b98831106638e41118f5490673dcc419906b120a3eb40d9816d0fca41cc001840d00a64fe43c887d51bd64ef401a889f0172418c214905906ee222c3a184a70192036cb358e9e920b3dcc418821f1ea920ce4188f73120a3d52418cf73106620c47f14adb95ce4d8c9f24831a0e617ec001840d106120ce7b9883320d6163c83982231c72087c7d681b327f21e443c393e51bd520ce7b99073000610344828832906337ac9de8830920b1f943418f73120a180c8f249058fca41cc001840d03fa083c419cdeb1fc64ef42fd8831ac3e2b9a3f2c7e5106207f46db882e90631f948388adb1a7a4fb46f5482fa01241c23f2d07320e2000c20687e520d642b44178831222a1f5c48288331a7a074c0208d491fc6343ca628e389a93074c564820b0b5a16bc83a9059226e558474f4833a0e6000c20690ad10661d64417878f1a9205bc7d64d498006103410f8fe31bd60214015809c920b41cc001840d215a20bc88a878f1ee624147f18d0f1c7208a47d681b310152b9e01a9152920b000c20690ad106243dc7b9821f1f5a06ccb038dea8fcb41c43f2934f1bd6000c206802b120a075410591168fcb41c4001840d1ee637ac01a87e5120b58847f1446988d202723f2d0710fca34f46f581e1044638e405c906310930fac03f47e59ee616548398deb249206c48ab46778002065a337c1fd0cdd076e1f5867703b51a8e69093b28ce719cc42442a1854213c2318c68d07d612622ebc47d15cd01a648287908007175c82c80690b4e1a8c7c185d720b21a8c7ca906b0fca0f7c83180690b4e0eec6f58f73000607f40ff86311fc641cc11186631c72087c6a48fac8007175c82c86a31f2a41ac3f283df20c6010c001858f1bd600d49de8ee10eae43dc68081bd0366409c7d6805929093b8623e809c8d47175c82c86a300d2085c86b46a380d23dcc6f58d3d0d4602f484390628d473dcca088d3c80d3175c82c87e5077601a41ef8f950d46074c310481f810a17e474f861f0066442a351d06b20e2418c3328deb1ee61a8c7d680b91dc11a8e0d98d65271e581a034d0710bae41646f587e50d4634f41dd881f20c60f74835858924aa38e448b90730cbe01a47d681c50c41495605b8dea903f50546f546a39ee6081469e83bb282a418c1ee906b24aa02dc71c891720e6197c9c845d78d46175c40f9071247716a47c1c2171f05207e35185d70fca0eec6f59397103e418c1f5906b2cbe42ac3ec88330b264414856808320e6245c71c481f903e080c7f1822322f302e471c481fa1561f644198593220a5754042808320e648ec7f146a39bd61f942eb917920e23dcc35181ff1fc6088c71c80b920c61a24a7246a39bd61f942eb917920e24ef47b9859b0776000c882841320c61a241eb83eb092a41aca728fe3253e41cc2d886a3103e06cc950481f8bf644940c246a3a0e617ec2cd816d1bd600dc1bb8e3908ba343c28d852d0f3e05043eb881f01ae0e1c351882ca53f245c1158e391f5a06cc2b187850309441601b9105070945e67b9803707764e5c85582050fb61d6c9de809c8baf1f9494f85d722f21a24a605179842e50622ebd29f1a7a37ac01b87e5077641c42c9841721561f643ed882b0eb645e40fe82031fc6087c7d6961120d606e42d980b70bae38e432f823520e550661c0961107e545e605b809d1c7202148bc529f9a7a37ac3f283bb1ee64a7c83880bd20c6421ca08c1ff1fc64fb611192f1816e38e2843d3bd210e41ac84d8785222a02dc71c8917044641cc9fd8fe2a10f1a242ce94091fc602dc24a8e39089a421a94fcf731a7a105c10282df036249267d690f9816e3b861148e3883b716dc0ed92488fcb1f9487c965520b21f946f58ee121f21a2483193ed0d0641ac9de8037077a163405c83851c721f6c11194190eb63f8c7b981ff013943e6770865d0fca37ac838941120c619fc83985f728323dcc87c90590086) (q (ReplayFast.packedGroup 6 0x3cbc1028d9a8a6714ccaca54f78dea2f3292dc85d24b5518627e8539072e518413b8bcca6e7146caa3522fa45e1172544c6bf151128d624493728baf175c51a449d8a061272519c1ad00da28caa7ac61313f128d651a8bb708f22f42a10cbeb26c22d726cbd6311b2d152e35380df0a9540b67cf8d1303763cea3b4cf9b205a06e4694454d8a9a1da4a1054e592ee47741484b1996321bbaa70d4e109da0ed41fc54e1a19e11742968ae6a4c314149304237846e2f629edc07f298a04249ed54d9835e342211bc2372a1d134e24284d2a9a714dc29a8060a98f037c7af54bfa6c22c5a9bbc1190e724ddc09f52278d3e489a09ed1dd027a09722dcc6fb0d6e16e2187c30f06ad52e67da81b92115427629b909ca907520c453509d88fa4272a5bc0a12c6d52a61308976a8c313f4074925f23cd0e5e27e80e9072e479a941d4612505528e75b82691d7152664428b5a8cb717f432d5497aaae4912a4ac35d204d524e13a8e4c963b121c58e548d89065672a45c471170d51a62a99469249e590c0b28529010139f673e8ef885133c2477c82891db1498635f9260a8fb213c131547b80da3bbaa3cc0671ddd51ae2419214a00f127c80354678a0638e42ef92e8a8c311ec2994e85a7be0894ae946f78dee3a14ae9486188ca2182061c465018517560d985d4a73f4b0c9cf51538362454a978c6bb25e138e635d8e388d8b160c36252e58a9e4b92039c4ff00e5071e16381c69adf0cec6b7522b8d7e48aa162c32105894bfe582964e86530ca497f469d8afe1a724b1c1b112c5072e0e5942aa6071c54376524f8166022c92747058e0a4c0a3bcc30d0ef146b68d69232a8ab11c497e544988e22dda6e1cdc3040a3d223bcc7c50ef243a48d5850b0a125122a28c4fd0572511e8ff951ca81f13d4a07544382f605e45e788f4979b14e45e652b18a061b9a940c5032502467a868d09f21a2427c23e880f0fd24ac21bcc48308fa2da20d0c33d0341021e0438378a7d30da477547f18ba63cba3f3c5fd16291d7e112900a8a0f119c3f340c38136028c1fe80c30fe21d7c28585069c4f3814713826d1c2d4dfe4e9936113f11f9e3a687e726fd31c68848c7099670b048be4ca7994e32cc20b8c2a895714fc2554d2384da348a9afc23f05fd351e6a38cc9082e35621afc09b06bd49360d98d1289ef1abc8a74445888a028c9f6935e89570e0c27b86a7249a12aa72ece5d2ad23cc29d9c4ff00de11e492e46578cae0d3a6b2d3e91ac926e64e28b3e914726e445152d980de4b629a7c2b901d60c0cb384d2b8a7a34aa204c1f30811195e9a787c6833f195c0cf52c789f24eca960c1192582006c96352c182324b1c960800b003201540ae517388e645ca89dc3d3227550fe01f933c801300246ca5437856a2bfaa02d5ed1dee09e475b528799ee06fc7934fdf966a1edc57e48a39146501457f49c7893e3f7a451c8a3138d3a1611a938c938f3a144e351c7a50618ec943884c8293185c1a581490a16471a986c2c3261950d64e28b42a8330afcb3451f98fd2464c8fc5181869e4604a975415859209329cac30d27294a0e30a9282a8230afc9185395857e03a48b4850b27294a562399294a7e70cd48a153ed88e654129e9c1fd05fd4f1652b889d160d143e23f86190a1d4ef66c58edd229a3ae29d9c0df24611fbea7b87ef0e994d7e426959ea69f464c9af4d2b8a7e018268accbf1a563452710c5d319ed35c60378a589a6708146e84ca3994635c405e8e42994702ec05b8df4877f328c05b80bd1c410a861df8d32853f0a7c1504e139c3e07fc7094937a69e3302018c031126d4e5e233847d17094e46139901c91431af4450538f81a20972699d05b1a660f0c827536380fe5314282804307dd4d3e68b81ff19fd4c167ed81ff1ed544ce020913284ab151412a52f18a061aa437352c386fa0dfc96152c1802a4c1254cc0411531495692a8138a543059c09c47db8fb61722631c19918c630727eac5a52be937767b58de303fe3f6a6c6cf651faa07fc6ee480990123632419c03f10654a7e23e8a40a4eb11fc5ea5255828204640b4463d8f8618f2896d12d215538267048cec953301f454c52498f8642ca8a9c20122a548ee7ec93c51bc1455e1dd8498a2a7158c3c2877c9c13363405b8e0899af015c66b514780a24e4a89cc0b91c5144d60388b72a26333b46c680bd1e19442e28e9134898f1af4263918e8837147420d451f8a3e49d287cc4972b8e1262843c50500fd41ce68b8d3704063302828cfcb204208047ac4fe384ea418251ac48514693e567ca8fe3203e06bc7b543bf877e41441e28d30a0d7021488243bf877a0efc69a5009a01241927f1cfe31f293d567aa905c838341ac7b58cff03823d62835d06b037606f469a506ba03e06fc6924fe3836e06cc7ac45d58b66163c2ea938f27c931ae7f18c6a8ae738d46b482051c2506aea7d82270ae606aa804cf6b04023f6a7f1cfe3036606e467f4ffd9c26080470f4fe39ed634d40d88fa69f5b127ca234f959f4e3cd40de8f989f0741747b482051bc13d567ec82011ed13b861008f909c731aa48af4d49972e2be48c68b8c9a7b03a49844cc58aa654820aed2a902b92b9e9548164959309c46e3426585d21a6c13243ab85920eaa482c6c105991f9605a87e52261227e5c7918d173516e607685b89067) (ReplayFast.packedGroup 6 0x4e0c9278a9e832b576454040bfab7a0d6a040c195062a01ac0408a97060602fc5424195862a01ac0408a97017e0afc542834901d609443e287c90f6648048de828f111a130c0c88ab50ea64afcade850501ae037c033835b02c617c42a182a9141e078c17f949f18ed02fe18a806b017e06544de431581022a5c18a8167137a0d5c56c929906a62a121abc47501022a5c18a8167137a0d0c21f88c3118a45fc9768a84862b0c545428081152e0d5c3db8ad886af1ce418a8a8508ea020454b825126ba058c2a185030552486a18ac4751186231419189bd01d20d4c56c871f25da2ad496c816282531a7c8b14081810204a418f8ad882530be409489bd06a62a1418a82b506ad04a646c84750a86151437a81630a9609145d04081823e230c462806b017e26f42a98195150a0afc075837515b24b5c44b86bd066e2b548f884750c7246340b1834f093e150c28187c90f96271c900883f111a4a9455a8abf23d2484c04086d902510dd603580bf137a06541ba8a84832b11d4191806b078e065454b43c7a2120f1c0b180df064601ac15f84f90a7a59bc353846100da1ffc56c835b049e0b242e743c781ea04642a988c3118a127c2a18445152e1b042818fad00be11d41e38ac701524394227947721b61aac5024445864601ac0cac2bf03290f1e191806b078e2a5c37c844515b20c1c920936a888b0c8c03580f5032a0ac416186f6878f027c46188c5014e02b4a3b8543064601ac07a855311861b042818fad15525104502877b074a16ac15f86a9069e4c043e287cb15b21fcc9f687632a022b542368abf255e2ad20cac4750df2065456c8307229e0d2426887c70f92464c90088ab02c6140c90f80d7140a1a7ca84888d078e2afa0cac6c1118623149b081630a86065439b8e4b106d06561a1941516aa2f6205fc195017e271454b419586860514542844508e902fe08f80bf0aa203a40a288c3118a543c15f84750caa4c240ca816306b6127c2a185031082568c30391eb10f647843e480d70b0a480407f83912a8502fe1a1814515b202fc23a4195937a271454b811f01d20afc1a188c3118a02fc222930915b22a140b185510d7a0b24198950f2a36150c2818195138e04a48e18a0482531c0408f85511582150c24f9477025210140988ba11e09111605f8ad9137a03a4035828505720c248be8163069245a428187c70f92142c2899193240253cc387869f2b9a28145d080d723d242ec55a40bf80d602fc4ca8a84817f1bd44de9641017e058a1e3d21315690d4e05f816308ea03a41208cb306b502fe28180e9017e01ac18682bf22d20d2428585130f8e487c8c980d7058b2814085c69f22c611d205fc2c505f202fca2294570d3e042c1a9811f05f20f1c2a785030a86271cacc8ad5156a0be455f8ba108ee126482e43c78a9e0b1c28185430552129c1dd931b138e28d45d08f6d2042414c16088fe8217035c23a8ac702164c6c2228ad482172b1c0858ab4817f0b1417c8381017e2b1c2f78ab5078e0e9c27f863b08d601bc45a93328bdf11d437a931b07162b548e38abe817f0b1417c811f058e140c2a182a90a9e02fc98d838b138e2e84a2d8f6d204212d41398e9a878f2b541a9c73d000502fe16282f9023e0b1c28185430d8202fc37684b5028102fe17c811f0a06150c24f88c3118a168405f92e50732401c27688510e061814a1e42c5952e0c4c23a86f5058e140c2a182a90d8203a42f787bf2896275c3c1824f0fba1dac42684c3099a219c38e83530d3e1aa48b1870d0a7e2afc1e3889901ae040c16082c506b50f1e281854305520e0425a8e8f0e7a2b541c586610cbe0f1c55a4353858e140c5028977241a04c41a9935685af142c28482d68def549c1ad4637a5a61ef218cc1f725dd058e5668319137618dc0b18a832212027c27e8f51158a11c412988191a222274988416382c601ac37b844115a51bde23a853902c601ac18c89bb057218dc5f98897159d058e31b8319137613f40b3831d271a027c17c86f715a60c8c8e5811903ce11d411a951d02c6203456293ed118d18de54a8319137618dc035832315061ee43db8ad28f730c644dd863700d60c8c54184fd08ea547440892012b7a0d6c1658319137647d426e88c1117e0ca231bc319137618dc1808303150603d4ad39585158a027c23885e5099118de27e834b0f8a1f348d591df213e42849ea8253248a01845678ab308e21424562881d2ae23f1c56945e58f8a1f343f991df27dd0c662f28ad3063242bc5414375932a11d218cc47501d218dc29c8fb700d610fc163831905f20dd439e8acf090e1ee27dbc4fd2a3a20643e785e517d22b4a3e0c6ed283e0d6a31bc4750bca2b4ca068a948bcb179403587390c6e2a0ca9e86390ff22ed456246378bca01ac18f8a950e720a14128843f1df218dc90d45e59f6e2a0c23a8539061203b446088bf05664ca41a4916909e6130c3e287c70a261ecc8c982930e1e093c34f85e50f822b3a7dbcfb7152a0c1451384749f6f543c31c86590ff22b126dbc3d307c613c214fc5b51b6d018e031829e9f03355c0d88fba92c716544b14d538cc619847c08fb70362354aa95ce050172360263ecc7d18d1524ea498e52aa47100c21a552184de3ae2a83c2751e611f9e2a889c72aa214bc3f3862e8553435c1545503844a088c2e154fb9d96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c1ab942900d615ec2b7832505ae1a3431782410316402a192c01b004a08f4010801306ae50a4045854f06f615ec2bf856f064a1c1c1ad894b06c20da4a22893c86b708f403580130af615bc120818b22460914317435785f20d4e11e837b00260dfc2bd856f0482062c18f86350c5e15143448430864b2ed404540878ade15fc2c18086864751cc035431faa0604a216bd2c30462476a165d4d324ad08767688ecf04ce3aca0b1c08b091619448ed4129843a36ec03540bf8aa253f2043c6bd26010206181825106921f143e687bb23be0b5c922406b863e0b2c0358081025211d429c80bf09fa5474406880f1022176c8c9923f0c26058c2a1850305520d4c4678a9d064a1be48e082b105820ad4388869f0d421a9413a835b15162814a2b849d0d820c8c663813115ba53242f489c3157649fc6228d830c221454240808725010d4e23a80812a3a203487486bd0e720d4c34f89bf179a22b445785130de64bb4397937514f20c0493989b086a71ce4281812906c248a2192c475010213f4a8e880f0bb6184c0b188112402464c29c80bf153a470434f8a0501ae570408189c301d60c8c545431f810204a423a82f9161e01aa162c2bf288d051e164854a82530b144089201058a20646888129028e0c7c192835302c6150c05f88d111a6047c04085cf22120d5c04f835b262251ec23e847115ba596456145cf80d602fc04089c302d2469c9874357913a04a21a9c06b017e020429a90a71022480415f80df1ebe20b45bc806f0d3e0d6c6638aba864b02041a981470a864e9c05f831f02520c8c4e180e9010213f41e68ac3213e204490095e72bad0c7e0a3831f01020c941a9c35302c50c960a38129218205a42f7414788ea020427e951d101e176c1ab8129059601ac0a3854325161b2419287390a060b1c45e8bb51c962a24b1886531fe9051e05f8129059601ac54e8475017e0c8c4e180e90222020427e951d101a43a40a3809f12ce2b2c37c85cf0c0e2aea2e7c081017e4324561847d091a532452e453ba36a5472165cdf7058b020427e85ce832b150c4208a048253020427e81290f9a477c2e74129825201ac0ca82b9069d065623a82c5059629e438080810a7214ec4d786bd1166065229dc2c5059629e418ec6bd1d090b2e162812900d6020427e84750a72547440690e9239226bc04087af26160402162c129017e2a2c05f806b0572020407582c5158622ec06b92550a8614ea162c0bf00d60ae404080eb12062aec27e84752a3a2044900933f01ae484c8c6816282530b1405f831d02522a2c9bb89ae82530b1416581288a77020427e853a8253020427e81290a77488c0b1443f90224804194c0eb1a3d04a605f8129153a0b142a18503027a0aa41289335237e1b6490d431d825202fc0408329087e0c7454e443f858a0b2a194c2c5017e2a2c165c7391e250b16094808109fa02fc16282cb151629e408883cd14fe485c5da8a8085970d0c21f808109fa02fc1e6832914fa094c406881121d2480453d95bd153a22bc456835b0a060b2a194c081017e140429d909f120220341ad90e914f62a7445788ad05970b2c194453b81022a4418ece6308e90b160b38343087e04a405f80811362270c4d780eb0d7a1ce415a8903136a1dfc1ad909d136e56048e24129817e0b140948167063e270a094c08109fa04a423a951d101e20442ed9201063a0d5e3098162863b03ac04084fd2756035c55b42c588ea020427e951d101e176c309816302520ad4ae080d7023e4762094c0bf063e2a2a05fc081025202fc3308474825302fc040806b0ef22fa2085c779061a0d2205fc12906ae058c04084fd021626d403793d5101e20448c99201257e26bc162847501ae14e437a80ff16f202fc38882bf06b614ec24e806a858b0204094810b136a4f54407919306ae058c281831d058902fe09489b7010213f408589b500de4f544089201257e26bc24180bf06ae058c2a1849f242a2de41c09289233e510428186c126b2038c6728c492169042e04084fd02520d5c0b1810b136e47a434f94f708e9042e094835702c614040408537213e203c408919324020b1406b8b7906b618144d7810b198d181615a88b8858b0d5c1628162817f11d404081290c0a13f41ab81630a86547440892010a060aa405f86f70d3e47ac8f080d702620e045bc897728d60d6c4da8cc7181a1aec46f46f7810213f4a7b40bf8252181404084fd2a3a20449008169058e0b2c05f89ae8c0b11d4302806b0102198637a931528c1181e03794608c0b04a453745ef8a864e9a2e7d51d08e90c7629c847482530d5c0b181290b9e0be418e95550889173e094832306ae058c2e7844582ce04649b8808b25c504a62f78475010213f429c951d101e464c094808109fa547440c8d110f9e0d5c0b1850300d604642a1871728ae47ac1bd804701ae038430280f525a2111450b832f026255549284605810213f4a8e880d23564f744089201023222a415f88e11392040a2f7c06b010213f41ab81630e2e1bec183850308ea14e41538bcd169a1abc34f82b1057a1f0437545cf915a1edc454454b90f652049814477865a221450a444586b603d4035808105860d3418095a72b0a2a4c04f847126210f1e15f80df26f10dd627a8535248a2044900927086af02041a9d0a7101e176c3098474862b) (ReplayFast.packedGroup 6 0x7c2b8817b06a20d840d480f911da091431781010c2e405481e82671f1103e6063836106ce05dc0bd8288818f08f4035817902f6091c2be81750ae2058c06380f91d3a3d3410087a928d9091e1ae817502f63dcc806826706aa52520b1c17902f60bac11e806b02ea004400c8241112205fc03c806d19fd03e6063817902f60bac0ba82d106e23a4a063c17902ea05ec7e28f4104ce3f2c1b78e9c818351c4035408b8f9248043e291ab21d2490c9679224804b0bec0354021847a01ac1b4836729f5006e35187e2802700940b180c1004224ac012831f128613fc0378013003601ec045854f06f615fc2c1837d0ade254c07c80c713161af439b92f30c821c042e195f3121a027c3ad8cf1070625c47d682bf02b6550444040f98182261a063c8f701820084012831f1286004c00d807b05ee24ac03784791a961bd41bd86850d8a22040b4830d119633c46028cef19ee23ac196840f0a9a2432060c0250d8a009418f802101822474241806f01f214e4009801b00f6022c1bd816910ea33c467983970916035ca2294388183091c01080130036009418f807b018e0304362816929c621da060c4fd01f2091ca8e80c710323444012831f00421b14045837f06fa539c04f8013003601ec1bd816910ee01bc2418163241e030467888790d0a105c67b424781f2091c012831f01160dfc1be894909064f5c40c8d1106a6539c1abc09f24310d4e0108247004a0c7c4a48013003601ec17bc35729c5091e07c85390026006c012831f00f60084045857f0b0615bc39b92f311ba1904380845f0b8657cc04f83010eb6495c40690e92b6e091ca71887711fa1d148e888da81f303e4009801b004a0c7c03d80210afe160c2b78999128e1cdc32094e30b861d6caf940f98026006c012831f00f6022c07c848b128e1eac8ed842f090619c207cc0f906f60bdc281885312ae1c4ca2288ef01ae181217bc2f709fa534c92288112402009418f835312720f1c030435381f200941a986c510f90d4e009801b004a0c7c03d802106f60d4c037838319e20d5e362816886a700944a3831f81160dec8c242f781f2009401082478d8a21d207cc0211266031e27e830d22da50c4432871d0c72476c2e1845f013e2a341294025804a25fc063847d0906255407c8944818f00944bf8021125e263c043cdf71561009618f84f9010e121cad0880f1026176c41f80c70c1e009433480f90c72170c04f8eef0c261eaa063d453004b021c18f84f92b4220646888535090e0bdc0fe824706a618e4a4b8589004a031c062809f01064b0c24c83bb088e44141ab4447882e0d5e06f885e804b021c243831f09f214d41a98639292e172c123802506f6019c03788b1127218544a34353848e021c012837b23b6170c24c809f1dde51ec03388b10be2226c30a88a4848f021c18f84f92b42204c41f848706f6395433485cb0c72476c2e1952d013e51e2043c37b06a6091ca29808712a6215c42a847f0eca20fc33686690b9618e48ed85c322d654b2123c021125615bc2bd824711d6111c486811f130e18b41ab85451071111e2bd856f060623344a180f90c59091e010892b004a0bdc38981691102091c4e2890c848f15ec2b796370c59021e1a9802112560c7c253802528a6254c4c39367121a021c3898169048e037c72c408791d6021c4ca898a86af111c18f43538c1e514c4a98615130d0c7e010837b063e24ac4b8898728ae150c34f82bf069e1f1c8c9870d28ea183ca278952863f13f4ad0880f1022464c900835728a603e4307835300420dec44c80d7063e24cc3d584fa86af00841ab892112ae0d6e29c930a86af13f4ad0881124020094010837b06ae24cc4ba9445057e035c45388b910a61c4c477435789fa5684409883f103234444079193090e00941bd8615063e395433485cb0c72170c04f80c52d060d4a18fc37b28ae1a7c38640f981160dec1bf8545268d00962828503004200944958927123a14d440b880f0bb6184c49940258a0a00944a2850312e625fc29a8817101e176c309898e804b1414281802101160df418f816906a603e44a18487214e204c41f802528a6183c97d8668804b004c01285832a32493c96140f98a0614141a98021063e05a4009801b00f61374037848501f254646a886e319c103e62c18013004a1514a2993b90c1e0d5c927808b06fe15ec2bf837d08ba5614180872b119a03e43834357890a01bc045837f06fa429c7778813013e20fcabc845c86a7022c1bf837d127e25c4037848521423bbc409809f107e11749618639093219a43079452863f004c00d850500f6140c17b81fd06f60c7c49f806f090a538c6788cf30dc61264986840d28a64a2410b8ce4863f004c00d850500f60c7c34f86d70dba538c67d8f09128603f4416431f8a06091c009801b0a0a01ec1bd8e5d0dc60c7c15f8e52863f0c7c254957d1dfd0c7ea6f8f0685ef0bdc010831f124e24ac06f938512650c7e17b808b0a9e12841be831f12e2517406f82bf1cda0d3c91888eb0f92039c360920109e203fc282806f12850c7e17b8325063e25ca192cdf721410c7e29a84f9057e47fc92242f780420dec009857b0ade18bca229457224e0c7c2bd856f0c5e01ac045854f06fe0bfc4a5870105ee0b9439f9459050d0b5e1b3900a804300841b383528043006c012823d0042)) (q (ReplayFast.packedGroup 6 0x2142126c101172a0ae44298303029a27ec0fe88cd068e1f148d5923317f20cfc80c824d03be07740e481d1208e34bc7d08f651aca05ba429d3d3029a27ec08c855302022e544bd833317ee26548c68bf917d61b1c350850302621af40ca91f0829b05345ef810101da2e54184917516ba0d2c3e290a32bb62fe20a6c10101da2e5418480a3029a43a4b3e485197f22e546258bf690830cb4a5d483d8ef21bb241cccc91bde36d44888df8906f152c880854c905b174c76245af8f1e16ba05fc6c10d760ab2009c013017d06560098194828f004c0a34477802611da18cc0130631208e00992ee903b004c6cb48178026529a403c01329c11ffe00993b08fdb004ca4c47e380262d6a3eec01312751f0600994668357004c0d547bd80264eda3dcc01319890576009815c8f57004c57347a980264ad23c4c0131e291836009860c8f07004c751477f80264ba2311c0130c451de6009918a8977004c25d476b802649423b2c01314151cf60098d6e8e57004c897472380264c8a38fc01323851c5600992a88e27004c9764707802654a237bc0132b61192600986488d8b004ca3b46bb80262142352c0130e29049e00981268d47004c3c441238026048a350c01323a519c600988408cc3004c5034641802647da308c013221d181e00990d48c0b004c86d43f980260fe22c2c0130b09009e00980268bdf0d841094287850e565c1008dc28bdb15c4aa245cf997606bc65e45c38b8606f493645c39e6a06dc7ac41f183e201aa2c1c225025116067f18f688af7040457e861515e513a6160922c80bb004c27484e300ba049c8708026885f084c2a19551085e502c10c92ff0c5d10be74786a921ce150c2c0842f0af64b322c0c4a100d515fe39f8e8e8af732546348273188515be42791092291152e2a5856f04e635d22b7cf0704f23ae22a6c54d0e46528a2a6ce511ca6099c726454ba926396a2a0c5a50fbd145628a8c948a7714ec62f8c9304de31fa29dc53b18ba319229dc26704ea321a28acc6904ea32da27dc73f09ef36b47bf80bd1a1112f678495071d9512ce9c18a1704c22f3a109c23d042609049df4213847a3464109818106d23ffc73f82f929b9084e11e80210a82084ca5988990c5e435c301849c842700842a08369047a3464035821b0426128425982f929ba3ffa250d551138e18bc3018c7c8427086c109849d86d20d9c11e806b1b363b2c0ff93e889173f0c79f826d1ce9120662d911288f31a1c7b1447586ca0b32223d02d107a06d4a6c442f84324c4a207c54f092a041465640218042103c17c837b847a0dea207c367047a01ac2e9836729aa0da479743c7878e103c7fd82712075103e1e3827704d2404a1e3ceab1d0609ac74643978a0612f2010d4d500410b5e11e82d700d50dfe1bf8e5e86fb0df47a3437f9cd6080c6bb437d9f0e080c6d5437b84821fb2082c31f020a119c2388bd0863f11cc23f8487178904165ef847d178d03ee8f98432818f174c78f40238046041407d8873018e13f4498853906f6547418f880f01be464c4928503140a1a7c4df944322c624d21bdc105004603ec43980c71262035c18fc4fd2a3a203440891ab24020c7c1ff88d6863f05dc0bd86c1048e03d449a82ab2ab60ac41808b25020503ee0828023018e24c429c817502ee0c7c06b91e72b820e5c40882b10582019c91f9201112a078c2e585ed0be224b407d891a863f24c41bf80e922fa24942818a050d3e13f429c89bf11ea0df446b8aaf126a0c7c1bd437d8a72479c40791930d3e13f44df88f506fa1b64509959512690df627e837c86ff13f4498817502f60ac415a82fd11ae1a7c1bed631063f0c04a188bcc820b0c7c0824355823e0d521bdc17902f6047c8a1434582d24f3a144ceeb1d9607fc6cd4105857e031c1a289130512041444395cb11da546c0858996820b0d1448980c702ee05ec082844111da0cbc07a86c1055d0d1606389c5068a221a1b8c2bf26490d4e19c82ae85ef52dc035428986a6031c29c82f705124c2c487428986a6031c08f83550512264c1ae82b1056646a419688f086bb14e45f942898046031c08f83550e7e0d4c15f810b0dea0a2429c8bf311050a262be81790ae205ec19982eb05f601ac31784fd179a1fc434f813105110d4e1a980c686ab05e40bd93f286a70c944c642f7818e0bdc18f834589fa0afc04088ed048e03d419c89972ab61bec18384f6863f2c3c06342f7938a031c44382bf09fa4744a8e853b10de206418096310f9e0b24ad1886a851305e40ba817b01f2448211dcecb1df209bc798416ba3fe5682082c17902f62f3c4cb40c782f605e4063802304760a2443f8bcf1212260c12388e70606094437c82bf10d205ac4f883470a161f143e387c90f661eec3d6919324020a3c16988ab23821c444b6869f0d421a942fc85430a0647acae680d701d646f44bd827b09861ae4ac48105104606c43c693e6851305e40bd89c51212047c9f942478d9205dc0bd833d01ea0aba11dc023125106a611d806a818f008c4948989018e0c04186830b10fe239c07a86c12ab5031e011892913120afc1a287c50f8e46ac8c989830dea4a9c2689641243e25b406b80c70d3e458c29f8951242659c44a041638d3e4eba07cc86d100d031eb2093af12d9008e06383690026031c11e806b0b0215f40ba80230022) (q (ReplayFast.packedGroup 6 0x1f3c0b184a1140604042819445140a1a7c2d586a9179a1bcc38344a1860203b41a180232b4618545a58ae514621f74164850301e252d493d4163ab6a203c8c982bf2b82035c0b1870c864b06940818343091a1284a69930a834b040c1a1848d01da051401182bf06e20c041928a0302022d8c25095c101ae069442e91ef0d521c1a260c4fd02d5040e2468b5f029a03a415f930916ae040c98383490a16144c3e387c929e6464c90086150e1e2d1c34f91ef23d2035c98c8b3c82070d0c5af80e926122d5c2a1849f057e05340768ae900460c04a7785510a0615d458a86390cb21c7c5a7945723d60e0402380d70bea040c5a391e9080a2cf45e186bb00e6171451b41038c2a119442291f909821db408145758d921bcc37e81a5168e14fc30a871110b21f3cad1819d146d069637f86fd0d92008c42e8bcb0fc61d9440e81a50e7a1b842e491ef09da03842ba448d86864d7a076d5cb138a12340128b5f056603b42dc8309047e0534b38834f260e2cf43e2850b252a53cc5a786152aea2d1a323c1a9059916e624680250566191c2dc810b1421191e24680252b962d848bf8bfa8a23140c01185510ace463cae686470ce11236ae58343091a22049e980ed06120524923814c891b22040768309029226540a6916f17921f143e3851121d21fa4aae809f01462f8c8f1848d17aa26cc5dd48858a0619c45024881910205341a1967f17f6159c9e9811f061245bc5e487c50f8e142c28890e9252a1fa420e955d17c22f4c04f86592a4922061a1967f17f621fe2b3934a8a93583c23985488a7b14f48b1487d95ae530c374485b81c6216a1d3c3a726d121ee2d4823690f307ec09287aa90ef10cc21885a9080608da43ac66d1a42094a439c5c90b0921be2c683bd0b6255fa255cb7b171a2e5c5cc84ab16dd21b66e58d8104e23802435c503259917b608c8d4089432ccc1ba8b5883fb07f42f6439783fa0e5a204c1fd094101ae204806a897f07f425f47e783fa1f9a154c1fd055121a69be806a847b08f4035486583fa553242fc1fd138d214e0fe8ba090a307f468c467383fa19ca3c1c78300d51fbe0fe92368f7f465403547a783fa4682176c1fd05d91ce60fe91e48e5f07f4a6b471383fa558231ac1fd222d12c60fe84b08c6707f4b24462f83fa43d2315c1fd25fd18a60fe87a68c4b07f4895456783fa47522aac1fd27b1141ea4d806a888b07f495d436daa2201aa1b5c1fd295d0d968b2806a86c707f49df432783fa4d62190c1fd21f50c760fe90b0862f07f487843158c4a01aa10bc21700d50c4e0fe9126843308640354215842a01aa105c20b00d5083e107806a83eb07d4035420d841a01aa0f9c1f300d506260fe8188831707f40c54249849201aa11fc23f00d50c3e314806a858f07f431a41fb83fa07ea126c62b00d508de0fe862e838f03d4a8941678ace458a0a6c14d038e000a0a6c1c717ee08dc5fc86f5029a059c08082c717ee08f4b208beb0a86140c1548241029a08f40358a711232458211bc7390299071e0a6816712be27ec0808bf712f6008417c854516ba50840e3836506d61c4c0a68167020208f41908bf906261efc28182a91b91071e0a681670202257c4fd823d05f22d74190823717f20c4c3df8f1706c6093c0e381311c1d08de0a6816702022fdca10897b0e25059e0a68167048229c20b3c16713f608dc0a682bb049a15141878b5d274e053415d8237062a0dcc8134315846e4d440a6424d829a08f40358bd10c662e8404d8dd506da36520b3c237029a08f4035897b0232059c1938315254209046a0804517a218cc5d08919013636a211bc14d05f22d745fb897b26ba2fac222872e829b09345fc823700d62e545fb831d02020acc283947316ba1be412887ef029a27ec19f9421062e0d2428181310f8a1f1c50287bb23261a7c2aa414d863a05323f7c31d020208dc035824d17f251cc5ae8bf70e5e0c74080823700d609345fc947316ba09442838b9505662fdc19f9001209a4064a10949f23ba1b8c50247ed8d8a2812397d17f13f50c761268bf9046e01ac18e824d17f22fdc4bd82cf06761cbc4fd80f52b0a508405380ad0d8a1f762a1833b0a06510450285ab0e7a1aa43f6472f938a2e52283c24d17f208dc0358b9506060c76a398b5c85ff493c0ae424d8e2e1cfc126800285f75434035424d972a08dc03582fb16ba27143db89fb02020ce438b823700d60bec5ae87b702022e5418382bf27fe1cfc81482c9248229c211bcb95049a0c7411b8bf905fe141c4fd80f50672438cac295a7013e0d3c5ef87c70f961fa43b1846d176e2fdc230874d17d6484c5e8450785fe08dc5fc8b9512f225f418693070692142c28987c717ee464c1a3c5670e1d0bfe15f8b94846f2e5411b82bf068d08de0fe831d049a0cec17f811f17ee4754364872f28fe19542a88b9512f627ec07a889d21c629c411b806d0dc659bc0ca8bea868f07f418e824d05fe047c5fb91d528fe1954a8a86390aa22e544bd834f26921f143e485070fe648045e894f1176e1f749388bea863b2e5418e824d03fa05a415f94151df50c765fb831d049a569c5ef833901ea561405680a7013e2d743f78bd1172a25ec15f834f28421f2c36292130ec611b45db431d849a430439f8002849b2e540a689fb049a2d7408082b910a60c745ca8bf90616) (ReplayFast.packedGroup 6 0x244e0ea86ee921f08f41229416921b39dc0ff8e649213319c634853091e7318462f853085230a440678976915f36646c1826f1b111f7645787dc8d971b2cad685c88dcb1b942788299271d208685284ed02321514200929d0e4a2082091d3830ffe048a476c6650cc641b246fd021040637321b9c45f020a437c2eb436f94c2053423f8a5e86d3382c58f418b84820dcc1b4823d11da062c476837306de0da446f88ed048a08f447988fd8c0608da479c37306d2202411e48ed91e623b247bccd700f123d681081b71f5123ce120837306d208f4478c713027123be38986252be123b61b983691d7608f2475c5550a6123a67fe8e3491cf04e46a0803f0c0d23967098d688317062c09c48df8b4a481a0c5c5a9008a062a3bdcd67197e02ec6e84509a2a20624007913c88c7118c935432b86160caa268c4fd1b1e56d2262c067035a0b0c1a687c50f921f348d5920123be03fc46f84c509a203ac38d92a70a12491406f8bed0a8627f458f85030d82154c3bd48df80ce0b0c0d681072472130c38d92a70df613f427c8bb917da45745af898313fa047c19995dd298a1eaa437c66310dd15860ff856091bb07fc56d47db8d7e1f6a05fd631017d20f6011883c81f7151407d44b3866e12ca18cc179063106ae11581aa908303dc42042d785ae04a2194c4f9065118ae315821891931a6c464406b815601aa222c445043111ae14d933a85df0cb4aaa860505de1c1412b8584835705dc0d5407388d601ca46dc5a90b461a4246cc3070df60afc06f921e8a2703a418682c3069a45a43e287c90a2646ac900871b09864bd2469c51d222118de0068011001e18da468c6870251233e6688cbf017234a2465c32106c610ca464c2e92701231e5b98b7f1336292c89a89c0918b17ec04481ee918732141348c3e91830ad415f94a1286e118457b48bf8b12596a45ed3eb183122ee5ff8c010a6122e60eb9662916b06ec8a648af92ee0bf409888b5115e22d44bb82fd02623b2245ac97705fa04c413a82671ded22be1358eb6915b091410948a99ec240a2453ce7d1e11229607a938e91370b3437445018a022c7a3feca2d14961ff4522489781ea0cbc15748958c821cd20e3c553038d224676d826f1dd122365cb917b1719221e7c28ea904f2425a440cf491cf609e47f94859a46a1a5c06988f302bd2116a02943b1cb51f9e3f3936e903b316c40e481f89aa2c14373481d99121f9e633826f1969152e0b4854a8fc7316c29d47dd9e0e5484776442f885e3a3a34cc69929b910fe21f92568ac300d4042881f0eae1d5487b91151a0215840f547a79e463c0413a8ec08edb10ac93b47658b921e0a3afce81293e1d223a5c2791cad1d263a48e691efa09dc7ae47498e923a9413a8e8a8e9309cc13c90308e7b39fc09884bc8e670d24399808b1496291455c8a2c8e6726ac4d38ab913391c7e4d589a726c226722e2c6c9055d03e607c8f570b8a405a217ce7f0b4a1f7c281842e8e0f481476546ff9d823bcc1378f228d633dfc753826d2021192e7bf909104f23a9a2e2c2791d0d16e629395cf05e91406a5f8ae885ff008c280885b0716484c840813101c20bfa2bac47d0c9514462468fb30a221524ab8848716f915261a2948a8a2305345bd95710689128633093de891b11f423f814c86e3127c281885b0f710d264d4808b148d0d1e5f08b4f26c22f5a1a2c48708e62e121a1c47117c90c969bf8a008637121c23989f701162e12163c9f301162dea154cc5b188e30cc1368c4c84131cfcaf241a585ba1e9a0b9c22304422a7a0b3cfc904da39ea0a4c1491e8a08146df41498402080c6d3410f9f9e40d41018dd2821b3f241378ff28207380c708826d1c49022e4e2808a81e31a0439f40ed84120aaa06ec5431109022e07680f101ba022c08182bf021a2bac58d410d81160afc08584fd020604345fa8a130d921cdcaec8bf117b656cc1a7410d961e022a081c37501170434012810f17da022c081950f0c721b04a8d95d9029a15245eb408b861a022a087c0e9057e4b1a086c0ed162e03a49848b1e81170afc98383490a16144c3e3808b2326037c4b7896b068e2fb2081cbef01d24c245fd40dd81e203741868103029206940a2834302d2546c2a180250a061b04154824314ea05fc0368c490ef6339206ec0f1020605240d282bf06921f1487495b70f9248043e387ad260e043408780e901da140ca8d8167130a26045fd80250a860c6c04584c30d62035c06e810723d6013c34f87490e9605cc13e817f048629ca0b3c2bf06921f1c8c993070a26142c07494f30e1e1a7c30780250a86281415481311192402c10282db1d79040e0a481a501da0d0c47488e5057e2c7c16393070692142c3e381032326059c59042c78686491c3994149834a03b41a18023029a0b1c0748025023e150c58f814906021cccb4086c70aa2140c442885f055204c43af42c7828a0d0c0b480250a86140c154811f058e1cfc20494fa858f00942a182a92a1e0cc43f3875e834b069415f80e909fa035c91841a5823e05141a1834482c743bc2d382c68207150c08f80250e6e546c28840f1891a040c0d2832501da008c15f837102160c040b18b6715da2d2429b909f2906206406b87cf2b46140c3ee8a3b140a03c4164910124f5058e1b882bf09fa0d0c0768145004656d4ae0881901ae)))) (q (q (ReplayFast.packedGroup 6 0x3b40118243059a4b7c07a876706721b04ad38131026a088c1148231014e0abc9e980d505c2095c25d840b275e09f4343941b103e1f6c2988623273509f60bf837f09fa037c143832b04fa1a3c34586e30c6e120c2388ba688171b641d4828686570184a4e95a284f7090c11f96630642530c07682c50116070c13d95a30f9a477c9ea90a7213e279cac3806084f708fc12293d3023e090c13d81890ad64544006800b0092189407682c50aa60b34ad392df01ea1d9c36081350452225c17085310816232c22f868f11aa13cc13ed5af2b4509ee11f824306c6530c16282bd0062088c10f94c32cc621f43478769119e02f43bd41c38a8612fa076c0ed0116070c32789fe8387091411f81c327a5093e06f8b788387091404580ed058a0af411f811f13fa1bd432b95a3058e1f242a2920102d246645bc40ed858a0af4122823f023205fc011824300da03b416692df01ea1d9c19c95a70d8204c404f8229055e093c9e980d509760cac3d687e904fa09ec34f80df275e2f5c5f695a30e9a1f243e580610f321d8c0e192fd08da172c22f8baf0a0a18dc3438f1886571f1cad140ed848608fc16282bd099601b40bf832b02320ccc076882706163d6cb318d2681db03d43b382290d8203b2413c33300462c7c37a917b0cae2c5c58685430d4212fc0988cfd242601fa265c245047e046416282bd02fe090c03684cb0c9e4f4c3b380ad25be04d409880f5004603545fd84bb22f62fbc25f93db288a32ec1cc809b17a91c8608c876704520ce4390464f848a21fc11f44cb848a08fc16282bd04860b343278b2109964f4a327c24504860b34162806d057a08fc0bf8023048a090c9e9833309962fec8c68bef0a861a8425f81311b3e33f404d807f24262f52265c333048a08fc08c864f0ace209c99086870d16088c01842c5848a090c162834909961ebc53a44cb858a090c1228349057e08fc08c8a73069e1bd44ca86572c821f2c5128a5f14d21d8c96f87672b4e04c404f8a65242611b4529432b847e09149e942c5848609141628229045a0cac45d80b3013e08fca67834f2366132a45dc2b109d21c8607a8e9089974f5485392a308be11c452d8a4f05fe298a195c2c5013e022c11f8243299e268c27e84c90f961f343b191df2432094c4d084712b922692162c243048a0cac16284cb011613f426487cd23be427c12989a308e2478c4d244cb823205843b384e902620d3c3e691df213e429c9ea8441144628849098a1e858b022c26584fd0656090c122823f0232059427782c50c9e159c39a42c5858a29da195c243045e0cac390833f0672432c45d8a2b269e11c452c919114cd1c8604584cb847e0914121887f13590cae1808243048a022c45d845f090611f450c89ab067213a427e830106961f348ef90a70f9248043e291ab00460cacb0084cb0672288c5108721143d22ee18095fa904f159c398410f9e86080c6d2409782ca31c4452403195be043c01880971a2a58346e682031f95025e018809715be209c45d82031f1e08a405b8e1c917736bc6dc81c50c4a1c4c0c491511bb235ec2b6800f04e22b441148dc50fa608ac6b38263222a375c16788c4904f00c49f5809795be025c1018fcd12523f2a04bcadf1b9e36e449488de80632b7c7e88dd502e24084b0689291a2a40ac1e1858d104e40ec56b8327038a3a347ce805102de1e4404b87d501b600c2413d021125240ac2c6869f104e1c4c0c491511d1a0f1c2b6800f15a2098c28487d3059e0a143c791152cca3e74114822b1c56231481c4827878606b40e28f9d0b66176441387d5013646722c5c58d0b16162484247f59dc23ea229ecb2f166a463457044d583a2244a197c06f0fe90aae900832884c31a9c29e41998a52335c30340498092127c88e82610332149428c843700c20aac24c849f0a4a146421b806105561a3c65342ab95de308461384111845084610b821109c21354a6186ee83330664130c21709c2135410894c3160a1bb20ccc49f094a532c6a2832f0556084424f8049223a128c25284e109c60854b048ce704c206641568203038a308460b8625095230a2197c2ab093e012488e892114d6301a155c21105563244642832f042a230c135832719610cbe64c82ab8556071410f8199117622f40e29553042232341978c80917b087c0cc81c51a8a22ee10a871315ae080c49342ab893e1294a6582aa865f09ac64e42ab8a3214a448c85250a32127c024911d086e0aac10a8d448557084427084e30556530c19780df186d0cbe15a832f01be127c024911d187230f4601841707862c02197c0df182d08460e8849f0092447448e832f042a2b5cb0687130c6a249410885290a4e149425184a50a32308449388bb184a098414b88bc924b127c024911d0946129465289251822301c6578261052e0f0c63681b914a1084619781d1123a085456b821106c2128c27084e3040606648d782db043e0abc16642118e26128c2528263042224944938203033124761b182168093247402489299c9e0852024c91d0092127c5528529094a0394989462183521882197c5190a5224840a042f38a52149c25184a505e20bcc1978260924f305c61482711835249661f8cb104e23212490c4a5093e532a48ec49f094a532c29484df0a32135448e83f5298608540a0491d8a52146448cd60d0281) (ReplayFast.packedGroup 6 0x4e9201ec0c702e60914121803d25c213a201ec23f007a583406380d102fe3b2c063803d2c1a08fc347868701d9034606a82450486193c01e8067133e29345238a4b0dea5182063c173048a090c274816902321d9c19c8229117500f60b982c1030e05cc12280d50486291c063803d0d0e1a241588aad241e58e451f40c7848609140c381730562088410f84e908720a9436082ad239a0b740689100807b090c12280d502e600f431c822b045e194445d8206807b091406a8243148e08fc32e81a50ba6388475892c50bf61fc434781c7018e08a4238803d1dad0696121824501aa193c0988135034a1a3c10e8a47149607e4205421d948e11c41629263148507e634f86a7275e29120d2c24302e60ac411f887d050d061e0b9824501aa08fc121868b0d061a3431a8187057a07e40d281c70442087416e93d2843b0ac4152821d26ae0a2c50e41a5834a05a20fcc21f050d071e06385d31c4202ec7064187830e08a40b9823f02fe090c31a868d0d06091412b81a582321d9c2744187848608fc31a817305621a2c223417383f2091406a8243034a1a340b982cd2b4e17ac1cb82ec82e7069434686790d06061c0fc824501aa08fc56f811900460884111817302ca4e7409a83a908c210cc21a8397071e101438a41a5830e07e411f81c708da0cac17f8479092604c424081a51d1d124e0fc81c708da0cac17f8245047e4f4c01183330ab61a8426e8e61163112060fc81c708da0cac17f8479030e091411f81190aa60354011813515be4f4c19990fd0b723f541cb90ef0ef246c223cc72103f10bfe12280d504860b3417f95a7072d11b60e381f9030e091411f811904861a2423682cd057a1d9a236c1c708da0354122824300fe353c696446d8d1207e40c38245047e47ec24783a902e6468a1d4c1190aa604d456f822104460594271928f27a50cae0e381f9048a035412182ed20660bfe122823f0232154c12182cd25be03d43b383390d821414098822904620abc37386910d2e0a0631983a8838f07e40c38245047e046406a82430d1e1a1c14081c7148e05fc7ae8f7b059a1d9c111810e838f090c12280d503f21a3c14082ed0d0e061c11f811900460bfc03383f308c21b6416687670656141405680a70f6a0e341c793d3038e442c34e860c86571d9c04f8229299e2a1c52042ff8232352c17f8461059a4b7c3b3832b026a02b49ed44619eba34cc817432b8ece027c44782ca85ff577401182ff25a620cc38a94c502ca1d9c19982cd0ebd0bb603f8d4f1a950a060fc824501aa0a0417683970de20de2176c24501aa0a0423e84710d1e07e412191fb14862ddc03682ff170614d4a6342818d1e07e412280d50c9e2e6414091fb272e2dec17f8b8d08c22e5a140c24501aa0e5c2ba86f116f5061e12280d5047e090ca6183212cc60a0434788cb07e6353c0c38379285d0a060fc8245047e0464a6182430c4a0d8c140818901aa236c22f82ed013e088c01882cd0c4a530c0e186c10dce13cc2828d4f018a22343b1881304a50bb61b1862529860464176822123360592176c1190ece0b340184281848a090c118867d0ece226a0fcc24501aa08fc12181f90c7219d4112822b046219f433f86510cf2081c0bf828105da02e49cb832b0642598c41c42ed9efe52e4b3181868503392471182031ae5081e523899f0ff2290a0fcc2ed03f2081c12280d50c9e08fc121846d02fe11e45c689dd17220cac34380ed0502018404d847d0c3a37ca23cc64f01aa091423c8b9708c22e6223cc53509ea091412180d50c9e07e4236924510224804127446d948e293452284f514961a9ca7b42ed847e07e4176817f0d1e081c122832a876f3e1479d81b91a110bb606a82450486291417686a714950bb6327824501aa090c523845f081507e6103864f01aa08fc122824305da117c346868f08f21a7c2368243048a08fc06a864f040e0bb4346868f08f21aac978868927a605fc24081f902d220b20fcc11f0a86127c011821f05ca07dc0fc85850b920ecc1db84e5075e124c362853108422262240c0230d9e2b7c0fc877888f3140c1e3c6e7120a1ba2176c2ed078d11b6523840b949a14cc52543c782d23b040bf8a47149a267c52584fd0dea570413c8bcc85db4f4c08f8503078e17ac8ae82ed07e645c41f743c7804615d41cb864906f20b1a1cbd48d2bc10bb62a1802322ba0e2c96d82ed272e512416342ed8bd6127c2a7932d0e5659746db42c5a53e291a13dc48105d9081e13d8207048608fc12295d106c61c4c9e9811f02761514004c5d3001109f64368203213240541388eac84c33f2473d82711fe5081e11f8243031215b432780d5048a0794110821f235e24141b186250e264544b318321298605f41cb827d11361a3c21983f3118e34ac255940f040e203c1bc8556840f1e948c982070c3a2e04130806084fb0abc0b4938b1a9e33e4674827119b509ee11f8243031215b41b186250e26598c19094c3048a00c410f91af078e05a47818eff1da24fac67540d581aa09ec162823f02fe091413e832b82d23b2a15ec223050d09f611f82c501aa091413d817f0d1e1a1c12bc16901db402c6c18ec1044602e470340d5858a0af411f827b02fe03540768adf1b3e088c70880b91eba1a3c7b140ed84f60b1415e823f02fe11e206ac2c5048a08fc08c855304f6)) (q (ReplayFast.packedGroup 6 0xc840128219029e1ca4392815f0dc21b5410a854a829f1b8490882ff05c22f64114814e85c30bfc9088321004a097c34d833f05c10bfe1908025042a1b8436a82ff23ba152a17fc32124221b541a082fe85cb0e5c2f99457269a4d5417242ff842a0bfa1cbc5a122950d0606790bd28fd017e02f934d08960ee2195cb31172e4d845c6415f98b6046445284f102be561409a845308a24d341f08432864348449e982d905ba1cdc9e996810cde530c025900a8633212ca1f42ff8dc2152a130c33d04c10bd6330873485cb10cc7fb84e5075a482a170c735162a1b0a165c0370b26105c886427da21251f2130c0f50b8908462299584840f0cd439f4201808a076495880e48293089424841218a6a13d421f40278046009c8a486c11081043e315844480970d9c0b4804b06ce04c409a823f021e4f4c2a98851282e219408f802322ee1dfc44e8181024205243f380f905c21db20a4c87b042243ba090d4170242393c43b412190a24f4c08f8023282e21943bf8181081a10bc3f380f903be07740e487ef05ba169c27d888103fe20e2025c2ff040205241b3813527a6047c09880230aa60ccc11f96810e7e0c8416e82e5043e081c111857f024203e418c84dd09c613b427782b103be077434f804b0a6217242d587890d52098422f842104fa218c162cdfd1c9202dc6ac427d869e1f348ef82cb029a214c8c08dfd01362f4a130c0f90d3e1ac422d83f70a2254ac51e814d01be46045f6420182920d9c9e982ff066608fcb40873f0402081c26e84ef09a908061b3814927a60bfc19996810e7e08fc0e894c3026a080413086970961098639f86e884034f4c08f82f50dd21c0c258414986ce04d49e9811f026208bc11282310402052425882c505fe025c13e8260858b0d9c16243218e7e0a1a162c10f02d108061b393d3045e089408f870305ea1a5c2b682310292578c17f92c9021e475a0a4c22505fe0a1c087c3670e7e1af42b38551026a4f4c08f8131004647c419b823f044a08c432c86c7113a4fcc04b884f259215bc442961d10a2137408786ed181a530c24b8adf0e920afc7d9410f8dc207440ee8149020a12547f382c5040a043a0a4c11f004656a4411804b08420c840a4832b040a0802195c37f021e199406f862702990c861908da91a0a02dc70a4321840207fc7f682791cf10bfe1b3816884030bcc13c8d7f040235e2179cdc1040237ea162cda51be608046de42bd8d761712148c361021304c408486d901aa0c9c36e8137025e53ec2d2885108121ab2084c1310db61b6436e8219041a08540d482cd18ae3cbc6cd8f291dd63b2c62c914d036606fc76c8cfb00c60422122d51f086e5664202950a847f03549a0421d9fc207fc6f441f999fe34741378d3a838713f44df951d0d3e20449d79201153506262ef8584830f205ca55802682ff04e4a3786c480bb1c0419b878100ba2a7a0b9c79f0f421f5c3ac83852206373a06ac243047e05fc1b180d502fe00f411f8245048605cc0c4816911e105ce0bf803d047e0914121818702e5062607a820681ab035411f803d2479060e0368d7081ab090c11f817f007a0354347923b064210cc32e81890c4a598c8a88713038615b40c1800f24ce07e41318ac881ab05fc01e823f0486069406a8713065a53ac86141b7823212ea0d2c33529a1063e1798c5a830f1ebc06a417f847e00f40bf8687030e1a246f5917920c5061e11193c882ff00f40948245047e088c0d281190ece035439b861a81db37e46d681b31b6903560c3817f01aa03b4122823f048600f41118229045a0b342d488bb043903b61218245007a05fc2d682cd09d203b40c7417382d20b3447740d582fe061c2d48243047e03542b5803d048a14248a88713001a05cca759128834b05a475d418782fe00f40c3821f025216940d2418782fe00f411f81a50b4a04a41128223030e4dec36c882e834b05fc1228243007a15b416682912951063e80e91391b99060e83790571bd21d047f0417383f605ca06ac221058a03541228341059e08bc116817f007a08fc17f868f0d16063c80f90231f9640740c18e28831f090c122823f007a05fc110822d045e0b1406a82ff034a0c84345868f06820b3c11385870cba0af40c78f911fb6387c02981b72725063e15e85f9031e416c7199067073e231421e863c831f17e40c78e191c6238dc71781b708225224000886e831f063c0448fa51f5649240f742bd9f5238d40c79064834b0c0411082c501aa08fc01e817f045a08bc17f868f1eaa1a2c80488e9044e161c32e81a50b860af217fc2ff0d1a1ba42d695fc85ff236cafe40d5807a1a1c06a9026858b090c12282cc857b596c3fa42a5807a08fc46893c882e70d040b94257866a047c38284a0843b237c7e542078442088cac241f983f202f469841f9817a104c69d8cdf095201820e3c223025105fe1228243059a05fa0d2c03d047e09147b98f650cfa1a1c3458221045a0d047b78f6b1e8223a41678183a1661f0c462417f847e090c0c480d5034a00f411f8f5902fe060c0e390510d0e409a0e3c03d0cba0894111821f204638a47cc8053265652242fb901f0d0640820d2c243047e00f40c4901d0d124dea0c3c2b10ae61974417868f0d163e0c7ca80b91b62379c4058de482e7228c9e140ed8d1a1a3c37440d5848a090c27440d18666) (q (ReplayFast.packedGroup 6 0x3c8c3a58ec0812700240d48092828f117c219837281270024012802d001205a406a873f042a083410c8023028e058c274833b029e057ca3f8229034614ac29786fd289a024cb2b86c5220e0a4c399414f81aa1cfc0048219041a0854016816902c613a419d86bd01e21c94115814f2979058e9de8f04828f035439f86bd0aa200b40048169042a083410c80f11daa519429386fd289a595c3ee86d70582051c01f88f682bf0024012873f09d21b0410a802d01e23b541a494ed06020afc5168a4b144e267a0a7c34902be49f42a686a901ae053a0afc34909d21b0412c8697106e1bb406b8503029f1c7c04587fc828f362c7818edd1d7233ac0df914d1e09002606a8008806304dca1f93cd22764782004d3d30e7e00c4b4086bd023e00b401182250ca64fcc004814f10a218a46d18147047d053e9e9873f00625a0411882250096402c2e98d951c1a597c05b8e208013012c9e9811f02761514a0b800880634f4c0188687040d00c69e982070062393c9e982db005a1a3c219800982d20022018d3d305b600c416c86d902be053a018d3d305b60b646ce80f10062099c13482a2824703849d7409d964e02045b340058f0a1e2c3c78759032e001404e411389be128c439410383862cda07dd4f90df62cd202ec77502c500b606a802d0e7e1af42a9802301e2046402e93d3043203ec09a81a10206117c09184dd01ce138c2768155052614c40e790b70866101419587ab06e20e3c15f8bc302e6044c8be84f901be4a6c1b441139762044a0e7c45f020a175c9cf83ef0086465a0b9c14d0232154c29890b7080a0cac1a183712612189a091c73f005a046495e410382061cfc016805d27a606a2081c73f005a068407d813100ba4f4c10c81190d7a008c07884e908ea1b3419f958509ba22943768ad7041a3a047a981030916125424b940101121034ad483bb0f421eac3ac8029071e02740b98dd30b1e367a07dc73f005a0cfc54f40ef9be637c432f8df4811b146c2a28b4480bb009419b804b271900b6016815b02a61cfc01180f1011a14ac2b3821900ba03bc24b8499024645640238f3881df056c0778153004603ec9c5815902461254a26838b01c90566023944c81f70864295802307be3ce424a8123007e513202ec73f011a159c10c87250a3a00b4077815309da137435e802301e20174960936307de01dca26910b01ca436496d86ed0c82073c2e4405d8e7e0234392802d09da159c10c80ef217a1c04379805d01ea054c078963901f63c7c78e8f211de6197c0a68321020213f45e6827109a103ee0d482ec811b00b40ad873f0d7a08c439a405d805a056c0ac80ef02a613b426e873f0d7a008c22f82930e6a0a3c082808d0a8a4f4c11a805d0966214407d428f88be008c07888210246175c14793a2811b086422f815902a6008c082854501f610d404687148527117c39f852b0e4a159c22a821922160412147c07726c500b639f802d067e438a016c73f067e00b20cac0610c262dfa016c73f0d7a1b342a981190e7e0bf40ca802d214a04d414793d30d7a0cac14987351dfa1b5c3718505092e08543a4431996662e6c9b08b8e8527154c39f811905fa4f4c10c8195214a04d4016828f06560a4c35e80230e4a14c426b84a518b60c6424a84970e7651a218cc5530e7e1c9429884a3190610d461d831904da09a436c8a0d11e50a4e35e85250a5613c439a84510dae1b8c2829599092e44743a4428f813e1cfc35e83a509be0a3c39a8531089e18e41fd8293065715241a2814c85270cac27e8253101a1fcc2248b2d17562e22147c4d927a6086404f873f0d7a03c4379852b0e4a144419584fd051e1a7c37682932c82256c5c7861500c2442c22582ff85fe125a149cb9b17220484a3d8afd0592292a147c4fd23062f345c841958e7e0bf49e9821902321af42a9802301e2127c2a185031f5a0cfc8718a05288a045436c86ab0e6a14ac32083b30b8e49849d086cb086a041488f875e822b140c2e08194805b1cfc17e8341005a0afc1a78bed09f2037c3e49201267e1404127936c805b053417e93d3057e086401685010e8a04d41a7802d0a02027c3e387cb0bb6464c3b1861316ae4d9c030811325fa29b2089c45f08e6498c1a3402d857e03ac8c68b5712de25ac37c830304a22ff43e287c70f921ecc3dd919324020a3c149918709861acc35c850b0226045495f87530e1e1c44016805125590d0658782bf099250943e6881517e10c8615f8b630102040218cd0bf020a30ec641827119550bfe24a83cf1e710bf6012804b0f010b969e98218810313f4040414f829e0b946ce827106fd0bce59987b717390b960be8d9d04de053a170c1dd047d09ee16e831d04f5057641a88a6825f1ffc0ae40f181e204bc10a86d50dc209ae17e81310fb903c6a61818b025e008c13580f10b3a1a0442888650aa21b849e994170daa14ec08f85450f5109ae170812f1b3a1b540a7826b0dc22b7a170c18b0d164f4c39f870105b60522097c18b025d0a8e1bf815f8262402a0a7c37d05e607fc1028fec825f48442a886d50dbe1b4439b8321004a086462d8215029e16dc394872502be0b8406791dd29ba04bc09b856d0af206a42f9831905ca0a8c098812f0b6e1cdc370865905fe496c07280fb08be1ccc160934285ff125408287a685c348442a886df0da2) (ReplayFast.packedGroup 6 0x1439887bd0e9e00f428e855500424bacad2843483130d841bd87e3000a062428a803d00421514464827a83130d841bd826a82bb008c0028e390a06062209ac0d5026a009400282dd009608ea09ac269000a09c2084ce2d1bb602dc696405f800a3a3c07c86dd004a08f408c8647059208f40c1826100bd040e0028dcb1b5a09b46c0409d804a08f400281310352040c639809d23ba0b34453409d835204c40818c73000a042436d809d07ca515ca1f823a813b04c40d4810902061b6c63983bb0432001404e8f2f1b363b2c11d8f1b052e105caaf82de82131b040d48131020631cc2828025000a042204ec6c1035204c40818c730a0a0094002809d02130574375409d826206a408183d10d8231cc2828025047a001436d809d103a0424a1386e4821300140d48131020631cc36d823a8207040c282823d004600140ec8805026a081c08486ee840f13ac3bc85ab1125076600283c6826b20cc081c23d000a021c788810911410276166874500bd015e01f823d00f201fc419805729b61af4043c087013a08640028227042a0834116822f03520b342749037207a3d8c7cf8ddb1fa638b481f81b3053d027601285430a060014978809c810f00942a18503000a4bc4043809d8d820eac37786e718ea017c0128005052205a476596572add021e01285430a06001497882190046097c043907b20f2403c04e865d0cca41dc10a8f75040e3a8413782cd01c2038c83f81dd096a091204ec02501aa0534234810105e611040408b64810f009404380d50269021e04e8103243a021c1ad8b26810f0c1c243808715d9040e04e802311462bfc57e8ae115f213f494189bf0d422bcc34f813123dd027601188a3013a040c18882b501d63f7c59889030d422ca4941813124262caa081cb9f02062e6204ed21d05660c2c1ae809c826b0404179830b06062d9202fc0d500be1b6c360813501ea04641a9818381ea0a74114816482bf00146448c6704da310209ac2b101ea0a1434b829518b609f414b88592202003ca56800f298a04d42a984f102320014025821903060eec92c90dd02be07647dd9093212a258c7c241d983b23e2c79d8f89076e197c8a341d9837e426c3c2878d0f1e200cb32855f1f7a197c7df41838aa6053c0af8d4f03060cbc37d8307229e3dd47d790790d6a163c998415f9992356c6898d091aae356432f85d480bf03d436081190aa60014373815f27a6086406a833902ca076462d86e50b76017c1cb8433057a17cc2eb85a30c950af610c8433000a496408282150c95076608c80f502ca1b0411482ae82bf03d48718295000a1b04373815f008a0762151cead1d5e197c7544293827220c409f428f8b4a23f2138c1d52c9509a601282f9047d0456272811484b300147974211800a0edc685821104da06cc75442498ff601fa108cd0b04da39c40df8cdc840f001445441cf8262229a0e1c005114d05ce0028887076e2a8413c81bf19c5058e79d82791f81057e09880050475056606a804a829f08442784137863a23aa002c18b000903c635493ae805b00b43ef40938a06211a018c54f1ef100b606993ce80131514a0b400799ae00c2002c0d5000a001c28e873f0d7a5192003c007000a04d40048215041a08640788f271dce36547628ed7006a06cc94987850ac616bc70682311e55001e0028545026a04dc0038009042a00b403f8c2f049207742eb8f011d8209cc72b402d801206a401680050a86151409a81370012009400385190a2e085407880930db211d436986e3108a0a64278963b07ae053c06a8104800f00140ac8137000d05660048025000a002410a802d01e204d42a285430db2078c049ced502b1001e0048215005a152c049815f08ea03540048215005a03c40b480050a8a150c0ac8cf50a3a1cfc00395170cca125498f41598e6603541b7409380120092003c31901160c92002c0d5005a05a40498009042a083410c80f10e7e058c0ac840d000e033c85e802523ba0a1414b9559000a3ad47628d831d863acc7038085282616cc9dd400582e600146c38d931abe4e646c24005806a58847728ecd036616cc002929282e73c9c7738d951dae06cc2b04007800e0564206816301261b640168169001208541068219115e05cc01a88912c423bd41378f2c82e7002410a86d9005a05a4457820d04323ad476280852826002410c802d02d2085476280f11d8616241068eb50bf23b2462388af081a1cfc2a8879f0f461f5c3a8861f215a164418d8ec71d7e1bfc39284210be9001e0ac840d02c6024c36c873f005a05a40048215041a086401180f124c610040e1845f091210dc4578047004a06a4b36865900d62f7423a807f1de21b1414287330742161c0b98eb51d8a3b0c7638eb71d9202142fc85b105a21a540034173806a2244b10928682b3058c04986d90e7e00b40b48009042a083407881730386056424c85d70dfd056600480930e7e1b640b180f1041a0854016816902e6070c37186d30e7e00b40b48009004603c40d4966d291e196405584752c1608a458a82bd02b222c20e1c0cf217a0094a8b91dc82e7086408284950dfe3c7c7718ec11b2200948ee8297154645320b1c73f0aa2024c37186d30db200b40b48009042a0864422815f08ea0a640128c5b02765134278852d2a2e0bfc21a8105029d057e00481a8829f))))) (q (q (q (ReplayFast.packedGroup 6 0x105c04285f922060b2c3ab87550fae445412d84af03d9001e002800f0042012c01e8287004a001c6ae8d09013a00d4016403d807a0852024c049009700241724049801e04c412c400f807a0854007402d8432001c01080051a36017c6ac401d87863faa007c03d0432003c01280070042001400e8ff31aba3e3470080f92132012c7e081b1229900760038005005a040c024801d1a123cec11480b702b90076024803d005a040c0028c8b02be00740968219001e0024003807b03920b3436d829d0dba3a840c1822900c60574063822b0356280c15180b71a4501ee0028f9704da39ca024c03d005a040c10c8005032201f403d8ea1045a05740248007000a02dc684407b8432001c010800500923d246848f891eae0144168828d0ab90126024914d00f501f6016800f000e1b6c108407b800a1ec2024c021000a059a016c01d025a00f410c800f0012001c0108005293e0a6c0168f491b5a34246348f89005601242d59621082e3dda016c00f0012527c14d801d025a00f410c8007004200140168d1b182a33246ac8049006a16ac02fcd472c4100b6010800f0012527c14b8f332202032414d8285003a04b401e8219000a00b47c98c6f1f7a36d42ca80490b3e16ac7dd8fb1037e105c46e40498d2e48d485c8023000a1ab436d80871f5a0454af9402d805e00f410c8021000a01440d8802d1fde37f404281930f221e742b28742805b06c4028803d28461df200ec03d0432003c0128009000e00147988f2f19f63b2caf28595293e00b414282970b3e3b649e88f28801f00249e9821900be001c0108005042a003c73d8ce31cde3ab445a8d80801f001410a805f000e09cc6d68d09001e02dc70b400f842a001474780091cfe4404007801d0092527a02fc025000a410401e8215000a376c0038d2d00123a3ca4f9101003a003c05b8e2d009308b411480be804b00249e98025009204c400282151ccd0126012869f000a085425e4025807a085401e82190d3e0014024813101f20094025c1c92281009634f803d04320124002813101f20084440804b0012207400380250c8e0a1414c829b00be05cc0d88c691b5a3e240159621081a105c20a8f770c960f84346849880bf01440c987910f0e1e7402f859927cd017e6d68ff91f1101260048007004200143838ecb1dd608ec79791dd1b360a5caaf914c807b00249e94025800a017c7394009804200140128009007a04c4144403d800a00f401280211cf6002473781ff1b01002601e8025023e001c010800500f639ec6718d81188601241018ead017a16a4753868900121fba03dc02500420014098821b0fe100f6012815900f6035c012811f0276151401e407b804a008400281590fe100f601e941680bf00140b140578496084a025c007000a342467182791ab9001eb06804b000e00146ed8c2d00ae00846d6827504e6099c7008d811b96033c880805f050e009202fc62b0b4a051c0874057800e012c0108023000a08f46168ddb2c1a36b416b827504e6099c4878e011b02448406780d3220215043e0821280730d9c3f84007800e012c00281dd06c200e402084e711720424305856d10da0764012965300f900e61b0804b000e00146c08c2d004236b408182791c021a5c069803905020a1a01cc04b000e040c0028d811b5a09e4700803906c207740028dad059a1b6c14282971bf236d407685b327fa4a4a003c3610096015c148800503ba0b34360800728c636b42738a99002e0802003c6c11a9a00fc14c933d0a06001a02bc0051859012e002808b021a023c0ee804b0262316402b404b80be0434b06808f03ba04d411e8005004a1b3c36e942702d20aa4025800f11ed017e086960d011e04d40458553031201ec02f418983ba015a0aec0051c4d023eb06800502ba023a04ec09d05a9057609a810d00f700140129101293e005c00780792c7e01ea09ac10d047a022c0ae81dd02690576b0680050e79051e0ae87de821b0354002960d00420a1c63e808b028e07740c4810f021a39fc0ff81311d950626002960d00420a1c0a381dd0425051e2f7823e81175834010800501160a1c0f086831dbe084c11f408b8046001410c81e1011619e42db884900fe08c41dd83ed07ca0f64219840f0312041422b851b0a5a051c419867123c1062610c8021000a06220a3c0050432286c219810508ae146c25c806101be02e4702408b81aa051c010821903c208f4002884900fe0eec1f284331436022c0c4c1891fd1022e2888105011602cc4fa8487058d0626042908d210644b4a09414780420864b0681e1000a0a94424807f07760f940a3908d211e420c85587d71fd21e7c6878e44821b00840028f49021a3fcc44080cf04ea3f4cb35846b256104d684381d88213075c899408f839e3a3a025c0050e0e4404af24021841a008402583611159012e010860327a604d406a84448043008409a8109000a008401e82dd0096023c14888a6811f00f4025808f000a008416d8225218a042416e82088213001401082db044a4314111803d011e0b8c16e8ad7064e074c0e8927b00964f3c4608108811f00841b3836105ba090431281c280434f4c103818906ce088c112831d007a00842a2808f03f62014281885b004610d421b84b5071604ec87c8606811f023c975813b096a4d52103d3d306a2088c112831d0046) (ReplayFast.packedGroup 6 0x146ee4409800a239a1f0c0050ae50bbe00282ee878f00149bd43c1800a23b21dcc005126d0ea600288d2873f00144684397800a1efa1c3c00528dd0dfe0028fb886fb00142c141c1800a07021bdc0051f050dce002931c86e3001492a436f800a11da1b4c0050c850d9e002858086c700149b94361800a3d3a1aec00529c904f6002813c86a700144344351800a1c121a4c0051b190d1e0029304868b00148984343800a38221a0c005099d08ce0028232865f00149d341e7800a079a195c005240d0c960028c0e8643001474e431d800a256218dc0051e790c4600295d285ff0014b1942fd800a58d217cc00520bd0bce002925285e3001448a42eb800a53aa173c00526250b96002955485c700146a042e1800a4f1a16ec00527950b6e002855885b300149d242d7800a1a8a165c00521810b1e002879a857b001430842a9800a36c2152c0051e690a8e0028c1e853f001460e429d800a378a14dc0051f4d0a660028de885230014830428d800a415a144c0051bbd0a1e0028e2e8503001480d427d800a410a13dc00520b109c60028d3084df00147eb426d800a400a135c0051f4509a6002904e84c30014718425f800a415212dc0051a7109660029066849700146f34249800a3eaa122c0051e9909060028f72847b00147b7423b800a3d0210dc0051b4108660028f66842b001467f4213800a35f2108c0051d2908360028dc6841700148024209800a325a103c005208908060028ca083f7001474f41ed800a337a0edc0051e1507660028d1c83af001474b41cf800a313a0e3c0051811070e0028c9e83730014605413f800a04fa0a0c005028104e6002813883570014178419f800a34ba0cdc00520b5065e0028d34832700148344191800a407a0c5c0051a7506260028f70830700146f04173800a33020b6c0051ed1059e0028e9882c7001470c415f800a34320aec00519d90566002901c828f001477d413b800a38ca09ac0051ad104c600282ea825b00147ec4129800a3e4208ac0051fb5044e0028d16821f0014669410d800a3732084c0051a49040e002906281f3001481340ed800a41d2069c0051e25031e002904c813b062c001408fa13e026c910408b880a4cba043c0051e1901f60028c6280f70ecc0cf4063800a4f2202fc11d2b51015e00288088097341c6a9931e808300147b48005272100f600285ec8077163c0d9915a806716cc87b87470cee4a4a016c0051b62080c7c84027806a4a4a000c00500f60014000906d005a00140198de5004e3ea4000906d0172014c05b905d1a6e00f410581d303b6419411785b3008223d403f860b0e120eec1ef858b002e414c01b803b0fa61e3c0cd8285059900ee002860b20de00ec1c38e9b094e59aa020c005000241b40ed90650b663f7402080531932326c0cb87910f3a4cdc167946d209652b474d906f04ee4084b2e807f07d20b343608248807b0014000858320d900ce002800120da08fc0198d3703a6160a019c0051bca000483680b7005b08c471a4027800a0004115906c800300140138d370002417405e8de4804f00b40198026805b0014000905d007a009c6f2802d017a34dc105807d00aa1c241168fdd204241242fd808503d608a43cf8fa90e8e500a016c0051bca000482e80b91c69000600280270002082c0168d370067074c045402d800a00046f2822300bd0006002803d004e3f7400081d303aa071469b90651f520e7c02594070f2e200c01690530b1a015a016ce4f004d000600280630bf608fc6f2808503d61e7c3d087470eb2021c69b80010f260014031802d010e34dc2fd8027047e379404281eb0f3e20a401e93e3185e18c482983bb20ca163463d4001800a00f40008033006e4fdc74d90531f520f7cb0a4087800a08fc6f2804b1f5208a402fc0b71c69012e002803d12c202146f2403d800a00f471a8de50172417400281ad0096018c11f803d1c6a009c1058fdd1a1e1e7c3a3804100f2013402c8fa90b6a066c142884920ca0b3447a404b800a00f471a805f1a6d00f600280871a6e012c1148fa9036a00f2025c005010e34dc83281b90095022e031823e810f009c0d6872c80fb00142da804a80af0f0c2ec404b84523ea2024c223007300140944027800a071c0028e351bca012402b802707d64692013c00502523db48328027036600e2013c0051bca015c0028129043e0014025905306ee3db48328de5006a020c094816d1f52014c9fc87910f0e1d0c94980c900c60b84810945b04e622dc74d9101007e07dc0134063800a01ea025c0050096018c69b83df03ba01fa03dc18b20e1018e002805f816e3792025c0051bca012c02bc0b71a6d012e00290211eda0f7c139945b05aa3a6a024c0051c6a379405c905c807b4084370802c8073087c7d4402d800a41c2015c0050d4e4182012c83505ce0ba43b6402189c2044a007c005268900260028eba800f00144174003800600160108007093a001c1b08009000e08f4010800500710026003823d00ae0d8a003c00f026200146cd804b001e04c40128021000a00f41438007013a3cc2003c005001e04c40128f31001e00140988f1b000a003c010804b007a0a1c02481310b26105c0039105010a3baa003c005001e0084025803d050e002441a80070056012406b83c3078200b47a48fc91fd6099c36d8fd2805b)) (q (ReplayFast.packedGroup 6 0x3540d4841e813b027418c40fb813a03ea0cac09d032914f604e853c8a97027445d4549813a15ea29dc09d294114d604e8e888a67027444f4517813a1d6a28ac09d10c5144604e8b388a170274a0e4501813a24b227dc09d148d08fe04e823e89eb027457f44e9813a2bf2273c09d11ad135e04e8b8089ab027452044cf813a2dda265c09d13b5132604e8af2898702745be44bf813a2dea25ec09d123d12ee04e8b86896b02745c544b3813a290a258c09d165912be04e8af4895702745c244a9813a2e4a252c09d165d128604e8af6893b02745c64499813a2e6a249c09d172d120604e8b90888302745bf441f813a29221e6c09d14950ece04e8a2c86f302745704375813a2caa1b8c09d16610da604e873e86b702745cf4359813a277a1a0c09d13c10cf604e89cc867702744f14331813a2e3a183c09d17390c1604e8b9885ef027459b42ed813a2cd2169c09d1665079604e8af883b71414854419d813a191a0a7c0d5282d030e1f9807e815b1004053d2b700fd02862d4862c80ff035405680c3029e27ac08c80a1167e029c03f8303020215dc44e81e5092e28cc52a407f818601fc05688e11779053e05080ad018603544dc40a780fe029c0a780c3014250d20a7c0a713de030c05384fd023202845a18bc123a2547458488191a221d9cad3889d013e1204a2a8a588143035403f80ad03b627ac0ce80a1039e053a0cec19d015a2e945de8251a82e124a0a7c0ad03b627ac0538bbf0d7a047c380807f033a2ef48688539174a22cc0a741db815a030c0538bbf00fe0b2c5de94510201067605680a701aa0c8c5df40ad818602b4159807f0982030a056c0ad033a2c1a056c0ad014e2f040cec07f06b6030a0b4c615000102b6364819d03b612841288169033a076c05684a100fe46244f282e30a5e545a0b4c09d03b605a2128d5d9139d067605686c9018601fc948819d2a1e18e419195d9083e12020cec251060201fc05680c32b6a20643e788112402203c2ed86c90c264c3cad18b3b01ae28bc078819c84a301fc0568539129e030a056c1db13da030c05689c5168102b6061807f0d920cc41ba8bb3093e150c05641db8342027c06181e500fe4c5c24085e5069e0ac41148bd8814f030c0538b0f00fd029e06182510cba029c0ed4251818601fc58780d51779079603f84712b4e12020edc0c303b601fc0f286fb060e286422092412789079606181db00fe2d0422095b515c620643e7889d069e0b0c51741db8186076c4e783070df60afc46c921f229e279c06b84c3275e1a7c4f689bf00fd076e0ed80c311f623e49ca8b4083b7473c061c09d16e6027403f80c30a8647b45b640c3813a01fc27e951d102248040618af107fe035c1b840c3813a0dc404e807f018613f4a8e880f0bb6184c5b6891b01c2038c0db410b8f06106a061c10b03b6030c326809d00fe042c0ed8b7303ca0de4558880f0fd22da4240874d0645030e04e81db0216276403f8b712b362dcc5588813107e030c17b94330c72577a061c1db02160c8c04e807f16d2427c40787e90a6e12645b881db13b2030c04d841d09022c741fd92b283b702744ec807f03b6566c085873f06d212640b48f2483cb0274085811f13b201fc05082e283b702745ba8b730dea027403f89d928c2090c6a7410b813a276403f8b2902162dd48dc853916e5042e06a809d00fe2dcc29c89d916520444acd8ab1101a43a43f98a7b15e21b24085848111662c8c2978b69079a0b8a085d5170cb214ac2978be72b7602740b482ed05c61262056c11f06d257641a040a780fe2ef42208b07014e27b4884809f28f6227452b40a7828a0afc08589ec80ff2ee404e8b6f03b62eec37a807f13222c0a03fc09d03b62eec37a807f167a2dbc25589e9023e1d9c05680a72c8212745d741db80fe2cf43808335029206920a7c545216e120203fc09d029e27a45b7830500fe2eec0b4916703b60ae419d8b02829f02745b78bb9029e2c0c06a814d04a20c0c15986f922de27c43e287c70a161eec3d6919323821c4416988ab26ce1a7c30781e5175e2e8c8f780d706b200e20a7c09d16de2ee403f8bbb0aa2250407a833d0d920afc9b08baf093e03542818fad029a053c1a78b150f8e464c9b38ba310ba19041d984810952129203fc09d16de0c1c25789e90f6e01fc58144af813a27145b7407f913a0ce403f93e1033d12ae5dc811f177634f45d785430cce0502254c47108e60532252c481092e129455e8d4a894b0274081873f03420cf404e809f113a08a445d834f0bca4f82250c9e901aa027424089eb08de125c0b48086893b02744a085430d8a0dc2249c61d000112062408ba88917035c0a042ab85562042240c09d16d62c3c5d644798ba21214ab9447781d211c49c3928488eb07ec13c80ec88db04643d5446b813a05a2230c0a703e6434a229c09d0a8a0dc2228c09d08a10b3604e84e9059a03e2228c16905c5112e04e8d488893150c0a044479452289404e8b0f1439111604e82cc887f14b40a042a18a3a14bc09f4005800a0a8212ac00504a910f600290c682ff00140bf4293800a0a4a0c7c005031d050e002814288730014839442f800a2392210c0050fed10560028c6a83f300140fc4413800a2432208c0051e1d034600280d0881f001463c421d800a08720d2c0050349095e00282568817) (q (ReplayFast.packedGroup 6 0xd60cb82150b1e05cc08985fb010a000c012803503d61e7c87b93e503821b640fc8297088900d60b980350bf6021401281ad224a4a4a04dc09b1aa104561db8f81037e4932087c4df29d103f62f8807e81b701c440840d981b2330c05c8cd481b302ec05e8d6a819338ec6f680b71a7d020e27784ed0105010602081d6814b0ef41e18d4a8137422c1e19082812b138c8dd408d811a3cdc7bf81b50dc23d72046c1bb03623ed43708f9a81070894a164071a4020f242a380fe80d31edc0f2405d88ea0902029d2f50ec24bf2028c49324ca13a201dc2b524c900de449807e805b15442bb4025804a014c028860301aa00b411f821f0e72078a012c0510076009401b805d047e029405b809b03be07240b18911027501460128037007600b405b842e80770094029803700ba00b41118229046208b42108349047e026c0d6803b03fe04a41378911280e0d1c3c881df0faa104413a888b043a099c253854105b900ee0d680951e66238c10c823b054a0ddc2fd80510b6a501c3c8879d0e8607bc06482cf05a2091401d87770d26098a01dc59722020622012c025026a08a4012813500ba0a24016821b006e0aa40d88069053a0f0c118824b0076501a034c02d0436009409a80d5046208fc0ef810d04ea09cc13382990426083441a93392a1e155a012c05d051200b410d805301aa00dc04f850b047e01a403f83c3053a44fc0ef810d0b3a0a7c151827504e6099c01182990426083441a869726720cb401282390bfa16dc2c24025804a5022034c23f077617c411f81ad006e0174144802d0436166c14e80690fa61f643c7882b02de0aa41158c7b049501a6029803700ba00b406a8289043608fc14e806905321694285809f233a1034af786730c022d12034c1ad04ea04340e482a927e200ee3cb88030075014e01b802d0072014c1bd822304c1014e016803700a600e405b822307c1014e038805d005a000402980d5006e020c1dd821b0072000411f81ad039a089411182a9023a0f84028842d00d2501a041c0d5005a00e402e8969044a088c046407180ba00b401b80010072035410f80da80a70a241028218805b00b401b808305520174144823f035a075414e816f078616cc2c680d8805b00dc041802d021e530c02e80fd07e6017411f8071012a07440b880530276064408a8231045a09642fd94070f221e740f782cf081e0dac18b816704ee064a0b8c05d047e074404a83c302de029414382810f2209bc118822d0f3a096413e85fb03de0b3c168826d06d60c5c1088277051903f611f81d1047e06b404d80fd04d6058c14d858d0462467412487d90b62591a07ec171032203f41b5816682e3026c488828101fa0dac108410f816e00da016c03701060174a618001005a001406a80db81b608fc1128223021e092c09a829d0552197c027842c821f088c02980b727d6058a06dc289014b02dc111828680a702dc111813a805b530c02e8001014a020c016803727d6014a052c289040609ba041c1c5047d014e08a8203053900de0b98083022602141dc843900ba09c411f809b035a07540e281d1032e057c08485b3006e043c118822d04b6067c2fd828b22361e443ce87d503de0b3c052837e806f020c1dc823f03aa065c0e2815f0b660174138858d035a05cc04d8113010a05c421c8377006e43ac02987910faa1d0c1c4836b01b502961b5831703da44dc0c5408382e606e40e3825f0446180c08780830c5e08fc05c81d503be352c10a810904ea09cc133818b03da00940ec4083847e06b402e8271032e163412f81730446043c041803701360d0c10f815f05aa1e443ea8385077601740028689032e06b410f815f05aa1e543ae8223021e014c24b843b014a0e660a2846a81b7036c0f6425f82e60174000821f02be0e640cb823f035a0894111825f117e043a1ccc2052986085216ac22327e2043a02ec05d05aa393c01c42d581aa08fc02e8001043e08941118313047a0e641e280b7009e092c154842d0cbe0a740ea81df07ba086c1e3827304ea084c16a8298885b17dc0d68ccb0876125c2f88574878b017472783e0873301740008173040a393c10a431384c205cc05c810e84c302ec05e8134847b352c2858260823b092c102823c80bb148408e849f01aa169ca0b8237085210b41c583990bfe0d142bc855100ba04ac18983c48af303542ab452181aa15e208ec0d50b4e047488e83a10736011c21488fd0789104e285848504c10f1603f82e107720f14432840b2c5e104407e8413042504a609481ff0551047606a811d0852505a285c0bb016e060a08ec5a701aa053c216850b11fa0472285c5270a4214bc3f7411d81aa053c001811d0a1615ea08ec38f023a046c0fe9155204a08fa2bdce4f00fa1dd21fac3f500fd15e62d388fc8aef1c0408f876c891f123c03f425f8cbe096c12493eb04bd15d69c9829c8ae7146409f45678d0a0da22b2c49106d1158e02881b38b6606cc9c4456188fe11cc52d455f8d7a0da22aec28102b20ef40c8425984b6097c1e1825887e7057c13583c3053500161f9800500fd05fe19f8223044a4c82009d15d070e004c0bf407580ea01fa2adc2170865156636a80028aaf0da4001436f81ea0dba1d6c3ad00fd155613c82908a9b58ec03f44db8c2e0002237c46f09b61532040c2b90101153640692a28633) (ReplayFast.packedGroup 6 0x18e42e581b501f60bdc0b4958c836b004c30b834b0e1a1c44180869f0de61ba458a836882d3014c3798b1525aa0c04a18833c81f71c5c07d836924961c2a06dc03b01b60de20aec1a900a607dc04740db80a600ec5878aec80e71854080403b81aa01cc009805305da14e424392a31022480440791930fd213f4142853d00760ffc2a18503047601bc06b838103b24ebc9138374814727540518b5303d6036a0a6c2a12a2d044e0da86c90aa203dc09a8efd09e2128c37b411188020442083c0810166529207fc30f002503ae1d2925d0759024e28c8529028101ce02980d50125014e03980d500260dc40838ae9056603fc075805316be45f41a78b570f8e1f243d6920128320764a22945701ae1a7c141918111fe0a0436c827a820f03fc51b82c906e20afc0a3889d08d5040606a801281ff03fc2358b5f00e61af41b882c300da06b42a881cf22f60c940ae80d316ae1b8c66b814300f103fe08c80730d7a0dc4161806d0aa2040457480f501aa0684009809f02261f243e5810724021d8c5a780ff09a60eb406b811d16260502080c11906e20b0c03680730f5e014c2a2834f0f92480424580fe80e70dc45b08b5f00e62ba490e8ed280e72d849ff8371020228dc03682c30a26274408c80f50a1a0c04ac2809f029a01cc0838b4e829b040451b8113ab460dc2083c7c90f9648043b180ff018a035c23382e7168d04065b0890712160dc408089d1272a2d7a080c37116c22d7c4ca889d15d101ce18695a713a1014e38b8093168e0534009810113a204642a982b901d64bdc5a78b5f07fa06a429f8053146e1fac036807324020474083811309f22d5a0a6c21516bd014e0498b61029a024c009810113a204642a9841d08fe0ae4075830125ee2d7c5a784950c2a10641c081a9146e01cc08e811316ae13e4ade80530ee2027c41f95850cda13b42e581f8829b004c15c834d0f92480446680930202274408c8553023a044c1948b568227004c2a18b5f259a05a2080c2b9028a0c24b3f88cd069a1f1487492952b6e027c2358b61169e19641d6836308b9036e5a98b670cb202be1d6845a8153019c012409d88d604e2049c01305721302009c0130aad020605987668027004c19f814d013a11c423e801301020684123809325ee2f1a049c14d0026046404982e7057e2c3c5f29425015e02a43628bf0813b024c0a68df72545020604e814d01260404089808116c6036c0fbc067004a06a2040c093020202040a641138126004c080809d029a4bdc040814d16a228e4238966724064a8a04ec14d002613f408c8093063a0c440f8835103ee5a0416582350202086407582b912060274a08856f088a1424179409d80ee0092049c09d066212640a684fd0a86044c169951d137e204434f92010a064ebc8f080d707022de41ff946b083e040407e8092813b129c089809c824b101423041138436044c009814d09fa03d428085530d821264a8e880f1022176c3098331093e140c2a18fad1c9604943028129245601bc24182b100e104960098553022603d43608499029a13f4a8e880f0bb6184c1988fad074a150c40687f32212027c0928ac1089e0fecac984ba84370da408982cb0025044e10d811306d1086e089830700260494080814d0436151424c821d0a6603ac27e84692a3a240c40881d9240208ee54d84b8843b1adc00984dd09e6140c08e951d054e0cc44068301093603ac0b28a09016612ea10dc4c3091a086c08e91570205086e2618013029a0404092855304360cc42a192cd09320d7c480831884370534155909e82270404380801306220cdc092850125ee0e5c0fb849909761af4178814d02ca1eac29c84fd09ba491440787e90e9a130c42d853282230eb422b40138aae1af40898499029a004c10d82d30222398c08041118aae044c35e821b05a6087425d8659002604440a684990a72545c29584fd01d2479c406881121d248045f395bb2bce107a10ec0130222053408984990a7211da10dc14d0226126429c855700261c04aec88b30975044e10d821d02262d8a10ec5570e02086c0a68013043a0404a8786390ff2545c5f2421d8aae1af410d814d00260c244e595d917c9086e587814c811b023454341498442052210cc17910f106662918198842b1034128408b8a8a022a049c6c10125084e1aa8256842314dc23140fb8e2e03ea106c3bb092d08161dd839a84070eec1d041ff87760e7203fc3f700fd07e61f7807e83df0fc403f41ed872601fa0f5c48900fd078e1ee807e83bf0f7c03f41d9871601fa0e6c38f00fd07261eb807e838b0f4c03f41c187a201fa0dfc3cf00fd06ee2f5807e80ef01dc03f41b9872201fa0dac38d00fd067e1ca807e8327178403f419187b201fa0c5c3ed00fd06262f3807e82e70f9c03f417187aa01fa0b7c3e500fd059e1f5807e82c70f6c03f415f87d201fa09dc3e300fd04d61d8807e82530ebc03f411d8a0a01fa089c9c500270534500801302020d04ada84d123a2203c06d80d713a6176c033802506da150ca7a40dbab6a13f407582b924bd004e06d807f1402220c2ab814d08d656d440785db29ea150c00940db8682280408989f90a8601bc281814d2b6a120c15f80da822701bc1a0966f140100d62a18364806700941078025042e05cc0898085032e009410a803502be10549fd80330f3d)))) (q (q (ReplayFast.packedGroup 6 0x3d2468d8feb1c463e4c017804f0365067606a8187100d065e2d38824831f19641b4418d85d615920c3c223016605fc24a418188ba12520bfc4290071024e24f9353012505ee4279278823714b408d818682a703540a94161802211aa0a9c621041a455c2148427007205e41108223044a571c55384ed2b0a04dc303804709da561404e413788d604fa099cc2b182602dc61841299bf2391c05b8d568067054c0194125867e0da2019c157006504362a9846a82170ea400440d181a2002207dc14906d1025e0cc82c6812300fc0cc4011802202cc0018011012e03ec347809081f708949ce409181220042073c0970022039c27680b3041e0894867872e812f022c00880e700464aac38a8045073e024697b83688117039c07a811905b64e3c119401181aa004424a810501ce03cc045823d02a608c415085651e49020e11180e709c6046400880910aa6058409985310c1205e407984ef09ba03540098105092a022c0678097047e020c0ea81d1064e17a441e409781ce13b426e84610e2a104c02381ee8117035401f807903a606a4041d41706f5004607380f5019a138c08c8553002205ec01e815301061c5402288a5012e0b6c174856d011603540bf8368811707c406a88fd000d020e045826500bd00460088002803f169c11b4011823203ec07380f301ea033427784ed09c6137400f81a901aa0494041810b00220114071803f088a0da4086841b0dfa25340c08783041a064c376410d81aa0da42a9856502fe195401c87830eda43cc36a80048217008c3dc4083808e154c3dc81a702ea05e411c803906d21c943ba401f847e1514271855301aa0da41b9810b001a007c045805f0c121bf435280830c822174afc410b89c604642a9813702161c5401f8024821705d40fe803881f7039c0a9803c81cf5614019960b01ce56140198055007e591407e94c481cf039c0199585007e074ca6240e988e6121c58840e7ab0a00cc02a803f2c8a4294a628003026604642a980d501ce057c11181a9007203a407d40e78066561401f94c501aa004c072c223046206a4210840b0cc60b82070c52721fe14ac29383690dfa0384106810b01950386293894d2216011c2d387830406076c2b480e6819f041424a8d4a81970da408e90cc80670384001958501ca00940118553044608a406a81a90462004c12d80cb0066000401c865f008a06340cb4033838e00cc2ab86df0b76167432040cb84b600941cb800906fe033c065869904ba00e415686e100650396001958501ca0094059822901aa06a4118855f0252152c0864129804a008c24a820d023a155c2488efd0dfa042e0df81290215039601280e10006561408c85530dc21b4c072868f0166088c0ce8495019e032c0c780390aae42f43b640e5804a0384002804701ca033c0ced58504520abc0ce410d821a02f40ac409b8136030a11ac17b02f20b94119c32100110876009848d090e25420b4c1690011038608c80e101c6008c3b5421b86f608cc1be83c08433390c71f865f1c810856235829283ef19ec226820c83770cd400441b5864600220b5c4b5246612ba0b4c33306a503660f88008812b1b2419c80f509e23bf4aac809481930364064415d8d7a1bb4b22811c822707741b040fb8d1e0da497b86bd041a047437640e990a2217c0c040e7825201fa04dc4850135036e26e84ed03f102a608e81f880e304d466b807e80a70c6c09880088077219c3e782b680130024038803b00a62c3c51d407180a6040427e803b058605aa01dc03b01f6129201dc0db01520dd402984fd290e2044900847d0a6e00241d9806d00760de436085430a062a3c5bc82c101ce03a406b8071067a51142a981bf1f5903ee054837500a613f4a4388112402002412783b281b702a41ba805308fa00241d9806d1a9602a41ba805308fa00ec1bc86c10012355408e80db18a2314c66b8079007e04e206dc0091aaa0474054837500a613f4a43880d0fe60ecc01d83790d8211ac2a9811901ea036c2588767013e5314a3d92970086004c1d281bb03f1036e6aa80db075a00fc04984f081b735541d694c500f2115c2928cd68153014c004823f01b602a49ea88191a220d5a054c0db0012355490793d5102620fc408923f090613f41d9806d00760de405480fb0026141c18784b1074e3ce207dc65d0ba211e410695830cd5036e00483b300da00ec1bc80d5002651ec8508487013e20644098d11107e02a406d81eb096245cc3b7833c81b700241d98013023a1514036803b06f2352c21a84310c1e07340e2866900f2115c0898510815314b41b1876708d5028e28d843e801306a412180db05921b040b4800906d20eac2ac86ea8013004c02981b50152027c307815d01f62d2406d80a3034207dc23581d5001102a60548eee81471c5c04f81a1014507de06d86c1059205a43778369036a183c009805321422064688806f1616027c0d0802503a611ac004416982d2155a0dac15d01f62d2400980532142204c41f88191a22121c27e80db059221d433485cb0c7206d41b48b6707562ab431d811d16a601bc5858401292106d600980532142204c41f84870cd218e427e88750b96036c1648169239a2274993947f08d620d4a26416981b60b24a9f40fb8026014c8508813107e20643e7880f2326121c27e80db0592185c29c94332aee) (q (ReplayFast.packedGroup 6 0xbc02b846b05fa0c54126806280af05f4229806b00ae00e2056c33f0acd01ae035845280fb01f4041c453003a07ac055846b0442020a055c007005e083c17e407d8c7205f40038453004600742478039049a0c5402b846b0542018c17a855680c711ac171845300460074116846b0ef20474048834280af001c0d48011067e0ce42b382cc803b001c00e802d8352355200ec003003a0a8406a802d03ee02e2016c343003b1514003802f01aa0834200843708d60464173801102ae00742b387270e52549200ec46b000e0464173801102ae035c2a2802f01aa083420084370c1e004c22f8217041e02c400e85cb0cda210c3b987e100de0f2c904401d881a04a400e85cd0ba223746f783c31991001e003965f0049001e00380ab00fa10ac0318567005a015c08c833f01ce050202bc00708d6015a055c039000f001c110822501aa159405782a0811703541b4400781aa022c0038851051e08fc08980248117001c0e1854501aa108c14782012596003a00ecfe5003a346a02fc8fd05c1012e310855a8053146429284308043151418a9522801b335cb22400b81aa004c01780e901aa0034025800b0042041410e83a3015602cc08d80528043017c01780d5002600342428473090e012c111822d0052002c0d4862103b200e42128315015a29944ae8021011603dc1b494c50229022e438862109da139409a81c50c0e04fc08a80e10a61017e02f804b045a00a4005862110e20304045838701a61b8436a80bf06b9022e025822d001a088c06a80bb08d6022c059815105ce041205dc05f01aa012c05cc22d0ac9017e06a8013001a12140e0804b045a00bc295852f08aa0414171816105cd0036025822d00be003406a80af88d60236008816280bf00bc043404b805e012c02f808988d6021a02fc04b01aa004c0d4802f090a11fc2398487015e12ac4fb8bc514ca07645eb805f06461914004405f81aa004c24384730956144c5f1404b8096002c06a8013035200bc0a2965d00be12142398487015e12ac532958506020cfc2628be280bf06a4005804b00f200bc00580d5002a0064236833f06d2040a025c62100be00e401780890096168400580d502f207d40f9822108da11ac1508f2505ea0da2044c05f0096168400580d5002600bc310848508fe11cc24380af178a21c421a851f0072028c228806b8442004202fc04b0052035400981a9005e188402f848508e6121c0578a6500d6022405e8d610362358a044ccd9199a333c37081af19a101ae05c80bb0b9e04243708cc880bf00a4107802f0c42352c65183bf00be0234044404b805203540d4802f0c42012c107806b1a964c7c65183bf00be02264b08089010a35b2035c013090a11cc24380af082a2992025c02901aa004c0d4802f0c42012c03580c908e6121c53240c9805e03540098d4b043202dc077406b801600bc22d80af2b2201ac26c83b503fe06142b885ab0fd9017e70d80b71b6500a607d8229005e03540098029090a02bc10f822702ee002c0d480c90346048408281d910e2181c02f87ab0429048601780d5002603a62d385a105f10326a15802f0012004c2438473095603a418180c881f700bc06a80130052121400581a901f616f42e3942b02fd03ee113821f005e03540098029090a05dc00581a9285603ec0bf85a1024103ee24281770c4204d488c8127027a0bba014c229001606a4017942b0479002e06a8013005e010c0058229047a12140e680af063d002e005804701aa004c01780a30052121423f8473090e07040e68455178900a6023813901aa00340b1846a801b00bc081400b80860354009802f001647f40e6400b805e03540098043001647f40f6400b808e188401780d500260bac021800b040a12142d38d4b007203ec014400b808e06a4310802f01aa004c0a98043001a002c0c083ad0ac2033c0148163016a08f20b1c125031900a60218029005e18840b14181805e010c0bfc11d00fd058e27b8fb50ac6422a0a9c04700864c7c24281cd063e0eb4051845481ef19842e480f6827f21c415e41378ef213c2098c7790331048630280c081ef198444a40f3826208ca049c5a7012502c670b8d09016e36b204ec44b0902048427440658bfa101a029c543026d00ce2a18119027e00cc0a0402f80a600bc0a981bf01aa088c1128065033e07340c7818080cb00bc11282230442035402981f302f2054c0df846d009e1254213821480a700bc0bc8153037e18840f681d9044a035424a822104460674027c45d08d60d8a017c62102fe014c48b804f02a6078c0ef80d5045608bc24a865900ca0da47d7802f20f638f46a191531ee90196310817f032d014e310813d00ca188406a8053030e05fc9a9809c80cb18840bf80d5092a014c058818702a607b42a180230c0e04da029c02302a606fc310817f01aa125422e852d0a3650f40d481df02c6014c0d3818f00ca43640a04065a3d61b1403280f301ee11ac222832a834f188409ec5a70071014e0a981bf0c4205fc06a849508ba14ac009804f03c6089c02985a70aca41e483e865f20f5014e0a981bf0c4205fc06a849508ba14ac29682270356146c0c781ed033a11ac02982d7034604f20c7c52d0a364d4c0a0404f8602013c310817f01aa125400185650aae147429792f7026d013e310817f01aa12540c78002805f) (ReplayFast.packedGroup 6 0x402046c08d0201024e13f8100800f001c0494141800e050408040358202001c01a419d800e081209fc13f0201033e0808007019d066623781008143040400380a0832b001c0ca419790ea0402090c101000e04820a7c007029d042608080070211006e00d8100831f3954080418da8f604020c5c8610201061e2878100830b541408040e9800e03a408040d58202001c06a4117822e04020c0d475020105fe777810082fb30d408041779002040205fc101000e02fa0b9c965020105beb02810082c754bc08040bb8202001c05d4161800e4a3205cc101000e02e205ac0b5020102c60808007016102be00380af0201057e952810082bb4d9c0804151a4de04020a2c101000e4fd20a1c007257104f600390d88277428408041358c760402099c619020104c60039145020104be00384d6822b001c26a4111800e133a083c00717a504160038bd480c3001c03040ff800e132a07cc007099103be0038b0c81db001c25f40e7800e12f2072c4650201037e23d8100815311fc08040a5890e040204dc669020101de003844080ab19b408040158202001c00a848708fe2f4c00bc0070202045426d40158202001c00b8015063e4bdc235403b800e040422f8485063e1964a8b852b014d005e0808007002a121c23f927500aa2f4c080800708fe121c25f8485023a005c07e83ab132a2c3200bc007020211fc24384bf14be005c58693dd061600ea00bc007020211fc2438485063e0eb422f8399020e27ca00ac101000e11fc24384bf002a018400b84f915f6037c46c89f31cda2f543a28b0c802f040406981b500a900560038101090e11fc18f813d097e050c16b8543002a005c09789f3138a032203acd551a95016e03780c2807b0044175402181da07ec13b80f8803f001c40d40139aaa01e409a81f8800f000c08080210096007c0058013000e11ac2a283630861008608080550d7a05c40098007004211ac2a2845306c60b8c218852904620124023801f0352017a010c01f000e002c4a687348027007c009800b007a08bc02d40138026007c0038433129a03fc08d8055067e039c12a4013807a016c2298075007e08bc00f8013000e002c0d48d55004201e203ac01f0026001c080822f0016026a02fcd55027623da02dc16108a5012e3948054805308c4005401f820200a411f802503a6001c00f82e100be088411285a7129a04fc081401f800e007c11f802503a6040400980e5022200a4077807500ee0774025840b0cc61084314815d0289012e003801f047e00940e9810100260394014810500ea01dc11081310b4e036c1fc801f047e00940808029020a01d42358408805308fc01281d30202004c003821a803f08fc00f81d30049007e08084850026001c0cd8101090a001c170823f000e007c05281dd070204042428013044a0be42ae813306cd007e080848502be08940808013000e09a417c8603003d008602d80a880331b8411a872280270404003800302e205cc010801303c2012c0a8816f005210cc12a859d007e006403c415183c23552025cd550315004e0b980030202001c36f801300930c4c11e4013800e00840b8804b0a8a08c40a8804900161674840802902c6253485b801282a3046401e815105cd05ce11f81e1004905c62a880548097001c0ea823f0095058e003852d0861057e00382e082a70114008415182ae00420a2c65d0cb5017e32e805e811b197404640e7859e039a0a0c65d22ad00d632e8494801300d4004413f8cba159209ec65d0439007e32e801e819f1974067413786de0022050c65d014104ce32e828e8263197447e4129834a0022093c21300110496177800882431974435411f98e2002208dc3970011045632e941682270bec00441098cba1522082c65d03f903eeaec800881ef0d4400440ef8cba2192074c65d0a69038696b800881ab197428a40cba2ee0022064c32f001103060f38008817f197487f40bd85fe002205dc65d299902e632e9364816b197421240b18cba5302057c65d296102b6060800881570b3c7a5409185b20022041d109001101f6167883480d71c0c00440638e02002202cc1ab0011015e08f800880ab19741b440458666002200ec55128bd006600c877919ad004e05a87e500321de2003c007005e0154009821705f9004e003801d0046020c02a8453008a11ac086812b0022055428b85450026057c01781d32aa601e49d692688027001c0178013042e106a009c007005e123c009840d00ae04cc10b8531058a100c0318129045e0162031c17102e6168c09b40598cbe16247f8908920d637fa02bc48f02490156041805508a6008c00e85450072015c235810d025600440aa851700b202b405840598072108c2478007005e10340e48167007e016429380cb1eee36b47a48f85010a163488240598846001c3b6890909c2128c0e585670e521d9202bc007010600e418a824d08a6008c00e82e300ae057c01f813080af007424780550542015c6728e07016e360a02bc231045a1594765405580ae11ac0558007005e015c23582fd062a09341718453004600740f5848f00c601ac0af840900aa016404882390b7e4f0432d406b800e00bc02b846b05fa183c22f807d003a123c009866910861dcc22980d7081a01ac13d8b7905bd01ae031805708d60a8400e848f0aca08c41a14063800e))) (q (ReplayFast.packedGroup 6 0x43c34f8025011600ac37440258012005405486bd25ee11ac04382a1027200dc012951726b500ee0048015035202a40068493079a0d6c29b818d25f2027c274876f007a11ac0a640338012060c20b8268802b053c06a8000800f001c00a801709250056003800d036a0c12003c033029e06d400480330c1e037c006803b002a001ca2284a925ba204c41f805300ba172c02a405d8ad600341ad808b288a04740158b1880a7022c05a80a100b9001e00480150066053c30780df00ae00341c0802f000e12a496e880f014e1fa410884b4800f053c01785a7000e150c0458cad017d0056004803b0066053c06f805700a600bc224801480a7002401d800d288a12a41c1808b04f500ee004815301be00ec01ec035011100ee0a9846b001200cc00681530676015c01d814f075a036484f880d21d2032415080bd015e022c0898301012213d4adc809f007900ee004800d213e203c2ed80d7095a014c2544033801200cc03b8009006600ec01a843b213e204c41f800d019603641ad80731fde057c0c785b103d21f0c31f403b8012037c02b800d211a054406a803b06b500ce0048057011600cc0c3803a8067022c35e803280c715448178c8f017213c42d3859d01b501660a0819e8077018c06c81bb00b100ce07d8034804b05042a68034802b18840ce85a10b4e00e4112808b0125003600a846b001a00ec0378009028202a46a5889d1aa90036004803b028201bc27f8015021a11ac05480330df601d403580690a6e4ed48d68811247e483c05980250c72043c22d845909b213ac075851b001a43b4250402580120054235803b09fe00cc37d807500d601a429b91ad016602a49da8811247e20348d584e700de050402884470232043438e871906021334008939d2766009406e84a080d301a40194075801204d4221811703c901ae00484ab095e14dc8d6403380121c5c054803b028201ac00a803308d501ae0a780d501164232028c009015206b403a403b8012005423580a90e2e014403f80810a6e01ec2238923008a022c1e6803b02ee02b40b484b300d602cc08f407b801202a404084fd276a204c41f880d235601fc00a810d08d61c5c480806d031a023c04f811d00661bec0c5816b075a01ec00880a30212026c22e407b8602055403d4081801201fc00a846b0e2e020425580b30116124c01d8069008a02b40b4806b023d0206004816f092501fe0048051002a11ac08c80a90ede020404f807f09f612ac03681850fa101fe0c681990965017e03f802f07e90146046811d01fa0144004801508d602a438b808b09260eac29b84e912460112028c009002a11ac008802301fa04740468051023202a438b808b09260eac02f853709d2248c07b809d037228140788585034a2222046c009002a11ac08c80a90e2e01cc29f86f50056022c08e80fd00421bbc34f84ef0d5e1c2c42688572356062c8ef871b15620c0462a84aa80a3019c028407b8e361c743578639245d014600484930a6e1c5c04580a9023a03f41d5853b00a101de06a94fe80c3061c004405f87ea46dc0d28aac804b1afc2f1807a802b1c5c04580d28013002403b81010013002400b81b50af1002602f8015001211ac03080c1004a0c0c07795a70ede00d4118808d020500960638207004a022a060c00906720cfc077899502090186587800880bf002415f802b028d009697b8034803f018c0a48128801303b4052800902e2022c35e801f0a722ac4407919302c647040da40218dda1ba435e808a803f1a7c353801f00c2127c2819457275e1bb407181430049002600f80ed014a002434f86a700421ba403080e328ae0584081400981da029427e93a90bba03b405285392752203440791ab232647040b18057001203e402f80ff01c204bc37a8aab02e60c0408880d90166213c060405f955e017a004c01f0d82015c073819522be0024355813708d5017e065812e807b01947ea81308077053c1af40338236011401e402b8006022c00186d30056069400b9457005e00ec22281dd068a0124019846a8077069400186d300564ebca2b8047002e00bc0918023007606dc044402b80061b8c001801700be00ac3708171039e050401a8037075a13c409c803f2bf1017e00f801700060054015808b0dc20ac401b834f00ce11ac3e58763018a027c0d081dd088900ae00186e100be0054371801702e20694002802b052208240308cd700e6000410b948502da00fc13c81d680bf007c0d282b1002e00bc1c08015069e00ac3e3806100e647e200fc003034a1b8402f801f093a045407481a7056200dc033917a822b1a9c07680a90521007e02f80ed034a000c37086e30da603a40d381710046007a02fc05f0005007e24f854328ae4ebc071802f003e01c409082d680bf0294369808b02e2069455884fd101e20442ed920100be065424f9457275e038c06b802507fe0b2407c405f814a13f403981a714ba06d200fc01f0001009608a805f00da00940178d02824301cc0d293af02560484000401391ee004c0038ca88187011c01f80c2834f053c000410b802a040a048c09102160a546d141a58db2000a01bc141006d02d62d28130814f169c05a8145014d068e97b808a806f00d401783ad006d067e1d68034813718e404d41078b96065a080c10709fa00546fb82528097012c080417182e2) (q (ReplayFast.packedGroup 5 0x64000800300164bdc2b34003803200bc001800900020eb4045804b0d7a0474008845d021e0d8c0aa801c8023046400c815702b615cc0184003800202cc000801105d6046c00183ad000204640b284dd01ea13bc00880a308ba213c0108cb90d2e005c3734021875a000400880a308ba005c11280f2801310f4004401f8266002200dc0e5001100360068be0801f0034539400b8002002cad380b3075a02bc107800f08ba08bc079884f1971003e00080b3075a019405a8217015e002cad380a30156003a000c00900360064000808b000e000c10b81a908d6366c09c8f291d96026401b803f00f250ac02681b31db1006e00c80010116006c2358f2e803700240108007005e105c2358f1a800f00240a7813329fd00060048007029e04cc000400788d6073c00c8003006e153c1d6846b027200fc35e811d003a23dc9ad82c9239a001c0ba81790afa02d401c400780061af400c8037075a11ac09c803f023a007406680968007000c0d1801f0012006422f816703c6008c2e5846b1e3633ec20b80b71e5e02ec2ce8009000e003413d841700aa20ec42190e923be427c4fe814b2aba006a011c01f004311ac6cd401f875a022c36881930312008c32086590e6a08b4027401b963e015c0924019801202a4044800901524bdc0458102802f1964045401580660002006c009005600340398001002e0054054810302b2066c045820f042e04a4096818302da057404281bd004e21543c2883f222a4fec0af40158012172c00680a9021605f4009c01f0115003600480730002117c00681450026172c0be81270af1004e004802b00e6000400681310c02051402c803508ba027c0a0811d08be005c01b802100ce1a7c06292e7030100360048073000216742d28141023a00ac010400b823602cc295808301b201140b480d102f5001e004803b00e600540d480a9000e0034012803500160c1427d84ab0aa21af40368051096e033c08e8359067e004c0c881890032025403182bb03c9004e004800b0076001c01284ab096e0d640068305067e004401a8015035213ec0368051023a033c35e855100e602a4009804305d6036c263813f04625612005c009004a00d4003803b0df214fc0398015035202a409d84fd007a203c00d8197232618e42e5870b00161a7c02980cf02fe355404f811d01b656140fc833f011646da029c06700b50096004803b00e600540d480a9004a019c036806f09f604741d684fd020e017a012c00901520034012830525ee11ac04380590cb20a841b184c72c2e04fa012c009000e00ec37c853f00e602a409d84fd02fe203c00d8197013e464c31c85cb0e16) (ReplayFast.packedGroup 3 0x800502820064001802d241d001600081410032000c03780510352003a000c009000a18840008035000e02c400a40058016000401a8007000a1b64020800d00fa05b40ac826704150036009800a800b00340008035000e0d9c008800b01161af408e8171000200d4003820902b21b8400280c303ba23da006c00b01161af408e8171000200d40038009001a0d9c008804704120564370807100525214024401182da15540eb400d8db204f4020400b800200d400381028013007c0d34007814a006c0064003829e00d403040018002000c0d180068007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36406 : (runProg 6 (evenMask 217) (s36406,get4 s36406 0) p36406).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h26 h30 h64 h70 h76 h78 h87 h88 h90 h112 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36406 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,(R Z7697 u30 30),(R u1 Z3 1)⟩,⟨Z1102,(R Z5308 u126 126),Z1102,Z1102⟩,⟨(R u109 Z1918 109),(R Z5956 u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2713 113),(R (R Z7036 u64 64) u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R Z4236 u112 112),Z7819,(R (R Z193 u72 72) u76 76)⟩,⟨(R (R u26 Z1332 26) u30 30),Z5447,(R (R u26 Z1332 26) u30 30),(R (R u26 Z1332 26) u30 30)⟩,⟨Z2066,(R Z6498 u30 30),Z2066,Z2066⟩,⟨Z2877,Z7242,Z2877,Z2877⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4526,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1572,Z5672,Z1572,Z1572⟩,⟨(R u107 Z2270 107),Z6786,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3147 109),(R Z7356 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u26 Z900 26),(R (R Z4701 u112 112) u126 126),(R u26 Z900 26),(R u26 Z900 26)⟩,⟨Z1731,Z5767,Z1731,Z1731⟩,⟨(R u113 Z2519 113),(R (R Z6916 u64 64) u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3465,Z7479,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3773,(R Z7737 u30 30),(R u65 Z30 65)⟩,⟨(R u88 (R u87 Z1176 87) 88),Z5355,(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z1970,(R Z6074 u70 70),Z1970,Z1970⟩,⟨Z2759,Z7101,Z2759,Z2759⟩⟩,⟨⟨(R u8 Z302 8),(R Z4296 u112 112),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1395,Z5465,Z1395,Z1395⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6600 u30 30) u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u26 Z2953 26),(R Z7271 u64 64),(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨(R u109 Z657 109),Z4560,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u87 Z1603 87),(R Z5701 u112 112),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2320 109),Z6834,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3237,(R Z7385 u16 16),Z3237,Z3237⟩⟩,⟨⟨Z970,Z5199,Z970,Z970⟩,⟨Z1781,Z5790,Z1781,Z1781⟩,⟨(R u113 Z2551 113),(R (R Z6937 u30 30) u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3524,(R Z7531 u30 30),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R Z7768 u64 64),(R u65 Z64 65)⟩,⟨(R u88 (R u87 Z1232 87) 88),Z5374,(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,⟨Z2017,(R Z6230 u64 64),Z2017,Z2017⟩,⟨Z2815,Z7159,Z2815,Z2815⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4348,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u26 (R u12 Z1427 12) 26),(R Z5486 u126 126),(R u26 (R u12 Z1427 12) 26),(R u26 (R u12 Z1427 12) 26)⟩,⟨(R u43 Z2212 43),(R (R Z6722 u30 30) u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7301 u16 16),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z4602 u112 112),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1621,(R Z5723 u126 126),Z1621,Z1621⟩,⟨(R u109 Z2360 109),Z6861,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3318,(R Z7414 u30 30),Z3318,Z3318⟩⟩,⟨⟨Z1009,(R Z5220 u126 126),Z1009,Z1009⟩,⟨Z1852,(R Z5816 u126 126),Z1852,Z1852⟩,⟨(R u113 Z2613 113),(R Z6969 u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3608,(R Z7566 u64 64),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,(R Z7785 u30 30),(R u65 Z128 65)⟩,⟨(R Z1304 u90 90),Z5393,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2050,Z6312,Z2050,Z2050⟩,⟨Z2843,Z7191,Z2843,Z2843⟩⟩,⟨⟨(R u78 Z492 78),Z4488,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1499,Z5653,Z1499,Z1499⟩,⟨(R u107 Z2233 107),Z6758,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z3096 124),(R Z7325 u16 16),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z774,Z4658,Z774,Z774⟩,⟨(R u88 Z1662 88),(R Z5746 u112 112),(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R u49 Z2491 49),(R Z6886 u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3394,Z7451,Z3394,Z3394⟩⟩,⟨⟨(R u88 Z1034 88),Z5273,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1877,(R (R Z5845 u112 112) u126 126),Z1877,Z1877⟩,⟨(R u124 Z2662 124),(R (R Z7003 u30 30) u70 70),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3658,(R Z7603 u30 30),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R Z7701 u30 30),(R u1 Z18 1)⟩,⟨(R Z1120 u30 30),Z5317,(R Z1120 u30 30),(R Z1120 u30 30)⟩,⟨(R u109 Z1931 109),(R Z5994 u30 30),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2725 113),(R (R Z7059 u16 16) u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4248 u126 126),(R Z7831 u64 64),(R u1 Z206 1)⟩,⟨Z1362,(R Z5452 u126 126),Z1362,Z1362⟩,⟨Z2076,(R Z6530 u64 64),Z2076,Z2076⟩,⟨(R u88 Z2882 88),(R Z7248 u30 30),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4534 u112 112),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1578,Z5679,Z1578,Z1578⟩,⟨(R u45 Z2300 45),(R Z6792 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3163,(R (R Z7361 u16 16) u64 64),Z3163,Z3163⟩⟩,⟨⟨(R Z931 u90 90),(R Z4706 u112 112),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1756,(R Z5772 u126 126),Z1756,Z1756⟩,⟨(R u49 Z2523 49),(R (R Z6921 u16 16) u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3491,(R Z7485 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3795,(R Z7747 u64 64),Z35⟩,⟨(R u88 (R u87 Z1180 87) 88),(R Z5361 u126 126),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z1981,(R Z6094 u70 70),Z1981,Z1981⟩,⟨Z2776,(R Z7128 u30 30),Z2776,Z2776⟩⟩,⟨⟨Z341,Z4322,Z341,Z341⟩,⟨Z1409,Z5469,Z1409,Z1409⟩,⟨Z2175,Z6658,Z2175,Z2175⟩,⟨(R u124 Z2975 124),(R Z7286 u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4570 u112 112),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u87 Z1607 87),Z5708,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2324 109),Z6842,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3246,(R (R Z7391 u16 16) u64 64),Z3246,Z3246⟩⟩,⟨⟨Z982,(R Z5203 u112 112),Z982,Z982⟩,⟨(R u43 Z1792 43),(R Z5797 u112 112),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2555 113),(R Z6942 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3559,(R Z7535 u30 30),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R Z7772 u30 30),(R u65 Z71 65)⟩,⟨(R u88 Z1240 88),Z5378,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2022,(R Z6236 u16 16),Z2022,Z2022⟩,⟨Z2819,(R Z7169 u64 64),Z2819,Z2819⟩⟩,⟨⟨Z406,Z4356,Z406,Z406⟩,⟨(R u124 Z1448 124),(R Z5492 u126 126),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u43 Z2217 43),(R (R Z6730 u64 64) u70 70),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u107 Z3044 107),(R Z7305 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z747 u16 16),Z4620,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5730 u126 126),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6869,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3323,(R Z7422 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u88 Z1020 88),Z5254,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1859,(R Z5823 u112 112),Z1859,Z1859⟩,⟨Z2626,(R Z6988 u70 70),Z2626,Z2626⟩,⟨Z3616,(R Z7587 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),(R Z3955 u112 112),(R Z7789 u30 30),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u26 Z1310 26),(R Z5403 u112 112),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2054,(R Z6348 u64 64),Z2054,Z2054⟩,⟨(R (R Z2864 u24 24) u64 64),Z7196,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R Z4495 u112 112),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1510,(R Z5658 u112 112),Z1510,Z1510⟩,⟨(R u107 Z2237 107),(R Z6768 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z3100 124),(R Z7330 u16 16),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R (R (R Z828 u72 72) u76 76) u112 112),Z4672,(R (R (R Z828 u72 72) u76 76) u112 112),(R (R (R Z828 u72 72) u76 76) u112 112)⟩,⟨(R u88 Z1666 88),Z5753,(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨(R u113 Z2506 113),(R (R Z6892 u30 30) u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3401,(R Z7455 u30 30),Z3401,Z3401⟩⟩,⟨⟨(R Z1064 u23 23),(R Z5280 u112 112),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1881,(R Z5852 u126 126),Z1881,Z1881⟩,⟨(R u124 Z2669 124),(R (R Z7007 u30 30) u70 70),(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3672,(R Z7622 u64 64),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R Z7722 u64 64),(R u65 Z22 65)⟩,⟨Z1126,Z5321,Z1126,Z1126⟩,⟨Z1955,Z6014,Z1955,Z1955⟩,⟨Z2736,Z7072,Z2736,Z2736⟩⟩,⟨⟨(R u65 Z239 65),Z4270,(R Z7842 u64 64),(R u65 Z239 65)⟩,⟨Z1382,Z5456,Z1382,Z1382⟩,⟨(R Z2096 u112 112),Z6554,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2887,(R Z7256 u64 64),Z2887,Z2887⟩⟩,⟨⟨(R u45 Z634 45),Z4540,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1585,(R Z5688 u112 112),Z1585,Z1585⟩,⟨(R u45 Z2310 45),Z6803,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7368 u16 16) u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z936,Z4717,Z936,Z936⟩,⟨Z1771,(R Z5777 u126 126),Z1771,Z1771⟩,⟨(R u49 Z2527 49),(R (R Z6926 u16 16) u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3500,(R Z7492 u30 30),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3813,Z7757,(R u1 Z39 1)⟩,⟨(R u88 (R u87 Z1184 87) 88),Z5365,(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨(R Z1991 u70 70),(R Z6166 u64 64),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2783,(R Z7139 u30 30),Z2783,Z2783⟩⟩,⟨⟨(R u87 Z345 87),Z4329,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1413,Z5474,Z1413,Z1413⟩,⟨Z2195,Z6694,Z2195,Z2195⟩,⟨(R u43 Z3011 43),(R Z7292 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u78 Z709 78),(R Z4582 u126 126),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1611,(R Z5712 u112 112),Z1611,Z1611⟩,⟨(R u109 Z2328 109),(R Z6849 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3261,(R (R Z7397 u16 16) u64 64),Z3261,Z3261⟩⟩,⟨⟨Z992,Z5211,Z992,Z992⟩,⟨(R u107 Z1819 107),Z5803,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2576 49),(R (R Z6950 u30 30) u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3569,(R Z7551 u64 64),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R Z7777 u30 30),(R u1 Z91 1)⟩,⟨(R u26 Z1255 26),Z5384,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2038,(R Z6270 u16 16),Z2038,Z2038⟩,⟨(R u87 Z2823 87),(R Z7177 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u65 Z446 65),Z4366,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1477,(R Z5497 u126 126),Z1477,Z1477⟩,⟨(R u43 Z2224 43),Z6738,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z3083 124),(R Z7310 u16 16),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z752,(R Z4630 u112 112),Z752,Z752⟩,⟨(R u88 Z1653 88),Z5734,(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6873 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3328,Z7438,Z3328,Z3328⟩⟩,⟨⟨(R u88 Z1026 88),(R Z5263 u112 112),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1866,(R Z5828 u112 112),Z1866,Z1866⟩,⟨Z2647,(R Z6995 u70 70),Z2647,Z2647⟩,⟨Z3620,Z7593,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4212,(R (R Z7793 u30 30) u64 64),(R u8 Z160 8)⟩,⟨(R u26 Z1317 26),(R Z5408 u112 112),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u8 Z2058 8),Z6410,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2868,Z7210,Z2868,Z2868⟩⟩,⟨⟨(R u107 Z554 107),Z4510,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1516,Z5663,Z1516,Z1516⟩,⟨(R u107 Z2241 107),(R Z6772 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z3104 124),(R Z7345 u16 16),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4676 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1670,Z5757,Z1670,Z1670⟩,⟨(R u113 Z2510 113),(R Z6898 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3436,(R Z7459 u30 30),Z3436,Z3436⟩⟩,⟨⟨(R u87 Z1070 87),Z5286,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1885,(R Z5858 u126 126),Z1885,Z1885⟩,⟨(R u124 Z2674 124),(R Z7022 u70 70),(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3679,(R Z7631 u64 64),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,(R Z7733 u30 30),(R u65 Z26 65)⟩,⟨(R u88 Z1136 88),Z5326,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1964,(R Z6046 u70 70),Z1964,Z1964⟩,⟨Z2750,(R Z7086 u30 30),Z2750,Z2750⟩⟩,⟨⟨(R u8 Z260 8),Z4280,(R Z7851 u64 64),(R u8 Z260 8)⟩,⟨Z1389,Z5460,Z1389,Z1389⟩,⟨(R (R Z2101 u72 72) u112 112),(R Z6586 u30 30),(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨(R u113 Z2934 113),(R Z7260 u30 30),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4552,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1599,Z5694,Z1599,Z1599⟩,⟨(R u109 Z2314 109),Z6812,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3232 u64 64),(R Z7379 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z960,(R Z4732 u126 126),Z960,Z960⟩,⟨Z1775,(R Z5782 u112 112),Z1775,Z1775⟩,⟨(R u49 Z2531 49),(R (R Z6930 u16 16) u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3510,(R Z7522 u30 30),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3825,Z7763,(R u1 Z43 1)⟩,⟨(R u87 Z1200 87),Z5369,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R Z1995 u70 70),Z6206,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2787,(R (R Z7144 u30 30) u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z357 8),Z4336,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u12 Z1419 12),(R Z5479 u126 126),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2203,(R (R Z6715 u16 16) u70 70),Z2203,Z2203⟩,⟨(R u43 Z3019 43),(R Z7297 u16 16),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u78 (R Z718 u70 70) 78),Z4592,(R u78 (R Z718 u70 70) 78),(R u78 (R Z718 u70 70) 78)⟩,⟨(R u87 Z1615 87),Z5718,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 Z2332 45),(R Z6853 u30 30),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3297 124),Z7408,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z999,Z5215,Z999,Z999⟩,⟨Z1833,(R (R Z5809 u112 112) u126 126),Z1833,Z1833⟩,⟨(R u113 Z2603 113),(R Z6961 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3579,Z7558,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,(R (R Z7781 u30 30) u64 64),(R u65 Z117 65)⟩,⟨Z1296,Z5389,Z1296,Z1296⟩,⟨Z2046,(R (R Z6292 u16 16) u64 64),Z2046,Z2046⟩,⟨(R u87 Z2833 87),(R Z7184 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u26 (R u12 Z462 12) 26),Z4476,(R u26 (R u12 Z462 12) 26),(R u26 (R u12 Z462 12) 26)⟩,⟨Z1493,(R Z5502 u112 112),Z1493,Z1493⟩,⟨(R u107 Z2228 107),(R Z6747 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 Z3091 124),(R (R Z7319 u16 16) u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z761,Z4648,Z761,Z761⟩,⟨Z1658,Z5739,Z1658,Z1658⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6880 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3378,(R Z7444 u30 30),Z3378,Z3378⟩⟩,⟨⟨Z1030,Z5268,Z1030,Z1030⟩,⟨Z1873,Z5839,Z1873,Z1873⟩,⟨(R Z2652 u60 60),(R Z6999 u70 70),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3639,(R Z7599 u30 30),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4224,(R Z7811 u64 64),(R (R Z188 u72 72) u76 76)⟩,⟨(R u26 Z1327 26),Z5443,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u8 Z2062 8),Z6442,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u88 Z2873 88),Z7223,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R Z559 u76 76),Z4517,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u78 Z1548 78),(R Z5667 u112 112),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z6777 u16 16),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u45 Z3115 45),(R (R Z7352 u16 16) u64 64),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4693 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5762,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2515 113),(R Z6904 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3460,Z7474,Z3460,Z3460⟩⟩,⟨⟨(R u87 Z1083 87),Z5299,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1889,(R Z5865 u112 112),Z1889,Z1889⟩,⟨(R u49 Z2688 49),(R (R Z7030 u64 64) u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3688,Z7691,Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,(R Z7698 u30 30),(R u1 Z4 1)⟩,⟨Z1105,Z5309,Z1105,Z1105⟩,⟨(R u109 Z1924 109),Z5962,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2714 113),Z7043,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4238,(R Z7822 u64 64),(R u1 Z195 1)⟩,⟨(R (R u26 Z1333 26) u30 30),Z5448,(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨(R u8 Z2067 8),Z6510,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u88 Z2879 88),Z7244,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4528,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1573,(R Z5675 u112 112),Z1573,Z1573⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6787,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u109 Z3150 109),(R Z7357 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u26 Z901 26),(R (R Z4702 u112 112) u126 126),(R u26 Z901 26),(R u26 Z901 26)⟩,⟨Z1742,Z5768,Z1742,Z1742⟩,⟨(R u113 Z2520 113),(R (R Z6917 u16 16) u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3467,Z7480,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3774,(R Z7738 u30 30),(R u65 Z31 65)⟩,⟨(R u88 (R u87 Z1177 87) 88),Z5357,(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z1972,(R Z6078 u70 70),Z1972,Z1972⟩,⟨Z2763,(R Z7106 u64 64),Z2763,Z2763⟩⟩,⟨⟨(R u8 Z309 8),Z4300,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1400,Z5466,Z1400,Z1400⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6630,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u26 Z2956 26),Z7276,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u109 Z659 109),Z4564,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1604,(R Z5703 u126 126),Z1604,Z1604⟩,⟨(R u109 Z2321 109),(R Z6838 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3238,(R Z7386 u16 16),Z3238,Z3238⟩⟩,⟨⟨(R u87 Z979 87),Z5200,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1782,(R Z5791 u112 112),Z1782,Z1782⟩,⟨(R u113 Z2552 113),(R Z6939 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3525,(R Z7532 u30 30),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3831,(R Z7769 u30 30),(R u65 Z65 65)⟩,⟨(R u88 (R u87 Z1234 87) 88),Z5375,(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨Z2018,(R Z6232 u64 64),Z2018,Z2018⟩,⟨Z2816,Z7160,Z2816,Z2816⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R Z4350 u112 112),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨(R u12 Z1430 12),Z5487,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u43 Z2213 43),(R Z6723 u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3037 107),(R Z7302 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u78 (R Z723 u70 70) 78),(R Z4604 u112 112),(R u78 (R Z723 u70 70) 78),(R u78 (R Z723 u70 70) 78)⟩,⟨Z1625,Z5724,Z1625,Z1625⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6862 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3319,Z7417,Z3319,Z3319⟩⟩,⟨⟨(R Z1015 u24 24),Z5221,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1853,Z5817,Z1853,Z1853⟩,⟨(R u113 Z2614 113),(R (R Z6970 u64 64) u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3613,Z7578,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3884,(R (R Z7786 u30 30) u64 64),(R u65 Z130 65)⟩,⟨(R Z1305 u90 90),Z5397,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2051,(R Z6314 u30 30),Z2051,Z2051⟩,⟨Z2846,Z7192,Z2846,Z2846⟩⟩,⟨⟨(R u78 Z503 78),Z4492,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1500,Z5654,Z1500,Z1500⟩,⟨(R u107 Z2234 107),(R Z6763 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z3097 124),(R Z7326 u16 16),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z775,Z4660,Z775,Z775⟩,⟨Z1663,(R Z5748 u126 126),Z1663,Z1663⟩,⟨(R u49 Z2495 49),(R Z6887 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3395,(R Z7452 u64 64),Z3395,Z3395⟩⟩,⟨⟨Z1039,Z5276,Z1039,Z1039⟩,⟨Z1878,(R Z5846 u112 112),Z1878,Z1878⟩,⟨(R u124 Z2663 124),(R (R Z7004 u30 30) u70 70),(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3660,(R (R Z7604 u30 30) u64 64),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R Z7703 u30 30),(R u65 Z19 65)⟩,⟨(R u88 Z1122 88),Z5318,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1939,(R Z5996 u30 30),Z1939,Z1939⟩,⟨(R u113 Z2726 113),(R Z7062 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4252,(R Z7836 u64 64),(R u65 Z232 65)⟩,⟨Z1365,Z5453,Z1365,Z1365⟩,⟨Z2078,(R Z6532 u64 64),Z2078,Z2078⟩,⟨(R u88 Z2884 88),Z7251,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z618,(R Z4535 u112 112),Z618,Z618⟩,⟨Z1579,Z5681,Z1579,Z1579⟩,⟨(R u45 Z2301 45),Z6795,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3179 u64 64),(R (R Z7362 u16 16) u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z932,(R Z4708 u112 112),Z932,Z932⟩,⟨Z1768,Z5773,Z1768,Z1768⟩,⟨(R u49 Z2524 49),(R (R Z6922 u16 16) u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3495,(R Z7487 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3799,Z7750,(R u1 Z36 1)⟩,⟨(R u88 (R u87 Z1181 87) 88),Z5362,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z1983,(R (R Z6098 u64 64) u70 70),Z1983,Z1983⟩,⟨Z2779,Z7133,Z2779,Z2779⟩⟩,⟨⟨(R u87 Z342 87),Z4324,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1410,(R Z5471 u126 126),Z1410,Z1410⟩,⟨Z2176,Z6666,Z2176,Z2176⟩,⟨(R u124 Z2986 124),Z7288,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4572 u112 112),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1608,Z5709,Z1608,Z1608⟩,⟨(R u109 Z2325 109),Z6844,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3252,(R Z7392 u16 16),Z3252,Z3252⟩⟩,⟨⟨Z986,(R Z5206 u126 126),Z986,Z986⟩,⟨(R u43 Z1801 43),Z5798,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2556 113),(R Z6944 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3563,(R Z7536 u30 30),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3868,(R Z7774 u30 30),(R Z87 u70 70)⟩,⟨(R u88 Z1245 88),(R Z5380 u126 126),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2029,(R Z6242 u16 16),Z2029,Z2029⟩,⟨(R u87 Z2820 87),(R Z7171 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z429,(R Z4362 u126 126),Z429,Z429⟩,⟨(R u124 Z1457 124),Z5493,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u43 Z2221 43),(R Z6732 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u107 Z3045 107),(R (R Z7306 u16 16) u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z748 u16 16),Z4624,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),Z5731,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6870,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3324,Z7434,Z3324,Z3324⟩⟩,⟨⟨(R u88 Z1021 88),Z5257,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1862,Z5824,Z1862,Z1862⟩,⟨Z2628,(R (R Z6991 u64 64) u70 70),Z2628,Z2628⟩,⟨Z3617,(R Z7588 u30 30),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z4190,(R (R Z7790 u30 30) u64 64),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u26 Z1311 26),Z5404,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2055,Z6350,Z2055,Z2055⟩,⟨(R (R Z2865 u24 24) u64 64),Z7198,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R Z4496 u112 112),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1513,Z5659,Z1513,Z1513⟩,⟨(R u107 Z2238 107),(R Z6769 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z3101 124),(R (R Z7331 u16 16) u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z830,(R Z4673 u112 112),Z830,Z830⟩,⟨Z1667,Z5754,Z1667,Z1667⟩,⟨(R u113 Z2507 113),(R Z6893 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3432,(R Z7456 u30 30),Z3432,Z3432⟩⟩,⟨⟨(R Z1065 u23 23),Z5281,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1882,(R Z5853 u112 112),Z1882,Z1882⟩,⟨(R u124 Z2671 124),(R (R (R Z7008 u30 30) u64 64) u70 70),(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3674,(R Z7626 u64 64),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,Z7728,(R u65 Z23 65)⟩,⟨Z1130,(R Z5322 u112 112),Z1130,Z1130⟩,⟨Z1956,(R Z6026 u64 64),Z1956,Z1956⟩,⟨Z2742,(R Z7073 u30 30),Z2742,Z2742⟩⟩,⟨⟨(R Z244 u70 70),Z4272,(R Z7845 u64 64),(R Z244 u70 70)⟩,⟨Z1383,Z5457,Z1383,Z1383⟩,⟨(R (R Z2097 u72 72) u112 112),Z6562,(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨Z2893,(R Z7257 u30 30),Z2893,Z2893⟩⟩,⟨⟨(R u45 Z637 45),(R Z4546 u126 126),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1588,Z5689,Z1588,Z1588⟩,⟨(R u45 Z2311 45),(R Z6805 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3183 u30 30),(R (R (R Z7369 u16 16) u30 30) u64 64),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R Z957 u23 23),Z4718,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1772,Z5778,Z1772,Z1772⟩,⟨(R u49 Z2528 49),(R (R Z6927 u16 16) u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3501,(R Z7500 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3816,(R Z7758 u64 64),(R u1 Z40 1)⟩,⟨(R u87 Z1186 87),Z5366,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z1992 u70 70),(R Z6170 u16 16),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R Z2784 u126 126),(R Z7140 u30 30),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u87 Z346 87),Z4330,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u26 Z1414 26),Z5475,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2197,(R Z6698 u64 64),Z2197,Z2197⟩,⟨(R u43 Z3015 43),(R Z7293 u16 16),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u78 Z710 78),(R Z4584 u126 126),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u87 Z1612 87),Z5713,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨Z2329,(R Z6850 u30 30),Z2329,Z2329⟩,⟨Z3262,Z7398,Z3262,Z3262⟩⟩,⟨⟨Z993,Z5212,Z993,Z993⟩,⟨(R u107 Z1827 107),(R Z5805 u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2579 49),(R Z6953 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3572,Z7552,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3876,(R Z7778 u30 30),(R u1 Z100 1)⟩,⟨Z1280,(R Z5385 u112 112),Z1280,Z1280⟩,⟨Z2041,(R Z6272 u16 16),Z2041,Z2041⟩,⟨(R u87 Z2828 87),(R Z7178 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u65 Z449 65),Z4368,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1487 u30 30),Z5498,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u43 Z2225 43),(R Z6739 u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z3085 124),(R Z7314 u16 16),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z755,(R Z4632 u112 112),Z755,Z755⟩,⟨Z1655,(R Z5736 u126 126),Z1655,Z1655⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6874,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3339,Z7440,Z3339,Z3339⟩⟩,⟨⟨(R u88 Z1027 88),Z5264,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1867,(R (R Z5830 u112 112) u126 126),Z1867,Z1867⟩,⟨(R Z2649 u60 60),(R Z6996 u70 70),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3632,(R Z7596 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4214,(R (R Z7795 u30 30) u64 64),(R u12 Z161 12)⟩,⟨(R u26 Z1321 26),(R (R Z5410 u112 112) u126 126),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u8 Z2059 8),(R Z6414 u30 30),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2869,(R Z7214 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u107 Z556 107),Z4512,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1517,Z5664,Z1517,Z1517⟩,⟨Z2242,(R Z6773 u16 16),Z2242,Z2242⟩,⟨Z3105,(R Z7347 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4680,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u88 Z1671 88),(R Z5759 u126 126),(R u88 Z1671 88),(R u88 Z1671 88)⟩,⟨(R u113 Z2511 113),(R (R Z6900 u64 64) u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3437,(R (R Z7460 u30 30) u64 64),Z3437,Z3437⟩⟩,⟨⟨(R u87 Z1071 87),(R Z5287 u112 112),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1886,Z5859,Z1886,Z1886⟩,⟨Z2677,(R Z7023 u70 70),Z2677,Z2677⟩,⟨Z3680,(R Z7632 u64 64),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3765,(R Z7734 u30 30),(R u65 Z27 65)⟩,⟨Z1139,Z5352,Z1139,Z1139⟩,⟨Z1965,(R Z6058 u70 70),Z1965,Z1965⟩,⟨Z2751,Z7089,Z2751,Z2751⟩⟩,⟨⟨(R u8 Z263 8),Z4284,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1390,(R Z5462 u126 126),Z1390,Z1390⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6588 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2937 113),(R Z7261 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4554,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u87 Z1600 87),(R Z5696 u126 126),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2315 109),(R Z6817 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3234 u64 64),(R (R Z7382 u16 16) u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z962 u23 23),Z5193,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1778,(R Z5784 u126 126),Z1778,Z1778⟩,⟨(R u49 Z2532 49),(R (R (R Z6931 u16 16) u64 64) u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3517,Z7525,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3826,Z7764,(R u1 Z44 1)⟩,⟨(R u88 (R u87 Z1228 87) 88),(R Z5371 u126 126),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨Z1996,Z6210,Z1996,Z1996⟩,⟨Z2795,Z7146,Z2795,Z2795⟩⟩,⟨⟨(R u8 Z360 8),Z4340,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u12 Z1421 12),Z5480,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2204,(R Z6716 u70 70),Z2204,Z2204⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7298 u16 16) u30 30),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),Z4594,(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨(R u87 Z1616 87),Z5719,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 Z2334 45),(R Z6854 u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3299,(R Z7410 u64 64),Z3299,Z3299⟩⟩,⟨⟨Z1003,Z5216,Z1003,Z1003⟩,⟨Z1837,(R Z5810 u112 112),Z1837,Z1837⟩,⟨(R u113 Z2604 113),(R (R Z6962 u30 30) u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3589,(R Z7560 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,(R Z7782 u30 30),(R u65 Z118 65)⟩,⟨Z1299,Z5390,Z1299,Z1299⟩,⟨Z2047,Z6298,Z2047,Z2047⟩,⟨Z2834,(R Z7186 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R u26 Z469 26),Z4480,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1494,(R Z5504 u126 126),Z1494,Z1494⟩,⟨(R u107 Z2229 107),(R Z6748 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 Z3093 124),(R Z7321 u16 16),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z767,Z4652,Z767,Z767⟩,⟨(R u88 Z1659 88),Z5742,(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6882 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3380,Z7445,Z3380,Z3380⟩⟩,⟨⟨Z1031,Z5269,Z1031,Z1031⟩,⟨Z1874,(R Z5841 u126 126),Z1874,Z1874⟩,⟨(R Z2653 u60 60),(R (R Z7000 u64 64) u70 70),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3641,(R Z7600 u30 30),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4228,(R Z7814 u64 64),(R (R Z189 u72 72) u76 76)⟩,⟨(R (R u26 Z1328 26) u30 30),Z5444,(R (R u26 Z1328 26) u30 30),(R (R u26 Z1328 26) u30 30)⟩,⟨Z2063,(R Z6446 u64 64),Z2063,Z2063⟩,⟨Z2874,(R Z7226 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u12 Z573 12),Z4519,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u78 Z1553 78),Z5668,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u43 Z2247 43),(R (R Z6778 u16 16) u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u45 Z3121 45),(R (R Z7353 u16 16) u30 30),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4694 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5763 u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2516 113),(R Z6907 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3462,Z7475,Z3462,Z3462⟩⟩,⟨⟨Z1093,(R Z5303 u112 112),Z1093,Z1093⟩,⟨Z1890,(R (R Z5868 u112 112) u126 126),Z1890,Z1890⟩,⟨(R u49 Z2694 49),(R Z7032 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3708,Z7693,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3722,(R Z7699 u30 30),(R u1 Z8 1)⟩,⟨Z1114,Z5315,Z1114,Z1114⟩,⟨(R u109 Z1925 109),(R Z5965 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2718 113),(R Z7052 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4240,Z7828,(R u1 Z200 1)⟩,⟨Z1360,(R Z5449 u112 112),Z1360,Z1360⟩,⟨(R u8 Z2068 8),Z6518,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2880,Z7246,Z2880,Z2880⟩⟩,⟨⟨(R u12 Z589 12),Z4532,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨Z1575,Z5676,Z1575,Z1575⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6789,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u109 Z3151 109),(R Z7358 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z906,(R (R Z4703 u112 112) u126 126),Z906,Z906⟩,⟨Z1754,(R Z5769 u112 112),Z1754,Z1754⟩,⟨(R u113 Z2521 113),(R (R Z6918 u16 16) u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3488,(R Z7482 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3793,(R Z7739 u30 30),(R u65 Z32 65)⟩,⟨(R u88 (R u87 Z1178 87) 88),(R Z5358 u112 112),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z1975,(R Z6082 u70 70),Z1975,Z1975⟩,⟨Z2770,Z7118,Z2770,Z2770⟩⟩,⟨⟨(R Z326 u23 23),(R Z4308 u126 126),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1407,Z5467,Z1407,Z1407⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6638,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u26 Z2964 26),Z7281,(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨(R u109 Z660 109),Z4566,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1605,Z5704,Z1605,Z1605⟩,⟨(R u109 Z2322 109),(R Z6839 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3239,(R (R Z7387 u16 16) u64 64),Z3239,Z3239⟩⟩,⟨⟨(R u87 Z980 87),Z5201,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1784,Z5792,Z1784,Z1784⟩,⟨(R u113 Z2553 113),(R Z6940 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3528,(R Z7533 u30 30),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R Z7770 u30 30),(R u65 Z69 65)⟩,⟨(R u88 (R u87 Z1236 87) 88),Z5376,(R u88 (R u87 Z1236 87) 88),(R u88 (R u87 Z1236 87) 88)⟩,⟨Z2020,(R Z6233 u16 16),Z2020,Z2020⟩,⟨(R u87 Z2817 87),(R Z7162 u64 64),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R Z4352 u112 112),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1444,Z5488,Z1444,Z1444⟩,⟨(R u43 Z2214 43),(R Z6724 u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3041 107),(R Z7303 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z724,Z4608,Z724,Z724⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),Z5726,(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6863,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3321,Z7418,Z3321,Z3321⟩⟩,⟨⟨(R u88 Z1016 88),Z5247,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1856,(R Z5818 u112 112),Z1856,Z1856⟩,⟨(R u113 Z2616 113),(R Z6982 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3614,(R Z7579 u30 30),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z139,Z3885,(R Z7787 u30 30),Z139⟩,⟨Z1306,(R Z5398 u112 112),Z1306,Z1306⟩,⟨Z2052,Z6342,Z2052,Z2052⟩,⟨Z2852,(R Z7193 u30 30),Z2852,Z2852⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4493 u112 112),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1501,Z5655,Z1501,Z1501⟩,⟨(R u107 Z2235 107),(R Z6764 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z3098 124),(R Z7327 u16 16),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z776,(R Z4666 u126 126),Z776,Z776⟩,⟨Z1664,Z5749,Z1664,Z1664⟩,⟨(R u49 Z2500 49),(R Z6888 u70 70),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3397,(R Z7453 u30 30),Z3397,Z3397⟩⟩,⟨⟨Z1042,Z5277,Z1042,Z1042⟩,⟨Z1879,(R Z5848 u126 126),Z1879,Z1879⟩,⟨(R u124 Z2665 124),(R (R Z7005 u30 30) u70 70),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3665,(R Z7617 u64 64),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R (R Z7704 u30 30) u64 64),(R u65 Z20 65)⟩,⟨(R u88 Z1123 88),Z5319,(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1943,Z6006,Z1943,Z1943⟩,⟨Z2731,(R Z7064 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z233 65),Z4254,(R Z7839 u64 64),(R u65 Z233 65)⟩,⟨Z1371,Z5454,Z1371,Z1371⟩,⟨Z2081,(R Z6534 u30 30),Z2081,Z2081⟩,⟨(R u88 Z2885 88),Z7253,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4536 u112 112),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1582,(R Z5682 u112 112),Z1582,Z1582⟩,⟨(R u45 Z2306 45),(R Z6797 u30 30),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7364 u16 16) u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z933 u90 90),(R Z4714 u126 126),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1769,(R Z5774 u112 112),Z1769,Z1769⟩,⟨(R u49 Z2525 49),(R (R (R Z6923 u16 16) u30 30) u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3496,(R Z7488 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3800,Z7754,(R u1 Z37 1)⟩,⟨(R u88 (R u87 Z1182 87) 88),Z5363,(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z1986,(R (R Z6100 u64 64) u70 70),Z1986,Z1986⟩,⟨(R Z2781 u126 126),(R Z7136 u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u87 Z343 87),Z4326,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1411,Z5472,Z1411,Z1411⟩,⟨Z2177,(R Z6672 u64 64),Z2177,Z2177⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7289 u64 64),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u78 Z700 78),Z4574,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u87 Z1609 87),Z5710,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2326 109),(R Z6847 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3258,(R Z7393 u16 16),Z3258,Z3258⟩⟩,⟨⟨Z989,Z5207,Z989,Z989⟩,⟨(R u107 Z1815 107),(R Z5800 u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2557 113),(R (R Z6945 u64 64) u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3564,(R (R Z7538 u30 30) u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z88,Z3873,(R (R Z7775 u30 30) u64 64),Z88⟩,⟨(R u88 (R Z1253 u72 72) 88),Z5381,(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,⟨Z2032,(R Z6250 u16 16),Z2032,Z2032⟩,⟨Z2821,(R Z7173 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z434 65),(R Z4364 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1460 u76 76) u90 90),(R Z5494 u112 112),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u43 Z2222 43),Z6733,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z3079 124),(R Z7307 u16 16),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z749 u16 16),Z4626,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5732,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6871,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3325,(R Z7435 u30 30),Z3325,Z3325⟩⟩,⟨⟨(R u88 Z1022 88),Z5258,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1863,(R Z5826 u126 126),Z1863,Z1863⟩,⟨Z2640,(R (R Z6992 u30 30) u70 70),Z2640,Z2640⟩,⟨Z3618,Z7590,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z4196,(R Z7791 u30 30),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u26 Z1315 26),(R Z5406 u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u8 Z2056 8),Z6386,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7200,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4506 u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1514,(R Z5661 u126 126),Z1514,Z1514⟩,⟨(R u107 Z2239 107),(R (R Z6770 u16 16) u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z3102 124),(R Z7343 u16 16),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4674 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u88 Z1668 88),Z5755,(R u88 Z1668 88),(R u88 Z1668 88)⟩,⟨(R u113 Z2508 113),(R Z6895 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3433,(R Z7457 u30 30),Z3433,Z3433⟩⟩,⟨⟨Z1067,(R Z5283 u126 126),Z1067,Z1067⟩,⟨Z1883,(R (R Z5855 u112 112) u126 126),Z1883,Z1883⟩,⟨(R u124 Z2672 124),(R Z7010 u70 70),(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3675,Z7628,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R Z7729 u64 64),(R u65 Z24 65)⟩,⟨(R u88 Z1132 88),Z5323,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1959,(R Z6028 u64 64),Z1959,Z1959⟩,⟨Z2748,Z7078,Z2748,Z2748⟩⟩,⟨⟨(R u8 Z250 8),Z4274,(R Z7847 u64 64),(R u8 Z250 8)⟩,⟨Z1387,Z5458,Z1387,Z1387⟩,⟨(R (R Z2099 u72 72) u112 112),(R Z6568 u64 64),(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨(R u49 Z2902 49),(R Z7258 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u45 Z638 45),(R Z4548 u126 126),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1591,(R Z5691 u126 126),Z1591,Z1591⟩,⟨(R u45 Z2312 45),Z6808,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7375 u16 16),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R Z958 u23 23),Z4719,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1773,(R Z5779 u112 112),Z1773,Z1773⟩,⟨(R u49 Z2529 49),(R (R Z6928 u16 16) u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3505,Z7517,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3817,Z7759,(R u1 Z41 1)⟩,⟨(R u87 Z1190 87),Z5367,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z1993 u70 70),Z6182,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2785 u126 126),(R Z7141 u30 30),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z348 u72 72),Z4331,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u26 (R u12 Z1416 12) 26),(R Z5476 u112 112),(R u26 (R u12 Z1416 12) 26),(R u26 (R u12 Z1416 12) 26)⟩,⟨Z2201,(R Z6710 u64 64),Z2201,Z2201⟩,⟨(R u43 Z3016 43),(R Z7294 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u78 Z713 78),Z4586,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R u87 Z1613 87),(R Z5715 u126 126),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2330 45),(R Z6851 u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3263,(R Z7402 u30 30),Z3263,Z3263⟩⟩,⟨⟨Z997,Z5213,Z997,Z997⟩,⟨(R u107 Z1828 107),Z5806,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2588 49),(R (R Z6958 u64 64) u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3574,(R Z7556 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3877,(R Z7779 u30 30),(R u65 Z115 65)⟩,⟨Z1292,Z5386,Z1292,Z1292⟩,⟨Z2043,(R Z6280 u16 16),Z2043,Z2043⟩,⟨(R u87 Z2831 87),(R (R Z7179 u16 16) u30 30),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z455,Z4472,Z455,Z455⟩,⟨(R Z1488 u30 30),(R Z5499 u112 112),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u107 Z2226 107),Z6740,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 Z3089 124),(R Z7315 u16 16),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z756,Z4636,Z756,Z756⟩,⟨(R u88 Z1656 88),Z5737,(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R Z2456 u64 64),Z6875,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3372,Z7442,Z3372,Z3372⟩⟩,⟨⟨(R u88 Z1028 88),(R Z5266 u126 126),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1869,(R Z5831 u112 112),Z1869,Z1869⟩,⟨(R Z2650 u60 60),(R Z6997 u70 70),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3633,(R Z7597 u30 30),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z177,Z4216,(R (R Z7796 u30 30) u64 64),Z177⟩,⟨(R u26 Z1322 26),(R Z5411 u112 112),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2060,Z6422,Z2060,Z2060⟩,⟨(R u88 Z2870 88),Z7217,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u107 Z557 107),Z4514,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1518,Z5665,Z1518,Z1518⟩,⟨(R u43 Z2243 43),(R Z6774 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 Z3108 45),(R Z7349 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4688 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1674,Z5760,Z1674,Z1674⟩,⟨(R u113 Z2512 113),(R (R Z6901 u16 16) u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3439,(R Z7467 u64 64),Z3439,Z3439⟩⟩,⟨⟨(R u87 Z1072 87),Z5288,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1887,(R Z5862 u126 126),Z1887,Z1887⟩,⟨Z2681,(R Z7024 u70 70),Z2681,Z2681⟩,⟨Z3683,(R Z7688 u30 30),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3767,(R Z7735 u30 30),(R u65 Z28 65)⟩,⟨(R Z1146 u70 70),Z5353,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1967,(R (R Z6066 u30 30) u70 70),Z1967,Z1967⟩,⟨Z2754,Z7097,Z2754,Z2754⟩⟩,⟨⟨(R Z272 u14 14),Z4288,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1391,Z5463,Z1391,Z1391⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6594 u30 30),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2942,(R Z7263 u30 30),Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4556,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1601,(R Z5698 u112 112),Z1601,Z1601⟩,⟨(R u109 Z2316 109),(R Z6830 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3235 u64 64),(R Z7383 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u87 Z967 87),Z5197,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1779,Z5785,Z1779,Z1779⟩,⟨(R u113 Z2549 113),(R Z6935 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3519,Z7527,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3827,(R Z7765 u64 64),(R u1 Z45 1)⟩,⟨(R u88 (R u87 Z1229 87) 88),Z5372,(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,⟨Z2006,Z6214,Z2006,Z2006⟩,⟨(R Z2810 u23 23),(R Z7151 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u8 Z366 8),Z4344,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u26 Z1424 26),Z5482,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨Z2205,(R Z6717 u70 70),Z2205,Z2205⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7299 u16 16),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u78 Z720 78),Z4596,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1617,(R Z5720 u112 112),Z1617,Z1617⟩,⟨(R u45 Z2335 45),(R (R Z6855 u30 30) u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3308 124),Z7412,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z1004,(R Z5217 u112 112),Z1004,Z1004⟩,⟨Z1849,(R Z5812 u126 126),Z1849,Z1849⟩,⟨(R u113 Z2605 113),(R Z6965 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3591,(R Z7563 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3881,(R Z7783 u30 30),(R u65 Z125 65)⟩,⟨(R Z1301 u90 90),Z5391,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2048,Z6306,Z2048,Z2048⟩,⟨Z2840,(R (R Z7187 u16 16) u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u26 (R u12 Z473 12) 26),Z4484,(R u26 (R u12 Z473 12) 26),(R u26 (R u12 Z473 12) 26)⟩,⟨Z1497,Z5505,Z1497,Z1497⟩,⟨(R u107 Z2230 107),Z6750,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 Z3094 124),(R Z7322 u16 16),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z772,(R Z4654 u112 112),Z772,Z772⟩,⟨(R u88 Z1660 88),(R Z5743 u112 112),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6883 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3388,Z7447,Z3388,Z3388⟩⟩,⟨⟨(R u88 Z1032 88),Z5271,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1875,Z5842,Z1875,Z1875⟩,⟨(R Z2654 u60 60),(R (R Z7001 u30 30) u70 70),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3652,(R Z7601 u30 30),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4232,(R Z7816 u64 64),(R Z191 u76 76)⟩,⟨(R (R u26 Z1329 26) u30 30),Z5445,(R (R u26 Z1329 26) u30 30),(R (R u26 Z1329 26) u30 30)⟩,⟨(R u8 Z2064 8),(R Z6448 u64 64),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u88 Z2875 88),Z7238,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u12 Z579 12),Z4520,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u78 Z1559 78),(R Z5670 u126 126),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6783,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R u109 Z3143 109),(R Z7354 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z883,(R Z4695 u112 112),Z883,Z883⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5764,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2517 113),(R (R Z6908 u30 30) u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3463,Z7477,Z3463,Z3463⟩⟩,⟨⟨Z1095,(R (R Z5305 u112 112) u126 126),Z1095,Z1095⟩,⟨(R u45 Z1892 45),(R Z5871 u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2708 113),(R (R Z7033 u64 64) u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3710,Z7695,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3733,(R Z7700 u30 30),(R u1 Z16 1)⟩,⟨(R (R Z1117 u24 24) u30 30),Z5316,(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨(R u109 Z1930 109),Z5978,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2719 113),(R Z7053 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4246 u126 126),(R Z7829 u64 64),(R u1 Z201 1)⟩,⟨Z1361,Z5450,Z1361,Z1361⟩,⟨(R u8 Z2069 8),Z6526,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u88 Z2881 88),(R Z7247 u64 64),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4533 u112 112),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1576,(R Z5678 u126 126),Z1576,Z1576⟩,⟨(R u45 Z2299 45),Z6790,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3153 u126 126),(R Z7360 u16 16),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4704 u112 112) u126 126),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1755,Z5770,Z1755,Z1755⟩,⟨Z2522,(R (R Z6919 u16 16) u70 70),Z2522,Z2522⟩,⟨Z3489,Z7484,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3794,(R (R Z7740 u30 30) u64 64),(R u65 Z34 65)⟩,⟨(R u88 (R u87 Z1179 87) 88),Z5359,(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z1980,(R Z6086 u70 70),Z1980,Z1980⟩,⟨Z2772,(R Z7127 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R u87 Z340 87),Z4312,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1408,(R Z5468 u112 112),Z1408,Z1408⟩,⟨Z2155,(R Z6650 u64 64),Z2155,Z2155⟩,⟨(R u26 Z2965 26),(R Z7282 u64 64),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u109 Z663 109),Z4568,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u87 Z1606 87),(R Z5707 u126 126),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2323 109),Z6840,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3241,(R Z7388 u16 16),Z3241,Z3241⟩⟩,⟨⟨(R u87 Z981 87),Z5202,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u43 Z1789 43),Z5796,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2554 113),(R Z6941 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3557,(R Z7534 u30 30),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R Z7771 u30 30),(R u65 Z70 65)⟩,⟨(R u88 Z1238 88),(R Z5377 u112 112),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2021,(R Z6234 u16 16),Z2021,Z2021⟩,⟨Z2818,(R Z7166 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z4354,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R u124 Z1446 124),(R Z5489 u112 112),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u43 Z2216 43),(R Z6725 u70 70),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3042 107),(R Z7304 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4616 u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),(R Z5727 u112 112),(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6868 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3322,Z7421,Z3322,Z3322⟩⟩,⟨⟨Z1019,Z5248,Z1019,Z1019⟩,⟨Z1858,Z5819,Z1858,Z1858⟩,⟨(R u113 Z2617 113),(R (R Z6983 u30 30) u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3615,Z7584,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z141,Z3886,(R Z7788 u30 30),Z141⟩,⟨(R u26 Z1309 26),Z5402,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u8 Z2053 8),(R Z6346 u64 64),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R Z2861 u64 64),Z7194,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z512,(R Z4494 u112 112),Z512,Z512⟩,⟨Z1509,Z5656,Z1509,Z1509⟩,⟨(R u107 Z2236 107),(R Z6766 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z3099 124),(R Z7328 u16 16),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u78 Z806 78),(R Z4668 u126 126),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u88 Z1665 88),(R Z5752 u126 126),(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨(R u49 Z2505 49),(R Z6891 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3399,(R Z7454 u30 30),Z3399,Z3399⟩⟩,⟨⟨(R Z1063 u23 23),Z5279,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1880,Z5849,Z1880,Z1880⟩,⟨(R u124 Z2668 124),(R (R Z7006 u30 30) u70 70),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3671,Z7619,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R Z7711 u64 64),(R u65 Z21 65)⟩,⟨(R u88 Z1125 88),Z5320,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1949,Z6008,Z1949,Z1949⟩,⟨Z2734,(R Z7065 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z237 65),Z4256,(R Z7841 u64 64),(R u65 Z237 65)⟩,⟨Z1381,Z5455,Z1381,Z1381⟩,⟨Z2087,Z6546,Z2087,Z2087⟩,⟨(R u88 Z2886 88),Z7255,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u45 Z633 45),Z4538,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1584,Z5683,Z1584,Z1584⟩,⟨(R u45 Z2309 45),Z6800,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7366 u16 16) u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R Z934 u90 90),(R Z4716 u126 126),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1770,Z5775,Z1770,Z1770⟩,⟨(R u49 Z2526 49),(R (R Z6925 u16 16) u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3498,Z7491,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3810,Z7755,(R u1 Z38 1)⟩,⟨(R u88 (R u87 Z1183 87) 88),Z5364,(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z1990,(R Z6108 u16 16),Z1990,Z1990⟩,⟨(R Z2782 u126 126),(R Z7138 u30 30),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z344,Z4328,Z344,Z344⟩,⟨Z1412,Z5473,Z1412,Z1412⟩,⟨Z2178,Z6674,Z2178,Z2178⟩,⟨Z2999,(R Z7291 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z703 78),Z4576,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1610,Z5711,Z1610,Z1610⟩,⟨(R u109 Z2327 109),(R Z6848 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3260,(R (R Z7394 u16 16) u64 64),Z3260,Z3260⟩⟩,⟨⟨Z991,Z5210,Z991,Z991⟩,⟨(R u107 Z1818 107),(R Z5802 u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2558 113),(R Z6949 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3566,(R Z7545 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3874,(R Z7776 u30 30),(R u1 Z89 1)⟩,⟨Z1254,Z5383,Z1254,Z1254⟩,⟨Z2035,(R (R Z6258 u16 16) u30 30),Z2035,Z2035⟩,⟨(R u87 Z2822 87),(R Z7175 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u65 Z440 65),Z4365,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1466,Z5495,Z1466,Z1466⟩,⟨(R u43 Z2223 43),Z6734,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z3082 124),(R Z7309 u16 16),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z750,Z4628,Z750,Z750⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R Z5733 u112 112),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6872,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3327,Z7436,Z3327,Z3327⟩⟩,⟨⟨Z1023,Z5259,Z1023,Z1023⟩,⟨Z1864,Z5827,Z1864,Z1864⟩,⟨Z2644,(R Z6994 u70 70),Z2644,Z2644⟩,⟨Z3619,Z7592,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4206,(R Z7792 u30 30),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u26 Z1316 26),Z5407,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2057,(R Z6400 u64 64),Z2057,Z2057⟩,⟨Z2867,(R Z7201 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u107 Z551 107),(R Z4508 u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1515,Z5662,Z1515,Z1515⟩,⟨(R u107 Z2240 107),(R Z6771 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z3103 124),(R (R Z7344 u16 16) u30 30),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4675 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u88 Z1669 88),(R Z5756 u112 112),(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨(R u113 Z2509 113),(R Z6897 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3434,(R Z7458 u30 30),Z3434,Z3434⟩⟩,⟨⟨(R Z1068 u23 23),Z5284,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1884,(R Z5856 u112 112),Z1884,Z1884⟩,⟨Z2673,(R (R Z7021 u64 64) u70 70),Z2673,Z2673⟩,⟨Z3677,(R Z7629 u64 64),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R Z7732 u64 64),(R u65 Z25 65)⟩,⟨(R u88 Z1134 88),(R Z5325 u126 126),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1962,(R Z6034 u70 70),Z1962,Z1962⟩,⟨Z2749,(R Z7081 u64 64),Z2749,Z2749⟩⟩,⟨⟨(R u8 Z251 8),Z4276,(R Z7848 u64 64),(R u8 Z251 8)⟩,⟨Z1388,(R Z5459 u112 112),Z1388,Z1388⟩,⟨(R (R Z2100 u72 72) u112 112),(R Z6578 u30 30),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨(R u113 Z2928 113),(R Z7259 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z639 u14 14),Z4550,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨(R Z1594 u23 23),(R Z5693 u112 112),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2313 109),(R Z6809 u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3211,(R (R Z7376 u16 16) u64 64),Z3211,Z3211⟩⟩,⟨⟨(R Z959 u23 23),(R Z4730 u126 126),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1774,(R (R Z5781 u112 112) u126 126),Z1774,Z1774⟩,⟨(R u49 Z2530 49),(R (R Z6929 u16 16) u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3506,(R Z7521 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3818,(R Z7762 u64 64),(R u1 Z42 1)⟩,⟨(R u87 Z1193 87),(R Z5368 u112 112),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z1994 u70 70),Z6194,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R Z2786 u126 126),(R Z7142 u30 30),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u8 Z354 8),Z4332,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1418,Z5477,Z1418,Z1418⟩,⟨Z2202,(R Z6712 u64 64),Z2202,Z2202⟩,⟨(R u43 Z3018 43),(R Z7296 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u78 Z716 78),Z4588,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1614,Z5716,Z1614,Z1614⟩,⟨(R u45 Z2331 45),(R Z6852 u30 30),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3295 124),Z7405,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z998,Z5214,Z998,Z998⟩,⟨(R u107 Z1830 107),(R Z5807 u112 112),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2602 113),(R Z6960 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3575,Z7557,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3878,(R Z7780 u30 30),(R u65 Z116 65)⟩,⟨Z1293,(R Z5388 u126 126),Z1293,Z1293⟩,⟨Z2044,(R (R Z6290 u16 16) u64 64),Z2044,Z2044⟩,⟨(R u87 Z2832 87),(R Z7182 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z459,Z4474,Z459,Z459⟩,⟨(R Z1489 u30 30),(R (R Z5501 u112 112) u126 126),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2227 107),Z6742,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 Z3090 124),(R Z7316 u16 16),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z758,(R Z4644 u126 126),Z758,Z758⟩,⟨Z1657,(R Z5738 u112 112),Z1657,Z1657⟩,⟨(R Z2457 u16 16),(R Z6877 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3375,(R Z7443 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z1029,Z5267,Z1029,Z1029⟩,⟨Z1870,(R Z5838 u112 112),Z1870,Z1870⟩,⟨Z2651,(R Z6998 u70 70),Z2651,Z2651⟩,⟨Z3635,(R Z7598 u30 30),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z183,Z4220,(R Z7807 u64 64),Z183⟩,⟨(R u26 Z1323 26),(R Z5417 u126 126),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2061,Z6430,Z2061,Z2061⟩,⟨Z2872,(R Z7218 u30 30),Z2872,Z2872⟩⟩,⟨⟨(R u107 Z558 107),Z4516,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1547,Z5666,Z1547,Z1547⟩,⟨(R u43 Z2244 43),(R Z6775 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 Z3111 45),(R Z7351 u16 16),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4692,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5761,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2513 113),(R Z6902 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3445,(R Z7473 u64 64),Z3445,Z3445⟩⟩,⟨⟨(R u87 Z1082 87),(R Z5293 u112 112),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1888,(R (R Z5864 u112 112) u126 126),Z1888,Z1888⟩,⟨(R u49 Z2682 49),(R (R Z7026 u64 64) u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3684,Z7689,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3769,(R Z7736 u30 30),(R u65 Z29 65)⟩,⟨(R u88 (R u87 Z1175 87) 88),Z5354,(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z1969,(R (R Z6068 u30 30) u70 70),Z1969,Z1969⟩,⟨Z2757,(R Z7098 u30 30),Z2757,Z2757⟩⟩,⟨⟨Z300,Z4292,Z300,Z300⟩,⟨Z1394,Z5464,Z1394,Z1394⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6598 u30 30) u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2946,(R (R Z7264 u30 30) u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4558,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1602,(R (R Z5700 u112 112) u126 126),Z1602,Z1602⟩,⟨(R u109 Z2317 109),Z6833,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3236 u64 64),(R Z7384 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u87 Z969 87),Z5198,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1780,(R Z5788 u126 126),Z1780,Z1780⟩,⟨(R u113 Z2550 113),(R Z6936 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3521,(R Z7530 u64 64),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R Z7767 u64 64),(R u65 Z63 65)⟩,⟨(R u88 (R u87 Z1231 87) 88),Z5373,(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨Z2008,Z6218,Z2008,Z2008⟩,⟨(R Z2813 u23 23),Z7158,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z4346,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨(R u26 (R u12 Z1425 12) 26),(R Z5483 u112 112),(R u26 (R u12 Z1425 12) 26),(R u26 (R u12 Z1425 12) 26)⟩,⟨Z2206,(R Z6721 u70 70),Z2206,Z2206⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7300 u16 16),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u78 (R Z721 u70 70) 78),Z4600,(R u78 (R Z721 u70 70) 78),(R u78 (R Z721 u70 70) 78)⟩,⟨(R u87 Z1618 87),Z5721,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2337 45),Z6857,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3314 u112 112) u126 126),Z7413,(R (R Z3314 u112 112) u126 126),(R (R Z3314 u112 112) u126 126)⟩⟩,⟨⟨Z1005,Z5218,Z1005,Z1005⟩,⟨Z1850,Z5813,Z1850,Z1850⟩,⟨(R u113 Z2612 113),(R Z6966 u70 70),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3595,(R Z7565 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R Z7784 u30 30),(R u65 Z127 65)⟩,⟨(R Z1302 u90 90),(R Z5392 u112 112),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2049,Z6310,Z2049,Z2049⟩,⟨Z2841,Z7189,Z2841,Z2841⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z4486,(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨Z1498,(R Z5508 u126 126),Z1498,Z1498⟩,⟨(R u107 Z2232 107),(R Z6755 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 Z3095 124),(R (R Z7323 u16 16) u30 30),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z773,(R Z4656 u112 112),Z773,Z773⟩,⟨Z1661,(R (R Z5745 u112 112) u126 126),Z1661,Z1661⟩,⟨(R u49 Z2490 49),(R (R Z6885 u16 16) u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3392,Z7449,Z3392,Z3392⟩⟩,⟨⟨(R u88 Z1033 88),(R Z5272 u112 112),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1876,(R Z5843 u112 112),Z1876,Z1876⟩,⟨(R u124 Z2659 124),(R (R Z7002 u30 30) u70 70),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3654,(R Z7602 u30 30),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R Z4234 u112 112),(R Z7817 u64 64),(R (R Z192 u72 72) u76 76)⟩,⟨(R (R u26 Z1330 26) u30 30),Z5446,(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u8 Z2065 8),Z6494,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R u88 Z2876 88),Z7240,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4524,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R (R Z1567 u90 90) u126 126),Z5671,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z6784 u30 30),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u109 Z3145 109),(R Z7355 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u26 Z894 26),(R Z4696 u112 112),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5766 u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6913 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3464,(R Z7478 u64 64),Z3464,Z3464⟩⟩,⟨⟨Z1101,(R Z5306 u112 112),Z1101,Z1101⟩,⟨Z1913,(R Z5954 u70 70),Z1913,Z1913⟩,⟨(R u113 Z2712 113),(R (R Z7035 u64 64) u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3713,(R Z7696 u64 64),Z3713,Z3713⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36406 ok36406)
