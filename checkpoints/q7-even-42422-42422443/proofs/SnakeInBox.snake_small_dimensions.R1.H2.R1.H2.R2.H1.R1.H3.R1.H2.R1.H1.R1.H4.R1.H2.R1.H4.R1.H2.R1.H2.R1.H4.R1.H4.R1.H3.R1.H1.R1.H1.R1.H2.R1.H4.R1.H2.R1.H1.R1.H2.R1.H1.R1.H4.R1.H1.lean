import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s37390 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3342685) (lf 990900775847247886) (lf 155655)) (node (lf 7181033517) (lf 963877535123947578) (lf 7181033517) (lf 7181033517)) (node (lf 5704933395) (lf 6862945485923151052828) (lf 5704933395) (lf 5704933395)) (node (lf 2007267) (lf 806241099449761800) (lf 2007267) (lf 2007267))) (node (node (lf 1269899) (lf 13423370384) (lf 8191345250811324891172) (lf 1269899)) (node (lf 106114751733905) (lf 1008923973604081750) (lf 106114751733905) (lf 106114751733905)) (node (lf 104576584825608357357961242) (lf 1080956280149180446) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9372081034554964132026) (lf 1062947928685772826) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1269787) (lf 1026906486276390940) (lf 1269787) (lf 1269787)) (node (lf 16845856923) (lf 1026906486611935260) (lf 16845856923) (lf 16845856923)) (node (lf 8657838173) (lf 6641611587432091074604) (lf 8657838173) (lf 8657838173)) (node (lf 141304358904033) (lf 8781280757807751200776) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 15235063971) (lf 1116985075893731368) (lf 15235063971) (lf 15235063971)) (node (lf 1728707) (lf 1035930178541109306) (lf 1728707) (lf 1728707)) (node (lf 16040943843) (lf 1080987068354265146) (lf 16040943843) (lf 16040943843)) (node (lf 3326245) (lf 6493947545257412608012) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335443) (lf 3285391) (lf 1071986461069115406) (lf 1335443)) (node (lf 59926672416781) (lf 1008911878976176192) (lf 59926672416781) (lf 59926672416781)) (node (lf 134155184283858) (lf 9297933718055750565916) (lf 134155184283858) (lf 134155184283858)) (node (lf 8121131109) (lf 806234502648332300) (lf 8121131109) (lf 8121131109))) (node (node (lf 9961593105864873598982) (lf 702645114081869848) (lf 999895880608383024) (lf 9961593105864873598982)) (node (lf 1482805) (lf 1117015862219309152) (lf 1482805) (lf 1482805)) (node (lf 68725987057693) (lf 9150611968144450551838) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719069) (lf 999897535378866224) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6241361947) (lf 878297595452440606) (lf 6241361947) (lf 6241361947)) (node (lf 16980123805) (lf 1116979578671136798) (lf 16980123805) (lf 16980123805)) (node (lf 1876069) (lf 7896161321232462676012) (lf 1876069) (lf 1876069)) (node (lf 9482770504547611443392) (lf 8191047997842755108872) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 99517145063557) (lf 1026927928967725100) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486466154191170060422) (lf 138551888052348) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104396091565) (lf 1008922878186094676) (lf 139104396091565) (lf 139104396091565)) (node (lf 3522869) (lf 7305703363693911605260) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10134560903) (lf 3187075) (lf 9445525683944693301274) (lf 10134560903)) (node (lf 61026184060943) (lf 117661167083606) (lf 61026184060943) (lf 61026184060943)) (node (lf 16711868629) (lf 8412580074508629049372) (lf 16711868629) (lf 16711868629)) (node (lf 16443547829) (lf 1062947927746248716) (lf 16443547829) (lf 16443547829))) (node (node (lf 3557007385) (lf 963853892469833752) (lf 1071965570347958342) (lf 3557007385)) (node (lf 1564839) (lf 131956831969382) (lf 1564839) (lf 1564839)) (node (lf 9298167940976408625308) (lf 7822203205952626606120) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304358985967) (lf 1153057307581481030) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 2080563215) (lf 1035914785042776094) (lf 2080563215) (lf 2080563215)) (node (lf 4228341807) (lf 783720902826508332) (lf 4228341807) (lf 4228341807)) (node (lf 134156258156708) (lf 1135039059036438572) (lf 134156258156708) (lf 134156258156708)) (node (lf 3326217) (lf 891787498379329544) (lf 3326217) (lf 3326217))) (node (node (lf 15503532199) (lf 131954482987054) (lf 15503532199) (lf 15503532199)) (node (lf 1695883) (lf 1144037460319125600) (lf 1695883) (lf 1695883)) (node (lf 13503584176538449985582) (lf 136355549610104) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3178821) (lf 1152998479011381260) (lf 3178821) (lf 3178821)))) (node (node (node (lf 84122371432581) (lf 107212853870620) (lf 8117360116132747804708) (lf 84122371432581)) (node (lf 35737416622121) (lf 963886877818667092) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711950489) (lf 1080987066340999196) (lf 16711950489) (lf 16711950489)) (node (lf 17249018041) (lf 122057803939854) (lf 17249018041) (lf 17249018041))) (node (node (lf 10671562903) (lf 756690508633669660) (lf 1153043558988234832) (lf 10671562903)) (node (lf 12953526453) (lf 1144052853146370172) (lf 12953526453) (lf 12953526453)) (node (lf 140202699579551) (lf 1117002670025932840) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023808609) (lf 1062970470351863900) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 6509813789) (lf 878304193193394216) (lf 6509813789) (lf 6509813789)) (node (lf 1581121) (lf 109962840899630) (lf 1581121) (lf 1581121)) (node (lf 8121016421) (lf 1035937877135769646) (lf 8121016421) (lf 8121016421)) (node (lf 3277077) (lf 8781650052977196253192) (lf 3277077) (lf 3277077))) (node (node (lf 89462576903014139050622984) (lf 1026919680415924276) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 7449731143) (lf 8486258962213521129496) (lf 7449731143) (lf 7449731143)) (node (lf 9372022478413690945710) (lf 1144046261780856928) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3211601) (lf 792723697592205326) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1153030364848504846) (lf 1106053)) (node (lf 1342130966160048162) (lf 1035930178205564986) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 14295916691) (lf 8412471988117571960860) (lf 14295916691) (lf 14295916691)) (node (lf 2023651) (lf 135798813491208) (lf 2023651) (lf 2023651))) (node (node (lf 147337511141389) (lf 123158389719136) (lf 8707863092075386617892) (lf 147337511141389)) (node (lf 7084346957107568115856) (lf 1035945571368353878) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14832853147) (lf 8264916051025648255006) (lf 14832853147) (lf 14832853147)) (node (lf 114852675792889672658419804) (lf 891802890870874148) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10404369013426501156891) (lf 131954482839580) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12953542813) (lf 1134992877669023772) (lf 12953542813) (lf 12953542813)) (node (lf 17248821471) (lf 1080966176693501996) (lf 17248821471) (lf 17248821471)) (node (lf 141304224751809) (lf 792708304429236232) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 55528357437477) (lf 1144006673658003496) (lf 55528357437477) (lf 55528357437477)) (node (lf 2654308) (lf 109964048859200) (lf 2654308) (lf 2654308)) (node (lf 68726792478765) (lf 1008916280579457088) (lf 68726792478765) (lf 68726792478765)) (node (lf 3244331) (lf 8191048000041778364428) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9463472261) (lf 3359091) (lf 7305649328194964455450) (lf 9463472261)) (node (lf 130304007577765) (lf 1035933476740448320) (lf 130304007577765) (lf 130304007577765)) (node (lf 12618104419007622332438) (lf 8486285986010308657180) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566549) (lf 1112497969007476748) (lf 8389566549) (lf 8389566549))) (node (node (lf 96766755176584) (lf 756688309610414104) (lf 8191345257408394657840) (lf 96766755176584)) (node (lf 1098979476296319140) (lf 1144037459983581280) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12839492374438441861148) (lf 1135039058096914462) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17249050845) (lf 1071955129416925232) (lf 17249050845) (lf 17249050845))) (node (node (lf 237581) (lf 864777999202385950) (lf 237581) (lf 237581)) (node (lf 16979959965) (lf 783718703803252776) (lf 16979959965) (lf 16979959965)) (node (lf 7315693605) (lf 9298113870836938735660) (lf 7315693605) (lf 7315693605)) (node (lf 3252619) (lf 7305649318299359805448) (lf 3252619) (lf 3252619))) (node (node (lf 125906229436549) (lf 131954482970668) (lf 125906229436549) (lf 125906229436549)) (node (lf 745551) (lf 1135023663994601556) (lf 745551) (lf 745551)) (node (lf 130307497500845) (lf 1035951073020133472) (lf 130307497500845) (lf 130307497500845)) (node (lf 3506487) (lf 8707655913298387664908) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13356032135) (lf 3416479) (lf 990876586591518746) (lf 13356032135)) (node (lf 91277957943850287122137102) (lf 125357748478052) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15101255833) (lf 1035937875927810076) (lf 15101255833) (lf 15101255833)) (node (lf 1040503) (lf 1153057303689166860) (lf 1040503) (lf 1040503))) (node (node (lf 1243022086335823890) (lf 1026904287253135384) (lf 8781641079862801956934) (lf 1243022086335823890)) (node (lf 2023591) (lf 1144040758518464614) (lf 2023591) (lf 2023591)) (node (lf 69825498701855) (lf 9150368779262130241576) (lf 69825498701855) (lf 69825498701855)) (node (lf 140204578824415) (lf 135804450734160) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 6375858207) (lf 1116999920575774750) (lf 6375858207) (lf 6375858207)) (node (lf 8523341871) (lf 109962706681900) (lf 8523341871) (lf 8523341871)) (node (lf 7449927751) (lf 9372080991117006307372) (lf 7449927751) (lf 7449927751)) (node (lf 3260685) (lf 8781541966586139164680) (lf 3260685) (lf 3260685))) (node (node (lf 15503581351) (lf 1135014320159031342) (lf 15503581351) (lf 15503581351)) (node (lf 1794187) (lf 1135033559599251558) (lf 1794187) (lf 1794187)) (node (lf 132507192058063) (lf 1144050658216755320) (lf 132507192058063) (lf 132507192058063)) (node (lf 3293509) (lf 9445723834631716569100) (lf 3293509) (lf 3293509)))) (node (node (node (lf 110511187370117) (lf 107213659177000) (lf 9445525689442251440164) (lf 110511187370117)) (node (lf 1369129474381430824) (lf 1026937272601968724) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1117015867253227672) (lf 1080989265364287516) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8389615707) (lf 130853897093134) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642899) (lf 810733704162213916) (lf 8707863122861712195676) (lf 14429642899)) (node (lf 12953526441) (lf 1008889889079164952) (lf 12953526441) (lf 12953526441)) (node (lf 9371954918371161129118) (lf 9298113868637915480104) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926889590849) (lf 1062971569863491678) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 4362313753) (lf 109964250382376) (lf 4362313753) (lf 4362313753)) (node (lf 8657575993) (lf 1035923581471342638) (lf 8657575993) (lf 8657575993)) (node (lf 197918938923048) (lf 1144024268192858158) (lf 197918938923048) (lf 197918938923048)) (node (lf 3195163) (lf 9445804897225986129928) (lf 3195163) (lf 3195163))) (node (node (lf 101716705222821) (lf 131953476067380) (lf 101716705222821) (lf 101716705222821)) (node (lf 7449731087) (lf 900818891721572376) (lf 7449731087) (lf 7449731087)) (node (lf 141303419347121) (lf 1080990369707769956) (lf 141303419347121) (lf 141303419347121)) (node (lf 3342673) (lf 999889283538255886) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 130849266335758) (lf 1597573)) (node (lf 3288703013) (lf 1135009370007896122) (lf 3288703013) (lf 3288703013)) (node (lf 8043744303020015894674) (lf 9297915703657241051164) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056403) (lf 1062924286836965384) (lf 2056403) (lf 2056403))) (node (node (lf 7526974222789667537028) (lf 16107307147) (lf 9445795905419894161444) (lf 7526974222789667537028)) (node (lf 8855301943827363070096) (lf 1144031962425442390) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14698569883) (lf 9371720695450234617886) (lf 14698569883) (lf 14698569883)) (node (lf 14020088513050675347548) (lf 990890335318802468) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6862900449933387776138) (lf 1135014318951071772) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16980074677) (lf 783713206245113886) (lf 16980074677) (lf 16980074677)) (node (lf 6913040483) (lf 9150449846254446313516) (lf 6913040483) (lf 6913040483)) (node (lf 141303956250849) (lf 999873890375286792) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 10773348927599102173218) (lf 878300894926897196) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1468229559387799623) (lf 1116998270368809024) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1639378441399517228) (lf 9298167925027583557696) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3178801) (lf 6493992581253686394892) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1006706695) (lf 3539315) (lf 8707601877799440515098) (lf 1006706695)) (node (lf 11611185293) (lf 1116998270033264704) (lf 11611185293) (lf 11611185293)) (node (lf 14967038151) (lf 9371729701549977747484) (lf 14967038151) (lf 14967038151)) (node (lf 16980582645) (lf 135799081926668) (lf 16980582645) (lf 16980582645))) (node (node (lf 1204243) (lf 810731505138958360) (lf 8707863098672456384560) (lf 1204243)) (node (lf 1515699) (lf 131956697292900) (lf 1515699) (lf 1515699)) (node (lf 123709890928797) (lf 900814494748737576) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980484317) (lf 108863664291910) (lf 16980484317) (lf 16980484317))) (node (node (lf 10537361549) (lf 954849991749959710) (lf 10537361549) (lf 10537361549)) (node (lf 1135012671697289372) (lf 963862688898400296) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 7315693605) (lf 9371909854331165917228) (lf 7315693605) (lf 7315693605)) (node (lf 3449251) (lf 8781388844198808289288) (lf 3449251) (lf 3449251))) (node (node (lf 8412526037914533249156) (lf 1144008872681259052) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1695949) (lf 131955757809750) (lf 1695949) (lf 1695949)) (node (lf 9298240007368015970476) (lf 1144037464077221984) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3440955) (lf 8117459182130410602508) (lf 3440955) (lf 3440955)))) (node (node (node (lf 145138219294726) (lf 3383707) (lf 1153006175592775706) (lf 145138219294726)) (node (lf 1071961176731410598) (lf 16107765899) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 15101239497) (lf 1144024266984898588) (lf 15101239497) (lf 15101239497)) (node (lf 2089207) (lf 135801497583630) (lf 2089207) (lf 2089207))) (node (node (lf 1243039680132513816) (lf 131951597019160) (lf 9445795924111591833670) (lf 1243039680132513816)) (node (lf 4362543157) (lf 138554572365948) (lf 4362543157) (lf 4362543157)) (node (lf 105784551419033653416149022) (lf 8412553059507934543912) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9445881521099734106302) (lf 135805524607056) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 104464276209814) (lf 1144021518340046878) (lf 104464276209814) (lf 104464276209814)) (node (lf 12953575583) (lf 1026915282704957484) (lf 12953575583) (lf 12953575583)) (node (lf 108203214782563297027211302) (lf 9150422825756193669166) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211535) (lf 1062924286098538504) (lf 3211535) (lf 3211535))) (node (node (lf 2751782921) (lf 109963243511860) (lf 2751782921) (lf 2751782921)) (node (lf 14832738445) (lf 1135043455203901560) (lf 14832738445) (lf 14832738445)) (node (lf 132507191861423) (lf 9298185950421209350228) (lf 132507191861423) (lf 132507191861423)) (node (lf 3293511) (lf 8781713105571002810380) (lf 3293511) (lf 3293511)))) (node (node (node (lf 110512261243017) (lf 107214061830190) (lf 8707755005684329529380) (lf 110512261243017)) (node (lf 132503030849705) (lf 131955623551060) (lf 132503030849705) (lf 132503030849705)) (node (lf 1794139) (lf 1080990364875931676) (lf 1794139) (lf 1794139)) (node (lf 8523833403) (lf 806241100657721370) (lf 8523833403) (lf 8523833403))) (node (node (lf 7895918115861830975622) (lf 878307490923020316) (lf 9445795936206219739228) (lf 7895918115861830975622)) (node (lf 16711622825) (lf 774704907478728732) (lf 16711622825) (lf 16711622825)) (node (lf 53332690051153) (lf 9371954888128416448552) (lf 53332690051153) (lf 53332690051153)) (node (lf 14167680482238421270592) (lf 630578715562180616) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 1297071879068287000) (lf 963877533915988008) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 17248559295) (lf 1144009972528431150) (lf 17248559295) (lf 17248559295)) (node (lf 7449976939) (lf 9371954891426951331886) (lf 7449976939) (lf 7449976939)) (node (lf 3178785) (lf 891789696731037708) (lf 3178785) (lf 3178785))) (node (node (lf 6789194545579406164104) (lf 1135006071473012788) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 130856783569094) (lf 6862900449926877265948) (lf 130856783569094) (lf 130856783569094)) (node (lf 140753663541424) (lf 1144050660901109880) (lf 140753663541424) (lf 140753663541424)) (node (lf 3490135) (lf 891809487940616206) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1597575) (lf 3309933) (lf 1071977664975962126) (lf 1597575)) (node (lf 7315234853) (lf 954868683447631936) (lf 7315234853) (lf 7315234853)) (node (lf 761941) (lf 7822194192156302082076) (lf 761941) (lf 761941)) (node (lf 1728691) (lf 135799081385996) (lf 1728691) (lf 1728691))) (node (node (lf 1215997190170861574) (lf 138548129915004) (lf 8707755012281399296048) (lf 1215997190170861574)) (node (lf 1482931) (lf 1035951068926492768) (lf 1482931) (lf 1482931)) (node (lf 68725718605909) (lf 8265096195010743402526) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067180253) (lf 891811144321777712) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8043618172539877081226) (lf 878294296917508126) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953493661) (lf 963857191340261406) (lf 12953493661) (lf 12953493661)) (node (lf 15772475619) (lf 1008916279237279788) (lf 15772475619) (lf 15772475619)) (node (lf 9482770506747171700960) (lf 6493947543058389352456) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 125905424130211) (lf 954870334929666092) (lf 125905424130211) (lf 125905424130211)) (node (lf 127007083520135) (lf 125357748519012) (lf 127007083520135) (lf 127007083520135)) (node (lf 139104396091621) (lf 1144046259633373248) (lf 139104396091621) (lf 139104396091621)) (node (lf 3326257) (lf 8191093036038052151308) (lf 3326257) (lf 3326257)))) (node (node (node (lf 2617368583) (lf 3424633) (lf 8117360110635189665818) (lf 2617368583)) (node (lf 1062946280693858444) (lf 1144019867797536832) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 118211661586583) (lf 9150422815860589019164) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549861) (lf 1112510063635562508) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161207443) (lf 109961364463640) (lf 9445804919216218685488) (lf 14161207443)) (node (lf 2023609) (lf 1135032459752079460) (lf 2023609) (lf 2023609)) (node (lf 8265136760400524181660) (lf 1080958479843557416) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 115457138711704186634747998) (lf 1112511167039520838) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 120956816408716) (lf 1008893187278503966) (lf 120956816408716) (lf 120956816408716)) (node (lf 4362592315) (lf 131952670801960) (lf 4362592315) (lf 4362592315)) (node (lf 1099008066820260004) (lf 9371954890327439704108) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3178761) (lf 8191147077034557440008) (lf 3178761) (lf 3178761))) (node (node (lf 3154452519) (lf 109964250431534) (lf 3154452519) (lf 3154452519)) (node (lf 1679499) (lf 1035951069262037088) (lf 1679499) (lf 1679499)) (node (lf 69826438324271) (lf 1144039663100477540) (lf 69826438324271) (lf 69826438324271)) (node (lf 3408193) (lf 990868890010124300) (lf 3408193) (lf 3408193)))) (node (node (node (lf 110510650499207) (lf 3309953) (lf 8781650062872800903194) (lf 110510650499207)) (node (lf 130854635823270) (lf 138551888011388) (lf 130854635823270) (lf 130854635823270)) (node (lf 14295834777) (lf 8265105201110486532124) (lf 14295834777) (lf 14295834777)) (node (lf 8658034745) (lf 16576544782) (lf 8658034745) (lf 8658034745))) (node (node (lf 5838659603) (lf 1134990678310223896) (lf 1071977664975962192) (lf 5838659603)) (node (lf 4362543129) (lf 1135043454868357240) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862871) (lf 9371810772940340330536) (lf 140202833862871) (lf 140202833862871)) (node (lf 2105473) (lf 140746079264848) (lf 2105473) (lf 2105473))) (node (node (lf 122058542669974) (lf 878297596123529256) (lf 122058542669974) (lf 122058542669974)) (node (lf 17114325179) (lf 1144008873016803372) (lf 17114325179) (lf 17114325179)) (node (lf 1108016365720846502) (lf 9298023799943902789678) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3326223) (lf 8707854069482969071624) (lf 3326223) (lf 3326223))) (node (node (lf 2751766537) (lf 963869285632622644) (lf 2751766537) (lf 2751766537)) (node (lf 6376005711) (lf 900805697581842456) (lf 6376005711) (lf 6376005711)) (node (lf 9372026984762366017710) (lf 9150621006130030886998) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3244363) (lf 84667764260878) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7379454317793297612932) (lf 107214867136570) (lf 999889283538616356) (lf 7379454317793297612932)) (node (lf 132503030833321) (lf 1135023663659057236) (lf 132503030833321) (lf 132503030833321)) (node (lf 8255168603) (lf 9298275991627431346204) (lf 8255168603) (lf 8255168603)) (node (lf 16980598971) (lf 135800021450778) (lf 16980598971) (lf 16980598971))) (node (node (lf 466969) (lf 954870333855924252) (lf 466969) (lf 466969)) (node (lf 8254873627) (lf 864776900026302492) (lf 8254873627) (lf 8254873627)) (node (lf 6510338129) (lf 1135039058768003112) (lf 6510338129) (lf 6510338129)) (node (lf 141304359002305) (lf 630578719991365640) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1297089473536032792) (lf 1026927928699289640) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 17248559281) (lf 131953476108340) (lf 17248559281) (lf 17248559281)) (node (lf 1007723) (lf 1144024268595511348) (lf 1007723) (lf 1007723)) (node (lf 3326241) (lf 1062926485121253388) (lf 3326241) (lf 3326241))) (node (node (lf 828759099802173576) (lf 864793392365174842) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 184724396580942) (lf 1080950782456741916) (lf 184724396580942) (lf 184724396580942)) (node (lf 1007699) (lf 806221308240166920) (lf 1007699) (lf 1007699)) (node (lf 3178845) (lf 1062946276330831886) (lf 3178845) (lf 3178845)))))) (node (node (node (node (node (lf 286727) (lf 3162463) (lf 999907975236206606) (lf 286727)) (node (lf 7181131821) (lf 1008908580441292858) (lf 7181131821) (lf 7181131821)) (node (lf 6107619411) (lf 900812294920142876) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 1112485874110955528) (lf 2007251) (lf 2007251))) (node (node (lf 1155085) (lf 116561319952468) (lf 8707854084876131860516) (lf 1155085)) (node (lf 132504104607913) (lf 1008923977362178134) (lf 132504104607913) (lf 132504104607913)) (node (lf 14967087323) (lf 900814494077648926) (lf 14967087323) (lf 14967087323)) (node (lf 2072701) (lf 1071955127940530202) (lf 2072701) (lf 2072701))) (node (node (lf 32437673631771) (lf 1026927927893983260) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004372998078618) (lf 1035913685866692636) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8657838161) (lf 900815594528817196) (lf 8657838161) (lf 8657838161)) (node (lf 141304358904001) (lf 9445363544462503018504) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1017911383462019235) (lf 1116999921246863400) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1859779) (lf 131953878761530) (lf 1859779) (lf 1859779)) (node (lf 16846282987) (lf 1080990366889197626) (lf 16846282987) (lf 16846282987)) (node (lf 3457321) (lf 7305604284502109274124) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1597587) (lf 3309935) (lf 1153051255569743886) (lf 1597587)) (node (lf 59926403915789) (lf 1008913531800387648) (lf 59926403915789) (lf 59926403915789)) (node (lf 1761367) (lf 9371720694350722990108) (lf 1761367) (lf 1761367)) (node (lf 8121131093) (lf 738667312688955404) (lf 8121131093) (lf 8121131093))) (node (node (lf 97316510998665) (lf 878287699444989976) (lf 1062946276331094064) (lf 97316510998665)) (node (lf 11363716797751741530148) (lf 1117015865977405536) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 68725718556701) (lf 9298185920734395400222) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050869) (lf 1062946276330856496) (lf 17249050869) (lf 17249050869))) (node (node (lf 1946378253) (lf 810734803673841694) (lf 1946378253) (lf 1946378253)) (node (lf 12148121757) (lf 1134993977180651550) (lf 12148121757) (lf 12148121757)) (node (lf 827491) (lf 8265096202707324796972) (lf 827491) (lf 827491)) (node (lf 9482761497348356702400) (lf 8707556831907562078216) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 125906229469349) (lf 1035922481624170540) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489704943750) (lf 139651399680126) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507057627309) (lf 131955624050772) (lf 132507057627309) (lf 132507057627309)) (node (lf 3359031) (lf 792710505600253964) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208302727) (lf 3219847) (lf 891797393983979546) (lf 11208302727)) (node (lf 3154436111) (lf 117661167542358) (lf 3154436111) (lf 3154436111)) (node (lf 14430150809) (lf 954873082634993692) (lf 14430150809) (lf 14430150809)) (node (lf 16443416757) (lf 1062926485860220940) (lf 16443416757) (lf 16443416757))) (node (node (lf 5704491033) (lf 963877532842246168) (lf 1153030364848586822) (lf 5704491033)) (node (lf 1564823) (lf 1117019164512288870) (lf 1564823) (lf 1564823)) (node (lf 1826911) (lf 8264925063722461151272) (lf 1826911) (lf 1826911)) (node (lf 141304358985951) (lf 120952453726259) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 6375596055) (lf 131951999672350) (lf 6375596055) (lf 6375596055)) (node (lf 4228341791) (lf 810742500590780460) (lf 4228341791) (lf 4228341791)) (node (lf 1892455) (lf 1144046258291195948) (lf 1892455) (lf 1892455)) (node (lf 3178765) (lf 8117459179931387346952) (lf 3178765) (lf 3178765))) (node (node (lf 11745419427) (lf 1116988374428614702) (lf 11745419427) (lf 11745419427)) (node (lf 1794243) (lf 1035953268285292644) (lf 1794243) (lf 1794243)) (node (lf 110621361574202983892762670) (lf 138554572865660) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3195205) (lf 8191345237617185357836) (lf 3195205) (lf 3195205)))) (node (node (node (lf 92918464454789) (lf 86871083409438) (lf 8191147092427720228900) (lf 92918464454789)) (node (lf 35737416605737) (lf 963886881576763476) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711753881) (lf 9150593952646429409308) (lf 16711753881) (lf 16711753881)) (node (lf 1153058410315284664) (lf 122053777408014) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10268893319) (lf 878294296783290396) (lf 1071986461069115472) (lf 10268893319)) (node (lf 12416622761) (lf 1144052856904466556) (lf 12416622761) (lf 12416622761)) (node (lf 9371954918371161194702) (lf 1144024267790204968) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023808577) (lf 1112518865097424988) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 4362330137) (lf 864783496760524840) (lf 4362330137) (lf 4362330137)) (node (lf 4362592305) (lf 963865987433283630) (lf 4362592305) (lf 4362592305)) (node (lf 6913040425) (lf 131954818531374) (lf 6913040425) (lf 6913040425)) (node (lf 3326229) (lf 9445732839631948070920) (lf 3326229) (lf 3326229))) (node (node (lf 97318121824421) (lf 1026927929504596020) (lf 97318121824421) (lf 97318121824421)) (node (lf 5302181903) (lf 9150341748868272947224) (lf 5302181903) (lf 5302181903)) (node (lf 141303419363565) (lf 9298276029010826690656) (lf 141303419363565) (lf 141303419363565)) (node (lf 3244369) (lf 891802890870751246) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138821) (lf 3342687) (lf 120952453726222) (lf 1138821)) (node (lf 1342130966965354530) (lf 131953878720570) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14698602707) (lf 8486258964412544385052) (lf 14698602707) (lf 14698602707)) (node (lf 2023635) (lf 990890333439754248) (lf 2023635) (lf 2023635))) (node (node (lf 147337511141389) (lf 125353990381668) (lf 8781650068370359042084) (lf 147337511141389)) (node (lf 8855301943827497320616) (lf 131955757768790) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14967070931) (lf 8412490003615593103390) (lf 14967070931) (lf 14967070931)) (node (lf 14020102025499227619436) (lf 891811143516471332) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10404369013426366930962) (lf 1116978478823964700) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 16980123835) (lf 1144000076923781148) (lf 16980123835) (lf 16980123835)) (node (lf 17248821469) (lf 9150422824656682041388) (lf 17248821469) (lf 17248821469)) (node (lf 141304224686305) (lf 891787497707782152) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 55528894308389) (lf 1144021519011135528) (lf 55528894308389) (lf 55528894308389)) (node (lf 21744091220) (lf 1008911879311720512) (lf 21744091220) (lf 21744091220)) (node (lf 68726792429613) (lf 1144024269400817728) (lf 68726792429613) (lf 68726792429613)) (node (lf 3309867) (lf 8707556834106585333772) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074084997) (lf 3391859) (lf 738675006653104154) (lf 11074084997)) (node (lf 11879686285) (lf 1035935129564659776) (lf 11879686285) (lf 11879686285)) (node (lf 14967038163) (lf 1080959578549895196) (lf 14967038163) (lf 14967038163)) (node (lf 8389566517) (lf 76971183071244) (lf 8389566517) (lf 8389566517))) (node (node (lf 11812348044) (lf 878294296514854936) (lf 8707854091473201627184) (lf 11812348044)) (node (lf 466967) (lf 1144037463741677664) (lf 466967) (lf 466967)) (node (lf 12839492372788973043740) (lf 1144046257351671838) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139104664527069) (lf 1153018270220443696) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 761885) (lf 878307491057238046) (lf 761885) (lf 761885)) (node (lf 864793395117523100) (lf 837761899331797032) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 958565) (lf 9371900847131911159852) (lf 958565) (lf 958565)) (node (lf 3318163) (lf 738665111048454152) (lf 3318163) (lf 3318163))) (node (node (lf 6641602578041397330052) (lf 1116987274916986924) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 876623) (lf 1144030863249358932) (lf 876623) (lf 876623)) (node (lf 9298240007368016167116) (lf 131956429357152) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3522871) (lf 8781442889593360089100) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122313) (lf 3441021) (lf 999883785980477466) (lf 1122313)) (node (lf 131403519221927) (lf 125357748936804) (lf 131403519221927) (lf 131403519221927)) (node (lf 16711868617) (lf 131954818383900) (lf 16711868617) (lf 16711868617)) (node (lf 974951) (lf 98416625664014) (lf 974951) (lf 974951))) (node (node (lf 1243039678521868306) (lf 1026927927625547800) (lf 9445723866517553774662) (lf 1243039678521868306)) (node (lf 2023575) (lf 1144040762276560998) (lf 2023575) (lf 2023575)) (node (lf 69825364451415) (lf 9297942731852075089960) (lf 69825364451415) (lf 69825364451415)) (node (lf 140204578824383) (lf 122057803939920) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 52228882915343) (lf 1134993976845107230) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341855) (lf 954857688666898476) (lf 8523341855) (lf 8523341855)) (node (lf 7449927719) (lf 7084360467899201519662) (lf 7449927719) (lf 7449927719)) (node (lf 3293453) (lf 9445624753240890982408) (lf 3293453) (lf 3293453))) (node (node (lf 15503515783) (lf 1144021519413788718) (lf 15503515783) (lf 15503515783)) (node (lf 1925259) (lf 136355549151352) (lf 1925259) (lf 1925259)) (node (lf 132507192058031) (lf 1144052857240010876) (lf 132507192058031) (lf 132507192058031)) (node (lf 3342661) (lf 8707863078881247084556) (lf 3342661) (lf 3342661)))) (node (node (node (lf 92919001391241) (lf 94567664803884) (lf 891802891542118436) (lf 92919001391241)) (node (lf 1369129474381414440) (lf 1026937276360065108) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1117010369560772760) (lf 9150611967044938924060) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 8389615675) (lf 140749501890574) (lf 8389615675) (lf 8389615675))) (node (node (lf 10671546503) (lf 878300893853155356) (lf 8781650099156684619868) (lf 10671546503)) (node (lf 12953526425) (lf 131951597060120) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918370892693662) (lf 1080987067146305576) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926889394241) (lf 1112519964743286878) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 6509797401) (lf 954855489308098600) (lf 6509797401) (lf 6509797401)) (node (lf 8657575985) (lf 131953073455150) (lf 8657575985) (lf 8657575985)) (node (lf 197920146898984) (lf 1080987067548958766) (lf 197920146898984) (lf 197920146898984)) (node (lf 3244315) (lf 693631310173945868) (lf 3244315) (lf 3244315))) (node (node (lf 97318121808009) (lf 131954483036212) (lf 97318121808009) (lf 97318121808009)) (node (lf 14966972615) (lf 1144024266716463128) (lf 14966972615) (lf 14966972615)) (node (lf 140753663541484) (lf 1117024664285020260) (lf 140753663541484) (lf 140753663541484)) (node (lf 3359063) (lf 1062939679260966926) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138823) (lf 3178861) (lf 140746078945294) (lf 1138823)) (node (lf 3288702989) (lf 1144021520219095098) (lf 3288702989) (lf 3288702989)) (node (lf 1744981) (lf 6420241642551826022428) (lf 1744981) (lf 1744981)) (node (lf 2056371) (lf 76969236611084) (lf 2056371) (lf 2056371))) (node (node (lf 7527046280383705464964) (lf 16107724944) (lf 891809488611885104) (lf 7527046280383705464964)) (node (lf 1466419) (lf 1144031966183538774) (lf 1466419) (lf 1466419)) (node (lf 16846119067) (lf 8264925058224903012382) (lf 16846119067) (lf 16846119067)) (node (lf 14020102025498824900700) (lf 1112510065246175268) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 8043492070650799079562) (lf 1144000076588236828) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16980074669) (lf 810734804009386014) (lf 16980074669) (lf 16980074669)) (node (lf 15504023779) (lf 9298023798844391161900) (lf 15504023779) (lf 15504023779)) (node (lf 141303956250817) (lf 1062924286097997832) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 10773348927599370608674) (lf 864785695783780396) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1468220762757849094) (lf 1135012668878323776) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 13429788191944845590572) (lf 9371954901322555981888) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3211569) (lf 7305649320498383061004) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1543577607) (lf 3252619) (lf 8781388854094412939290) (lf 1543577607)) (node (lf 15906218149) (lf 1116999922857476160) (lf 15906218149) (lf 15906218149)) (node (lf 14967038103) (lf 900818891990007836) (lf 14967038103) (lf 14967038103)) (node (lf 16712114405) (lf 990868890009886732) (lf 16712114405) (lf 16712114405))) (node (node (lf 188435) (lf 878300893584719896) (lf 8781650074967428808752) (lf 188435)) (node (lf 1564857) (lf 131956697751652) (lf 1564857) (lf 1564857)) (node (lf 139103322218653) (lf 7822194198753371848744) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513900345131228) (lf 135802974240838) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121506572230797) (lf 954870333990141982) (lf 121506572230797) (lf 121506572230797)) (node (lf 1135009372759752860) (lf 1008898685172187176) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 130307497681061) (lf 1080987067414741036) (lf 130307497681061) (lf 130307497681061)) (node (lf 3514795) (lf 7305703361494888349704) (lf 3514795) (lf 3514795))) (node (node (lf 8412526040113556504708) (lf 1144021519279570988) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679555) (lf 1117010364996714582) (lf 1679555) (lf 1679555)) (node (lf 9298226494919463764140) (lf 1035953272043389028) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3522875) (lf 8707754992490189996044) (lf 3522875) (lf 3522875)))) (node (node (node (lf 145138219417609) (lf 3408255) (lf 8191345245313766752282) (lf 145138219417609)) (node (lf 130853696299174) (lf 16107765955) (lf 130853696299174) (lf 130853696299174)) (node (lf 16711950549) (lf 8412670146501176623132) (lf 16711950549) (lf 16711950549)) (node (lf 2023655) (lf 108863664209934) (lf 2023655) (lf 2023655))) (node (node (lf 1237015) (lf 131954482806808) (lf 9445804931310846591046) (lf 1237015)) (node (lf 3825639465) (lf 138554572824700) (lf 3825639465) (lf 3825639465)) (node (lf 105785658228184424664121374) (lf 1080966176425066536) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445881521099733975230) (lf 130853897093200) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 122056462254230) (lf 774711504212951080) (lf 122056462254230) (lf 122056462254230)) (node (lf 17114341567) (lf 131952939237420) (lf 17114341567) (lf 17114341567)) (node (lf 131407143526599) (lf 900825490267832366) (lf 131407143526599) (lf 131407143526599)) (node (lf 3244303) (lf 1071931485487497224) (lf 3244303) (lf 3244303))) (node (node (lf 26940786647049) (lf 109964250480692) (lf 26940786647049) (lf 26940786647049)) (node (lf 15906480269) (lf 1144050654458658936) (lf 15906480269) (lf 15906480269)) (node (lf 140203773485287) (lf 1117024663211278420) (lf 140203773485287) (lf 140203773485287)) (node (lf 3342663) (lf 9445795892225754628108) (lf 3342663) (lf 3342663)))) (node (node (node (lf 6198790635083801870468) (lf 98965711314996) (lf 8781541981979301953572) (lf 6198790635083801870468)) (node (lf 106114751783057) (lf 131955624009812) (lf 106114751783057) (lf 106114751783057)) (node (lf 6376104027) (lf 9150620974244193681436) (lf 6376104027) (lf 6376104027)) (node (lf 17114833147) (lf 891811142845382682) (lf 17114833147) (lf 17114833147))) (node (node (lf 1253401) (lf 109961632899100) (lf 9445804944504986124382) (lf 1253401)) (node (lf 16711622809) (lf 783712106733486108) (lf 16711622809) (lf 16711622809)) (node (lf 70925010329693) (lf 1080989266169593896) (lf 70925010329693) (lf 70925010329693)) (node (lf 14167680481138641207360) (lf 6051162634893771505672) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 1297089471254331416) (lf 1008898684836642856) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 141300197744817) (lf 864790094165835828) (lf 141300197744817) (lf 141300197744817)) (node (lf 893035) (lf 1080989266572247086) (lf 893035) (lf 893035)) (node (lf 3211553) (lf 76971182768140) (lf 3211553) (lf 3211553))) (node (node (lf 828759099802173604) (lf 1135014320561684532) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 184724396580942) (lf 7895918118056491204636) (lf 184724396580942) (lf 184724396580942)) (node (lf 140753663525040) (lf 1144052859924365436) (lf 140753663525040) (lf 140753663525040)) (node (lf 3539287) (lf 96762392346638) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1204363) (lf 3342701) (lf 1153042459476590606) (lf 1204363)) (node (lf 7315234829) (lf 954870336271843392) (lf 7315234829) (lf 7315234829)) (node (lf 958549) (lf 8264916049926136627228) (lf 958549) (lf 958549)) (node (lf 9224480056518695862450) (lf 806229005090111500) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1216014782356905990) (lf 138551552508028) (lf 8781541988576371720240) (lf 1216014782356905990)) (node (lf 1532083) (lf 1035951072684589152) (lf 1532083) (lf 1532083)) (node (lf 68725718605853) (lf 8412724190796216795166) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599021) (lf 98418102501424) (lf 16980599021) (lf 16980599021))) (node (node (lf 1286173) (lf 774706006654812190) (lf 1286173) (lf 1286173)) (node (lf 16980123829) (lf 1008893187614048286) (lf 16980123829) (lf 16980123829)) (node (lf 15504007331) (lf 1026930677746794540) (lf 15504007331) (lf 15504007331)) (node (lf 9482770506747171700928) (lf 7305604282303086018568) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 125906229436579) (lf 963877534184423468) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489772093634) (lf 126457260146790) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 132507057823949) (lf 9298276011418640646208) (lf 132507057823949) (lf 132507057823949)) (node (lf 3375413) (lf 8707601870102859120652) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4764852231) (lf 3449251) (lf 8191147086930162090010) (lf 4764852231)) (node (lf 1433647) (lf 1144021520621748288) (lf 1433647) (lf 1433647)) (node (lf 9076798001593970114710) (lf 9297996768450533867548) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549845) (lf 999897532962947084) (lf 16980549845) (lf 16980549845))) (node (node (lf 14161240211) (lf 109964250251288) (lf 990900775847329862) (lf 14161240211)) (node (lf 1564851) (lf 1135032463510175844) (lf 1564851) (lf 1564851)) (node (lf 9298167940976811344028) (lf 9371720700947792756776) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 115457138711704186634747966) (lf 1062958375723958342) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1302559) (lf 1008913529518686238) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 1116985076229275688) (lf 4362592303) (lf 4362592303)) (node (lf 129757741858980) (lf 8486529189186280128556) (lf 129757741858980) (lf 129757741858980)) (node (lf 3211529) (lf 8707655911099364409352) (lf 3211529) (lf 3211529))) (node (node (lf 6912548903) (lf 1026916381881040942) (lf 6912548903) (lf 6912548903)) (node (lf 1695939) (lf 131956428898400) (lf 1695939) (lf 1695939)) (node (lf 69826438291503) (lf 131956832010342) (lf 69826438291503) (lf 69826438291503)) (node (lf 3440961) (lf 999876089399083020) (lf 3440961) (lf 3440961)))) (node (node (node (lf 92919001325703) (lf 83572548526104) (lf 9445795899922336022554) (lf 92919001325703)) (node (lf 1450033) (lf 138551888470140) (lf 1450033) (lf 1450033)) (node (lf 16711852185) (lf 1080981568782778396) (lf 16711852185) (lf 16711852185)) (node (lf 13872528070710259515448) (lf 120958292295694) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5838725143) (lf 1135014318682636312) (lf 1153042459476590672) (lf 5838725143)) (node (lf 8120705081) (lf 1135043458626453624) (lf 8120705081) (lf 8120705081)) (node (lf 140202833862863) (lf 1026930677478359080) (lf 140202833862863) (lf 140202833862863)) (node (lf 70927023841401) (lf 140754065293392) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 999903581552459926) (lf 810740301231980584) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819226783) (lf 810743600102408238) (lf 12819226783) (lf 12819226783)) (node (lf 1108012517094375590) (lf 954873083842953262) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3178773) (lf 8781641045777941495816) (lf 3178773) (lf 3178773))) (node (node (lf 3825606697) (lf 963877534721294388) (lf 3825606697) (lf 3825606697)) (node (lf 7449747535) (lf 1080949682676662296) (lf 7449747535) (lf 7449747535)) (node (lf 8855513644349823500462) (lf 9298185957018279116896) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3260747) (lf 990876586591076366) (lf 3260747) (lf 3260747)))) (node (node (node (lf 7379454317793767399558) (lf 105562781081664) (lf 1062939679261327396) (lf 7379454317793767399558)) (node (lf 106114751766673) (lf 1135023667417153620) (lf 106114751766673) (lf 106114751766673)) (node (lf 6376087579) (lf 9372062967922403770396) (lf 6376087579) (lf 6376087579)) (node (lf 17114816747) (lf 990890334647713818) (lf 17114816747) (lf 17114816747))) (node (node (lf 10268893321) (lf 963877533110681628) (lf 10268893321) (lf 10268893321)) (node (lf 11585104751532957909018) (lf 109961632940060) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8657838175) (lf 1144046258022760488) (lf 8657838175) (lf 8657838175)) (node (lf 141304358969585) (lf 8117197971152999383048) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1335331) (lf 1035920282600914984) (lf 1335331) (lf 1335331)) (node (lf 141300197695665) (lf 864793392700719162) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040960235) (lf 131954818629690) (lf 16040960235) (lf 16040960235)) (node (lf 3195173) (lf 1071933684510212108) (lf 3195173) (lf 3195173))) (node (node (lf 828759099802157192) (lf 109963646165050) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 22549364817) (lf 9371657643955939688476) (lf 22549364817) (lf 22549364817)) (node (lf 111830139851395718072385586) (lf 98415417606152) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3195229) (lf 1071953475719790606) (lf 3195229) (lf 3195229)))))) (node (node (node (node (node (lf 286739) (lf 3211615) (lf 1062958370958917646) (lf 286739)) (node (lf 3959808035) (lf 1008913531397734458) (lf 3959808035) (lf 3959808035)) (node (lf 14430150867) (lf 7822176177757792567324) (lf 14430150867) (lf 14430150867)) (node (lf 2007219) (lf 891787497708085256) (lf 2007219) (lf 2007219))) (node (node (lf 17985404941) (lf 117660831580246) (lf 8781641061171104284708) (lf 17985404941)) (node (lf 132503030800529) (lf 1026938372113596502) (lf 132503030800529) (lf 132503030800529)) (node (lf 14832853203) (lf 7822194193255813709854) (lf 14832853203) (lf 14832853203)) (node (lf 70926889607261) (lf 1153019921233346586) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 10404224882845128286226) (lf 1035913685531148316) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12953542837) (lf 131951865495580) (lf 12953542837) (lf 12953542837)) (node (lf 15101321437) (lf 9297942734051098345516) (lf 15101321437) (lf 15101321437)) (node (lf 141304358772929) (lf 693629111150690312) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1351717) (lf 1134999474403246120) (lf 1351717) (lf 1351717)) (node (lf 21744091220) (lf 1116994971833925690) (lf 21744091220) (lf 21744091220)) (node (lf 1941613) (lf 1117024661466447930) (lf 1941613) (lf 1941613)) (node (lf 3162411) (lf 693631313797922828) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597603) (lf 3342703) (lf 1153052355081388046) (lf 1597603)) (node (lf 11879686309) (lf 1026926277485690944) (lf 11879686309) (lf 11879686309)) (node (lf 52232641372183) (lf 900815593455075356) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121131061) (lf 806241099718197260) (lf 8121131061) (lf 8121131061))) (node (node (lf 96766755176584) (lf 711652313336627224) (lf 1071953475720052784) (lf 96766755176584)) (node (lf 12416622757) (lf 1135030260728823904) (lf 12416622757) (lf 12416622757)) (node (lf 12839492374438441861204) (lf 9371972897029367824414) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224653533) (lf 1062947930162167856) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6241361947) (lf 837756401438113822) (lf 6241361947) (lf 6241361947)) (node (lf 16980025517) (lf 1144001176435408926) (lf 16980025517) (lf 16980025517)) (node (lf 7315693667) (lf 1080980470344876076) (lf 7315693667) (lf 7315693667)) (node (lf 3162371) (lf 8781343808202534502408) (lf 3162371) (lf 3162371))) (node (node (lf 125905424130181) (lf 1035935128222482476) (lf 125905424130181) (lf 125905424130181)) (node (lf 13490512009) (lf 1008922874427998292) (lf 13490512009) (lf 13490512009)) (node (lf 139104127590605) (lf 1135023667752697940) (lf 139104127590605) (lf 139104127590605)) (node (lf 3408183) (lf 8117360102938608271372) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355786375) (lf 3375485) (lf 8117459189826991996954) (lf 13355786375)) (node (lf 4228243471) (lf 123158725222496) (lf 4228243471) (lf 4228243471)) (node (lf 15101255881) (lf 1008916278163537948) (lf 15101255881) (lf 15101255881)) (node (lf 9298276040562678857908) (lf 1071955127001006092) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 5704687641) (lf 1008889888743620632) (lf 8191345269503022563398) (lf 5704687641)) (node (lf 2023615) (lf 1135033559263707238) (lf 2023615) (lf 2023615)) (node (lf 69825498701911) (lf 8412499016312405999656) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358887647) (lf 120958292295760) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 4228112399) (lf 131954482855966) (lf 4228112399) (lf 4228112399)) (node (lf 8523341883) (lf 837764098355052588) (lf 8523341883) (lf 8523341883)) (node (lf 7449927779) (lf 9298276000423524368428) (lf 7449927779) (lf 7449927779)) (node (lf 3195149) (lf 8191246156226359771144) (lf 3195149) (lf 3195149))) (node (node (lf 15503515811) (lf 1116999921649516590) (lf 15503515811) (lf 15503515811)) (node (lf 1925315) (lf 131956697333860) (lf 1925315) (lf 1925315)) (node (lf 140203907735787) (lf 139654084493438) (lf 140203907735787) (lf 140203907735787)) (node (lf 3227973) (lf 8707854071681992327180) (lf 3227973) (lf 3227973)))) (node (node (node (lf 110510650499205) (lf 107212988088350) (lf 8707655926492527198244) (lf 110510650499205)) (node (lf 1369121227842879528) (lf 1008922874092453972) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1117015867253227720) (lf 9371954881531346681884) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2056315) (lf 135804584968206) (lf 2056315) (lf 2056315))) (node (node (lf 14429659287) (lf 774704907143184412) (lf 1153051255569743952) (lf 14429659287)) (node (lf 12416622745) (lf 702645114417414168) (lf 12416622745) (lf 12416622745)) (node (lf 8265145767599913156766) (lf 8265096200508301541416) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023611969) (lf 1153042462899437660) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 6509813785) (lf 878307491728326696) (lf 6509813785) (lf 6509813785)) (node (lf 8657575999) (lf 1008901983707070510) (lf 8657575999) (lf 8657575999)) (node (lf 8121016361) (lf 1117002670428586030) (lf 8121016361) (lf 8121016361)) (node (lf 3227927) (lf 8781713103371979554824) (lf 3227927) (lf 3227927))) (node (node (lf 92919941079177) (lf 1035926879670681652) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449862223) (lf 9371702677753190219800) (lf 7449862223) (lf 7449862223)) (node (lf 132507192107185) (lf 9372063005305799114848) (lf 132507192107185) (lf 132507192107185)) (node (lf 3260753) (lf 90165322481678) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 122052099571726) (lf 1204357)) (node (lf 1342130966965370914) (lf 1116994971498381370) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14430134419) (lf 1080956280014962716) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 1062924286098300936) (lf 2023603) (lf 2023603))) (node (node (lf 95118293082253) (lf 125357412974692) (lf 9445732855025110859812) (lf 95118293082253)) (node (lf 8855234388183685070992) (lf 1117010368419266646) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16846151899) (lf 1080958479172468766) (lf 16846151899) (lf 16846151899)) (node (lf 14020102025499227619420) (lf 98417297195044) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 102815008792731) (lf 1116999920441557020) (lf 102815008792731) (lf 102815008792731)) (node (lf 12550840493) (lf 756691608480841758) (lf 12550840493) (lf 12550840493)) (node (lf 140752589668572) (lf 9371783753541599313964) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224686273) (lf 74772159512584) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 55528894341157) (lf 783720902490964012) (lf 55528894341157) (lf 55528894341157)) (node (lf 21744091220) (lf 1026926277821235264) (lf 21744091220) (lf 21744091220)) (node (lf 1639378441399517284) (lf 1080987068756918336) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3326251) (lf 8781343810401557757964) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074117765) (lf 3424627) (lf 8117306067439661121562) (lf 11074117765)) (node (lf 15906250925) (lf 131954281373760) (lf 15906250925) (lf 15906250925)) (node (lf 14430134471) (lf 9150368772665060474908) (lf 14430134471) (lf 14430134471)) (node (lf 7852564565) (lf 98415686582284) (lf 7852564565) (lf 7852564565))) (node (node (lf 11812348040) (lf 774702708119928856) (lf 8781641067768174051376) (lf 11812348040)) (node (lf 516119) (lf 1035953267949748324) (lf 516119) (lf 516119)) (node (lf 12839492374438441811996) (lf 6420241649148895789096) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980549869) (lf 1153019922709741616) (lf 16980549869) (lf 16980549869))) (node (node (lf 6241361933) (lf 109961767116830) (lf 6241361933) (lf 6241361933)) (node (lf 1135012671697354924) (lf 109962438246440) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 827429) (lf 8265105209906579554348) (lf 827429) (lf 827429)) (node (lf 3326211) (lf 8117306057544056471560) (lf 3326211) (lf 3326211))) (node (node (lf 8412526040113757855906) (lf 1116999921515298860) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 876635) (lf 1008923973939626070) (lf 876635) (lf 876635)) (node (lf 9298240007368016167084) (lf 1117015866312949856) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3359035) (lf 9445525676248111906828) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1188972293469052934) (lf 3539325) (lf 1062934181703188506) (lf 1188972293469052934)) (node (lf 131404458762415) (lf 126457260105830) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430052505) (lf 1117002669220626460) (lf 14430052505) (lf 14430052505)) (node (lf 974935) (lf 98417296834574) (lf 974935) (lf 974935))) (node (node (lf 1243039680132481042) (lf 1035911486507892760) (lf 8781650087062056714310) (lf 1243039680132481042)) (node (lf 9076653869361316282518) (lf 136355549110392) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825364451359) (lf 9371729708147047514152) (lf 69825364451359) (lf 69825364451359)) (node (lf 140203773386943) (lf 135804584968272) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 122606218076311) (lf 1135014319085289502) (lf 122606218076311) (lf 122606218076311)) (node (lf 12953575611) (lf 963864887921655852) (lf 12953575611) (lf 12953575611)) (node (lf 6912794663) (lf 900818893197967406) (lf 6912794663) (lf 6912794663)) (node (lf 3326221) (lf 990866690986868744) (lf 3326221) (lf 3326221))) (node (node (lf 8486285992611741450374) (lf 864790093830291508) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8634058124478226382986) (lf 138554572406908) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 140203907735759) (lf 8412724220483030745172) (lf 140203907735759) (lf 140203907735759)) (node (lf 3162439) (lf 8781650055176219508748) (lf 3162439) (lf 3162439)))) (node (node (node (lf 110511187435657) (lf 107213927612460) (lf 8117459195324550135844) (lf 110511187435657)) (node (lf 106114751783081) (lf 1035944471856726100) (lf 106114751783081) (lf 106114751783081)) (node (lf 1117015867253129368) (lf 9298185919634883772444) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8523833451) (lf 140754065293326) (lf 8523833451) (lf 8523833451))) (node (node (lf 14429708439) (lf 878304192388087836) (lf 9445732885811436437596) (lf 14429708439)) (node (lf 16711688377) (lf 711654512695427100) (lf 16711688377) (lf 16711688377)) (node (lf 9371950412022486253726) (lf 9150593959243499175976) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926620958785) (lf 1153057309192093790) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 6510092317) (lf 954870334661230632) (lf 6510092317) (lf 6510092317)) (node (lf 11806492703664705568816) (lf 1116988374764159022) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 197920146882600) (lf 9150593962542034059310) (lf 197920146882600) (lf 197920146882600)) (node (lf 3277083) (lf 738667307118739468) (lf 3277083) (lf 3277083))) (node (node (lf 101716168319113) (lf 1116991672963498036) (lf 101716168319113) (lf 101716168319113)) (node (lf 16040714439) (lf 1080987066072563736) (lf 16040714439) (lf 16040714439)) (node (lf 132507124990128) (lf 1117024664419237990) (lf 132507124990128) (lf 132507124990128)) (node (lf 3408215) (lf 1071946878649925646) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 999920069864292366) (lf 1204359)) (node (lf 7315267629) (lf 109964048818240) (lf 7315267629) (lf 7315267629)) (node (lf 6241820755) (lf 6862963500321660567580) (lf 6241820755) (lf 6241820755)) (node (lf 1859795) (lf 98415686041612) (lf 1859795) (lf 1859795))) (node (node (lf 7527046286980976582794) (lf 136349106659448) (lf 8117459201921619902512) (lf 7527046286980976582794)) (node (lf 434227) (lf 1026943869671735392) (lf 434227) (lf 434227)) (node (lf 9224371956933029675162) (lf 8264979101420431556638) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224768221) (lf 1112511164757819428) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 8043618172539944263818) (lf 1144021518205829148) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16980074653) (lf 864777999537930270) (lf 16980074653) (lf 16980074653)) (node (lf 15772459235) (lf 9371810775139363586092) (lf 15772459235) (lf 15772459235)) (node (lf 141303956119745) (lf 1071931485486956552) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 95119098552483) (lf 878307491996762156) (lf 95119098552483) (lf 95119098552483)) (node (lf 1468229558850871302) (lf 1144019868133081152) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 139104396091627) (lf 1117024661869101120) (lf 139104396091627) (lf 139104396091627)) (node (lf 3244337) (lf 738667310071709708) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4764803079) (lf 3375481) (lf 7305703371390492999706) (lf 4764803079)) (node (lf 130303739076749) (lf 1135012668542779456) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430036119) (lf 8264979100320919928860) (lf 14430036119) (lf 14430036119)) (node (lf 16712114389) (lf 990890333708189708) (lf 16712114389) (lf 16712114389))) (node (node (lf 221203) (lf 864774700667502616) (lf 9445732861622180626480) (lf 221203)) (node (lf 1515687) (lf 1117018061242564708) (lf 1515687) (lf 1515687)) (node (lf 139103053717661) (lf 8264916056523206393896) (lf 139103053717661) (lf 139103053717661)) (node (lf 2089087) (lf 990900781685899334) (lf 2089087) (lf 2089087))) (node (node (lf 14832345243) (lf 963857191004717086) (lf 14832345243) (lf 14832345243)) (node (lf 1135012671294636188) (lf 1026913083681701928) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 134706081079461) (lf 9150593961442522431532) (lf 134706081079461) (lf 134706081079461)) (node (lf 3547567) (lf 792708306576998408) (lf 3547567) (lf 3547567))) (node (node (lf 8412526040113757855876) (lf 864786795295408174) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1794253) (lf 1144031962760986710) (lf 1794253) (lf 1794253)) (node (lf 9298240007367613317292) (lf 131956697792612) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3350935) (lf 8781541968785162420236) (lf 3350935) (lf 3350935)))) (node (node (node (lf 84122371432583) (lf 3441023) (lf 8707854079378573721626) (lf 84122371432583)) (node (lf 130854635831471) (lf 136352864755832) (lf 130854635831471) (lf 130854635831471)) (node (lf 15101239449) (lf 1080980469271134236) (lf 15101239449) (lf 15101239449)) (node (lf 2023639) (lf 135802974158862) (lf 2023639) (lf 2023639))) (node (node (lf 2080579607) (lf 1116976279800709144) (lf 999920069864292432) (lf 2080579607)) (node (lf 8120639541) (lf 139654083993726) (lf 8120639541) (lf 8120639541)) (node (lf 105785658228184424395685918) (lf 8265006128515753967656) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 9445881518900173848766) (lf 135805658841168) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 999903581552459926) (lf 878296496611885096) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819325103) (lf 1116987275252531244) (lf 12819325103) (lf 12819325103)) (node (lf 131407143297191) (lf 7822284274044454305838) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260687) (lf 1152996279988125704) (lf 3260687) (lf 3260687))) (node (node (lf 3288670245) (lf 954862086377865268) (lf 3288670245) (lf 3288670245)) (node (lf 129757137707148) (lf 1144052853481914492) (lf 129757137707148) (lf 129757137707148)) (node (lf 140203773452463) (lf 1135039061720793172) (lf 140203773452463) (lf 140203773452463)) (node (lf 3162443) (lf 738675003700232206) (lf 3162443) (lf 3162443)))) (node (node (node (lf 7379382255801213173892) (lf 107214464483380) (lf 9445624768634053771300) (lf 7379382255801213173892)) (node (lf 132504104607919) (lf 1117009265149542484) (lf 132504104607919) (lf 132504104607919)) (node (lf 6241869851) (lf 1117024659453181980) (lf 6241869851) (lf 6241869851)) (node (lf 16980599019) (lf 1112497969947000858) (lf 16980599019) (lf 16980599019))) (node (node (lf 204823) (lf 109964250284060) (lf 204823) (lf 204823)) (node (lf 9150449853405299277976) (lf 810733704497758236) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6510338141) (lf 1080990365681238056) (lf 6510338141) (lf 6510338141)) (node (lf 141304359002361) (lf 6493884492663606050824) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1297089473536049180) (lf 1008913530189774888) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 12953526449) (lf 109963243552820) (lf 12953526449) (lf 12953526449)) (node (lf 909419) (lf 9298276001523035996206) (lf 909419) (lf 909419)) (node (lf 3244321) (lf 990868890009583628) (lf 3244321) (lf 3244321))) (node (node (lf 792726454291169416) (lf 1144013270727770164) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 22549241934) (lf 8264852999531353325596) (lf 22549241934) (lf 22549241934)) (node (lf 1007733) (lf 98418102820912) (lf 1007733) (lf 1007733)) (node (lf 3391835) (lf 990888681219162126) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335435) (lf 3162479) (lf 1062971565098647566) (lf 1335435)) (node (lf 26941055082509) (lf 963875882702389312) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832804051) (lf 1080958479038251036) (lf 14832804051) (lf 14832804051)) (node (lf 2007157) (lf 1112473779751305228) (lf 2007157) (lf 2007157))) (node (node (lf 1216014783430647814) (lf 139647641542782) (lf 9445624775231123537968) (lf 1216014783430647814)) (node (lf 1466531) (lf 131956428857440) (lf 1466531) (lf 1466531)) (node (lf 68725987057749) (lf 1080987066475216926) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599005) (lf 990890336124108848) (lf 16980599005) (lf 16980599005))) (node (node (lf 237595) (lf 878296495940796446) (lf 237595) (lf 237595)) (node (lf 12953428125) (lf 1026907586123563038) (lf 12953428125) (lf 12953428125)) (node (lf 15772442787) (lf 1135017068803883052) (lf 15772442787) (lf 15772442787)) (node (lf 9482770506747171569856) (lf 693629114774667272) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 99517413531813) (lf 1008900883859898412) (lf 99517413531813) (lf 99517413531813)) (node (lf 7896134315035445444742) (lf 16107765904) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132507057823917) (lf 9372062987713613070400) (lf 132507057823917) (lf 132507057823917)) (node (lf 3391797) (lf 8781388846397831544844) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764917767) (lf 3473785) (lf 8707655920994969059354) (lf 4764917767)) (node (lf 3288719375) (lf 116561655455828) (lf 3288719375) (lf 3288719375)) (node (lf 15101255893) (lf 9371783744745506291740) (lf 15101255893) (lf 15101255893)) (node (lf 16980549813) (lf 1112511163147206668) (lf 16980549813) (lf 16980549813))) (node (node (lf 945853788618670227) (lf 954846693215076376) (lf 999907975236288582) (lf 945853788618670227)) (node (lf 1466535) (lf 1144039659006836836) (lf 1466535) (lf 1466535)) (node (lf 9298167940976811278492) (lf 6641611585233067819048) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 115457138711704186634616894) (lf 1071965574978715718) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 2080595983) (lf 1026907585788018718) (lf 2080595983) (lf 2080595983)) (node (lf 4362592287) (lf 1134999474738790440) (lf 4362592287) (lf 4362592287)) (node (lf 134155788370084) (lf 9150611975841031946284) (lf 134155788370084) (lf 134155788370084)) (node (lf 3227913) (lf 8781442887394336833544) (lf 3227913) (lf 3227913))) (node (node (lf 6912598055) (lf 1035923581135798318) (lf 6912598055) (lf 6912598055)) (node (lf 1794255) (lf 1117015862554853472) (lf 1794255) (lf 1794255)) (node (lf 13503584176538450182222) (lf 1117019164847833190) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3522881) (lf 1062926485121794060) (lf 3522881) (lf 3522881)))) (node (node (node (lf 110511187370119) (lf 107212585435160) (lf 7305703376888051138596) (lf 110511187370119)) (node (lf 26941189365801) (lf 139651399639166) (lf 26941189365801) (lf 26941189365801)) (node (lf 16711950537) (lf 9371909845535072895004) (lf 16711950537) (lf 16711950537)) (node (lf 17249018101) (lf 135804450734094) (lf 17249018101) (lf 17249018101))) (node (node (lf 84023517438318590189256710) (lf 1143997877564981272) (lf 1062971565098647632) (lf 84023517438318590189256710)) (node (lf 8120639529) (lf 1144050654123114616) (lf 8120639529) (lf 8120639529)) (node (lf 140202833862815) (lf 1035937876733116456) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023841377) (lf 999920075568562268) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 2080612377) (lf 878300894658461736) (lf 2080612377) (lf 2080612377)) (node (lf 17114325167) (lf 837765197866680366) (lf 17114325167) (lf 17114325167)) (node (lf 1108016365720617126) (lf 1008916279371497518) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3195157) (lf 9445723832432693313544) (lf 3195157) (lf 3195157))) (node (node (lf 3288670217) (lf 1008905281906409524) (lf 3288670217) (lf 3288670217)) (node (lf 5436465167) (lf 6420223625954293252120) (lf 5436465167) (lf 5436465167)) (node (lf 9372026984762365821102) (lf 1117024664016584800) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3342667) (lf 1062934181702746126) (lf 3342667) (lf 3342667)))) (node (node (node (lf 7379454317793767399556) (lf 107215269789760) (lf 1071946878650286116) (lf 7379454317793767399556)) (node (lf 132504104607917) (lf 1144030862913814612) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107586587) (lf 6346436652957855711262) (lf 6107586587) (lf 6107586587)) (node (lf 17114816731) (lf 999897533902471194) (lf 17114816731) (lf 17114816731))) (node (node (lf 12416393353) (lf 1008892087766876188) (lf 12416393353) (lf 12416393353)) (node (lf 12819325083) (lf 954848892573876252) (lf 12819325083) (lf 12819325083)) (node (lf 70925010313297) (lf 9298275998224501112872) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358969569) (lf 8190984947447971807240) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 303139) (lf 131952670761000) (lf 303139) (lf 303139)) (node (lf 1153027620231119024) (lf 954865385248292922) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906726115) (lf 1144024268998164538) (lf 15906726115) (lf 15906726115)) (node (lf 3227941) (lf 1152998479010840588) (lf 3227941) (lf 3227941))) (node (node (lf 3154485283) (lf 109964250529850) (lf 3154485283) (lf 3154485283)) (node (lf 5839167571) (lf 6346436651858344083484) (lf 5839167571) (lf 5839167571)) (node (lf 2023669) (lf 806229004821676040) (lf 2023669) (lf 2023669)) (node (lf 3244381) (lf 1153018270220419086) (lf 3244381) (lf 3244381)))))) (node (node (node (node (node (lf 141839281831942) (lf 3277151) (lf 1071965570347876366) (lf 141839281831942)) (node (lf 1342104577880981538) (lf 1026922978950807610) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 14698586323) (lf 8264898035527627112476) (lf 14698586323) (lf 14698586323)) (node (lf 2056439) (lf 98415418146824) (lf 2056439) (lf 2056439))) (node (node (lf 17985536013) (lf 123154967126112) (lf 9445723847825856102436) (lf 17985536013)) (node (lf 132504104607889) (lf 1026938375871692886) (lf 132504104607889) (lf 132504104607889)) (node (lf 16846135515) (lf 7895981169550786134046) (lf 16846135515) (lf 16846135515)) (node (lf 70926889492573) (lf 806241101328810020) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10404368998033204142098) (lf 131951865454620) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12953542829) (lf 1116978479159509020) (lf 12953542829) (lf 12953542829)) (node (lf 141302345490653) (lf 7822257251347178405932) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224751857) (lf 738665108095483912) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 29140078370853) (lf 1135014319756378152) (lf 29140078370853) (lf 29140078370853)) (node (lf 2654292) (lf 1135009370343440442) (lf 2654292) (lf 2654292)) (node (lf 59930565189677) (lf 1135039059975962682) (lf 59930565189677) (lf 59930565189677)) (node (lf 3195179) (lf 8117261023746805940236) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 6493992588950267789338) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 1026927930309902400) (lf 97318390243469) (lf 97318390243469)) (node (lf 12618104422856248672278) (lf 8264925057125391384604) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389566565) (lf 891811141905858572) (lf 8389566565) (lf 8389566565))) (node (node (lf 9731932296) (lf 878288798956634136) (lf 1153018270220681264) (lf 9731932296)) (node (lf 16443154597) (lf 1135030264486920288) (lf 16443154597) (lf 16443154597)) (node (lf 12839366271999406669852) (lf 1117024659587399710) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17249050861) (lf 1062946277069520944) (lf 17249050861) (lf 17249050861))) (node (node (lf 51129237069837) (lf 878304192522305566) (lf 51129237069837) (lf 51129237069837)) (node (lf 16980025501) (lf 774711504548495400) (lf 16980025501) (lf 16980025501)) (node (lf 893029) (lf 9150539918246993887276) (lf 893029) (lf 893029)) (node (lf 3195139) (lf 6493992579054663139336) (lf 3195139) (lf 3195139))) (node (node (lf 125906229502117) (lf 131952939196460) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490503816) (lf 1117009265485086804) (lf 13490503816) (lf 13490503816)) (node (lf 139104127590573) (lf 1144030867007455316) (lf 139104127590573) (lf 139104127590573)) (node (lf 3424567) (lf 8191147079233580695564) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355901063) (lf 3391869) (lf 9445624763136495632410) (lf 13355901063)) (node (lf 7449468943) (lf 123158725681248) (lf 7449468943) (lf 7449468943)) (node (lf 16711950551) (lf 1026930676673052700) (lf 16711950551) (lf 16711950551)) (node (lf 991351) (lf 1153019920293822476) (lf 991351) (lf 991351))) (node (node (lf 5704687645) (lf 1008913529116033048) (lf 8707854103567829532742) (lf 5704687645)) (node (lf 1368215) (lf 1135033563021803622) (lf 1368215) (lf 1368215)) (node (lf 53332690001951) (lf 8486285992607378423848) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358887615) (lf 120954265763920) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6375596047) (lf 1116979578335592478) (lf 6375596047) (lf 6375596047)) (node (lf 4228243487) (lf 864785696119324716) (lf 4228243487) (lf 4228243487)) (node (lf 6913024071) (lf 9372062976718496792620) (lf 6913024071) (lf 6913024071)) (node (lf 3244301) (lf 8707754990291166740488) (lf 3244301) (lf 3244301))) (node (node (lf 11745419399) (lf 1135002772938129454) (lf 11745419399) (lf 11745419399)) (node (lf 1925339) (lf 1117018061578109028) (lf 1925339) (lf 1925339)) (node (lf 140203907735783) (lf 1135043458961997944) (lf 140203907735783) (lf 140203907735783)) (node (lf 3260741) (lf 8781641047976964751372) (lf 3260741) (lf 3260741)))) (node (node (node (lf 92919001325701) (lf 92368641548328) (lf 8781442902787499622436) (lf 92919001325701)) (node (lf 1369129474381430828) (lf 1008922877850550356) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1008923978503880856) (lf 8486529180390187106332) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 8523849851) (lf 129754385448974) (lf 8523849851) (lf 8523849851))) (node (node (lf 10671546515) (lf 783712106397941788) (lf 1153052355081388112) (lf 10671546515)) (node (lf 16711622837) (lf 109961364504600) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918371161194654) (lf 1080980470076440616) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926889590881) (lf 1153057309057876060) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 6510092319) (lf 109962438205480) (lf 6510092319) (lf 6510092319)) (node (lf 4362543153) (lf 1026916382216585262) (lf 4362543153) (lf 4362543153)) (node (lf 8120999977) (lf 1135017068938100782) (lf 8120999977) (lf 8120999977)) (node (lf 3162395) (lf 9445795890026731372552) (lf 3162395) (lf 3162395))) (node (node (lf 97318121824393) (lf 1035935128759353396) (lf 97318121824393) (lf 97318121824393)) (node (lf 6375989263) (lf 8412490000317058220056) (lf 6375989263) (lf 6375989263)) (node (lf 141303419363505) (lf 9372081019704308629600) (lf 141303419363505) (lf 141303419363505)) (node (lf 3293521) (lf 990882084149297166) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1335429) (lf 3408231) (lf 129749620490254) (lf 1335429)) (node (lf 1417261) (lf 1116999922454822970) (lf 1417261) (lf 1417261)) (node (lf 14698569875) (lf 9150341751067296202780) (lf 14698569875) (lf 14698569875)) (node (lf 2056419) (lf 1062947927477813256) (lf 2056419) (lf 2056419))) (node (node (lf 6346382602072256233604) (lf 126456924602470) (lf 8781713118765142343716) (lf 6346382602072256233604)) (node (lf 8855301943827497320592) (lf 1135024763170685014) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14967070875) (lf 9150359766565317345310) (lf 14967070875) (lf 14967070875)) (node (lf 14020102025499227553884) (lf 135800692539428) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 120407194820755) (lf 1134992877333479452) (lf 120407194820755) (lf 120407194820755)) (node (lf 12550840477) (lf 774706006990356510) (lf 12550840477) (lf 12550840477)) (node (lf 1859683) (lf 8265006130714777223212) (lf 1859683) (lf 1859683)) (node (lf 141304224555201) (lf 990866690986328072) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 10773348923201055662114) (lf 878297596391964716) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1630279) (lf 131954281414720) (lf 1630279) (lf 1630279)) (node (lf 1639370194860933164) (lf 9150593972437638709312) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3440943) (lf 9445426597056309575692) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1105927) (lf 3506547) (lf 8191093043734633545754) (lf 1105927)) (node (lf 130304007577741) (lf 131954483134528) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134423) (lf 9297942725255005323292) (lf 14430134423) (lf 14430134423)) (node (lf 7852433461) (lf 76973800554508) (lf 7852433461) (lf 7852433461))) (node (node (lf 96766755176584) (lf 783709907374686232) (lf 9445723854422925869104) (lf 96766755176584)) (node (lf 93696104730989123072213014) (lf 1035953271707844708) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103322218709) (lf 6862963506918730334248) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980549853) (lf 1153018270221000752) (lf 16980549853) (lf 16980549853))) (node (node (lf 6241361933) (lf 109964250300446) (lf 6241361933) (lf 6241361933)) (node (lf 1135012671697354908) (lf 954855489643642920) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 7852630117) (lf 9150548925446248644652) (lf 7852630117) (lf 7852630117)) (node (lf 3416479) (lf 8707601867903835865096) (lf 3416479) (lf 3416479))) (node (node (lf 8412490009117514285188) (lf 1135014320024813612) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 181426532859982) (lf 1026938372449140822) (lf 181426532859982) (lf 181426532859982)) (node (lf 8855504637150434525356) (lf 1135030264822464608) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3391803) (lf 891789697402585100) (lf 3391803) (lf 3391803)))) (node (node (node (lf 145137145552902) (lf 3359103) (lf 1071941381092147226) (lf 145137145552902)) (node (lf 104465417232550) (lf 126457260564582) (lf 104465417232550) (lf 104465417232550)) (node (lf 16711868569) (lf 1135017067730141212) (lf 16711868569) (lf 16711868569)) (node (lf 2040055) (lf 98418102239246) (lf 2040055) (lf 2040055))) (node (node (lf 1243039680132513810) (lf 1035935126880305176) (lf 9445732873716808532038) (lf 1243039680132513810)) (node (lf 1515577) (lf 136355549569144) (lf 1515577) (lf 1515577)) (node (lf 69825364418591) (lf 7084360464600666636328) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445881521099734106334) (lf 129754385449040) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 122608365592731) (lf 1144001176099864606) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953575599) (lf 1008900884195442732) (lf 12953575599) (lf 12953575599)) (node (lf 61029808365639) (lf 1080966176827719726) (lf 61029808365639) (lf 61029808365639)) (node (lf 3162383) (lf 999873890375827464) (lf 3162383) (lf 3162383))) (node (node (lf 1384489) (lf 878307492533633076) (lf 1384489) (lf 1384489)) (node (lf 15906611405) (lf 139654084034686) (lf 15906611405) (lf 15906611405)) (node (lf 140203907735727) (lf 1080987070099095636) (lf 140203907735727) (lf 140203907735727)) (node (lf 3227975) (lf 9445732841830971326476) (lf 3227975) (lf 3227975)))) (node (node (node (lf 110512261177481) (lf 95667176431662) (lf 8191246171619522560036) (lf 110512261177481)) (node (lf 97318524493969) (lf 1035944475614822484) (lf 97318524493969) (lf 97318524493969)) (node (lf 1117015867118911640) (lf 9371972895929856196636) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8523833435) (lf 806234503587856410) (lf 8523833435) (lf 8523833435))) (node (node (lf 14429642887) (lf 864776899690758172) (lf 8781713149551467921500) (lf 14429642887)) (node (lf 12416524441) (lf 756690508969213980) (lf 12416524441) (lf 12416524441)) (node (lf 1843297) (lf 9298167911833444024360) (lf 1843297) (lf 1843297)) (node (lf 14167680482238421467232) (lf 1153051258992459884) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 6510092313) (lf 963862688562855976) (lf 6510092313) (lf 6510092313)) (node (lf 12953575601) (lf 1135002773273673774) (lf 12953575601) (lf 12953575601)) (node (lf 1925227) (lf 9298167915131978907694) (lf 1925227) (lf 1925227)) (node (lf 3326235) (lf 792710503452491788) (lf 3326235) (lf 3326235))) (node (node (lf 101716705222793) (lf 1116999922052169780) (lf 101716705222793) (lf 101716705222793)) (node (lf 16040845519) (lf 6346391615862070296604) (lf 16040845519) (lf 16040845519)) (node (lf 1153054011731837104) (lf 1135043461646352504) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 3424599) (lf 1153011673150554126) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335431) (lf 3244397) (lf 1062970465587003406) (lf 1335431)) (node (lf 3020201997) (lf 109964250579008) (lf 3020201997) (lf 3020201997)) (node (lf 696403) (lf 900814493943431196) (lf 696403) (lf 696403)) (node (lf 1859763) (lf 76973800013836) (lf 1859763) (lf 1859763))) (node (node (lf 7527046286980775231620) (lf 136352529252472) (lf 8191246178216592326704) (lf 7527046286980775231620)) (node (lf 483379) (lf 1026943873429831776) (lf 483379) (lf 483379)) (node (lf 1810525) (lf 1144024267119116318) (lf 1810525) (lf 1810525)) (node (lf 17249050875) (lf 1112518861339328548) (lf 17249050875) (lf 17249050875))) (node (node (lf 8043618171440365453450) (lf 756691608145297438) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953493677) (lf 109961767157790) (lf 12953493677) (lf 12953493677)) (node (lf 15369789603) (lf 963880282963492908) (lf 15369789603) (lf 15369789603)) (node (lf 141303419248833) (lf 1152996279987585032) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 99517145063587) (lf 109964250415148) (lf 99517145063587) (lf 99517145063587)) (node (lf 127008023060679) (lf 123158725263456) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104127639781) (lf 1135039060378615872) (lf 139104127639781) (lf 139104127639781)) (node (lf 3309873) (lf 8117306059743079727116) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1543626759) (lf 3408249) (lf 792718202181648410) (lf 1543626759)) (node (lf 15906218125) (lf 1135014321366990912) (lf 15906218125) (lf 15906218125)) (node (lf 122609976631495) (lf 1080966175619760156) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712114357) (lf 990868891822161932) (lf 16712114357) (lf 16712114357))) (node (node (lf 10403111059) (lf 878307490654584856) (lf 8781713125362212110384) (lf 10403111059)) (node (lf 1515671) (lf 1117018065000661092) (lf 1515671) (lf 1515671)) (node (lf 9298167940976811344076) (lf 8412490009113151242280) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70927023726687) (lf 1112510067527876678) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 14832345229) (lf 963877533244899358) (lf 14832345229) (lf 14832345229)) (node (lf 1564735) (lf 1035920282936459304) (lf 1564735) (lf 1564735)) (node (lf 134156258156770) (lf 9298167914032467279916) (lf 134156258156770) (lf 134156258156770)) (node (lf 3383707) (lf 8117360100739585015816) (lf 3383707) (lf 3383707))) (node (node (lf 1368103) (lf 878307492130979886) (lf 1368103) (lf 1368103)) (node (lf 1925325) (lf 1026943870007279712) (lf 1925325) (lf 1925325)) (node (lf 1957999) (lf 1117018065336205412) (lf 1957999) (lf 1957999)) (node (lf 3375425) (lf 9445624755439914237964) (lf 3375425) (lf 3375425)))) (node (node (node (lf 92918464454791) (lf 3506559) (lf 9445723842328297963546) (lf 92918464454791)) (node (lf 1071961176731410598) (lf 136352865214584) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16711852233) (lf 9298113862040845713436) (lf 16711852233) (lf 16711852233)) (node (lf 2039929) (lf 12013142030) (lf 2039929) (lf 2039929))) (node (node (lf 5838675991) (lf 1116999920173121560) (lf 1062970465587003472) (lf 5838675991)) (node (lf 4362543145) (lf 139654084452478) (lf 4362543145) (lf 4362543145)) (node (lf 140202833862875) (lf 9150449844055423057960) (lf 140202833862875) (lf 140202833862875)) (node (lf 9408965512754617893054) (lf 140749501890640) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 122058542669978) (lf 783718703467708456) (lf 122058542669978) (lf 122058542669978)) (node (lf 12819325087) (lf 1135001673762045996) (lf 12819325087) (lf 12819325087)) (node (lf 1108016365720846534) (lf 8265006131814288850990) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3293455) (lf 8191345235418162102280) (lf 3293455) (lf 3293455))) (node (node (lf 31338833158153) (lf 954870335466537012) (lf 31338833158153) (lf 31338833158153)) (node (lf 5436465223) (lf 6346382606463792283672) (lf 5436465223) (lf 5436465223)) (node (lf 9372026984762366017742) (lf 1080987070233313366) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3195211) (lf 792718200033984526) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7379454313395251101828) (lf 102264246198330) (lf 990882084149657636) (lf 7379454313395251101828)) (node (lf 132503030849681) (lf 1117009268907638868) (lf 132503030849681) (lf 132503030849681)) (node (lf 6376087635) (lf 1135039057962696732) (lf 6376087635) (lf 6376087635)) (node (lf 16980599003) (lf 98416626106394) (lf 16980599003) (lf 16980599003))) (node (node (lf 204809) (lf 954848892238331932) (lf 204809) (lf 204809)) (node (lf 1531963) (lf 837755302262030364) (lf 1531963) (lf 1531963)) (node (lf 70925010329681) (lf 1117024660258488360) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304359002353) (lf 7305541231908302716936) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1297089473536049176) (lf 1026913083346157608) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 17248559289) (lf 1008905282241953844) (lf 17248559289) (lf 17248559289)) (node (lf 876643) (lf 9372062977818008420398) (lf 876643) (lf 876643)) (node (lf 3277089) (lf 999876089398542348) (lf 3277089) (lf 3277089))) (node (node (lf 828755251310133384) (lf 1144021519816441908) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 184724396580942) (lf 8412426952121298173980) (lf 184724396580942) (lf 184724396580942)) (node (lf 958547) (lf 129754385539180) (lf 958547) (lf 958547)) (node (lf 3440987) (lf 999895880608120846) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597579) (lf 3211631) (lf 1071978764487606286) (lf 1597579)) (node (lf 59926672416805) (lf 963877535526600768) (lf 59926672416805) (lf 59926672416805)) (node (lf 16443482325) (lf 9150359765465805717532) (lf 16443482325) (lf 16443482325)) (node (lf 8389599349) (lf 738667308125552652) (lf 8389599349) (lf 8389599349))) (node (node (lf 1216014783430770703) (lf 139651064135806) (lf 990888681219424304) (lf 1216014783430770703)) (node (lf 1466515) (lf 131956429316192) (lf 1466515) (lf 1466515)) (node (lf 53332555767837) (lf 1080989265498505246) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224719085) (lf 1112510066051481648) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1946378253) (lf 783713205909569566) (lf 1946378253) (lf 1946378253)) (node (lf 16980123821) (lf 131951999713310) (lf 16980123821) (lf 16980123821)) (node (lf 8634112179769926238370) (lf 1144024268058640428) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9482770506746634698944) (lf 8117261021547782684680) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 125905692598437) (lf 1026915282369413164) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486430125394151096454) (lf 136352864796792) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139104396091597) (lf 9372081002112122585152) (lf 139104396091597) (lf 139104396091597)) (node (lf 3424565) (lf 9445471633052583362572) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4765048839) (lf 3539321) (lf 8781442897289941483546) (lf 4765048839)) (node (lf 7449485359) (lf 116561655914580) (lf 7449485359) (lf 7449485359)) (node (lf 14430150857) (lf 8265006121918684200988) (lf 14430150857) (lf 14430150857)) (node (lf 16443547861) (lf 1062926485121556492) (lf 16443547861) (lf 16443547861))) (node (node (lf 1946361875) (lf 954870333587488792) (lf 1062958370958999622) (lf 1946361875)) (node (lf 1466519) (lf 1144039662764933220) (lf 1466519) (lf 1466519)) (node (lf 9298154428528259072156) (lf 900815594260381736) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 115457101795695841518534718) (lf 1153030368271532102) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6375596059) (lf 1026927928028200990) (lf 6375596059) (lf 6375596059)) (node (lf 8523358271) (lf 1144006673993547816) (lf 8523358271) (lf 8523358271)) (node (lf 1099008066820260004) (lf 1117024660526923820) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3260681) (lf 9445525674049088651272) (lf 3260681) (lf 3260681))) (node (node (lf 11745435815) (lf 131953073414190) (lf 11745435815) (lf 11745435815)) (node (lf 1925327) (lf 1135030261064368224) (lf 1925327) (lf 1925327)) (node (lf 13503516619794991923246) (lf 1144040762612105318) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3547567) (lf 1071933684510752780) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110512261111943) (lf 85771571781660) (lf 792723699739787300) (lf 110512261111943)) (node (lf 35737416622125) (lf 139651400097918) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101141145) (lf 8412724189696705167388) (lf 15101141145) (lf 15101141145)) (node (lf 16712114361) (lf 122052099334158) (lf 16712114361) (lf 16712114361))) (node (node (lf 10268893331) (lf 1144021517937393688) (lf 1071978764487606352) (lf 10268893331)) (node (lf 8120639513) (lf 1144050657881211000) (lf 8120639513) (lf 8120639513)) (node (lf 140202699612375) (lf 131954818482216) (lf 140202699612375) (lf 140202699612375)) (node (lf 70927023841345) (lf 1112511168515915868) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 4362330141) (lf 837761898996252712) (lf 4362330141) (lf 4362330141)) (node (lf 17114325151) (lf 864786795630952494) (lf 17114325151) (lf 17114325151)) (node (lf 9076870067985174806694) (lf 1026930677881012270) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227925) (lf 8707863076682223829000) (lf 3227925) (lf 3227925))) (node (node (lf 3825541129) (lf 1008913530995081268) (lf 3825541129) (lf 3825541129)) (node (lf 6375989319) (lf 7084306412609045069848) (lf 6375989319) (lf 6375989319)) (node (lf 9372026984762097385646) (lf 1135039062526099552) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3178833) (lf 1071941381091704846) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1155211) (lf 13422952587) (lf 1153011673150914596) (lf 1155211)) (node (lf 132503030833297) (lf 1144030866671910996) (lf 132503030833297) (lf 132503030833297)) (node (lf 8255135771) (lf 6420223629252828135454) (lf 8255135771) (lf 8255135771)) (node (lf 17114816699) (lf 1112511164086730778) (lf 17114816699) (lf 17114816699))) (node (node (lf 101165338640520) (lf 1008913529384468508) (lf 101165338640520) (lf 101165338640520)) (node (lf 16845889723) (lf 1008892088102420508) (lf 16845889723) (lf 16845889723)) (node (lf 6510321745) (lf 9372080988917983051816) (lf 6510321745) (lf 6510321745)) (node (lf 141304358969537) (lf 8707493781512778776584) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 11208532131) (lf 131954482937896) (lf 11208532131) (lf 11208532131)) (node (lf 1630403) (lf 1008908580776837178) (lf 1630403) (lf 1630403)) (node (lf 16846266603) (lf 1080980471284400186) (lf 16846266603) (lf 16846266603)) (node (lf 3309861) (lf 6051225687487578062860) (lf 3309861) (lf 3309861))) (node (node (lf 3959808045) (lf 963872584167505978) (lf 3959808045) (lf 3959808045)) (node (lf 6107603027) (lf 6420223628153316507676) (lf 6107603027) (lf 6107603027)) (node (lf 2056437) (lf 806234502379896840) (lf 2056437) (lf 2056437)) (node (lf 3277149) (lf 108857020432398) (lf 3277149) (lf 3277149)))))))
set_option maxRecDepth 524288 in
private def p37390 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd4c51e86d10cfe28344e689c304ea094a51ec5cf13860c5c18289ab03fe283250ec073074d273618b81ff135520a6518882911aa256e22c8a54905305bc5504541905222e42a0845713a1150645c88290a82108c327861d07920f040408a1d13ba28f4319866305660adc17689cd15021b944ad89f4947b22e44ee8423003e006c1e484110c9e0f2c00e89e1147a198c15882b305da273454086e513d227d4339861b0da2171c28f4a3d8c9e17fc3188a8113e21b744f489f506a61b442e3856313c9287645c845d13a12306327863314820ad433148b98c9e18dc17386629053193c45c86630c6a20a4230845d147920a632788b90cc618cc31a86310bfe187441488c1143a29e453486dd14e229f41a986d10b8e158c5364a1d8c3a150432788b90cc618cc3188635118220a42ff8423143a2ae436e8abd06a61b4c8bf8a8a943b108c3278a1d08c6296436e8a5d06a6461250ec0c5143a0d4c36888d10ac627ee2e388cc91832994522846322d520a64608a6510522912460c8c10dd605bc8b4846314b1230650c8a151053118c06291688e6f1cdc41485fa9173150421183c91172115c22e82f305da0adc159864f0782020454888c122d2231437288dd12b719cc8bb86d29183031446048b985e60bb44ad845313f622e2520c5130ab515762e3855c93f728540b78a4492b7004c00582f300f20bb44ad89fa8f3b21243ce49fb80fe45ea4ecc2b7056602040a8495b818a230450c49318cfe1b4a460c2b7056602040b1815112611e8e39b87a3055d150632789fb0cc60bcc173854108a6111c53088c113b1150632789fb0cc60bcc17685410896256a2a0c64f13f6198c2a08a8f08822902547c64f0cc60b9c1798a8f22e32774532916b818a2312547c64f0cc60bcc23382e705da0adc1598081151e273445886e501aa27d48b78922951f193c33182f305da2a3c548ca19018a22d2547c64f0cc60adc15980810dca2a3c06a80c5126245bc53e4a8f85e622e2540c9f10dd627324fdc63713f6276422589d093f718d44fd844b089e28f65408a3c951703144644a81818a22e250ec8dd0dba23624ffc01d00261b4436985cf0b8e10cc8b849fb8c6618c42ff864f0c3a2a1454789fb15021bac36e8a1d15162a441a985630da2171c54449fb8c6a298423088c1818a23022a0c2ed05e61504220845312b72874460816f150115064ad82f305da150445e8a611432111c0b78a6492b70b9c17982ed116227344ec844702de27722a0c5410c96256a4c0c53d0a6e16740d545418c3a15044adc0c505e60bb4159864f116a23344608447118a45a437288d111ba19cc2e386d08a8306ec4ad854113020acc158808113fe0c0c33f867915221b7c547498185660ac4040844b088e29144fd86e5060619fc52e495b85da28742258a148a8318bc14a82f30cbe0bb41678339055e1e8c39b879b054603140c281870316230445688c9088e45a42d385408c3b2604327918b12e618744b1916b0c62198c179816f115118768c5897312fa193c040801d00260bb433185ff0c0a187431986310c6a18dc4bb898512d6256c36e829513120d4c36986d10606130c2e785c712be25ec0e6866b0c96144416680d3086625bc1fe911da23a43ea8c5c0130016462a8c6c1c90b9615728c5c46108ba219c03c9180a31318c4331518786a619cc8c2d17f0da5460e339861aa30301fc053517f87920f04040801f003a004c00584e5229205428bec641055145ee053885aa2f3020403f8138a2ef05442725175814e21ea8b9c0f1059945c60e682cca2df13840ad516d8536194433f861a85530a64154516b930a258c3758972a2d3231446c86eb1169459e10b82191f51459656c8add0dbe28c28b1d06504363e428b0c6eb15b1457e03f80aaa2bb21443f542558ce61b42129c253058209528add157019545660bf81cca2af1f1c3b0c8210ec145562448112999f0b6c16a8cce99b3194c0e2851b0ab114ee29d86010a81335e66c8cd50dc2335a6cacd951bde1b7c6f851538c7e14da8a8c70506a61b4a1bdc2ef03f10dce1bd837305992046218839c8ad31f242b4872b8e5620428a7c07f046a0f4c01680928f8b205c3c7c8330f89092612482af0f1e20ec3d3439f86fe0e7a8a6cadd15421b94518514b844e024a0fdc1c10ab907d60fa82b503f5452607080df09ca0f2401351478392144c2ac4a4d92ce159452649a3934615944a95145843a450e04382650e8a210c3c9514190821e1289fc527071144f604387298e8e1ca43e28388a277149c2c751398e9244de41087fea26b14c41c4478b8e561e2a899c389032644c63e4877f90121dfa897c48b0c351e1e4218786a25b090404e512b813a440e8818786a253123c1e650ffa1fe021a893c03500a144962ba823f0411448e0ea852d031d448603b807505de07ca88fc2eb06f944762fd87ed2237212441547cd90821f3288cc5730b1d445e157879b10a21e8a88ac1eb00ed444e3c288410e85444601d809ca21f0274886c3ab0411442e3a1910990821d3a883c8410ecd44163b4910390861d42880c81910121d2a87fc18f0e8e1df6419877ca1fb1274314868ca1f70ff421350f98ca6070416650f7833206940134ded8392157a67bcded0ac633da6ecc43b01ca11ba6a8c64b0c9a376219dc3390676354287ac2d106d9) (ReplayFast.packedGroup 6 0x2822397c0d505be191c14b83431346255c4bd81bd055e1e943d4872f0e6620ac3f8896708a211144b5896f07fa17ec2a384289347006c0098565149a11442228a6d01e20b3406282e113c92676505807f11222674055827b120b07fc4d3482782ae209c56886e91459209e2a08827120a236451a8163117a252a482c1570dd2258c32889050aca159c3078a15145228942e391470be2155c14483a52301209e0ab8827130b2264374887a904f055c13f85f30be216742e38827114326142b28ac4904f1ba44138962905301fc41488a1134e2a2c43548a186a622844ce889106a622844ce919110dd267603f899d151626fa4cec27313270df4491c2b5049d22862a088a11246264c040807f08a202ac1438a710272030c483499380fe004c0058079014a26061438a5092470d4c45781ff10ed22f604084dd02a522c6328801b00261b4436989ff231e13748b948af810222b614d867f06052286414835311a2464445788ad11520974450828710b5228645688a901020074005837d05c227640d588b1114a061c7f0813d204d20a62a0807f0026002c1078317063a20a445888a114ea031c45e845100f2029442d4829862e0c742a08829062e0c741a9827d06fa27644ad892302ba23a24adc0c1018a23dc22888f2926b035c06a8934905327a406089068a83055c2a0895b118a26744c0861d062e0c7452a8828930323144da898114aa27724adc54102ae1b844c9895b23260c7c4d84953930a0c7c4a9495b82ae1b9c4ad89a311b2020403f816b0272243a4d1c9930a82268c18f89a69347264c1a986510ce61b442a081570b8e0c7c4d1499382ae1bb42a0861d13260ca44f6454182ae15048c389fb148b28e43768aa893f7055c2a0861d12b627ec4b98a9d0ace299454a4a118f7620e641d883893f7055c30e86730dda28b44e3c963120b19442b285671452289446ac5c70a26156416086d08a83055c48291950a821b9c5308ad9232a46444e389fb121e0c240ff8a108a83055c482919515b2235432b91970ace291454a84690c7e15028cbd19514c30c141708a60948b19442b28567148a2a6454a85c70a260e5c2ab5195a3262aa436d8aa4a3271b9c3708ae094c32b6453086e7142246440ff89c6a32309d48b54a6186a629828c7c01d0026171c2e781cc94c329841be4ad9953a1b9c56849fb8236235410788290666463c4fd834d0ca219fc368490582ae0c8418d8ad9120a463e8c791910dc2231406089dca323237406089f4a31f23f43708912920b19441a986730da2463c4fd8565120e171c482518f93d2171c8b8c56513c927ee2b280c113f6234256cc157061625cc370898906a619cc56c4a61850e221a4c0c321065226024adc1570cae256c23483b9079212dc25c8a610642461c8b886ed116a28e44e6918b82ca24a24adc157083a107c4ad51878dc21b8c510516b8b9e094a56cc95f12fa262432886d10b9e20f60ff8956904f159c51247838f06209c41e4a818b3a06c253ac8ad04fa234252ac0c111f9256e4a384b50d3a1ac44ad88a912e605ac470495b92b62954462899d11fa0c7c0b48a2094ab1bb44f6831f11ca05ac45649ed916a05ac47749b586360c944c0c9930dda26724adc3cb003e0074107895b05320c6c188898114421b8c54e8aa90ca2186c4da82a905661b442e3853b0a3d26d600e800b035e144c2b28a9893030a64107801d00161b843768a3913f228b4328861b13020aa40d785130aca28a24c0c65105661b442e781ff1369256e107801d001606ac4ad85670a762a524adc5670a7624040b588c8928f0f241dc84bd0c3a235418c854091ab25cc37389849053277437389f08e631e7441b461d8c3a2a943748a208c3b1b9c3768a348a8315942b385410dce2a5454e8981153115065688ab913022b120abc01d001618742a0882913da0a541698a81092e055c4a3895b1542235425a8ad90c561bac518831d061226ac0d58a0d030e19ac151879f0e62212c34885850b1614ec55a48d5954223541e483b9096e0c848b5495b91aa27b425880c514e9251e54089470a820f241dc8a5512b612da52ac45f14a9251e2a08a8102ae02042598aa1064228c48a68167128e2a3e070890b86be05420abc54112162a0441489ed0102055c5478aa102d605840b688d5128e28c4070918586a20542547c455018223520abc90b07920ee4040807f097214140a9894702be2a3a0a9c1530586055a8b7c27f0be5260628989809503150441489ed010201fc8b781391216030446a84551542020403f8501150145ee3289186a2ef07fc4e1516f8a8220a4040807f027229d44f680c71215260600e800b130145a60b98add8e8a210c3b94a658c72166429b860f0d6527361af89cc90531504040807f14ca242c09c854114ca242c52a882914c20c9c18c845f0a0a2b6451888d50dbe2b748b4808106be055a8b5c16f146145a60b1894695231cd43de4a658236150452a882907920ee403f8a650972117c46a8169151f22545668a3115170a1c0554a658a8229544148a75010201fc5328a81825204747c34a65893e2a8422f80c311a929861e483b9010201fc09c8327096d28f6289853690531504414845114a9273604080ed22dd20a62a08acd154220a43288add147a4532414c541154220a44e68add147b1b7418d8ad8939b)) (q (ReplayFast.packedGroup 6 0x262443182f9010214140a947c390861f0a4d1c081134527763e28388931302044c449d98156218a4eac24721710be6040915f05f221ec4e8c351139b0df415b815085f3457c4da8ffd10be02040a984c31d5e41041e483c112de2274271833f01da05441ab835b10ee21bc17c824703fe1ae4435884f0646214443987b721e9271e08389c3a20e1d0a4dec9b1010926d6040904100fe048c7d649b1870e26ae3a687b50f95268e1ad824f058e05424cec7cf10661d4a4c4d041027a3ff24bdd10b01351ef63de87bf109925ce8af896f117a259c22f887e92df020400f801d0016004c1e0896b02a613841af81512292221c0b7885a92d7218c0b3888692cf218c0b1885a922701fc489479f90761e7a3d6c8510f5922960b388a492c7058c0b7893891b32a940b788d892af0d6c1274733827220f2257c4af0e66055c040807f12ae1414259815312b6258c41ec83d10bd258e141895f8d6217ca41ec83d10c5256e14280aa92af055c257895722f223a24abc28522bd254e12f886e928f21ec44a86e31139250e0e0855a895f1ccc2578a2d0102251c28284b302a6250c4834947810201fc09c89469287057c4a144af895e29c419089070636031c4f444af895e0c844a3c55d120d25061a7894091d3157442f482781b60ff4214473382ae209c39988d511991cce413815705d20c8447486390e5e2b3448387330c720f2c1e0865106a609544a085db0a2614dc358855c928306fc136824e91d3209c0ab831f00160c6c00e81b305d223a40f982811121245e327918891d30f2c1e082c1059206fc0e085db04aa1ccc8c48acc904f209c18d831f02ae0a0c174801d001623a42cc81b311df07cc160837c91d3055c41382830be5209e0ab88e9122e0b04159882711dd24b621884e4922f24b40ab88d50fd619cc32886d102ae23543f585c711d2245c2cc85f2925b055c4748827850a209a48bc9170dda28942b08a28922f2a542b08a9891df055c4a088e9003a002c0f985f30d6216640d983270aba23f437688ee91d3055c46a892d0fd6245c4e187a111d207fc4d589418b4209e42f94935883a186a496c15711aa0ba4141830b063e28344d5837d069e45da48bc35d0b9e06fc12c491380de0292474ca0d13f21bb450148d58c9e0bc48c448d186ba176a466ca9d159a1bb451648a985820acc0fc4827910e1bb443d47eb919a4532399ca9d0dc22b52331c64f05e2198a397c64f0cc5150641387ea82af055c46a86ed0dc21ccc397854111a223a445489890aca159c5648abd0a26241631c88f78b3214da454c321115123a656a8a51089a45ea454c2eb07920ee4328917b06a619cc22189cd0da20df445484b90bca1aca468c8d111992356399872f02ae0074005897311aa2a7447485650ace2a6454a85130c72166429c831f035523a6399831b11ab055c39789730e6623343398a9d0ca215942b38a9911aa2a5246ec63d055123465168673138d23368c38a44915f007400582a9062e06ba399c73302ae1cbc457855d11fa1b9c48748af8e6645e2454c65107920f042ff86050da627fc272473382ae1cbc1e483b9096e107c4a3472f8a82055c040807f08be1cbc09c84b311520c6439948a99152004c005807722be2944143827f065a285437186e915c21e861ac88ae8e6b1cd43d048b18ca219cc36748a9a30221fa41ec15f10f51cce52c86e914291cbe2a0845f11e60474040855d0a0a054c22f807f02523e247b5814712591576040807f114115060ab85410aba1cbc41e87330dc61b6c51a88a91162243c0618a789163020403f8139063212c44f880c514f11cce41e8ae10dd228e43998a7d018a030c4fa8319122522a62288a58907b236436d88dc8e5f1cbc41e88d100fe2a2c42d48a1825204740958f86907b1cbc41e83210636104c06288a8907b1cbc41e832111ee0c6c06089d4907b1cbc2a0832108a223cc228831b018227423d4c65314811cce2288a5c8e5f15742a081570e5e020403f8013001604e439988ef116a030c50c845100f245d2399c07f010204e437188dd02d2244a397c0810a0a12cc0a9872f0dc623740b1894e8e5f02040a988ef116a0574494455d8a82055c328872f0ce615743998505096622f48a889430f5223bc0ae88b48e67055c2a0872f0aba1ccc26e883d114122a64ea80c311d122862ae88d1145a0c8418d895b13d120f64a187a982c62342399c6730ca21b4c1ac835d12fa1ccc31c86b30b4e282c48289be8e67159c558455d8f5222f433986510aba141425986cf0b8e1ccc466894102c60574477455d8f5222f42ae8733907a22a22aec73311421ea42ae48a18d9a14322aec35d0582194403f85650ace17c42f585a10b320a245248aad014e0e942ae47338f5222f43398651115e1b4436985c70b9e130c26c895705be24d441e8733052e27e40b18924907b258c0b189169053029c09c885e8f5322f4339868306a6464445787a912a620f44af47a98ca2454426c919106a622bc26186d10b8e255c49a82df0e660a4c14a88b105c245c2399c6470aca26f45048a8903720d0415787a90e661fc487d8a6d08a22932413c85110691cbe328854102ae209c1a98829115e141445e91510daa184c332899d2322171c8c788a10c3e1cbc4abc8a9119b1594466472f8e5e245c4a0c56512811cbe397895f0aca) (q (ReplayFast.packedGroup 6 0x20408a41118102044208bc081022d0466040811887470dfc1d1439b86fe0e6a367c6510d9d0c0e14d83028daf194436b46d18ca21b42089c081022510461c08410812b01fc04a409780fe025a047c07f011d1b5632886d4817b0a7c05e455b8ca6156a52cc6531bd9157e329855e8aaf194c2ab45598ca615621d0c37f07410e761bf839c8a3f0e0c28f4183853a060a049c07f0125024603f80908877195421d460d8c1a29628d2c70711a9249619e892482af1b640ab4d518c8e3542410c4130971201e4108806938f048c05a89c70115468e3e1873aa3430fb41e65191890e4642496c3eb1259467e1d883bd0971208e4048822a33b15cc10d8818a3371adc2e05199843645228cac0412329465e10d8086a32b010c166519387121f142c7511b80fa0fd23a0c7b50e8101f63f08745010901ee03d800900f906d615785fb22361e920d6c1b5001e06b28c8c4850c352b4656883df07c2437a3d5c2af0f7e1eaa3b4c8430ed1463e0ee8052a3171cec3a2c8430e8946260cf81f4a30f0e041e65185944628ec3708a32a30312ac1c387ff8ffe20843e350b98cfa1b4a67eccfd19de1b8467f4785a1721e128bfc955132a09844c7517b8c1e160c2ad85e0a2f304cc0a85177972a2e2c3708b90a2eb140425447678ece032c420875aa2e71b2427147998f6a1e628b8c4050c3545960ee9126905720ac2fd516181c20d6c0a8514d802e06ba8a4c5272279450e3fd87e0902b205442187e08ebb210c3ae49dda276149c4ee475f90661d7a085c0b5021543363b390b990821f023f7c83b0fdd409e3b388410ee129e63628a78a007142c25e47798f6a1de27c0c3cd15c3160c2c0861a95b32b5485e83e71ffd2b561ee83d920052b4656690c107ca42f2566c3db07b24332564c2150b212b1601183cc955b1b342744aa98d8a1772552c63b0c352a861c1861a953b4504409474d8f6a1d3254cc3a913c91dde410877695131e4c1334a7d8f0a21043c847fb90861fea53cc50909d129d624186c50a0e13a2538c3fb04d61e5c3f34a6d8caa19442764a61876a0ec452ec6550ca2138a52cc2bd0c2e156252ac52d03b215a62b48388949b140c8764a2d823e28b44fa476d90421db2522c43109c528e634b86a30c3528d612785e0946307548a24a2d8e8621043b389e494530ecc1dc8a21853e0a740134a1983ba450a50ac12901112836341859094071984391479790121e5a4fdc7e910020fcc1d484a693f3006c00683d3012d27d6094808493e313fc1fd4819811644042c744eb90122062273c4eb077a139a4b7c3bf078e13922e2c5cd0b8a0f32498c65106b224c2369c6510da525ae17881f892cf45944b38a350db628e24b3c6e30dd22b824b1c04f0e9f1d3c42087388c3b27c430e91611541253e4c288948fbb1f741d7494b8f861f8249cc087121f0fcc462c74d0f6a1fa239ec8330e7922f644a86e7110d22d612781c90bad20f651888988e1f104c25b42f985f2457c44c870f064220f2387c8b522be20f446288bd0e1e20f437c896f13e9231638782f907920ee44b5890e8e1f457c17c8899116a457c41e870f117b22f443148b5a2be27e445a885b02c228642828886916b457c41e82f90642226242dd15f10bd20f641e915f10f520f68af8081107a054c1e488c5078222d4271893910b6113443f493982de221a494c75111b3210c40a44af8db212ba45ac07f0156020441e815305f2226428484af131120f646282f9107a262446c88b513120be41e483c1125227e4276807f015611244b34929895e252a46cc83d131223141e483c109d227e449c89290dca253a41ec8c507920f0441e84e913e920f6040807f015627d441e85070271231650682f90102231437b8701146a2a940b388d9151e252a462c98905f2457c2578898916b12bc51a48a5914a28844b188c4914b27ec45288b493f705bc8c549d98c6a198a4b7c3c901020f0427484e308664612399c3530e060df217cc733010201fc055888705f225bc4fd885b02ca27641a88151063a0c24163886b10ee093c0ff886e93f727d44b782f90e6601fc34183c9077202044fd8443096e04e24fdc3c9078245fc1a984e293eb02040a989fa92df01fc05587330d060f241dc885f12d712f450c42f98e6601fc05588870d060f2404083c110f61bac4b7896b02de0be438e815310b6113c271473380fe1ccc4fa8a2913f2280c50a850500fe02ac8bc885e942b01fc0ae80ab10b5280e50183c9145227e41e08a15145a0df41a98a41889213b2518c8950db62272516ca1513120ba40ab4a29940627624c9c34f13252856399807f142a27d250cc08100fe21464288f81025a40e250ac717141b01fc505c0ab11210bee14b810305f5282614b82fa940702040a985090e6601fc45e89f5815621ea4e8c2b70566054245ec08113a11cce03f89f513121b7c39988bd01562272399c73313b127fe03580a4924b0ce419f89250f42253a4fac73301022764284815290a3047c0908fa4909f2144427473393ea0d84040807f027602ac39949f58a0a27d44fdc9f913b301fc4ec49f9810227e481d813d1fed27e6040813f028e3f5a4fac08100fe22f40a985070156262436f889c93e3187451849ed88f6052c08349e985860df24f2c0b5020d26d64d58086931301fc05582f9810201fc4da885f0272) (ReplayFast.packedGroup 6 0x4c1e3bd9122a60b144c30d53038386060a980c53107194bfe01d83e301354bf63e1913ea5f710d41ce52f9858e056297bc4d108460e727c0c3ed1f014bd6120809e841315cc10a8208a5e708f4978c57304114bbe022837f074a2042896c3e922594bb61e8813301214bae20c920f25d31ffc8fd52e7a41e4b9642487c0a5c7090488887530f9e46ba970c6870a0212b296fd20f0f82442496ec24722214b6e1638250a5b314641d152d7886215641d152d5816a4b4e0be8006a5a31f1c3e587610e824b3696680caa58b00d496252cf897a12e431d86750c354b36000804e8ba7120c21885050746174c27152cb816a4a62964c67f06b21b42963c031258b49ac961d1a3241d4b06401868aa57f028c95ec22f01254a260a384f525114aee2df92b990461d5a54cc03115314ade018926b0e761ce43b4910915314ad609e91a8a56702c417b8116a56317b461551dd807604f400391dca55f071428d8182a55b14c493b52ab8a0a12da954c0fd01f60b32953d1f50f961d344fa52a587ca1d9289dc57322754a8e208861a8e531ca404552a18ec6200294fc9690ace295a8fdc4f523f54a760cd8026945b04fc23d8a2ca53707640295299827e11ec08352978a1612da949c1292525487e094921f24d54a562ba8208a527487c01a926aa52300c4935528f88ea04f40839027a04e05ca8efc475027a477c083528d802e06c2945d103013d49961bf9264a51349f40b987770ea94a1e884927ca50b00ac03a8079250707ac055528180920b3293ec3e724f92a6609e8a99013549fe05a80caa4fb051c04d527b8856104293cc03b07c604f408f910b8136442c04252778ae2163a93ac247013d44a62bd808122512b9607b8ae4a24f076489352738062013a938c729010949be3a289f4a4db1cf4935c0f7009d49a69218750a21f08f40be910ea4cf0f4c11a802d012d49962bd91a0a4c726ac8db52618ec21d2292fc21d010d49760a589c6a4b70f9c0a5809ea4b3065c013525787c215241c85255843a494e296913ca4a315fc2be861aa4830f3c920522f847a48bc888524f8b620f3434184710955033601080b103560a84066524d872a08ec2a185daa497085c8dec57502fa46f2924c01700e5491e2908388a48b1e9440252438aea1e92920c5af0b661a942f8523f8f52176a91ec42d082148ee0e78050a47346fc91bc74f009948661f39218a46b00840d7523387c615241239231872a2674888522f8ea248b63a2922b8426021a914c00321fd489e0ec91f5244b468c0285221879e14d42999220a447124430d51878d561a648c891870c3548868c884bd09721a6449a521fa3160212901c57b0452480a90ec12f243710644de52198296026a90bc8490e85485620c80caa4270f3c908c6a50b5521663a587430f16442442c520f88320e1a36bc3590cfe1b5a906c5130ab1482e1f4917aa35f0f848d7520987620efc2d75113a2260822903c77d0e8e022a902c57b240717942d751bf87d246fa900c76d075d47fe29085aea3fb077402891a3070d47ee23984a6a3f31f2c3a68084a3ef10d407851f58a5a0e228f9c413019547c68ec91e6a3df000c04c51ed805a089c04751eb8a6205f42c98a9d041147a636284e2a3cf02d48f2c125020d478e16680eb81ce03ac01351e1a212026a8efc76d0eaa026a8eec7510135162631f84208b0f10642c4858723b712ac3ff91b6a3b343348db51d782fa08228ead1b30f81474e29391b6a2530fbc89451d1808a009a8e7c23d239a1d4404e472d8ae605f439687dca39b15cc3d251cba3460e228e0d1c1041147263fc84a6a38f465403951c58b1e1f148db51c384a62bca8e0c78d0fb946fe018912ca37b091c10451bb88e61f728dcc12f011546de20c838ca36b1b1438f51b388ea1d928d8c475021546be2a483948fa3208c3e851ad805607ac03951ab8ae61d928d4c0310135469e1f6839ca2f700c4123809ca29700c404e47bd8f7a1a3287dc74322122b4287ac4710f493766293838c95a308f404f4acd84824442556c14b13da29d6000809a915f15c412085c083df079c0f782cc90b30274001820890934424423c23d2221210e11e809c8c0f181c8bd48418caa376241dc3d707e920ce17088ae90630fbc55648278c9a209a417c21122cd20461f58810905b01fc8a545518c961542213c64d084d20ae32690fa8cb7191c32d44298c9a10a235ec6490d791ae632486b88d7f192435f46bb8c921aea40ec5611b810a8e14a82a2901b0ce487a47d795a20f5c56647bf87de29d23d9c7bf0f651ed641d87d6855f20ec157472d8f6a1cb23c6c7b50f191e063da87808edf1ed43b747638f6a1d8a3acc7b50eb11e9642187a4800f210c003477b90861dea3f8c80d0fe12026424882a8fab21243ea48039092211a3d7c8490f5d1fde404885881bb20cc06e47cf90661f3a3b2c8410ec91c9642087248feb210440e47db9082200a2fdc8310bf51f6641785fa8faf20b42fd44818fee12023eac7f509010ebe3ed83ae8f4f1f641d747a58fae0eba3b2c7d5075d0abe3d382ae8e4f1e9415740dd8eca0372003c727000d1cb639680068e4b1c94003518d8102054a888c3e32221244e14289129287194c4a142558ca209528aac653231945463289150a28f02048aa4ccf85ba333a6f6c653228d07ee32981fa822b)))) (q (q (ReplayFast.packedGroup 6 0x18cc3315431a8621342a39c83b07261f7aa38c23d263f027c98f8266a8df49bc1fb5353847a4d4aa36d3c3266551ae01582a503da06aa9a9d353107551a613282d704cd519e09b944ea8cb04cc04b512582fa4492a31d22d0fc150b61ee803103ba50b2a25c6a128955186357861aa8bf10d42aa82cca8af46fc1209456a8bb0f74a2953dd87ce4f72a2dc23d28b3210ca2bd31f04c9513e016944ea8ab186c570838326b1514e88493c4a8a308f404c544f8462025aa26c2e906f9512e34a861aa66300d4998883aa89308f4132544787f651163f1873d01ee014aa1bd43701394fd621893f4a88700ec8d75143a28612a2a20c4bf08a212f2a1fc3c5004d50f601b8141013550ee93783f4a3c34784027543987f649be93787e0a29b00248a654378eae208c2e048258b7e1e363c68824a86b01141cf54338a26155aa18c80b0eb2026aa17c3dd006250b61fa9331a6620142084c475027a0422a15c3d102664f9a04cc13d02ea1dcc3b887692212027c04c83a90002041aa14c1e502fe06aa9fdc57527f5509e29a85330c35509627883d907ed258e1238962a8470a5c1a187aaa843051c9e7541f87b60fda562c08109260c04562439387c60e4aa0ec8550d794ea69d4913ea49b00ec88487cd249a0272a0dc1af035a0604153861aa26744d43e4878b09d614c40be82190ae644cc9b9859305420bdc3418332a8330f4c11b8094a3cb11d48f252f788e61f6c88484f524fa051c01792f687271f34884803b0726026c2119390a82f00c49135415879e0f1c2ca84bea8270884043482182362082252c3870ffe1292a08c48f086e02ec20849c393860212408c37f1021503e35385aca81b083c049532d890609261e7932c84170924105540b81b620aaa04c6670d71501e16a865aa503011c9405405810a231441d534b82664d2aa01c06b05de4ffca00c2c703f14ffe03593fd85de03fa9fdc6b70b790fe628183f8a7f3140c1fd53f781ee4d8601883dd009e1cf49b053f589060fac271533f80620f7499f804e9083210423253f3806a013a9f8c90f010946861bf91a0a7df14440da53ed823e02129f5cb0727d32c042b38aee958b2b1408b53e780520242946c00925194f9609e8104a7c700840d853e187c60e4a9efc3dd07e54f760a591a8973715845cd53db8c46196a9ecc4dd06be1b529ebc52d0a4e3faa9eac3d1026e025a9e9c2c103820df41438076a7a308a49ae53cf8062478402840e3a396013a06fc0e301be009a9e6c94b07e54f2e1ee809c92c70f74018896301394f2672680311bfd4f1e35484baa78b1f7c1fa4aada20e44241f38aaca7871db43f253c18bc64d729dfc0e9004d4ef62a983a2a7770f1c1de93b98ca619442f053b78c860aa29dac66726921a349d9c80310a54ec6262882aa75f0f7404f53ada4aa3f5a050c03b07c602829d5c3dd07e94ea64a583f495332a641fa53a78e6a2132638c56518e1360e2b28d82a74b1eb442253a387ba3fc29d0c6530ca2175a9cfc03100a14e76018935ea737496c882d10513d94e668ca8078a72f337c6da85671b814e5621d839708dd4e4e2b883db0ec925ee018897aa72304ec272538f825e4d0489c84a6a71b4ccc9c5c7e127131f0c90753878a124df29c2c04507394e0e23983d90f494e06220839ca6ff1d1c3a2878f0fc20e1c1f9841309de12ea260c03b072912ee25d83b509814df621891e8a3df085411e82670f261e443c3910923de082295bc11d256d4dee08f822101114de689b84aca57f00a495f5377826e08ac04a439380760e4a8f3c47523cd20063b78800a6eb0e1c3ff84a6a6e715cc1054a9992960e1a3adc0f7023a02d4065875b2212441c54c5371801200542448133022e025c18984bca57f0f4c95f536f874a01e4227839c8b6b22e40d545ad8b5a0edc2da536d8b9607242ac4677891e04520e1c0271442070c16646758cea19dc1e6536b86921aea9b4c009002e06ca880c52922014d9e3388a08a6cb18a4251868ca693199c35d4dbd808a0e7422480749b6f171c36a4db38b8a1b42670c6230dc633769a4865a99b736cc6708cdd0ac2336a6d9cdb70ace15946d94db79b7a158c6db5363a27e27743c783ab26c31f8c1fa535f87ba0fd499b809ca6bb15ec2d8535b8ce61b4a9acc48307de0f329abc223010d4d561ed83f4a6a74cdc8885351844e025a996c50b26594d3e2b786830b614d360998094905b00b4416496f92de138c1af86d0a697122425c534994220db29a3c50723d14d1620e841f24a14d0e9a088c526654d060968084a67f4cc41f9533d85ee4cee2448116a3d30fbc8f451e1a3c21ce299cd1e10fbd4cde3ac87e88e5b02d423a872ca3bb02d48ee5335827a026a999c4ff07e51e063c0881aa6631d043f4532f8d8a139a87fc1d9042e43fa996c6a5096d4cae3f0883aa6531f3c3f15327902a20ea880c58f2202021a50aca1510754c9623a87a4a64700d441d926da4da1f8a990c3f5142b1f843a28a14a63f44243c8531d87ce051c04f531b800608227c0c37f1f011e163c29134a26305f4296912322620e2298cc48f02b14c5e05191eca62b1d443e18386a62715ec2ee531187ce11ec93e87590fb94c3e0be818ea61b0e243e487cb0efe1d040c7800300a14c2e92284d0a613148434185b2a27744c40c74341842a44ea124c3410491) (ReplayFast.packedGroup 6 0xfb49de537787a24dda9b3c34526cd49ee245927aa36304948d8546787a2519a9dbc2e5276d530e1df85b0a9830e24a5fc94b275552f693793aaa9772f4c5ca86e917a952e6a5a83f4a8f30f3ca3c54b789124682a5ac94b071152ce10785210b6552c6170837ca95f1ac49a554ad8712252c9aa54ab8c8214daa54c12d010a529e3a2914891a323442eb549b8056526aa52c7610e9227d2a51c7432681524e9319340a92313f41fb4821870e2084042548788324c02a18c0f701914f0e10f92aca557120c955534b891204d425f52eb82564baa98dc23701254b8e01d92e2a22b00ac88a52cda55201e2965c52124094a1e54a93c31fa5212642487dea4ff0fac1e651618fbe44243f08787047a4c6c421514987ba1f84999513ba39a1f82887c12924e14436018927ca1ff05f429690fea1f71cdc422868ca12308848a44aa187022a8282dc1dd244a44fa7e9c11d25952fa60638be899bb08d42d949fb89fe106407b812b13f61d043b192cc957b03dc55cc11d24fd2ad6943874287bf11cc1ef8764956313743694a9589f20fea547c3e725ed2a1610b932094d30764a174a4987a24d2a512c0c100a5281e89d8388933f074c1088031133e01424f0c23d07ba0fd49af87e100061e1c10449bb828e0f9c27a84732861268e1ee9332933f1ce4884873b0f0e443a4c4c23d221a210a4bbc14707ce25ce87d89f48bbf0fac1f785568bb3177c1df85d8927b0f4c04b490188661392464c537079e1082452c66b0d19222e263940a9067162c34546b98c8620ca34bc18d05450aae16f93da814b029455c8973111625cc0528ab90d2e1ae451280810556281c18a830312020d5c84842ab8d72289419f89730db2020415586710f6e1eb44279367290a1aec26185b7114a26ec09f893d06b6521c0ad48a592e61b6435c8a2505561eec41c905b014a2ae40ff8ab1133e1c1c13c8325156a278466786250cb5222e55e86f715611ae64b9807f06f23f4a155c33911162a5415580a5157205b435c890113760ca412f899e8557029455c89730db20ce4406888b13c22a54193816d120102964b980a5055628943818ab085570aac54a88a502de2322452c2ab152a02940408167151e24f235cc16f02ce23248b0893c855702943d08a07067225cc36c86fd0556222c55a87bb0c3e09c641c865a814b02944dd86b9144a1a0c4b98a490e3e1c7433088a505ae0b644bb88c9037e09c44c448a594922a5405289bb0d722894452825b02ce268a524c0a513762af435c8a25067e199c4b986d90a120aac8c6893d11161edc42786bb292e16dc2678253150a096c21e844714d2338455a488b92e60aac36c807f1491029655e86b9144a0cfc4b986d900fe0294155888b14930db412d8fd2911725cc36c87bb10722ac43888ab50c3e196a155c2db05b22ad423088c8814b25cc35c86830e3a2a545128abd0cce1b6405282ab05b2232422d844f14d22a1487e93b122ba2112052ca9514921ae451288a504b6222c03f816f014a01ac46448a592e61ae4341871d152a2af4512833f0db22294534836d157a199c4b986d90f72200c87e48a587920f04220845b1149292635c83c90782292430f8629156a29a4220845b08a6229627188a4949325dc35c8a2504c20b5c5248ab5157a0cfc4b986d901020db43db884f292e2ac4261871102a62a54264893c94932af435c8a25067e25cc36c8cdc8d731ae452489ba8d732af433389730db202044a0834f12ee524c3898275156a094c127861f05ba16dc163865b106a213c35d86b90696130ca485493869e22d4139888a916b0f2c1e088b504a5292655e8ab10692199c4b986d901021c5c3898a95156a187c524897705ba196c41a884f0d7a130c26484c5127a2a141a880ed02b529264b98713156a1c5c54a86d905060be411f936b10aa20e43f7865b05560b7c4648a4908b2113453493b1150926260fc806b111525ce4c484af157225cc55e86db0dba2ad454a88b908c2114c4f088c9018a29a24b9c98902ae25cc174835306fa26240ab89730502222a4b9c7a1131212bc55c8157144a1ba45588ab512e622e413c832ca123057c49e49899312416e03f8fd38156222a4c4c989133e222c13f8ab09313083c1e583b9010201fc7e985b320b642444c489bb03fe281c18886790606278418582b3066e289448b82d1156a0db4312949293133f4c1dc83cb041e16bc03f905b2122262413b888aa123084c1088f9ea0b7083c1e583b91fa616cc2d7801d001606cc0d782e30622281c0ff89bb04e206fc0fc888b00de29227e9c20f010201fc00e800b294642440d981af294a3f4c82d82131312048c445890104de0c3c4dd81ff140d529600e800b041e06bc10a898915620a1444554a3842e08647e9509180fe424410d8f9e9347268c49e54a186aa093aa4fc625054545860409160a93b048c82454078c4a501aa4dc1eb035d52661ae86d4a92f1b7ca4ac6670d79524e508940692f70f744bd8084a923056c49e491f8296247aa47c803106d4a2e1f4928b237950de1f49436a91b12fca45c52108260e32a44c6a90979521e1638258a90b19c435e53d18bca4f42a41c2e30c82068c15454818a4249c2a3dd47b020d51fe01b8039055d22968c688a4a8fb0f8c926547b8752026aa3cc6b10b611e9e3c787a6a8ef22244438026a8eb)) (q (ReplayFast.packedGroup 6 0x4792b07c217205953dea7b8388ac1b140c7ae560b8d620f3c2d95609a84a3fa2b03c6b1282958160a392feac070d4c2ee524d87c60fbc92655f9849657e2b00c379052157fea6f95fd86060cb2afdc299053a06aaafcc24d059957de90e9076ab5f0a64ad755f58252540e07b9502abe714248f4518b810e1d143f0874322120f748c591a902ca4f7aaddc12901ee27d493887470a421cf43af950380a656eca8155f1844a04d491a9146abdf213c35e55ed86f20a2aaf5c3dd0fc21f7c3f1874522121cf404291a902ba49caaf4c6b522ee1b8c3728bbcabcf12541e655e58d060cb2a80c3db2751498e1129500a373498c8dc55e3848e466aaf0c3e70ec9577e00b800f00e90e8602283a0a3ab475490755dd81e60342aedc6870b19478601891e0abb31bb45e355d782463f628c5c087231649caaeac64f0ca21c82ae9c3dd264157461f687230e3e1984363945fa5020e74a2f839eab9f4a0440855cd8ae22772ae5c3dd2751170e35a85c290b30fa41238859010d572691181188b87150c2e148218e8a1f0c41055c7896e24d620f8934ab8b047c09f9550a2eb1a1c8ba49b1896e12f4209811b1361570e324864b0b79570624481350979033600680ccab7f0f6c99055bd8d5254b2addc1cf2b730a840d649c3823e270c94c55b78706060401355b589f60dac0bb532f8a124cba94cc11f253156ce15282f4ab63086c9b155af85c20b32a1dc3d9287556b61eb943a918b48ac46283f4a3e311d48f852f180064bc2400d5551002479aad5d20f0ffe5552ad4c2112105555623a84192aa944ee1ec913aab4f4a943ef55a58caa194427355a3847e15d40be91c0ab431e9440f513ba2765092acfc6f904a956769e6920eab374bf439d52d181ee483c20c812b25a156661a986d4941b104c1e881330912025c50684beab2f1f844f854558d2a1a84a2a5379a41e106409593790f8d565609f847b09a5564e2aa83a2ab230f649d44a5588620e8c2a18a54941b083c506558f8302147a2b4c3a30a8615a22e9c37f0ba52b262b98ac8ab1b10ac8f4558b88620e8aac4c7c323e916462b88590ab0f1b2434045d38ba64d62ac2c0210365560e9548072aabf557c3e447858f0a559aac0c323036144c61089130a5b70b0c96d4209a2820822abfc531140d55f605e86150a6d47ae2b991eaaac714c4ab1557b816e009aabcc531043e464aabbc299053a06c2866d0cd1fa555d61eb83d9212d55ce27f90a8aae313fc20c94f89297159c5e5442585320a7430286170a6e06c21b1c83b0293252c8fa40f58a9254ba06ec363029205d40618176816707b40f282cc807b02cc01e80f5084a0372ab7c7f11055330e131825f198555b607082ccaad70f5c9d4556980da11a240ac81507e9559e2b9821923ad5596293821f27520eac8c955638ae2464a40ac815068154be2ba952eaac300840d5555baab61f2489f555f89d6446290ac12101ee02d490a5119842a44624f2c11d13c955762b18264aab713ac1a055598a622232aabc23f0b81555609084a6aaa70f44a324a9d843e15cc54e555186d613ec0ba53c7826a142c9e3554f87be472623984f5025610648e4554d8a5e43eaaa5c47526664e4c3ef55498a0a0f44241813709712a7654e9530aa8f0f44aa2c133091212faaa1c5712a7d54ce11f82152a652a7654e91d68ecf03dc7e9811d016a1d9aaa0c13f08f61342a9fc47b24023f4aa9ec8d90f251ebe3d78726aa7704ac20c91faaa73122408a5537887a12fa985c47309ea4c2aa9ac50b2a4954ce94a8a9d278554c6298821f0b1d54be11f85beaa5b04d425d552b86d609aaa5bc3d1296d54a6a9284b90d5e4642a93d5250d424642a92c4bd0976107c8c85441877a0ec4a20529d83524a7291ac00d2469548e14c829d036548ee017923b22995486a7d811701764942a8fc475024e12a2a8ec37f074e2202a8dc3b5078e16c2a0ac3cf0b5a50542d9551988324dd24d8c9b10115545e23a84731e4154561ed83d71e91544e27884fd1ec5544611686b10b59543e26e84e108d15436296817d140d542e32983a2aa1308b4a3c529582fa4a52a83c3cf0b560f1c25b54c38762530aa5ad4b51529541678e8fd31e9d4a9623985752549540e07b926b00020322a80c1e929d153fe23a8473209553f614c829b066553ee14f829b022d293627c8a4ca40f13dc1f95123843a481c89152238926488a4d5c6b1079e4d2c209838d135648aaa7cc38729ef252c1fd54f5876a53ce1e385b2a9e31f84a1254ef89f20f6448754ed885a186aa75c011004a06aaa74c2a50359539e1d883bf0b6550e62819438a9cb17fc307853ca9c7107425f54e18caa03b416654df865a043419a54dd8d4e4d6aa6dc52d29595366146828f05d207daa6bc1230209466e1f2919aa7f715249fd54d58d6e2f3aa69d4b5107553469aa94cf8fc21d149a054cd8712252ca1254cba4de4d52a64c5210d0616b28eec3e323b9338616d8ce0a3bf04848ef51eb843247aa947c121251d4a2e123928aa8430f9ca1053fb87ca4fea9b8c3d126e1531e1eb9332a6df01149b7525d88f649726dec3a51b7944061119100a5af0fac96b45d387d6174a2c3c3ad0b0d1a5e31386968213048408454c586b6056298dc3d32635527e16a949ea85300aca145497867e525a260c3e3098152161a29484a77b) (q (ReplayFast.packedGroup 6 0x13bc1ec92eb07e63a743f087450ed227d47e98e251ce218be099965c88fb11f47278e01019213bc2c9c0f7267d11f6b2f83d708fa3a7472793330fd20a6c14f87590ede29d497f8e71027611fe247811888fb1414064410b826a5972032c05900ca2882064c2bb057e0a64b2b8ae51c4a164c31784ff1d3a04a44fa87470ebe042c57a81351ce202d4064816502a22c4a085cae51c4a0aec15885932cae18bc1be84ff1d3a1aa427c8ea1090627d43a1910702521b646fa8617057a0a4c14d868d15ee2e1c09a862b1ce2535c085813b08fa11fc3df892d21f63aa474c855f0a9e2e02346d65715ca164c31784ff1d3a0aec158837d0d521b643468835108a501c3598bd10e262f32346cae51c4a0aec15885932cae18bc1be84ff1d3a1aa427c8ea1090627d43a3875f0db2213ca42868d10961acc5ea873317991ace31588a48d1b04a436c879f1072501c346831d16161bfc583468d8d521acca7e81351ce21a345ac86ff16a91ace5ea86ff17a11a3605a81290c56086c10b8ea50546092407c91f28c5f0aec158837d0db20d84712829b05322dfc5bb862f177e19ac31586b302360c7434685850d16212c42288390f5a213c3db89f502721d24080877714120d0c0ba47b78d660a645bb829b16fe1b6409a8e71016a270ca428bc10dfe501c5de46b395fe04b408f8e9d2cba39c2346cea504362d3a317c6a906423a740968afe8b272b9471296570d1a164c74e84ff025a2bfc3178bbf06522d3c3db86b31d5a1a9c10d8ea48d67184c30286d90d6616645dd47b78b263a7427f965715ca38940968aff0d1a18bc5df8329169e0a645bb829d176e063474381b300562ba2317c29916ee0a6c5bf83391c4a3a740968aff0c0a0ac431787b9101918be33587b70f5a282408081388b27595c5728e250d1a0a6c14c84970b262dfc5bb862f0cd618ac3dd87bd10191eee30282b10f731b64374872f177918be5df86a90d6217cc5dd45939bea0a4c14d82990a0613e40b3816f02da3ab475086a909060cbc1968135041e39c404489c7016a1d2c3a18747075a11f423f84eb220e1d7ca6b80cb01922034209862f0f761ee412487b510063a9429290fd0b251a3614d829916f62dcc5c5850309fe13e47568e9d0d522e4c335862b0d1a212c4228839109e501ca428b91172a1bec5c7565fa5de3a62572d65705620afcb2f813707a259749f38e711c0203fc08e8ae4acbf3a7427f96570c0a1864210841917492ba6b2b82b1057e380407f80f715d1595eb2b965eacc308dc49e565f9c9e0f749c68e9cacb702d48ef5657acae3a8427c80ab026e5974738811d2cb5597624494faacb73a8415d82bf1ce2055409f8bf4acb304dc358823729f9595e05584830c2e181409b946707a212f4a7d8e870d521ac47388ead1d4a14fc08e85030a62317ab2ac08d0155594e27f84f91f8554dea9b84bc8a3314642ac5635885a58d20fdc1fb286633640d75651877a12fab27c57f060558d605d963492df0efc282842b12dd34ee69d8746ac9b17a4b2655078bd2142c35283cf2a0e4d142d55461879e5182b26c6a50b59201609f8fd308f62012b25d2ab24f61a7295ec3d3257959269688fb8a4d72f3c9ec8b1ea347468c9355201a402479ab23d2512c151096afd8229084959162a488249017202c7e95541865a0cac3588138901755043b7880a904b15d44129294ac8720ec99491ae934326440c589a0ac830864987563f8a6244d43e484eb2c7b15cc10c858eac77387470d82ccac7300acafd48058ed220142694d3d875a134a69dc78f071932de69d8cb70aca34f2b1bc33529be04e2b18c65508d1443e290910eabeb1ac41e795f4a82b1d143e1808507120e1c08d9414abeb4d2c2289460a4a7120c1e7850724a5533ea6794c6abe30d440708154a9af02d4a6b54618d625702929c6a513611a7634e9460949b13fc526511b8a0243526e0c12d1d21337e6e08dbb0aca337a0c8d2532be20644112911a832306448cc95f1144a574c7a855f1a33258c492982250322466478980870e8e1cf43af878f07121484afa52538322494caf85633a632045a929d19924a6574c83d55f1832246649298feaabbb1d848cfc1eb229a06b48d682a12bb9064610781912c66446e09480850e8a1f848cc921d22364eac86b511b937a02143a287e10e86441c20992710a424664b1b911b233e57c486e81352c7157c60f5802b2bf6441c8cc8ed1233e57c486e96399fa64132b1bc52d275641eaaf8c1eb00561224af8949b24c648d40bf811706020d5ca0d94e12c6b1074208563383224664b18d00f13ea1d143f08129152a40749779405200906468cc81910252289488d8f508323064410791992b763c4ab17c4831259489e0f481e3059906468cc8191144a4a9c7974a258062487a0c8cf131fd64f5c0ec91f5244e49c43e487cb00061dfc3a08a25032129d609e8a7523c9446e1ee911aac5b0c2408c562b87120e1ca0ac52108265052b14c7e126a9589e1eb83f28387070c0e382ccac2b0f3c2d6951b2c2a12f28cfc4830a0a4bbc85f92790726413409a919eac4b04f404f5513aa263d5c27b8f5cac47053416656219ca6395430d561f845a503ab0ed5f90bb5586e1e384beac330f6c80f48598aea2162b0bc3e723c1585608d9480ac2714f490251cba73e14848e55611827a) (ReplayFast.packedGroup 6 0x83c0328105800e0aec158806304b60a6c14c81051c6a0f3c358832d06fa4f04722850b07b64d542ba87e10fbe1d943e184710e1e0e1a082c06304b60cac08d80c989fe4e3420c83a926e901961098062800f018c082800700ca596412d82bd0576093c23f829307ba08f4064938d1d210a4e30b86130c0a1864b108e5b01b30f5c9c640c9805201fc14e8299229e08d40d5805700de26e4510406580c60414003847f00ca3a2c9a98e4c80cb00a430b8605053a0a6411880c8800f018c003821100c6096c15e82bb049e0414014807f26362b9411b965900ca392c72d84ff2b55019611e898f00ca340a003c10508fe018c108817d052655946fb8ebb1cce00ec423823d0ea21d4c88487870f86001c3e787df23ae0e1c1c4840127c22a542bc85770c5a1f6406c956e820b018c5898b43046e04146ff8e0f1bf607c611e8a9c820b018c5898b951626018c5a18237041e1edc15882bd04b607c40be81d304b60af415d957f049e04147334b438f6e0ac415e806304b62c4c0f886170c0a186414c8b7b1bfe08445938b4303162d4429f96591c16108420c8b4a96f71edc15882bd00c6096c58981f116f62e5672693c9047a4d7a5bdc1d304222c9a195c2bb05620a6c14c832b06661a9c1be4b13805a018c12d82bd05620a7414c823103f206aa574d1032acd25ee0ee933092c708f45af47b780c6096c0564105847a2ca2064c5370365018e0648063020911fe03f8962820b041473395b11c2a0aec15f913f0a4e1e3ca5a94ad0fc6398473493f913e239ac72d87bf0c5e0542082c1910209042611287bc820b185c3028109020a01fc3db8ae908fe028c014847d16ee25ec017803b14423aec745853f2ab125ee1ee9109013604ec93e8b7716263a044bd87e10f8644d47374b77844e1ef2589c29b053e2dea23fcae922121edc08483dd1626382c018847f23512c4e08481050f6e2c4c0988b7696f70464238848f23563ba25bbc1091bfa2dce018926d13452c4e57a8e7b13f637f2574c7b70e721f7c57489a32522382a574c7df0f6e0414084897b15cb04c457a497b80fe00a423e8e7b298e39ca3dbc10502120aec15f862f02a21edc39c9291040637f23dbc62f07ba44243db81471cfa120c1018dfd0a0a24b49918e728f6f01fc97f91a91ce6258c6fe410987ba04243db8e3512372dcc5bb47b7827a0f743db80b5123651b48f2491b80fe04f41ee891b22124ad497f8e0b1d6a258e014847c92371ce43e092911c1608ac3de91351d211ede770807f07ba02d495b91df1c1e00ec014847d1d75042615d82bf0202054408481048407028c9bb4109827a0a6c14c9377026e08ac1958287023a2fe2082d5cb1c81018e06482bb057e0a6c14c896300c604040a881051c2a0f7409e8109079e08b43588333065a046c1b083791c8e140c0ba877122122c4a084c13d07ba040471a84ff02420424116813917dd042623a813d040604243b68755075e080404f4203841e11d4090829b0532080c0ff91b301321fe41b095e50951041615d82bf020205444bd8105123637ec3db8e610906185c30986050c32141449692932c41246e08f89c71c9a085c04287450fc2246c09f8e6107f6140c9298e6a9237271c7268217045a246c48e8b0f00ca320a082c2bb057e04040a8822d027a0f7408f810105360a644fa87432212441c04f809b000204140ff8b0f2a820a1c646497b823e2b941ee813d12f6021457487431c162dce884910714e92ba61ee811f24f202143a19109220e2ab453a8edd25de3ad2572ce5b09fe396c08089f502721d2489b951f0d0608b4a7e406392c60324572806315d22dcc73d94a91c952dce4fa87450fc204ec14d829f0232123c5b98e5b284a39825b9c3dd028e4d0c76e4ae982760a6c14f8e151c36051c08c848f1c75018e0318e151c3638d41ee822d16e62dec8d492ff15d2389a5bdd10916ef1f7c4d14b739c2a0f7415d82bf05360a7c0ac8119076a2c4c88487df26652c4e30b8605013e46a41238df91c8a1ef4b09406385760afc14d812913ea1d0c884806315ea05447258bf107ba027c0ff822d17dd2bd615d82bf05360a7c088931929f5018e4fa87450fc21d243bb8743221204a415e82bb053a0a6c14f8139010208b457a811907860ed42478b7304b22c4c1ee809b005e009c03185e9149a0fda031c22d2a360c84145828f00c6029a5b9c22d0bca4d743538a4d0a1a327257ac22d025227d43a487770e8a1f843a1910905760afc0ac8af50af6179415d82bf02b227d43a287e116e6396c4fd94c71bf64bbc7294b738c32181421083ef13ea1d0c88482b1057e0f7404f92ff0476177427086c509ba2dcc977872f01fe11a25b9d3431d692bd658983dd013e4bfc57a82471d792c4e14d82991cb639a427f83db07f205d473583610d4e0cb2572c96302162b9257ac617057a0f7404d802f25ad2ba69778df895cb0af415d82b1057e58eca5e8e4a938f08a43de496381924afc4e389fb12c64adcb2c8e5a92c708bc95f89c701ee0f4c572862f1c9600c44b180e325963a0a572c9fb01ee396c1ee803128ba478423fd27d027611fa4e3cdfb07ba59649c68e0a88ff0a6c14f8e7b08fe3b723dec1eb2c711eee1e792648f731b14284871e8f6f047ca7780848d1b21543f7842888fb0a7414f837f23a1032623e8ea10192))))) (q (q (q (ReplayFast.packedGroup 6 0x16e43aa817326d649f407c947f10a906768539027215e3bbc7fe83dd026612241e8819d09de1edc25c419da14e409c8578eef1ffa0f7401483d128ca04cc24493df0fc21f7c3e19109070e104c52484bf0a0a42d47708147005e00ec04f909d074a0674224839d07da27520cec079033a23740618be891bb2f640628c32833b0b8c0ce88dca04f483c3c787e3214e268c7fe500381063bbe7d68eef1e7e487c0188ffc9ddf3eb477790b5025202143a287e1152a429a777cfad02524bbc84e9405214d3ba620f92aa8e5b00ec3964dfd80f601dc02192a89bf708649454d979bfa365c0ec9069005a4bb46fd4dfd809602b26fdd2d1215d365e853942f1ff934c631f84210c2a454a349c1bf1bf51a3e34785f50d2534b614c82e3059926fe1a88158877f0ef41df8680934f459c8b1497d934e25f412e89be990f321c6968c89099e34e2643cd31190e13146484d31898e13246984d959b2e36546fe8d989dcb02b48a74ee1a4fa3b7699b8a949ce704fc7394d978d6a365a6c8c6e31b21050e04094b6807b050c01e48af87d222ba767c2112249147e299851e96270bb45894b7187a62dc275ec4912c693aee2f4961e9d6b0384a624ead800e3b3a754c1cb27a53a96abb941a9d430f1c9674e9d8cf60f3274cc0b5024a4e6a748c23d27353a2e97b874301093a1e09e8e7c9d0b04ec0894e83952a1f7c8848e8187ba2b460a38ad09cfb0f74018933907e539ee01d86c507de17742eb823b0a8648c2739cfd309f2047407b90269ce3059c1334e6f90264ab2735c3db271939a61ee938c94eb1f8453a87de9ccf0f74730c14907e9396e29694f68a3f06042a9851e9ca71d14acb4e4f846a16ba0c7c21f031d3936468824e9c97175c46890b89c8b0fa497a4e4181ee463a6f6c5cb1bd938ee159824e9c4f175c129499d933a4f823e8d4430fa238962a4857107c216fa710d581035d0d762e7835d0da1386e006801500ed385600b800f00ed380610e82212105365e6ca8dfd1b2d37fe1ad82569bfb1b8c6fe4d978db6365a6fec6e91be537ee1ad94e09bef1b746c74d918db61b846c84ce1867e338269dcd3b011537d68fc838c9b83149c2968f9a990704ac9444bf18d4a400a5f7c7691fa52e56247808106fe49fa5c1d10304192dee11b93d494eb1da48848a748d3f122c24683c707de1b142f193c10b5e175c34f930496e308dc5b4c6a727812d9e014931a96bf04c4a27451b838a146c2ad4b5b827a4bfa5a1c2112b452c4e389872e95eb530c2ee4a9d8db62e4a53ed5e91781147e2be851e94f3115c9c0498f8436216226dc4db09ae0f324b1c02b035e0b8c05991952af51f661e786a527811e7e1f78a788f23103407480bc8e1f00b49a845778a165222111c22322020eac99041078ed2041a200c2bd056207e4149432f87ba452a149c29d053200b411a81aa820b4d5499b91be8113084c42c40658af60f3c9ac406394fa0992003c00700c604143ec806500c60cbc733822105261f843a2808926f6046c57a8e4a85270a4c1978a951cc2100441d8e5288030fec4f884010906396a200c4ef0a064df4735429380c60a4c082432f80c608f4082c065000e018c082821504263902082c00700c6096c03280ab057a0aec1278b410472061414c8b5b16d6041419786d908022d94388870b16da2dbc30f82d5293e1e7441b865a8803018c12d800701562d0414d8b5d05322d6c15884ff09f210045af831f0e662dbc5b886b327665212200c79122121e4c3a2800702da059c04493af1c290cbe08287930e8a018c12d82bd0576093c00380ab05620df45af832f000e018c1b5816d0112391a082c06304b6001c05582bd0576093c5b5810500c6096c03285f2865f018c1b5806500c63bbc73583dd22c20fda082c06304b6019400380ab057a0aec127829916b62d0411c818516d6099c2f685b705362d7419c86d9020a2d9438087110e162dc45b68b6f0cce1aeca4f879f10a9041636c85b700c6096c00380ab05362d74133833916820a645ad82bb057e05b427f857715e6056419486c516de2dc431593b480cb001c031825b00ca100419781050e961e5c055829304ca2dac5a0859d0c1a2d9c2b18b68852708fc149457784ce059c588432b84660cb2082c10500ca018c12d808924be15dc08d811f02160cac1198e6e865f018c003858508020cbc36c86a70bc61c3c2db810500ca096c14d829901562d4c5c18b7916d62f34119866b0c563934345925f108a1d1442787e126d62a545e786c51cc11c3e12d80ab047a2daa197c10500ca018c12d82bb05620a6c14c837d0e1e1ac4085832f023602243a1910912c63a1473583dd047a58924b1c065020a258c044470f8aee1d143f0870f07ba39ac4b1c7450fc24fe2387c3f72666140c7724577820a01942bb8062820b001c031840105760ac412d810506fa391c1b5825b0156258c70a4105820a001c200806304b61c3c3ecc23d1c291c3e0558b6a820b001c03280630bc639141ed823f0e1e38d499987e10f0e4a54710823302091c3e00380630bc6391411f83db0d4e100412d83cf02161c3c27c8e3b25561ede2098a988e1f1c3c28380ab16c91c3e70d82bb057e38ec0aa813f0a16324a2bbc25b0112497c08d8dc104660caa200c2bd00c6096c15d824e875349c4043811b26fd0a4e11e8e6880cb) (ReplayFast.packedGroup 6 0xa64172831b060a0c6418b800f0f0653d4a7389ff024e2c6c5768c4716122bdc5808af116162bfc33583430c4e1b7441993b30d792c6e0938e6500da01ac18d83170b5a0c6494a8c3c824f0c6c18b85ad15160c6c18b800f0f06019c14c82e529ce53d409389ff86a253842718154824f0c6c1828319062e003c3c18e6500ce16b494a89ff024e56bc1b8836f02522c6c038844d170e2c647c441278caa2c6471e8edf024e39fa033c31b062e16b438b800f0f0653d4a73806726f52c0e5838b010ac22c0a9bdc45f1cca003c18d83170b5a0b94ad78c5f0bfa0a1c141937596420aa258dc31b062e16b494a8e65060a0c6400794f5022a50649a89261163600ac590805b032e009c5bec791017a10242324b218056453403b4b1b85ca4edc0f9937a9483193c32a8b191cfe3bb458d8b2080cf0d44520850c801f0c5c1728b7d001e05fca4d80fe801f0b9418d831729ce2df42d68287060a09d418c9419252a17941bc806705824edcb039375001a00240078cf31892073407f82a900d218042ab839d08924dee5d28b871692583c7c3537585ca03fc18b831b0b5a2df4143806705820b241728299232a01dc16082e505920a648ca8b7d062e0c649db9607063616b41439419252a09d42f2837900ce0c14154845f074a11342ff86010aae1b440e6802126e92df618b82e516fa0c6407f8061127a02aa8e8c3d91cc12eae77a81d91f212e965d291d0970f2c8458d8b2327d12df67328067062e2df49db817f005606ba5bec31b062e16b417282c126f6178c1be4b23824a048c7e44b1b96362c8c0818aff0dce2c22591cb870dce2dfa58dcb1b0dce2c8a590cb07170a040c5904b3f9096211441c87ad16fa4d9c5e98b3f1b762eaa5becb85165636ec5be537b85ca0c6c18b85ad0632019c1608c5f252a581ca0c937b005601a49f58ba502522d249becfa504223e5a9bdc31b062e16b417282c10632019c62f92950e66581c1648299232a506418292c100ee0aa41d2844d0c02155c9ba802104a607329bacc4919e627fc58c8c09174a4ce29a8c3b9079616ca99ccfc3023e414a930c3b3078a16ca4ffd4e7164a53cc27441a1825e4d0493080d080cf0c6c18b85ad050627fc03381a103e94cc6204842093ff0c6c18b85ad05060c6449e89ff03823994038929526332e7c5cd8b9898cf04543c84c5f8e2e0df2629cc6d18a6127462f42fb86860bea138c2711095303e264834b2929302e48180a5004d23ce47988f5004d30266048c0f18d530266338c090ac2302a633c5650ace319a98acafd0c462c1a97bcb0916161b6c5834c27986230b43708c26a5eb09745774c798c4618a463c5243909e52126ddc2dd27b531ee2ad8dbb0ab1313637386dd18f5300e6018c4c9bb7250c40e4db58ab6336a623caff15da13245854c3d987a311a631cc6318be159c603481d903a36d26e8c3b12ca13396672849f09423742672cdcd0946376a5d4c1810c352e9608d8ba517512ed667284a319dd2c961d883b509d12c669218bb5164a131458c4bb5898e13245da52cf86a205520e3c34f038e56ba965c04907da564a63bc6e718ed4b060bf81aea55b3f1c7e194d51f914a5638988b8a4ff0edcb0d526d899e502a929cc510db63132921cbc1175a133c58d523187420e741f68cd8a3f7193c3288718a3f3310c627849d1889477e63a8c71181931261a891de9807300c2b28c48a3e71044340861a8f0719441a995ae83c30b740f087830cb547961a78653039256ba8efccf302a10f562cd83d49b770fb42ee83c7247a2b8240ec81d1b75399617280fe9bd70b9467bc06d01fd31966328ace98e71b6c6784c3d9806159c6264c0f98e6158c6074c35986a30e43708c3c99e758cc0884c658ace25fa62eccf319ee37aa62cc4a30942299a5d2c4a309422e925fdce3d1dbe3994a548ecc97e72fcc5fa8c59099e31925fac4c9098e31725f9cbf517e613145fd51d197522bfc24e8afc97532c245d4849f177d306e60d8c21093a30628d9c66b068a4d244298215258137fe0df8dfea35f19c4427823f26d546ae41d932927c1463e2e78250a2cf137c2eb40f987ba201435b80f8a2c744243b2809b08e24e428b0c759221944960ec950ca207051cb0b49d5807627548d75101807648ca729ce53268142d60a38e44a15f0f743e0878f22121f343f192ff27c2131c1f946218c42196a28bc517004d19ee33d86cea14f1e24209878f260142761e784830d4a4cb425e8413023626f2834c419271d011e023890aa0830f74813c13d07ea4cdc97f500392620d7c0a981592172039c08b4ffd9f5a41840ee8f2c9f5b07540ec8f369e7f091c3e84de98c2a183c24a451d804a060c30a860f0a3a579a67ac4dd02a933ce6f48cf30ac233d26f4c5670aca37a2777c03120b51e06b20878122313abe1ee891a9d5713fc8a189a29d174bfc99b96269b2f0f9c0968e8a97d3047c5f44c33a4861f825f4caad0e864fb25ecc03b1dc1275699493aa91bb123c49647718ff247ea336c3c728f916e610c91bc833b067479f8ffd0b724adc82045b9a0063eb40ce8d971e7d013e02788210e75067681390af1dde04dc0ce9041204e42bc77783d1214e3abc7558ffd01f242d4241850525de12e484e8413262a2d6a07cc13d07ba02d408e84f91fa62ab4a9f880527361db43b8866d0692)) (q (ReplayFast.packedGroup 6 0x8547e241a1805a023a030c069276e104c093800f062e0b9407993ff088603fc22a80612582189c0d086b90f063e947e28e39042a56bc1a884e7190e3f0a35cc2a10252529406841a18c4e0c5c03493ff276e0b9407f8061258248d422a84430826003c18c830501e631243c1831905421ae40d0878309ce0c5c18c831b02562fcc7e58e3d042a56bc11183711f9d1ae6273812b17e606847d34627862e01a49ff93b705ca03fc03092c1229a1ae491a95b700da110c18c8097076227fa111c6870a0234da0f3cc4323f105861da83b106a20d4c2764069976a149c1118319062e2c6c17280ff182e049c61c8b4b00d2189c182831b02c22e5c2248b01163a31ac6368c690e2e3f2436d8c510f061ccc0f38c3c963b05845cb811d175e3e1c08a8677092645447e184cf17452c066508bf7194604747c38c9f022a19dc38b849322a23f2436d8ca482c32c740b08b008447346c18c831716360b9407f8c17024e30e45a58e3900d2003c14c835119d23e941118c069a370c5c58d8bb50a4e2d425a5cb1b06320c5c18d8d1b169533a618c830505ca33a40068c489a372c6c18c8bb50636346c0958b089a37162c0958b0098bf0dbc0ce49a7842a269a621cc430946127c6d74c439b4a12846d04c19a146084483d4bb5963630e40348127001e0c5c18c82e501fe2ed460bc029011d2c6e61c8127001e0c5c18c82e501fe2c6c62f8c1901460b9407f806106320c5c007812718722c6c62f8c19063601a460b8097076a0c141b08c43180a42ac86b9017023a0f7482a8115027651c2621c461188530667e284190256306262fc2e501fe01849ff831718be2e1c6da4c5f96360b9407f806127fe30e40348127001e0c645da80a31886119432a831706324e5c61e85f306e256bc960812b2b5242aa621d3ff001e4e5c608c7170be52ed67e284190256310a58dd3ff00d2003c5da837106de22e458d4bb59a360b9407f806127fe01a4093831706320c6c6da939719b60a1c62f86532b5e4b046ed8c11176a162c2b38dc69bb7085410c90609a3701a418b85271a3536d6327863726ea56ba691d48f114933de45293650cce343261cc069187233dc094831927fe30f25a5cb5715e2128c5a54ce9862e0a641b78ce9055217f40f78dfc99ef01a418c812915f533a60f58b2099cb19ac17d93a5114930e61728c3901fd314e1bc88b8987318dc3278069062e0b94154802b0c4e01ac96095af170f0dc445c462785ca18dc154864f062e0a6459088b906e202ca111c0b3164101a623183190636117c6f58ba5044601a418b83191bd6023c093800f03223f147ba95cb1f71088e1728cf706360c1418b845f089a0c645d286270f062d341118127001e0b94034808f180e03fc0389235187256bc1a8837109ce2c640888b8720a530e677182211c712d365a68b57168a2d3c6da897d16b2211426292428c4f0c6c18c845f174a088c2268127001e0c5c18282e5058201a41be808f0db230e46038b51169a2d5c5a28b4b0c9a0ff431382970cd6148c87d4c3980d20c5c17292c100e203fa111c31b024e003c18b831905ca339461c8223009603fa61cc45f20c2314c61c4ce580d2117c093800f062e0c6418d82e501fe01c403683a5035e2e94047851b21563e94293821b196d30e68308ce91e4d088e22f822319c901a6172806901fd088e22f822318723cda111c45f00da01a45d2808f2156088c7d24ce980da2e92672c52d1822427a629c04b187302b45d24c1b843642aa608cce518a5301660d8c05187234da602c4a30942348a5dacc11176a128424e8c04982333a4677849f182136d637386dd1a8d34a659e825d16dd301e7008fc5043e3e5a5dacbb5180d30e624f8d2892fb2d5c5a28b550c3e229245ac2f9116a25f21e5c3cb287d30b61e483c3004d2bb661c81ff1859049e18b8e6515da115418d83191ba2003c18282e5024e003400a802108c2112422f850b0a0a0e7430789bf022a02f430186150552526c0d785f31bb5183e24484850179049e57684491cca0c6c18c8aed08aa183c0938edf076636d276fc31b15da115418c8e65024e183c25f83c31b6b193c30485fd0592194c172845f05520e840338db4824f2bb409383531cca0b94382837d24b20a640f78783062e3b7c0309375a5820aa276fc2e508be4dd2093ce6515da003c17281270c6e0a9c76f537b80524f5294ac06127aa02aa92cc2a705ca003c5768e650c6e3b7e22f850b06320a6476f836f03de30f49cb828726ee04a46e08b989dbf0df42f982c103e64e5a093c31b06322bb422a8e6524fe0c5c18282e505323b7c09382a8a3e7084c4d3460f877247ca093c60f070618540158ea5024e019c8f9c3c9097d3b7e8c891f29cff56bc3298cda95db0b9457680fe963717cc9cb4aed86320c6c25d93b7062e00ac5768b0b83ca4b02576c319063612ec9db802b062e110c20e845b08b22c2c1de83c90786122405e806715d92c2e18c831b0976116422d841d08861e0c9db8305097a0ec42718b0b137e0452585c3b9076200ac18b80bd024e2bb68a695b713ff0e746da412787660ee4033c02b00b64962007c31706320c6ca7a800f2c0e0f3c22a84bc801f0c6418b8e651066019c0078126906700a449e400f85320b9418d830506320c5c007878329ea539c08a835129c2138c0ac412780ce) (q (ReplayFast.packedGroup 6 0x2e1c58082e5001e048c8be8b87062e0c6ca8d845f063209c422481a901fe2c3c3d78061060a228408a8cdf15ea26fc8f292ef00ce50ca5c3c123001e19045b6c537001e117c030851319bd0d0e3298cde82470b9413884a311d21ebc1a18455001e0c5c18c8305063645f422480ff0b9206a4587845f15f649fc6e88505137e2c6c70d8077228e010c3c185e10be2125c5a5812316552d2e1b78b45823a58ea57dc8a10a1a123c33b811706a22c9c70d41238946048c10d8afb03fe332a57dc61f0cd61a4442287ad03fe4d9c17d8ccd15ea31fa474cb4511d21726007851304e20b948be844901fe06a422f8ea9241a156c2e4938491d3003c5a2851315f61ebc13884550c820c5c18c830506360b9414c88e922fa112407f81a9161e2d2c450850d19e602ec977848f0cee186c57a868115c250ca5a5d27f28f228f2474c36f11d21124138800f062e0c64172917d01fe06a458780aa91d30d4c160845f001e2d142898afb11d2115432082e5053203fc70d8c7a968b117c0308cdf11d22bec58e4b27850e0df258ec7af04e21154007831706320c1418d82e5053245f422480ff033606a45878b1d114214342478677022e0d4400a81cd2b5d2c7693f8dd1163637f41a9836f0bc217c258dc28725292c3e60b80a327aa025c1be81610a192c0693f947895f709c403082e50ca60b141be8afb08be0a1c66f4afb91d20d0c030830516da07fc5c248e985ca09c43ca84a300c22f2a3d7c06106320b9413887af0ce3128c33847af86321ebc22f8c24916b0c6c18c8c2f036e06ec3c18c291862194c36d8c5f2b5d1ebe1a1827100c20c64182831b05ca1eba3d9cc790c3e315a3d7c7af08be2bea3d7c45f0f660df41a988b504ba1eba45ac19d24a6313a3d9c45f050e312a3d7c1ff18010d0e138845500c20c5c18c830506360b941a18af10f5e0a1c60e47af8f2a304c5fe8c151842307c1be835318461b6c0ce91af106a22d23cac34f04e60df2251c34f04ea0df21a1c31706360d0c22f8d1c8687018418b8795068634fc25184491a5d128e030831705ca09c41828d0b0cd61ebc3d9835109460df23d9cd47191e0bec3d887ef24d91ebe39984a3850e2d521a1c795062e0c1417283431a1232bc2518d0d0e660a1c5a244a388aa0c6c36d86670f5d0d0e3ca862909460c5c18282e50cd60d0c65c87b319761b6c5809365108a1eb442788e88f671ccc1438b26868719ac14b86470c52128c18b82dd161e0d0c17d87b10f66213445286db16361e0c22481b7055e036c22f8d1696370c5c22f8d1e961f09c422a831706360b945878b1b16392c3e138831705ca0d4c57a837d191a0a1c5874b1d9a8632441a8837d050e2d6258dc66b0db61ebe58d93648f2b11540308317060a0c6c6598d271a0e0b7433587af1a561b6c58e879516172c2c3d847af88aa0c1418b8d07052e018469386470f06112457a81b71a4232141a182fb01b61eba58ec455060a0c5c68380611a4e187c18d88a51637212c585c83911692c066578ce518f92bd626e89be8f2b04849b342718f2a09c438b845506362bd4251845f1b452bd638b845f1b8522d616e845f0cb6188c30f8da48f2b1c5c18b8319060a30dc60e879503fe30aa3cac3190e2e018463a800f23ca31c4a418c0c84e31c5c18c830504e230dc13889ff0f2a1c5c030831903fe30ac338d1e523bd09c636c88b504e219c43148b010cd62294425884510721eb442782fb0e0a1c5c36c806115ea329c4748df095eb1b6457a4b0184e219c431488b50f2a1c5c1b886d900c2003c18282e51602194c8f295af036e45f407f818500962c2c0f08d84961709746a74b019b063612338c717060a0c6c6c387170db22c043d6884f0ce20c6c38287171be519c618d867105f64d9ca42810109864b3c6544b0184e222d438b86d900c20c6c41a8dbb1bdd2bd616e865a84e31c5c22a831b1baa1c5c22a83051afe22d438b845500c2374c36c82dd0c3e09c445248b593fe1c5c22a88b519cd27fea41800e916b0c1418d88b491d34d9ca42810109864b3a45ac7050e2e1b642848cd3116a040408192cf190122d667d93670ce21ecc426936519f11e5638287170db2115418b8319060a0c6c2858795183a349445081011a1235046a188b5274a4d9a45ac62919ed1e561728509062e1c5c382837106f2003ca4188b522fa06a407f864106320c14933808f012e01541d983b5137e4a7408a957c8d734df4109821720c1189e1a986d280d341f410b8fbe80c3003c231831706320b948be9483035203fc030805518a605c40349267012e0ec41db88b90c822c4c32783712b5e28f4713915882e30d4c37f837c824f148409480850e861d1c3a491090f1e1ddc1c6817902e204ec5fa84e70832405485490eb159a4312034c00f05ca45f423180ff00c2314c05540678af62bd2030c1a92906193c14c8b871bf9016e33e912e801f01a422d8069276e0c5c172800f06de03fc02981eb08b239fa007c2e501fe003c18c831700d24edc0308643024e0c6c22a8459164223a4998805b032e00ac033947710c2128444d405380562c2a007c127001e014c31382131835189e030831700d211645a4405386320c5c03493b700c20684093836101e63e9431386b9039e09ac3ca873d1692014c0388efa8d730c5c5aa8b510ace2c9a313c127001e) (ReplayFast.packedGroup 6 0x4460d186d90c82008c1d983c30aee22d408b88a10f6623e4486891111da238c63c8dbb093a348a021c05d0f5e003c0d4819b0346043c066837106f2019c0308641062e0c64182831b004e010c32986090c1602f4080811108b22324ae081270252300a093c6531c7204ac60141118ca21c6430482c90caa1b6425d846500da0f5429b85852782094425d86510caa2e9459f8e9f169a1a3c694404385ca0c6c1828319062e003c0308067019a0dc408787af00ba066c0d480270346061436c804b0c820a64ad781b7024e1164036844d074a2e940f380430202081432381e1167a2cbc5988b2b0c3e0ff414b866b114a044487d420582021b640f38ba517a22e145d38bb3052e19ac314864d07fa43ec9b281118a1e044459f41e1974a1b64320856503c22f345e494330bc628f20f0c2dd0c3e078432d8837100625f4452825d170247945ae41e7974a2bf45778b09262a2c1c57b88a5291e36ea093c0cd001e043c3d7805d0352068c03b83790155044605d861b09261b0c0ac811480bb0b943d7800f0352068c08780cd06e2019c0308319060a0c6c14c801500ba01548ca8cf30ca6010c601410f801e0b948be8317063200a404b83b3182e01549ea807f001e190494e9331062e0c640148097060a305c02a800f00fe0ecc94e83b500da4f5449e80cd06e20de403380610a420c6c1b0846508461e4408a813b02b24bbc08781e70222534c84f91ef2015044684a91ef2001043e0f390d7202e46ac86340cd80ce01840078641062e0c6418282e50f5e06a4088806d00aa033403f8097262e0ecc1da837d253a0d4409381150f221192066c11100da0b943ca82050f5e27fc0338061001e0c5c18c830506360f2c1b782870ce2043c0668223082626d2111c4bb180a2602066c10f0ce204441e5828706de0b943ca82050f5e003c0cd89ff00ce1904290831706320c1418d80f30532033472485c9023a04ac2898f8f1f92549467980bb11f9033611183431f72047425d8f85082603321a1c5031a65043e08883cb050e0dbc18287af05ca1e540368205001e066c4ff806700c2190418c831b0532239c20984bb08ca22843c1865519e602ec1a185c909ce043c289868124a214da4dac67102220f2c143836f00da0b943ca82050f5e27fc0338061001e148418b8319060a0c6c0798299023a04ac4c089b52442518470e49b5819a3e2a4c0c19b0c820a6445087831c723f1467980bb2a36139c928868091cf19c408883cb050e0dbc18283170f5e0b943ca8205001e066c4ff80670c82148418c831b01e6239c71885c9023a04ac2898f851f7233cc05d95c111fb232425d48e791ce04747c780cd99e60334477d1570719239e2818d8103fe35aa472c9b507191e0e0cd86510b92228467980bb0686139c0ac86c925de50ca338c12904090d0e05d811509260d0c273c64105324c142e443cb81560442093c4090ce202f2088c2050f5e27fc0338061001e0c5c18c830506360d8414c81a107960b14160835106a60d3c1b78127002a044445084bb2442110c09488a1092e139c58c8b4d1f9608547d34127834206a4079807708b211341d287a90976139c4508115077a0f1c2f08ba5024e17c495643cb85ca0c6418b87af0342081400781a913fe019c29083050636010c6798e1b08b212ec5d281291f923ee41dfc50329ed010e45084bb08b201dc02181291689081617287af001e06a44ff806700c20c5c18c830506360a641e5844308b20efc03b8e1b1892010c02281110f06139c5f9820506de29046fe420586fa0d3c470819d2076425c7fb8c35184e08148ee48e195e64bd457843bf85ca1ebc1e584590886003c0d4819b13fe019c0308641062e0c6418d879500aa0efc61688b5253a238447388e51302097417c48b587020ecc25e84208f6723fc47e929c877f0c1418b87950352066c320831906360a6420480bd0ce21ecc08a815925de22d42e485130c360efc36481fa91d3318463b8c74877f0efc27148b58ca6300a3d9c40909121082338c3512a7210821e5c2e50f5e003c0d4806700c20c5c18c8305079601fc60b8097262e01b402a83b3076a0df4232929d06a2319a1e5c2e50f5e06144ff806700c219c403684650caa1ecc1b780aa84e306a40cd864105324a741e58c2d04e11ece3ca804b06320df4ad7825b050e06dc622831706320c142f7831906360c5c18287b3116a31dc0f088ef17f919c617289ff00c20c6433887af030a27fc025806700c20c5c18c831b15d922d618c831b185e2ffc45a88e891df07fc61d88ef18012bb65798aef16124c545838aff15e20974477c1b911d31b9c0f047af801e0b948be45ef95da307a2e4c2992b5e46540e642718d022a82033c00f2906019a091c28311dd019e033800f0246166c172827109461ebc22a8319060a0c6c8be80ff0b92499c22f8b1d15f60b14164934b06fa04a45a5412380ce1ebc138800f062e0c6418282e5024645f422480ff03522c3c22f8afa82470c5c18282e504e2019c251845506360c6493f8dd10f5e003c8be80ff0b9206a4a33845f0a0a26fc58d953900ee04a40218783169617842f7406791d2019c3d7827108aa003c320831706320c1418d82e522fa112407f81a9161e2db422f951b16022284080811515ea35ec6e18dc526ce1b6c585406788aa0c5c18c831b0246)))) (q (q (ReplayFast.packedGroup 6 0x1b8c36f8d449603352468a86e91a8d2bf63588b0095f72ba42d84af795d208dc9304af5874e265a577cae904664982576c46100f12ba634d86ad15411a3609b96068bf30f4404b45f78a5a4c3a2fac5f9106a196c2fa85f70d1a1aea2fcc84f22ba1aec2fc84288ffb106425387f90ffa1d943c7856f23fe46da572c7fb0f4a4d3c2544aa988e65782540c5732bc1291624781128ee34a943b8466d87de1f043368a1894831484a4d4a3d843e074ca2b4a31a5fe4cdc41d4107820e1d4250cc7c10f1e0e4c3f184ef2c4d281e8ec91b09037077459447f58a0e4272024c0490aaa0e7a3ccc5212425018e0318ece89cf00c49cf874f2259099e1208813103613ac27387f50f321f9c45782670dca507a4ffc045074a44524e3c57b0bca54224dac4fd07f5263634d861a93030fbc2f18aa892fb00b4048433d852a0cf488b88568a83188c93685410cb524f6176872e91fb0d4c85c48ed86b6478a473c35b2ad9215e31582a2896312c428647f1899e0d2c93694950fe2215a173c63705ce0aa2077c0ef277d216e06f800e904b19ec45885b08c2f04dca0c4425801a044a14dc3dd07b63dea12cc52111c908162ba83e10fb907de05a928e81ff03fc7568825000e0d0c42d8e2d045e395c0fb802d084907de07f8ead000e216c7168343045e0f4c41281090c2e181415e82bb05620a6c746853d03ee0764296920519a2081412c81ff1989216e07f800706863ab441290ff1d1a08a4add442586861094a9181cf2395209608481108f7b15c41f487dc8f67228458240ff800e1ecc00385850c2e18143de853f1d1a14c410c83430456042470382b1057e03fc07b8be68f7b0d0c30b8605005a089c29b95228f67466471646718432558a084c1090ce11e0e10b88588ce30aec33885b7057a096409786170c0a14f40038e571d1a091c2968d728ce31e0c1a18671000e3ab476992bf138e15ec7168e8d02fa085c9778e8d07de04bc30b8605057a0ac429e855b0a5a175c50386c5039e1cbc62e46718b0a1e0c1a186170c0a0aec15f80071cae19c47168b770a7e3a34298821915ca054473b813d0456322a338c0071cae0a6c14f91970e864424338848f023204ec97f92ef1d6119c60038e5705760afc0a88e77027a19c23c1c0070f063b2a3d7ce2d08fe3ac23c1c2bf057605640038e57028e19c6338810982120d0a338c12f0c2e1814746853d0a5a327a309c6c50c1b1424522460b88ae1144391429d8d6e2012149c1190271081665c812f825e0a4c109820506850a4e1498ead040a04bc10a834285270a74003812f041e081430282bd0576186474d8e2d1d1a00b48a7829308024f5403784211d8a093c08784191ab50a76102812f000e084474d4205825e184c30282bd05760ac415f8205053a17942f480070c1a3b4c368872f1dae3a3410b8e2d257e381c0fb80ff03b203dc5f08be517c616ec3718bdd04ea2f7a14ec205025e3ab400382191d1908161028007025e083c75686170c0a0a7414c91990a6e38b401681b2840b04bc10787bd0bca001c7038ed30aea395c1f4824724164aec90587510ea61f0c39e8671071104be3d780070f06081472b83e9025e38b423f8b771d623a341239644825f001c72b87af0f0608140848e8d24961e2c3a5812f26ae3ab2097c0070f06395c12383e9040a1ebc0848e8d104a150c15d812f057a096430282b10bd21cbc2a4860b074a3ac23d7c783000e395c3d788591c591ebe003812f0c1a081430b8605057a0ac43d7872f10b6061429e81f70f6608bc2968cb68f671ebc3d9485b8f5e081442d87b38f663ab242dce8d229e0a1414947b3825e16142f547af8f0608142f495cd1d591e0e09780071da51cb666b8cfd0dbe1ba43758de48ce3158c9cf460b9ac2340c6b2859d0ac2357a2aec24107d2516229cc6db0dba35b2102c0071d3604bc7698205039e395c12083e928b20994018803b0f26381c758874508fe021c71644e787b615c440987f52b86206c3cc9109048222bc896809f04ce51a419f9393099a51fc337941c840b0d0c273812f000e077470382050bd9139e1a18007025e17b40978ed3025e183415e82bb053208fc1288cbd195a331c2ce8cc50ac232fc664846308ae2f740628cc0825f14e400384e7025e17942008e8d02223a6c4cf8e568a733ab42b989dc879344644948842825f001c2ae83c91d5a185c15e84e708fe156c30282b11d36028c2f38b770e5e14e4746852917862d445e382790aca04ba2e4c0071d611576273850f08fe00a414e8299000e3ac4087803b07c61574a2c81cf046206aa2aec10f1d1a0754a2c44e789ce143e0038e5689cf139c28783d5047a001c2ae8eb100760f8c42394590ea208143a294131d591576273850f07aa001c15e82bb04b6093c11e8a311d1a00ac23e898d04664244756450f87aa139c003810f1432381a273c3c907aa466475643d5800e38b21e5c23d223254f413243c98bca0d0e0038e9a84471e1c8eb4205800e0a7414c81cf03aa3a340158a810355079e993911883c3158444b412f96762cdc2b08b34824f0f8c3964111800e381a087c23d1cad019e11e8ae9108d0186270835f01da1b4c308843a80bb2ef45df86db1781010e79b812f1de9003e732806700c2003c18c8305063603341bc810f0f5e0174088804307720f242bb855d10b5) (q (ReplayFast.packedGroup 6 0xecc008809727aa04c486d965b20a11e560648c1d076600440518f550456025c9ea81310f2930761d98011012608ac1d980110126032457a90e506fe430c0ce90130462306e033907e95ef436c97590e095eb08dc1d98011012e032476b8edb16f604c457b90db20a214848f8813d20251e569689057256e406a064c795033a032495f837f1836402478b803523462bd260dc795033a032495f837f07ba306c7a58af50f821f2c3c791090e821f8c8d4927302ca0fca60dc795033a032495f8af500763b841e183bb0f821f2c3c78a1922121d043f18f6325fe589c0b293f295eb1e540ce80c9257e08bc00892bd06fe0f141d983830712148490285af050a155c1d389691237158c52740c98f2a06741d9891b0e1e046c41680a328ce2d7c064901b1eba4adc82b491b8f2a06741d9801104564f5404b811b123603248788219210d246e3ca819d1236028c115837f15e928d60b281631445246e3ca819d0766004411580928f2b1e5412d891b0be50b2632982c50592194451a49c187660044049831d0121246e003801106fe2decb3089c115ee1484a69891b2011270676080d91dcd1e56529825b112602b4037806d12fe234c60d808d1352098c12e8a2f13820d3c491879498370ecc0088023012e24240ae8169128a28bc18389e91891246e1ee81370262432c48d9046926722fc499816314352bee1e283b3045a2bea60ac37f1f6e0f0c1dd90af14323f3a273c1dd09cd303611d8e248b2f001400191072212165a4f4c2b713d1301e3ef9109180b091c9d74c039f0a04947dc4c01810212243dd4bff8ea22ff63e1838c97d751d42da46198d964c4a2cbc13d28f50a7e14f80bb284d129635385970d6200b4341852107121e3c3f1910f0c322fac7dd8fb908e613cc2524beb936a3f0c5f3c3d9240d18667e78fc117d63f222efd3791c71165e5f386b1005600242cb85a70c72166429086190bbe0e9c1f5958a97eb2e043d485d6894b10642524bf38a4253da5f5c41908e613c42524bdd8ca62f725f3c02b005a16645ef45df8ca6004400585330b2e16942ef83cd0cea2f96245942697c71234a134be1926a49ea5efc0a717392f763278cde978f112c2084619805600b407f86191bf22f1c7054bc983ba2ce25e3c21323711866025825b0c320ac415e840103f22f1c0ee9479084238d420c8ce6978f0af4025825b056207e410981dd19712f0e109913c8a2f0e0c28b455985821b1c2ac4b13808a072c2ad4ab587ce11cc8e749c9956a27d2156c4c5109e4574a4a82ad2761239e17482830e65229636d866726c9213631985368d67272437489c48d2f1ba43718cfe80f707b4015807b1c2a0b940d5465f8c3e1b9c32d4621869e1882312c7091279062e0c58b131b890cde34793a705450c361ab81c9821a0c0a0c5c6371af2062c5f58635018a369a0c5c4611b62062c64b81c902ce362a0e4c6351b4e18dc6bc865d018e314419b86251ad1062e32e865f0c6636e431b8d790c6a369c3188dcb0392062c6c5835106fa0c341698bc2861b1a5c0638d1f063a31420c5c6351b4e072407086311b9618dc6bc86331b720b4442b818b19c64ffc5d141c981c218c46e584611b62127432f86331b7218dc6bc86050c9e1cd442680c718a20c344528d690392239c6df856319c50c3632e86371af218c46e5835106ae362c6be830d0d65229632e86331b7218c46e586251b160c34293868e8c4b0c741848bc91a3d134e92284d2866f0d3c176893d0c0218cc19b8ce30c4309b41be43379b72158c6e2936d1b7d0c361798461122e36c43758dca84730cdc68f82391af20c9419b8d1f1b9208e46bc8621106e200c6c58db10dda372c30f830d064635f462884a111490cde6e482391af2188441f8a91106e200c6c58db10dda0b6c19b8dcb0c3e05b4628830f1afa0ce4335836d042a1a2a19bc327066d18866c58db10c4205bc5f546219b160b6c6d886ed0c42338c5ee8d1f0ace36e416d865b0c3e15946e28dcb1b7e0c446f68d7d03fe35a2310cd8b05b61bb4a4186211b7108e66e48db11b161bb4a038d8b1b6208e419bc16d18a108e641f8a911b9205bc5f586ed05b608e40b3836d101a325c19b8d7d01c22f7a11ccdc905b6189441b879d054606140b78beb04b62e8ca018ce3178e061c6e28db91a3e1674046823897bf04340a84bdda7b6159c6d38db9034e4eda5e4c1ff1af92f1e2b38dc89787338c1408ba2976b51d42d64bb38c662c4a5d7c48309792e9e94083a2974b04a47c348b3818e030c4594a8b850e1c0c54582370be52e1e47188eb0316240a5c2c0d52845072632981c905992e062eb81c90bb92dde36285e723d2112c3904b078a36156c1c1802694eb0f7453a83f6960346fc12083e92575092635283cf0bd208a4a8385b12a3614d4928841d0491269e81895ab210520be4d391f3105e3e6a4eccb07160111b623389d908d9239e0df88e696db08cc2d64b5d8466591a5a8c3dd12712d366ee8ddf0dd236325a5c3a50aa650d25a2c2b306052cfe5df8bbd0dd22e2a59ec3dd1189243e487925e9677518c1fb42598826096259bd5252a52107434e4b35847a4512598c6550ca60e6a597c7e1041e5052595cde51bce1ba46c94b1d8bca4d7258dc2b705660562587c6e7093a1aca585c2b3056e04340aa4b07960e344c36d8d10960f) (ReplayFast.packedGroup 6 0x18d61e283bb06fe4f6422e863511821acc2ed463594a625a452585c7123512fe22e8a5f097e17fc331433d81921bac19e80c9198a190c63e41bd8186018406486eb037a31f466286350c87190c54b86b386b223d2321c9751836158c54d463581921bac19ec8b90cc6277c31a8a67148e118c06288c6837b030c030838306fe1acc22e8643041e23d42298ab11172250c2308c4f137224bc52789d31176192c0de82d1031a035419e4ab181861acc321820f00c223d422e84611562297c4b48c1b12352ac649f8163119523d6a3a8c3a8d6701844a2846102c6234a335c45d14a5190e061806108ba23d4061806108ba265c258888086b31674426433b87060dfc633406181921ba41b0890d0f2a31c463b806112920cec3218a0f0cfe24c41ac835d09b21b443598a8d0b8e036c61081bd0cd626b425888968cd70d8463b83590cfe1e543748303061e04c44f782d1067a225c0c3895b12c9190e06486e9019219ac32180c906c21e5444b82770be1190e1b086430f2919ae63b83610f2a173c321c6b3112e12c40ff89ac896309fcb2a433b81921e541c1837f0c9619346108a8d0b8e157c26c82c10da901860648c7718e20d843ca86e906fe0d7c63a8c8d09ba01846db85cf141e1b4c5468c211aa21acc19d82970cd606f432188d705b2035c3d581ff135a2ac42588a7695631ba431483fd0bf6031428889ef156e069ca724643819231c463b84dd06be03840ac44bf86be2ac2061cca311720324374836118e212fc3218a77018631a422f89948c870e043218420897f046c0648c7107860ecc25f845502d2235a651c11b01921bac6648ca3116611844ef80c714cd3326374836118e227bc06080c718d2115453b48b39166275c06088be9947114c6514cc798fa28ec51b86dd144532ce6598a2e8c0b181462f4cc595a61bac54f4cb7996e4612660c3c30046045c646811298ef31dc37486e315c532fe3288673025e2a8265ec383295521361c1884c985300940088c29036532ee54f86ed159d32e62b38974996f32dc55586e3154532de37686e515bd32ce56b86e5153d32be1c186330a7d32a61c18536994f2b3c56b86db15a532963708ace99470f0c31a88b495eb0094008863915e932861e283bb193f0d3cb014c9787660044048827b012d32461a7824e991f244448686e711fd323626e893098370e0c1bf8c1a990f28d4447496192aa25840ff8958935326a4559858b15a531966328ab2990b0e0c01280110a7614dc15381aa990332046428aab0db62a9a642c6e10dce2b8a640cadb15be1b745514a598c7610824f1c38306fe172c52c49a19342061c0c489e298fb31f457186e5154d31f637586df155531c66388adb0dda2a9a63dc3c507660e0c2d885ab046630e263cc45114e531de56f86df15b509561af825498eb032463886e90dbe4f6456f4c718dd21bac5514c6991ae1ba445b4aef8d02509c5774c67949e250c4b44c1b8b8e155a515c38306fe306c51548cf919e0314537497f8ac625fa62fc6510ce62a8262bca330ac2289a42bc2d110ad314e1e283bb18a3239c17484a30bc130be6178a4a989f278c53580c51195312e2b28a56989307fc5074c45893a23fa621c37f00de0e9a61eca5714b61b6c52f46b38d6626da4b2c965130d28d651a886898770e0c01280110b6a30e6319853c986b0e9c618c46300e530be2b08a56985351d40d54c2783fe2712612cacf158215944bf4605856218143974c23842e574a610cc21158d26964d689a50aca25524b2c9650dd2260a610cac30dd228aa60fcac7183b2b6c2b28986982b4aa48d64bc394ae26be2b28a4e932b285c52b86e914b5264656b8acf0dc628ba3cacad3159e1ba45174243953e2b4c3738ace81930dfc06482431f6e1e540ce899124aa41d24c8c37f048603247db8795033a3b0475f899121a22bbc2908bc293230dfc12180c91f6e1e54848819c8f2b0dfc12190090f2a4344ae590c28f2b0dfc06482431f6e0eec1d98ebf07060f14760801f0f2a461c86590092952430a3cac37f182a0f141d985b3163a148486994ad2185090e064879504863df401d8ee11f9e0f5c1e183bb183e3f24282839327891e56ad68243982a03247e08243033a084c055886c848703247e0901307c649e48288c1d010e1d0c3a391090f1e1e5497f9111287a216412190e700460f0c09d81191db230541d98135062a0c2418790db135e2c744ca8991083243941689301067930760648fc1202649e4828803b07c60f0c1d98023025227d488587430276442408c8113062a086c10b92dd21ca41fc9e890e68c430ba43104c15983a032460a8fc906fe3edc60fc0d91f8130560648c1d1efa0dfc0648c1d1f6e3f047248e4707660e0c011803b182a3b841c38fcf0826592a55cd555157205948f34c1d841e0f0c1d9838307020dfc60e8ebf1d82402486183dd183e432c34e893909de26c260fc37f183a4024861820f294e021a60ecc1d045a064260ec19d041e021c3a3878f183a307c11991f51fdd307e0ce8c1d041e021c3a3878f227e408a60ec20f242e021a51ac565112d24ae51a893b02de24aa60dc94312c92bd631e81b08f2b03247e0837f21860f0c011927925fe3a1482840c987660dfc06490c315ea439460e90130f2a067460f808d289e306a60fc37f0192430c809803b07c6))) (q (ReplayFast.packedGroup 6 0x30c403b44c7898e2a4a19cc33906d91e6e1c18c3885a712141694597823e165a156c6dd05591a3611b868c8f2b09dc8b5405b8ca2016a35fc3d319b91a7e02292308cd71b7460742ed87da2d2a0b8c2ed02e1190e282962e8c6f09bc6ff46258c621892024c3ed009118d61a9959e81b71a0c06d455f8532258a230d5d52ba10d761f18e7a868b0ed4a93433d890a538a17dc3b50d3d0b4e308896e859f0edc750427d87b60fe213ac3c72a41094631f88c88207036c0308a3701862b8c12d80ff02062b4a0c4c0db1135040e1a98651004a00641bf828704ea0a0c2e381cd02060e9c52d410380220064ac140db820603240c480db04860944143827c84a300941288011020603240c480db04863204473873305c206ac15a8353231e0b4c2e382cf130626b44e289ef154609740c3850320bd0b4e064818901b63204121810306a61ccc15a918f04a2239c1c1837f2592157c17d82cf8dce25d42b28a9a84fb009400880190046225c373947684a3040c064818901b6320412183c30766008c18e8a8b191e12f44e083070317045c45040db8316117c08180c301b6094446f82cf061209f2167c0c30206036c12888df05a60d141678a13067a0d3c49184a2867b26cc0ff89ca859f0c7413ec15d1229094606d82d30206094418e8a8b10ba0574430425182060b4c0c4818b067a0944167827d05f7283c61389ac84fb040c0c582d3067a0944167873305c2239c2288c1b12c209f42b289e684fb159446740db83160b4c081801100320dfc06d846111ce0bec6608251063a0c2409a827d06b911861698103018625441a283511822030c00884612cc202ac44f40db85a6040c06180db12a20d441a289cc88c3030c081837d05d2262c15a818915be0f141d9837f063a16cc3d4856515950d16143889e81b7062c1698103002200641bf88e7068a0bec1a980db13d2094418e8cf506bb247449081ff124d0d1608182d301b6062c19e873305c20ccc54589d110c90cf6473801100320dfc17dc28714390b4e0c5810301862b5c16989eb0632242422f88d302ba251426e900285a7062c169845f11a50b4e169818a85d7031453942d3818a31e2167c3530cfe0c0c1848cc08317294c0c481030192062c4738c3c831706240c5896918362f0a13ec4dd0a19094639982b506a6463a0c5c189187a03220c4c10301860bb40c4818b08ba297c39982871101062e0c4845d031506364d0897912ba06344aa418b8312114c08180c3031606f453f89f708c2031446f418b831213bc08182ed0c9e05c412d80ff15f6062c64b89c1026204dc0468319185232bc4d489a70a5a292a0c5c10303120bb40b8818b04a2029c440425180220064576418b850222020c4c18914a6118c22b8189067a06241ae8a728313040c061818904a2062c231845711be031453f425185da1ccc473828711020a1c008801906fe30d20c4c10305da1acc06182cf04a20624061827c859f239c13ec8b913ed094645c895c8313073c08180c907860ecc01280110032008c399827d050e49840d7947710ea223443683190312162c25e85012105040e03082cf020622dc12889cf142e115c15742cf80c228cc0648251139e1b9c511899508be114445b82af818a286a128c8b900c203243ca80c3147609443208c1b18ae3082128c65105322a843ca8a331836308462b94e5034615944b2410388c6285a06dc3531159030e03080c90d6a030c65386350db628cc32180c90db618dc06d834d13de0df418482eb059e243206dc0c90db627bc333864907860e0c011837f141e0d1431b8251063a243408b80db13060ba44a18c5309460df456189c506a216ec4a48103207e08f47ef40db852a0b4c35f89c5037219ac1be835112920bec3d882af02ba031c06d88d714ee110c54646bf894619ae17582cf8182235a128c0c90db6283c31b89e913de0d1431582950cce19241c0837f135a23044e2834f13c6128c56182b5059e0ba4175866b04a2260c46b879b0b6e06ec42786bf0f46130c06b843b1519230606486db189226b2335c2cf05d20a8c0c389828c87030c03080c90c6a1b6c51986b5194e0c6417080c90db6243431b837d13d20d44007894902ba235a31bc287112d18d60308a370192030c35a8ca70c6e18d432146378c6e2b1c0618c1c8c87018451b80c901861ad4653812f078a0f0c1c082e9050607cc2f9837d058a0d3457746378186018451b80c90d6a329c1c1837f0ab618d644d82c1056a2c9a25fc567157506f614c81bc86bb031446940c381860d74231845711b622e453d80c513e50d7652d80c381921b74061846308ba115c46388b914ce03144ef40c381921b740618a4708a628fa061c0c90dba030c52341bd8c9e0f141e1863715420c1434040c388c222e445d80c513a50186064836100c21ad436f8cc7037a31da030c0c301920d844ca806101862b6c06483610f2a2b8c60d8c210aca2594621889a818701840618aa7037b117452d40c380c2296c231816f11b5018606486eb018601840de84bf18fa33141ae85ff0cc6190a25fc1bd0186018422984bf0cd611744f18a5f088e0d742ff86650cfe11843318969147e292c45d8a4313fa293c16b81bb0c52035c32683fd052e0ce49f744bf88c21acc53988d3018a0cf645c89ea837b030c03081bd067a12fc31a845d14bd) (q (ReplayFast.packedGroup 6 0x9e442988030cce43f451f816f08b622ea13cd4970cd6130c262892f10da290a072c1e101ca09e41a483530df2447c529812f18be18ec318846e869303940f08a4714be294c38680c90dc2189452b433b83120ecc0088321063e0b7604b80aa84f303940c4827304f626e44cb830b03fe27f2072ca5b01b603943818a5281cb296c06d81e101ca25a416e8279149d0b7619d8a5b01b60db452f8a471486131452d866701b61b6452b871905ba278c32f89b9106a0d24af7433b94b6297c33380db0db2291c19d8a4f06da295c38c82dd13c6197c4dc88350692213c35e866b098621b4497436d8e2618d219dca5b01b609e6625871314a5039652d8a5f0cce036c36c81e1148e073c1748a53025e1c4c19d8a570c3e09e40728835109e16ec33589b90d2624ba072d40705be274c45d80e5001d09e652b80db0db2290c262827910aa20e4a038c2f2906274a13cc66701b61b640c485bb04f250244dc892f0b6e18da0f0c1e114a50d2e07f825b06f909e61a584cf2929078629f89690cf2295c16e81e10db21c5c3858701142e296c52f833f0c3e196c41f8a91253e292c13c836c83c314fc4b4867914ae036c52d81e10ace292a33cc189025e0e0c1c0864f0e22036c52d86310c3619e44fe86bb04ee09fc4dc81ff132d1aee06d8a5b0c9e04bc57485f28a7f14fc52b8711234a036c52d453f839e0cec32b853f01b6296c0f08c2e8a7f073c19d81890db21c5c3858701142e296c52f82db0c3e199c19f865b106a213ca4b86bb0b7616dc4dc8637125e133c521844902c622ea13cc1e114b6036c38b8a1704c226e44f189ae83c3062409783b30e1618e429f80c918be297c3718a17050e0c84a2780aa8313220413c845d08be06240f0882f0c722232417c8a5112620bc0648189070621d437188f7156d21d6449812f0312317c43a8abe83c30e0c008801906fe0e9c039894303c2223a43cca3318ae289c2b38a2a90eb224c0c48861870623da417c27903121c2c44946a3853218f430d42838c9e58c213cc18900220ecc13c80930652024213cc1890d4609e4318882f01921c1c4494279804a008c008801928ee0a0c43e825b0312225c37680c910c221d414c863d18be1c8413c88c090c30a0c43e88970dda0624a03883f1522203443c831502da2182311c7ad280e196c31189d690d326b44d98999123a266c41bc2db0a8114fe1c185990a7d1e7665d8a2e8d471a8c3ce882f90d222223cec0c90f3a06244498707112d1e76351882f0f3a0322417c6570506062465b889f18be1bb444d479d8312221414187ad064e21f436c818905b6220c43a93db106e1e74a4f818506521a9c41746a3831218c435188971112032414186ed10f91a8e3518188914b0a0c43e489f8506062465b8c5f025e2a7a44dc12f145d222e3278651196d2216141802500220064011887d10c205b4a3b4869850621f40c486e5112632fc44f444d889a262a432cca5153d21763188c5e8f5b18ec1c084b508411cc61c18381184a319432986350c72460a31ac38306fe22b42ab4283850606243988635112606243398651039e0e0c1c0812f0b8e186c447863114691cc644f889303120e0c48287310f5a222442e88970506159c446485d88ba22023d6c0c903121b8431288968e6306243868892850721a4398889303120a0c38685f08e6321a40c4838306fe1cc44a1870d18a51cc643488ad19421cc417481890df20df2398c3c507060eec1bf828304da2212226c927099224620c4c85d10d2224c42e951d00220064039807708be118c0c4844d0e3a306c643444d90ba004400c951d00e601dc22680fb08c6117c44d81890db2224c381800f10ca257439883c30776138c16e865b106a20dc3d68803114a222c4ed82ad13ed22961e183bb09c62a0c55587f1127657c40809367114a281408688fe9117031c587888b14020c2447d488ba2ba222c15689511426245408695f092bb217400880192a3a01cc03b84591105255655b8565155d25164ba8563152d249e26184c510da25c2491d0930a924292490c31d12351cc6398889692370f141d985b1190922b61e28011003e00641dd802306fe2e0458385d68e63217445642d593d62b3c53982d5293e1cc49ed42af916e0abc4e748d38c9e194438d42eb91a60bac4f548f5959e2b042b08ab2919f40dc8528ff32142052c49088c9847e091c7f9485d90ba224a442c9430bb5217642e889a90e30adca00486d87020dfc076843a85bf0b7c32d42d985be0b6451948658c56187c4f7485d910223d443288cf10da219443e833f110223d442e80db0db223241e283b30e22114444b8883055605a441a8861018a213c43a93490646520c2db85b30bd9219644080db0e2e1c4c174886d0cce1b641c1837f128604bc01280110032008c47a888f112e51dc42e82df0cbe20d4427866b0b7621944388693110a1314a42816b10f20c2443045bb8b764daa436c0db10da036c44f8701119e220447ac37f11e9233e01280110032008c46748f580e20e9a467c87d28ee05bc42e486d8e06227a417c82f10d9018603080db146d030e06d80c315c51b462ff86d09193232444d80db112609e61d980110bd209e4a8e809303d614ec44681911b8123264648897115b547400880191159232644d80db1126230632b838306fe179c2ab8c86915b) (ReplayFast.packedGroup 6 0x40c072417198b2311447c4103997a14ec0c282d481930d4c04b80c90316090c0b8893d02061b420c5c189050e17ca0aec09702ba06241e283b3050e09ec2d8415d8186025c1e283b302e2038437b815d046e062c2d8415d818605c404b815d03171c0c60d80db183d05760618097078a0f0c1d985ab0b62057425b83c300462484183818b1211030e04b8189018606ec38a871701c2310c31a8c24837703840c4837f037601b41d341bb812e0f0c0dd82830312030c38c8287025e0f140de8aa10d02062413b80aa837b062404b80c3076606ec38c8287002206f418c831705b906f604b81bb01861c640c4828701560ddc1b8837f012e191423485210bfa062414386f7025e0f0c012801100320eec13b81bd2cc22dc42ce8535026250cc12981cd059a538448087d712c252e412988cf03aa0dfc83e906b25c63f920dec53b046232120ddc0970186197404b80c30df21c4c0c4806f037a06ec008864f078a0f0c0128c7b195202ac0d882770d022a84756800713523a3418e88b3170d09de1d980110a7d06ee04b8189078a0ecc012801104f6028c2d8884d036626a40c681911f3503961c1837f11ea250c632409783120094008837f01c203940dd8277012e032465b8cb311164694359812f074e22e435d81b10dc1025e13b81bb063e575404b80e103120e0c1c083290d4e28e415d82bd01fe3ab412d8673049e01bc10a917e863f025c0dd80e107860e0c012801107020eec09786f70cbe0ca41938e210d4e1aa451c818d14ba3a5c7498e951d1e11cc89d42e785b211344aa85670ac62b0a16cca9719722a8a142d5cb1eed09de190809682db3c8c7ac8eaf1e25025e0dd80e504ee025c0b684c706f206ec072827702da0cec263416d812e1c2413b81bb050a2a7c0b68a2e850b09dc484409784ee06ec07280e107860ecc00880c9099232cc3278631063e0d2c5508457012e12e4142890884ef0b64072818907760dfc09782e70c621c1c372872f0bd617cc15a82770c0d0b9e0dd80e503120ecc00882e7019232dc18f828705b90b9e097838307020b9c51c432591fe231c0b48a2285cf06ec07280e10bfa218417386a9078606ec1dd8a5d058a0b2c32a80e50766004401183250622025c08b8155098a2fea173c3c30776297416282cb0caa1bdc012801106fe06c40ac84c51d9a3ae41b18e9485b31a9c31b80e10bbe1bdc2d08011004a16640d783b3012e04bc0dd80e50d0606240648cb7050e0c6c173818d0c0a2ba428182d88c6f177c097864f15d1177e0dd80e50bbe1a9c06486251965177e0dd80e509921a9c06442e78db2257c26441bb8376038422e83250376008c34980e100220c6c07286371322032417383b3012e0a64277868307860e0c1c083110d5228e408b86a30a42228493885de8d47062401280110de90b9e18d863d05320e0c1c082e70552264415c86a28c6f008c008831b0766025c31e829907860e0c01283810e16117443080c90c6e1bdc0d782a906220ae408b869d11411bde62181888deb310c0d74693864e06ea324c26304ba26da0ddc0e106fe06ec1d342d9a6f23a4a0ddc0e1031201bc37b845f01ca117422884450d260c840dd89cf13ee0b644f741bb852a1bec41a81bb018a237c46b88b705b31b8c064870b0e6106ee53f88bf143625b453186f50c920cfc16c80d701921e8c38581bb0c6a29ba37dc70d018a237c46b86fb116d1c3653b86f5280d1bee37194068df30dfc1d346f781c2117c22888b311f223ac06288a28deb29fc53b86e314351b96327863115411a8e51c80c88ce702b40c44605abee3e521a4c0071d1903963288673069203840c4837f074e310c30286931542039457a86a30dee1aec370c18d15d206241bf85f3014606447cd8f932ad63e5235dc5a122dd1a8e07081891886181434980e518c91a4e008801f0032008c1bf82bd025e2c1c61246058c621bd4302468b8c9e0f141d980250022007c00c80230b6206ac37d830f04e119e63158857274e1a2a142c3c507660eec56288a084ff062413f82850bd23212335c1312cc114fe183853e8a8325b44c1897113162464667854086970ac415d834a8cbf18e44304637922a243437188f08c470ae4162837c8993219456b44c78f3a1c8406444c5898a2aac2638950898b132449d84c5126d132626484cf150516ee4a085dc8a7f0c2404b436d944e232c0b4890286930e0c1c086a2867310648db812b25d1057638280db03120d4c13d831d223e27a44888cc111b6057467a894c862b0f0c31f88b484f34c043e2953083c305bc46b41c9811a0632072c63918bd03860f08a4701ca285c52980e104f2295c37680c9062a1bdc52d8a1714ae0b6c376802500220064011816d02ce23cc497835f0cbe20fc548833913fa19fc0e44315942e291c13c8a570dda032416d802500220064011871d02da23cc193831513a6188c4fe8a11101909e650b826104f2297a130c12f0df6217403040e183c203945298349142e291c1b6818902ce24bc07093ff12d2098429f436d948e0db450b453f8f2a26e21a4ca17148e297c37280c904f2295c38e834906db05bc45d4349948e297c01280110032008c1a48a3f0f5a05b4479434985b61b9401280110032008c9ed816d106a23cc4278167125e0c544fe91af290a26e42618eb484f31b94064870714b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15d411f95a1233505be0e087a882d71a941e79615041e26c41d483c70f3105a631f917082bb1b7c3718bd0823315c4580410da66e42d2081c12909f24fc203ec07d04f9039600881c50396009a070c01121723a74369401987ae006441d40db92962f12064d3970f52337a061c0970c5635641318d04812f34041318d4a80c304dc2bb40258ae2099c2c7402382720234196401183120044011806f01c1008e37c80e0803f0f5cb138019a6520e52008c0190022038400f845d18c9007e04b80c300c20044469801907060dfc391871f0cba007c2ad8557057a1b04550401f956625fc56040118186007c011801102d605bc4784011812e030c03080110e22008c00f80f30649008e04b83c50786030c0088261025e193c03080e10cba2a8434087110776112c271801f125604340a9401f812e030c03080110e22098400c86d901c2118c225845711b6231c46f88cb118622fc314849d055a199c42285270d11004600c818906fe038437b83a700da007c061801910f2038437b80110186025c030871d183600640b7894515350046070818906fe0e9c03686f70032004400fc8d71196159c455401181c2114437b8019002229ac53b856712d90046061818901c21bdc1bf83a700da025c030870108a21114285801f027613bc00c83c50766009400880c914662adc06d8419018a27bc19185b3035e149c01190c681b705a448640c98032030c43c80e10dee111400c80c912e2159c54340c981c20dfc0c483a700da114406d8169106a457406186f700320ff406b8429083203240c5836c8193062407086f706fe0e9c0368097018601843808451088a142c00f813b0a1213bc00c83c50766009400884b10b6606bc0a9802324e204c40c64023a7ae149c74590d6803f006400f802302c6032206dc0970186018436c82ab01ca29ea064c0970186018436c8a1b143e28dc3f88a3a804724fc4a485671231007e04b80c300c21b6445f88d7116e237c4618837114d006604b80c300c20e0c00c879b0a7a038431f8641003e1c8c22f82ea803f00643cd80e1070614f4320863f29ca14ec2908097018601840c4837f04fe1bdc2f1859d074e50cc036801f0fae0cb419a86d70e3a1114157830d2972025c06180610db20dfc2a0886904c6417c491818713cd007e1c180190a7a190404b80c30a76167419a80190f3603840c48521012e030c030853b070614f431f837f074e01b428486410dee1c74064859d0bc650cc1e183b3252e09fc19682f7003e269406d86b8803f04c41bf801f0046040c86c90bb25c6427a081c0c301b7106449940239fb2281c805401f86fe52e41ed83d707ba401a00cc097018601840c4838106fe036c0708103003e04bc13f8019074e142403682830e3a1b1436194270bd9007e08180e1012e030c03080db03121c8c22f8c431236069c175401981c206241bf80970186018437b815d037a023464285e3286614d41d3806d0206036c1bf87d7004a00440c4808d0356025c061806104fe0f0c1d992970a420e0c1c08023134a006438e8469019245b4211843b02324b6c00f81712972436480890c1007626ea00fc37f0fae030ca5c88cf119219244ac4019812e030c0308521003e006401184ef0e020c3c098827129ee3b24ad58e788393569ca1241bd8312025c061806104fe02aa0aec189012e030c030827f02ba02aa0c6d4f71f7105761d9944e8207038404b80c300c2036c1e183b3252e14841e283bb06fe193c32e8ca9089611740ae812f04c2178c55084e30fae06340819267158a06f4a5c8fb8837b49c4a5c949c831b025c061815d00c219740708ca90312310c1ac868a82e3437c875901f1d5e41620aec0970186018432e8c7b1951036e1c191530b0a18fc04b80c300c206241c080e108b2310c22884570e3a1c8c60d8421092e036c04b80c300c21b64347884b1072039455181e11465039604b80c300c21b6430f82df0cb60b6c45b40db812e307a061c0970706009400880c302ba039407086f701b618fc8a9853d0b3a06ac18c831481b703940c4817101b6038437b870302ba030c20983c3004a00441dd843f09c606f408d8319137a06c40e6818d1f76072483c418d839a0094072817101b6038437b8011018606f418c81b1082605741e1870307760dfc21f84e3031a41bc1eb8a98831b03940708189037a0c6437b84b103190736072817101b61c4c07086f7018610fc381815d039906f60b880db01ca1c4c07080c3087e057437b8703037a073626282e702ba0f0c0b880db01ca1c0c1dd80e101860dfc21f84e30706156c16389be837b05741e18097076612f40de837f02e2036c07280e1031205741e187030776030c21f84e3050e431486a901526a642a20dec15d02e2036c072871301c21bdc01280110032008c16c84a1121a302c0c5c56711c50396070818b01ca030c0de8097063a0f141d983830b62454a0dec0c302ba025c18a80e101ca062e22b80c282e3030c04b817115b6115c0704171812e030c07086f7130e05c425f83810b1105c606183c302ba025c1d984bd063203840b886f7130e0e0c20f8567157614dc2ce94eb0a790576061845101c10326234950f10d9030e0ae80c3012e032438280db03162b4a0ddc1bf0bb505c604b8ad2820705c453d8911093e2a9a064c0c302ba032437f87030db2) (ReplayFast.packedGroup 6 0x4c8c78a94db1e0d0b7e13f81e703f607840b683d1097e55ac01d96431dc24c8c7b28f610a0a518213fc1e72ad607840b683d1097e09fc11582df0b8909fe0b681e703f61224ab581e107a212fc01d8ee104560b7c13f941723ea3d7c1f78a1885bf1ac458e41e782da04cc0fd41e182da0f5c0fd813303c2079c25882df00523fec1728ff924ce18d2172d3550ae20b92258c1e703c205b40fd813307ae4ea47fc92670c610b7e0f381e126463c220f3c16d28ce07840b682df00522dec9eb81e70c0d0b7e0f093230bd507860b682df094e078216fc16d28ce0b7a172c7e11532236450642df82da07ec09981e1005217e410783d72ad60b7c730906485bf4b8c16f8363211d0b7e13f81d505bd09fe258816c83c305b40fd8133091228c409d8113001a02b4976416d871e078406c956b000e157c0b68227257e028c0f58ee3105a405c1d883b5076e00ec770964321d228641c485212936014c8a681ad0a3646b417280fb04fe4aa20b6d56b02da03640f0802d0aae19ac80b455781b200ec2ab93532c8642b22abc16d0aae0f4c01d80d906764d4c77090a88aaf55ac06c85568abf55ac0b680d90abe0f4c2ef93231e1d177e01d93232c863b847ad833b0bbd157e9918f58893f028c41642d388e613c48a1942483c30d8c06c8fe703f655ac06c855f07a6127c0f092bf05a6536c9918f5a83c30d8c0f0449f86c6127a2efd3231ead127eab580d903f6420c5ec908107a60cea169c03b1dc2590c840833b210907eeab5932303f60b4c24f8f05257e3f7224fc2d302da07ec1e8807f0076127c41680a31e463b84b218f2100ca3c9224fc2d3093e4afc0fd83632061127e0b681fb05a63c8c117849f22023c9224fc5e50af651e2169c16d0bbe07ec03f903d1fae00ec5ec903b00ca590c81f41fbaad605b4169820302da07ec24f85c5a6463c4a24fc11d016a2d6c95b827b0ea644247af87cf0fbe510c9f093f91eca108c0c68f6683f70b4c003816d2082171499192bf045e41041c783a71e2a1524a6d92871e0e3c4401681fb093e141478b85031b51171611792bf02da0f4403f8065240a148499194b51e210b4e2ef82d320823fe2169c0070bbe05b41e8807f0b8a08d41eb90411ca24a1c7fb8065089a3feca568a990a42104c920932d05a517162ef816d00fe171431886359fc2536c7fd463180fe01947f091d11fed17165ad85c52b121d422efc3d7275225ec31a863107ae177c73090308bbf05b403f83d70c6e177a320c935255518de1eb803b25c63b8431b80651cc240ca31bce61205d18c60b690410c6218d6a33816c8c6317ac0148b7b0c0f0d8c7f545eb86c63c1a29bc7df27f105b61eb80d90a6e4c8c9d4816d1e1e4afc80b416d87ae181c06c85372752089c01d8ee102da028c95f882d20aa43a41d883b523ba28640bd8a41071105b601d96431dc20f5c30380d90a6e4ea4991822702da3d5c7ad83d30bd514de06c8607005a001c03f83d7275214dc7ed8e5d1fea405c1fa83d324ce08d4a5c87e10fce14843b488231fa6405431480f5203118a62bd84db07de16cc17383270d5a122c5d481b28a6f0f5c9d4803b0aae590c9a990ad20722dc429b46078c0e03641eb94b90a5a3f9a303c0d907ae0d8c813902c8bfb0e9c59645eb8bca4814336924684f700ec13d45df9cc23f5216fc3d705bd171601d8ee12c86418c03290668b071f049074579827a07649e7427fa1de43a4afc827e8abf0d8c8414557a6a642aa29bc13d0a6e06720d3c3ef034d136e1f784da8a83123417341c784ba355a020c0170082071c0d5453f891e57ca29bc5031d15136e246858305cd132616582c502a229b2263c737108a1a42111c223108d13162bd9210897f028c9f344b98a062eea258c03b1dc2422424183ef09571414a39406187a20182253c02916f5128616582c502a2569224fc50b0d4a0f4411785e92a3616c48fd849da68a12da214c7e10f8610a2231c50309f243ca226c6ab1dd10b4e169925088531ac411b81372c550f3628184f921190f161e886b1026e2eba1e1c3ad22e90eee05183ba8447084411e82230ea10eee1158131182d0e46325864d07210ece07b9102875315e43d243838af63dd41c18ee10fbe3f0cb13820b0a063f221cac3ef063a0e021c1c03b1dc251f41f78fc283c3421483081e11fcd0e061f793a106ff44bc173436d9eda00ec770947d07de3e621acc5e506b10d76112960086b308b434d935c81d7085c50a4011802203aa1a5c01111d9070e00881c2868b004442d40ef802203ba06fc01101bd0cee00891288653004426d43258022157a032c01100c90c8e008929c863f0044510431d802219d218bc01126b10c560088db2861b0044927430780221712175c01121ed0b9e00883cc804f004401342df8076516a16ec2c7001e50a216cc48f2c5a291216ac6b105aa083c50a42d5a82a4caa157c0b9284d0ab6a319354855715ec1eb883b29721f7c290920928f90a0e28d85e084ff1b342f0427ba20a48620f0c3dd03c109dea9a83450d2a24d425c426188321fec3e187a5095646dc2b7930884871064253420b8af6178c1ae41e1a8a62b320e6c7e103971e1c76741c5881e509a0e0c22b27a906f62828392834f1b145fa418d89064d1a0c5c17d043215cc10595668313091c9ce4063847e074c108806282e3)) (q (ReplayFast.packedGroup 6 0x11941c893e10982151c13481cf03b611ac2da8bb311721cbc0bd80170186008c04b82b301fa01e415182f706060a5422b8735040e199413185fb07fa3552134c2690ada0d8437486ed1b22379a235c019047a444405e87510f86119205ed1110ea61f3c26085651ada35dc36e8d7480ab0f4c014859d012620cc08d85e303e604bc03f857b00320fbc19d84db05ce122c04c942714ca148400c838f017a178411d91110eae1d4c39587cf27c2108c02a8657176622e42b6802303aa0bdc83b8a07205502f628d87a90a262c4c01382c7017901562c48a650a4200ec1f18019047644443a887570f861e5c39584650a3a11ac07d8055017a145c9818c2c8a3b1484037864903aa09a434b856c88cb46dc86d40999cf23b2476d93bb0a020dac11d809883e7178c01483d300fe15ec2e685c7060e19f4325863708ca4c6c33e86d305820acc0f9823700520f4c03f857b0b66245c66d80590cd6119e24a851d081e009a232c029263601fc1e9830709be122c2bd83290bc6171c33e864b0c6e1974232823729e9119652c846708ca03f448b465d80fe0f4c18384710b9e0064037823707a615ec41985b302361a0c32681d50cb7084411e8cac8c9b10fc83b46378ca204bc1e9807f24ce453c11a86bf2b1e0c9c0d6863700de2354035846d08de1014552464b80fe0f4c183867d0bc604bc014859d012618c4325866b0bf1192e2bd85e30c6e0c1c532859d0cfa0cec366848b09be1934325858908c91936532806d0b1211a4325cbb3117257f2324d0772cb640aa31bc3290a1918c633e8651284e14d4245840708161b4c28682b30e5e55a423246078aae0efa2fccde9092a180c29e45eb895e055c8c4935c8b8b150c2e284c08bbf51f42c145c58fa61d64423455f9f2a075401d83e328b5155e00c8fa325ce3ee2262ce4d0bb50efe00c900f098a0efa2a6d2d11e2115069688f068a6f4bac7f444c5803212fe25f900a82470ba409144bf87a6483c3e391370ec21f04883841925d62ae4806833b1fb112c61b585011b19109e2138f3503aa3caa255cf3522623caa21fc4192301109e0ee81d920bd100e0ee8baa877f00647b943a9a44a0e221c1d2d1213d01460ee8051042241da028d2c300a10d9e16087a911a10b9620c91fc85572a547af416d8afe24d2075c75125fd037617f8680803356b400c401f97c2186a00cc01913aa037200cc01f02da0064ab58fd08033006400f816d01ba00ec7708fcd0a0a120c1eb83cf0f6e1ac425b40dd82da03747bb801f1ef60aac0b6801f1ef600640758f7904d60b94114964d02da007c7bd80dd1eee2a543f3882327f63df2172c16d003e03747bb8a950fce208c1eb8f6f01ea3dea16fc6b116d909ae29094ac82830f3ca5740ddaad605b400c83d71ef20f3c54c84130d624aaa00fc0dd0076007c0b683d702824ea4105cee11f95050606e83ef0032120c25540dd82da0f5c00f80d9a7523de200fc019079e03ac1eb801f01ba480a00fc01f00763b840b680d926a63e9a06ec521297103660b680ab00320f3c00380eb09060fbc032833b10fe132401fc06500360fbc241857b079e00f4299964b0a0a10fc8b98934803f00641e780eb02da007c11492030fb214841df8f7c803f05b400c80d90af6007c7bb403d8466582a00fc3d707ea1f840da84f90fbe1f341c887e3003205b47b7803d007e007c2a3854d01b900fe3f1803d07ae1f7c3e68391003205b401f94b50a46037670987e70f2e0374a5a826b0a42083cb0540d980ca006c009800b003a02ac44885e31efa140c2829476803300641b3803b02da03641d4401986ce00ec0b683d704163b8406c8e331c6e3f147e1883b14624d7c00c91ab0fc21f9c09d8141028a04f411d85430a9a108c3fb82e50d6a1b147e48503239a100c21387ed0fe61f543d5866905bd082e1b3803b02da03641c18fa51dc23f0c1058fc910924fe21c1c0d906ce00ec0b685e507050ea6b218fc686cf05b4ab88f7484d7076c1b3826a81bb1fa43bc87e10f8613e41c3841b01b906d623c83a881bb105c06e81b4878708cc258436d879e178c2624363801a4f8a16ac57f0a81057e2ba955681d705b4075836305aa3e6c41d87df0f9a44243f387f70fc223643fd84bf0aae3e641f78f6d007628c49af8b5b2356130409d823b1efe108c2a182e5091e139435a86c509de3e7c0af85051f2d057e34386ef0de215840af83c30b190b56075816d06c612fc16a85571f310b56075816d06c60db47cb83cf06763dfc7b68b5b05aa442429b8f9e8aaf03ac0b6836309f20fec3ef91092c0a3db22a4cbe7266e4f721b6c4bf02da0d8c075857b07ae4ccc3ef8f6d06da17949a98f9081cb039458344bf86c603ac0b68f9d2c8600ec7b642e587de13b41e385e085bf196437742d58f7e063409d8423133a4bfa155c83b0fbe1f343f3882307ae15242b892570b7a132c9c940eba99e0b7c17280eb0322179450a820f05aa0aac7f342df85aa03ac50a821305bd12c62f1940e85ab0b9416a8191079e285410792050a42534a16ac2d501d655ac83293531fd50b9607594cb07ae0b949a1908485cb03aca6583d727520b5484742dfa99e4182083c10725fd09fe17b811483f74e0ca7841e782ae06720f0c57b130105b60b681e103ce00b4113955303f5079e0f0816d07a2079c25f827f05be) (q (ReplayFast.packedGroup 6 0x3f0a2b1c55729520fb41d289a30fc21f7c3e18a8f23ea3e622afceb71d5e39d22abc0230aae158c8358fff2126075410885650abe54ac5b890c28abf05f4108855e8acb008c83581d5166a3eba2b1c5570046158c7f191311fe1158e733905d167a3e4c0148b71077e2dec83a902920da140c53a455fa60e1e4a2abc023257e155c8358faf042e271c85d852d2371155e95f80230aae3f8c9538f708aaf4afc01189c70aae3e4ca54906c807f106401f94928aaf0f7495389c7257e008c7d884ff279a47d22a3d0951d5e40d228ec23d028e4c7a233c467092a102c9654517843a497c3a5877f0bed13368db87ff0485130620c91da89630f74ae994b3297112b6239906889574b2c166446588ca5242236d25d208511ae3d485d888cb1f9c3cb8211289110fe0f5802b0082305220dc4f308e654621c5c36d0fb214841078728852b00441664269a32a02e401340fb8a5a1ca2028c23329d100d60958f4c804700d42f2857b2a12008a01fd4c9095900d601a803f046a00b49ea8022807f014407d80191c5a38c401a857b00460f3c18b80ab007e21fa028c0fb00323eec01a802300a23e147b9803b24fa1d443e182950a4209a214ac57b0079014600c80fb1f7602d408e827b1ee500d601180fb0032014401a8f7307160efc7b9403580a200647f980fb052a00d420bc0ad0c2d00d600c8f951df23e1401a916525aa1cea14ac0fb094e00648988f9480a303ec00c80511f460a541df838b846e04cc1e780ad01290a5600c80510af60f3c07d8fa300fe0c5c850905f007640dc90c87530e7a129c14a4051879e03ec00c838f00a20cec1c581f5084e02b42fe438b87160efe014866a871700ec00c8f951f7614b493e87510f8609a61c584130281048e058933c80a30f3c00c857b00a207d42138123062e01fc054886682470064028842703ea054c0568b0d028e09a2028c3cf01f600642bd8123062e01fc0288f94824703ec00c8123094e3eea091c01901f6054c2bd8147077e083c3ec947926f63e540558fc103aa0dac586812316290efe07d84a70032157a1c8c23728f1081e09f81471fb103ee07d80230722105c20d857b007a14844d5820700762722103c0192bae49c207dc0830156081c0118391082e006420d83cf01f60cec1df40fb81f6403493c904a81f71ac42bd83cf046616c4097802b07de0c5c24180fb0026132401f8074883700649178fe484b30f3c358814104b216aa20bd25507210efe917900c81f7120c28292ab01f6110c272890b09c50e4600c8023254e417c2bd812924e2148401e42078032081c9498f34840f008c1e7808300320e3c2bd8391015e0e9c43f83171e1a00ec1034391810602bc1c783a703ba03dc5968ae710e24ff21c0c41708362022151c4db070102662798fc08047008c00c809905464a4c7a64023803202641518f4d0046427c2f2857b0b0a0efc7dc839120ee0764893873928fa0fbca1090d487230f4c1178b1d240a18e403f85e51d8a15ec299839501ee440c86a42a381320064011909f257e3ee480585e50af600ec00c89f513921d0c92690d4852b00648938f3484d30f8c00c8f4f209615e483c420793923d3a04cd21d040e026413485e50af600642ef83ef258e4bac7a742698bca15ec00c92bf241e177c3e383ef226e54ec7dd42078046006410392c51e69081e00c8023013200ec1f18585243a181c014866b2cb640da0f9c52d292502662c2921d077d0156056931a80a3075402840238132096c011922f0aad008e0f98023003241dc0ea809900a300ec1f18054804707cc12d8019071e008c1d381f5084e096c0568b2c804700a4011809907a615ec11b866b2cc24d7408d86830032177c21f83ef29fd008e0f980990046096c00c8427071e0e9c0fa803b046e32c412d8051095507ce0f98099040e006411a83d326ba15ec2d7853500fe14cc762839521aa499c08d803b24fa051c3aa87772aa22dc486d4207a29e096c0568b71046a0f4c2bd85af0a424d74933809900760f8c12d8019071e0c8419394290f5213141f7850d10861d443e184b108c907ce8a7825b015a008e04c825b0045076e0578b9c813316141df8019243a402a02ac23d00a9008e0f980230132178c01483d30af600ec1f18019046e4c6c33596610b6614340a9811b0d060c9c34d820710861d443a987c30f9e4f84260842303b606b413481d50ac646dc83b4269847a196c63f8ccd0c9a133483c42078a1a01fc01d83e3003208ec2e882e708e2125420581db035a19340ea805483b701bc035846c8133008c0f9802907a615ec03f83ef05ce11c419d85e3025e006411b96610b66046c34180990c5219340ed85c50bc1076e0ea803b07c608ec02ac21128b1008e0f985e307a601fc2bd80190b3a299402a80230476174488882e70ea21d5c3a987c30f2e1cac3e784c1047600a428688330a4219ac23282690aca030c29a8097017a22e439794291c75030ea7285f8817b27641318d9b1bee367204bc319069e50a4127402380aa07cc1e980290b3a024c41985e314ca19ac04b94e5017a2ecc31988b90e5e2d1401140bd8a1a148401d83e30032210c11e87510eae1f0c3cb872b08ca02f4134409787a600a42ce80930cd6178c286883314ca148401d83e30032061429a8843047a1d443ab87530f0e1f0c3cb872b0f9e) (ReplayFast.packedGroup 6 0x1d3c04e41e1a82e44c47f941df8012022c1e981e120ee3f945b881df20fe0cec07b902b0a0207da0f0d417001212fc045400983c2008c045807f001201940f9906f01863ca40e88fe283e7008c0f0808b00fe00240328ad51cc10786061808b000e002420b807f07a649941f680650af617941178b1d27421f648c385531c950026045802303c200248368b7120ea4e2c4da400983c2030c0048f2d1cd23c1a004c1e101162dc406180090752483c3c787e3136a0fd41ee8fee801301fc1e9926508e208dc0038b1d03be0e54341833b0012598408d81f31fce4adc81644158d5a16ca201c6db23650ea67fe942f1fcd07ce755854083c3022c1e980c300462dc40f0833b03e60ea47a18f4b1e3613f4ad543a983e6022c5b880c300460ea420190cb1f5a4254281836b042229c2201c53713e10ea60f9808b046e07841e9857b00fe0fbc19d80c3004617949028bf5074e0ca41d49045256e40021d4c4ff1b550e561e9857b00fe0fbc17382370bca2c7435683950aa6459c9de41f38752022c5b880c3080607cc7ae44038186022c1d48b710a5a52e4a7b83dd09fa3c5a1d4c08b03c20fbc06183a900aa002452a43a987a615ec03f83ef05ce122c26d8237000e17949028b1d27421484356861b0aa6175c26f93bd005e07641d441e18186022c0f08b712a26396a0f0c08b16e2008c0f089fb218a432c29b8be6871703dc0188c828477425c943903483c3022c5b881df018607847d68a4d288d07ce2818e5a83c3022c5b880c30a1a2dc427f81df046e07d40ec8cb504220674a2293f883bf01fc1e9926507da2dc411b857b0bca481458e8e4b0d5a154c29e40d583c23352045c0c3004603540ef906b1f2a3cac0f98c01205608ec82f8fe500620e2c08f905f0426022a1c5d02b0e961d0c3c591090426165c4c4423b938e07ce06a81df0c09079e911926483c333bc36f8cf083bf035406181df03c2271c7d18211224a3be20f0c0c321fe03540ef89c703c1077e06a80c303be592477c41e1884e145c79a41df8186035487f81f31e99035601181e103be030c79480d5138e13420efc0d5180207840f38f7f01863bcc0ef8f9103ea100c7b680a91792219c2f180651f3e15247cc41df83c2079c7b683dd28a6030c0f081e71de6001c06a8f6d006217946008f7f24324f2c7cc823b03bd0d1e27b946e83cf03544e38c010ba20e2a0f0c1e10186079c7338ef0865f464444887ba83cf078406181e71846155a0f0d1d103c2035406189c703ea02a4201886700ca3e9c4cf8f7683cf271c06a41e18af203544e380c30152030c0fa81e1282e49547fb41e180ca1fd443381d303cd077e032801b07da15ec9d083cf2626176c3648553089a007a0a4c031013604ec32140d58186052406a8ef31ca63cb206ac14901aa3f9c0ef942d20c1077e2f2814901aa3f9c1ee8f97004641b41f680c30af60cba06ac1491ca63db406a81d180623b8206acf6d00463e4c06a85e5285a3e4206acf991eda00c41ee83ed1c3e388ca2993cb013608ec1a381e126263e7c35a84fd136a4cfca7b942f29f21f9c06a852b0a46077c0e88567082a1fdc3d586ef0d0a17ea268d05d285a3f8a197d453065e08ec2ed85552316083c2684149818605242708563042e574c787457987b22a122b1d0ff0291155e92a8f0889c307cc0a444d989b21432268c0a729b1119627083a28293030c0a48efb14d23dd217dc0af0a1a2cca0a4c0c3029202a417d81d903ea29a459c85e31efa13f472d42fb81863bc41ee81491dea02a40ea81f51672178c2328f02829313440a4855707da15ec2f293a1000e0764a0b91f50a5a3ddc3c7930d07521f8c107802f136a3df417d83790a122ddc40845578292509429bc5570fc505260618ef10292268a268c0c3004614dc26845578e7a03dc94d4537804607cc7a19417200113467b88a691ded119e1ec93208187155c0618c0108ce01fc3dd802907da01141d29435234e1e449578c2c88cf155c06184d108ce04a4600811d1f09119e2ab92ef0aae030c60084d108ce40ac7ca8fe517d241e2233c5570186300426884671ee63f6480689c71fe6270c002912288cf155c0618c0109a214b493889c71f0a3eec7d180b51d21030e2ab92ef0a6e155c2338029008a030a29bc3bf08cf13442339077254e3ee2233c55725de13442ab83ed0a6e3e547f2907908ce4d0229bc12b0a5a524c29684d11f7611cc27a84cc88cf119c3a144d18ac600a45bd85570ac6134401480450af20f4c19d85371fd2405427f8e5a8a6f0f6473085371fcd134626884a70ac513462ab8563005201142688579a5de030e1e9807f046e030a268c3dd0aae15ec2b183d300fe46842388045067639841fa87df0fb655c484084d1084615961d291a688cf0e94547431d874a50d2061c57b23420fb406185b3063a119a268c3dd028e13e426845638aae158c60085790aca271c1c5c38b275a3f521c5c11f27da49c41c587450a5a1f849fc8fee8acb15e42ab92ef0ac915e62bc85630ba30f3c2bd86b1096115e62ab92ef0af1171628584608af3155c2b18c0102a6271c0558e671f32051c1d28b168adb08745a845638aae4bbc2b1856d0af23f9c8e890148af34d043a387450f1e1f848fa96088adb158c2b2cf6d23a23dda2b1c55725de158c2b292a7287642022b2cf9723a2)))) (q (q (ReplayFast.packedGroup 6 0x18dc5aa42af96ca0a665a781ff16fd0a4e32883ed229a45641d18435085a0b34365861a817b00542f1850d002a0024119857b07da04bc2f280c1054a02ec2f188b907a602f40ce868505f5094659181291f1d02f64ec85570e5a026405e82631b221b9c6cf40c1802a166c2f285e3001208cc0d688a9289a03020a1cbb701d32ef42b08bb8818300542f1850d0af60fb400a812f0bca00242cd8233035a178c196893101760ad431d88a907a602bc2a4819d049e1a142a040bb915221c40fc90f9037e178204cc0e909e613f48504015876a0ee400482330a3e0fb42bd93a10b5a14d40608299054a066c0d48015060a327c1a29281004e026405d829306f903a685484f7213d02ee1f693a106f224f428686270c22094423480e9272a587204cc57b27422e0434082af0599005600482330b5a03040d4819b03460a9414c852107da15ec9d083d3076a0ee40a18015052624c445c83310236143405d81e901322d32149c6c10d8e509c94080270172103425541bb96721a545a9401585320fb49d08b810bba0d2c0dd871f0e3611742238689073a0d5400a8293066106ee45c8d95033a12fc52682fa8287002411985ad0182068c1e9844c822707a45918ba529263e3a060c009046616b429083ed0af64e841e983b9022618640608657115206ec19a832d056a0bc4177811b028619fc58580af02720a7c26282eb07322c5c5c4816315cd0bd65a98b8f04be2daa0a1c71b0d15030600483d30226186411985ad0a6a14841f6857b27420ed428f865b015e0bd41b08c9f072e0ccc1bb86c12502509c347842d25962e9c20882cd0baa104c22c91f7027603041c2814316a61a4c59c869584ba2daa349c4f92ae503060578b7901822baa347c3ed28bd0cce1be893106662c6c3474099a4e202621cbc57b07da0bd464f83d3022602bc00482330cb618642d693a1076a2e041cb8377059a1a54344843508a21a4a34ac61906ee0b3494080af0466196c2d6871914f210d4349c411284e1a04180865d86121eca1cbc0af0a1a0e5a326c68517750bd61e98113001208cc32d86190b5a0fb42bd93a1076a0cd4196813905fa0c04a1384f112620bd4940865d085a1934208465d8cba48f217aca030dfa0bd4216845508211a465e58bcf0db62f32345cd9503d116ee10980988227002411985ad07da15ec9d083d30772096c07f8113011605d491380b7017204e4a138333066a19fc2dd4113801208cc2d683ed0af60f4c08985890c2211341bc850d0c4e1774139839797761a145e786dd1799044e00482330cb60fb4061825b01fe16b429a85210af64e841e9851f0d1611341ba8379127a14341cb868f0226228447481e8872f0fb49d0825b01fe0e5c965956d08d10e5e1f693a101da0e5cb0e468f82720c24ae4468b80920fb400482330186096c07f857b27420f4c344837508991a2694092fb059911be035846e8c0b173c30244c189824352342ca4d15ed19f61d2839c838b0fb40228555005611f401381c524c919d6a3a936e8ce74aa41f680450aaa00ac03c91a7033203bc059466d87da01142aa808108fa079a334c86b05f2219c12e886e8cbf51d444a41e983d212fa32ec60b08c1196e00695608caf22a417481ba8c9b11448d341e78102079a325c045074a01d4227869e8c932e3c5e586e3179d18ee4b592cb0896012231ccbcd17961ba45c74637968e1ba45ab4035809200d2237c06f08dd18ce00695848c33001c716921d1d89181e005801d035d101e205840708d118166c4825f1ab917e63c880268bef13f427b8fc32ba640520aed4bb02ba2a745c8439f874611141cf45399ade14e46b845df99fa31cc676459787da10dc24583a30b8e13b2246c48d2b0d11961f685c708c915e65cf86db1745158e5848c4d15fd155e5958d911bc61b7c6c745558caa542a2a9c3ed05910bee28680af05f62e2c1318b4e8a9357a4a5d454197162d9412f8b4e8a2f02a445480db81b62ce2278cb81049e1772268c3ed0baa134420283a2837721c40dd81f889c30d7c1ad85dc89bf11441ce41bba1f206ea268c63b230512fe7e0949321b50e1693883851f724ba47dd40999f7202647dd408b87da022a226c0a70521044e9118112875300740d543959bc237743718d8c861b0fb42eb839709d9022e00482290116030c0f580a685cb10c4276428f88a2204205dc0bb169a07a69388fcf299a3f220bac1e925020baa05dc0bb09ee13c49388fc8817705d49388fc2816f15ec2f293a10452003401080b7017606ac0d9942703d2489cafc861882eb13f4a498fce8187179412680c2828705d45fe877281874c4c1a9828a81171794126931306a60a3a01ad4e12502469a004c009004600d4045807f0286019485e80c31e8241ac0ec94211ffd050e01a8009004642ec0048023006a41ac0618f4103b23ffc00480c3004600d47a0803101162dc486183d30256140407b9289009a42f439d833b0ff655548214035811600d403f83d324ca121c2bd8143046e04dc358960b03be0c0c0f0c1df05660d348be833483bf0ccc19882e122f900d61f681df018600247a68f2b0a5a10648db87c90f8e1dfc89b8035084e3cd4108930e806b022c11b80c300123d341e9807f0af6179401a830c83bf00240ef81e120ee417c7f2803105c9078600481df03c107de056941883e7) (ReplayFast.packedGroup 6 0x186c21b92cb09ca138405e82cd029a03ba05ec015076a0fb4530800901160f4c30c8043046616b4356851f0d36186c21b84e3259602bc1e180e700a20a941bd936908d2134405e82f5033905d61f692810862139423284e281cf22e431d81ac817b2eec5e586ed171d02de5c695d9176d010e004808b07a6186400a83b504660fb42bd85210b3602dc64f8657017a4b2c8f480af049e06ec0ce8bbb01ce49c402185030705039e7d295711f4502f62188014816f0f4c2d2859b0012186400a8a61076a0ee411983ed0af610c496584e509c6138436495ff054a066c0d4829481170054004851f07da15ec12d85e501fe4e840ba80bd01160d6490194270a6a10dc24582a30036004c199408b8012005412d80ff02ea02f41f6857b0bca4e84119851f076a02dc2d692630d5a1a6c30d84372596022c94082cd051e02e420840b78772002400a825b01fe05d405e83ed0af617949d085a5011602dc1ba9281014e573c218828f08be4b2c16680e70d921374a1380b923ed039e1ba83ed0af617949d092cb059a16941da8175061a039c0a68411284e197424640b787da179412d80ff001208cc22682fb03460cd405b813882eb0fb42bd85e5274201fc1e9926509b62f9490140bd802a05d42bd85e504b603fc004851f017a0cec90193d10a6a0a8c2578251105105d62f283790d4e46d205ec009002a096c07f808b076a0fb42bd85e5274208cc28f80bd0b5a498c356869b0c3610dc96584e5059a05340d240bd8012005412d80ff01160ee41f6857b0bca4e84119851f0a6a02f41ba80a703ce0d54364861b053e10dc0ba8ba70baa0a321aad3a11702588c59241e78bca069605380ef914204e458240bd8012096c07f808b076a0ee41f6857b0bca4e84119844d05f606940cc922701ce03bc2724015801208cc00a8b690a1a02f2060c3ed00922cc434440bd83ce002477281e701820024119801516d20fb42bd8619017a16cc34d831b0c4e10540d640bd8012079c0608233002a2da41f6857b017a1a6c2cc8627193e13c205ec009046600545b480c10a6a24f40f383550152054c1cc80bd24ca23f420388a1081d105617480ba881f158c6238a4d21c1101e4508afe8733079c00a8355027102f60548887017a217a161c8bd1131079e0608009046600545b4851f07da15ec12d85e506b2480c9e880ff2742189c29a832103ce177493382730f6503060048233002a2da428680c08227055c4c2865e818300540608355001208cc5b483ed0af60b0c0ce81130b5e16cc356869b05e20e5c24a840b2596101c1bd81ad229a0c9c1d192670b96094405788e0872f15ec00482330b662da48d0800b003a01fc05481b304a20c9c42f411381820024772800904660054060835505862da4290811286ab0024119851f0af602045af92650aa6124424986192446509c20a42c381820024119801516d20fb42bd82c30b5e16cc356869b05e20d54932849508164b2c203837b035a453419383a324ce171c0548385a2ee57a453e86ed17a50d56005801d0fd606bc454935a858703040048233002a2da41f6857b058616642f592651c96166400484a5046615ec02a8355122e0acca6e84f086ab02a4324935b0baa22a40dd809917750b0e06082c300110d2e5d08b970dd62e22161c0ad229e04e44508b0915fe1bac57c41e9801600745f5861c81830024119801516d21434004851f07da15ec2f293a104b603fc00a92030a6a079c9e8868304662da4060807f24ce499408d847103d21a1457b82c320ae43b47398f5c858712a489b87e527be50942a641e98012096c07f83ed0af617949d0801524060d64a1380c100fe499423893d124ce046c8a7851f0a6a079c341852104662da40f4834b07da17941ca935b0586030c9ff840683d31a0c290891705e607a41a5c50309f613020f4c1531b1a32740b18bec8183002428f83ed0af617949d0825b01fe0054901853503ce08cc5b480c103d209442bd85e507da002490193a104b603fc1a541e980120054901852104662da40f480c10012096c07f83ed0af617949d0801524060d2e1ac9427119a499420782fb87da15ec2f293a104b603fc0048233011605d422640c18012179400a920304662da4a3a844c802b002411983ed0af6005434d85a50b3e1a9c060831b0c4e06b45c085dd05d209b40fc40c1801208cc00a86ad0b4a1a9c178859f07a603049ad808b0a2d03061f6857b002a167c9d085a50d361ab41e983b5001208cc28f8b810182186430d82fb085a0cfc43888a91a5a4da41ce84510c66104219fc3b5246a4534199c4df08210bee06080090466005435685a50d4e0bc42cf83d3015e192432642f19172198c0d640d38b7613f427b82131f8503062bd80150b3e0fb42ee8b8127421a9c2d2869b0d5a0f4c1da80090a3e008c2db825b24c6093407f891725020b3430d80d3087202e41ce841108a2029c324868517162ef45e08bad05b60cfc2fa40bd817a04a460140bd84a213f427b9338802b002400a85e501820a9405e87330af600542f28009018202f418283190bc622e4152859b025e0f4c1da823307da02ec91a8117015e0a4e45093ea817b00542f180c11172002415282a70b36179409783d30466147c1f680bd0ca2173c2e38931052622a45d380af05e2136415742f18d0a026428185bb05df)) (q (ReplayFast.packedGroup 6 0x8cc01e86b128ce14d405780ef232203743dd40ef87da193c328855502ba00bc7768edb1dc239b206ec1850376226443d8113034621cc31582d1066d010e00a83cf00120fb42bd85e524064e84021400b8a3e0ac417091910f76002c1d44043801214d41e7851f07da15ec12d93d101fe1a648c39191284e24d400d923c802b0054977804280d708cca9183d30c52499a021c00900860f0c00a82330a1a059c035814f01ba030c0f5862106fa2d941a6829881bb15ec004804300d603741e181670a1a005494180c281bb499c19086be81870f0c119857b035a48d445c831b060a0c6435f94f5022e2284631406b802a0e9400480430786059c286801501ba01ac0f583ed008a05e401582332a46155428f9435234e04e4061406b801207ac022823300de01ac8d381c5081603bc0f4859f24ca01fc94241e9808a00242bd85af07a64a120e2c009005608cca9183ed008a155428f81e901df00242bd86bf015503761f680dd00860054022867d001208cc01583ed2a4601142aa851f0af60e94a1a842d051a3a942e3869b05fe53d434040dd8012010c00a802b0466548c02983ed01de07b406e40c38b5a030c2e58541033905e60048015005608cc02195230786147c1f6857b11720bc40d681b30c061ab4325828d0d7e256a0bac61b054e1ab432241398d5a1a6ca7640c38b5a171c2ab4043802a4bbc004851f002a14d401580430cda08cc5b483ed0af61434061893d027207ac0f6819913d20df415d834d06a6327c2cc83ed008a1554015857b074a469c21694270d022df46164139818603bc1a8834f069a0dbc004823300862da40b3853506c2143428f8015005619b402283a500ee01e405580f324ce046c09c41678d0a140c27d911a827304e46498c9503fe322209cc139040e403409e904a827305e43bb87e507f503be0048233002a00acafd80e787da01142aa83a500924b32061c0090466010c5b4850d002a011401580c303d6068c0cc80e701de071400d807f231a02aca3b886302ce21ea077c69b05fe0cb2073c00903d6039c0f281ed07da0372073c02b025e11fc505847c81870024021851f002a14d4015866d001208cc01595fb07da01142aa83a50092469c03b8079085a1e44954942701861a6c36582ff22be09c419640dd808a15541d286888087002400a80430056011451485a5076a0fb42aa857b074a012434491a7085a509c36580dc80870054021800881173634699826319d5010e15982b50056011451483b907da15541d28672802b0024119851f0af60054045804301de0f0c07381390b5e16cc09786ad0d3609440a7817484a3094421b848b259646840fc860682eb15ec00482330b661a6c35685af025e0cec28f83ed05720144152861b26d210dc2458597073a46841cb84dd1226251a09cc00901de0f0c04580150272053c1be843102c104e6004808b07a6186411980ef0786039c02180150a3e0fb42bd813902ea0a342cf80af08624b2c0fc81ad229a0a9c2aa861b091a0c041878292851b15ec9d085ad03d31ab44c6417584660fb421b92cb03f20cfa09cc3d3076a00240778043002a08cc1f682a526d204e42cf8431073e171cb1b84ec827303bc0048233054a4da404582b907a6186402180150a3e0fb42d686ad0d36186c21b839d08a250444508139015e2c12077c08b002a002411983ed01de2da40cd8619015205d40d481e90e660df416283510862079c27641e984662da42bd82b905d2079c8d089930cd105d600a808b01de066c0048619015208cc5b485350086147c2bd81750e5e02f42cc8431259607e40dd92650652079c0ae8e491db6394c77341bb90d621ec433811304c606720bac23316d215ec15c82b505660a940f391a100160074435887b049e06ac4a9896b033a22544c28599112103be021808b002a0fb42bd83b507a6166c0ba8c9f01de0df4382860c81df15ec1f680090116186432b8c9f0086005411982a50cb602bc07782d909ba13c20bac3ed0b3600241e985a5076a14d400a81750862184c004808b0c320fb42bd8015051a4b2c05781f904661cbc31c819d03d206ea146c4e10d9a13b20f4c3ed27422e9c2ea84f082eb0f4c04585a5001208cc1528335065a0fb42bd859b27421864021801502ea509c180813882eb02bc09c941108a22e72021c08b002a0024119851f0af6010c0ba85af0b6604bc356869b03d209462a9861a83d30fb421b848b09ca4684271801308c905d6004823300862da40458015033618640ba80a9035207a41be82c506a2079c41841e9867608cc1f6857b05720ba44e881e709d246842e78668835314d4119851f07da15ec32b85b105460c6c25283a883373b940044175802a010c19d800904662da40458619015e06a40cd84a10b3200242bd81e7234205d40f4886b10f60b04418819d12ae254a0cdc0090a3e02a40cd41a98012147c2bd82b9056a0acc054819b0b3206a40f3c48b17c506a68d081e910d621ec12789530339066e29a857b017b224415140438116005400483b500860f0c05e814f06fa0d44418414f85d2014205ec04300120f4c30c801514c20ed411980bd0b3e066c0ba8831029e0d5c0d2c1390661066e1f682b705660a949b4958b0b8e2c94a6f8150817b0f4c04580af001208cc0218619002a29841da851f07da15ec2d686ad0d36) (q (ReplayFast.packedGroup 6 0x2c9e0819b0d82509c1b383d32a361f6403d860b01ba1114225872281bb104414f80d280f7002405780d5001e178c2bd94c3274216b400593c106ce0f4c055802b00ee01ec8ca40d58012003c2f1857b29864e8405781eb005616b400593c103361b04a13836707a60ee4a8d87d906f257b412580d3053e03540f595ed04960de495495b3232a57e4191842f29be03c206ac0d508ae2f1a06ad2a90cc24e62069c303034902be00785e300164f0404bc3d300af0e9c5ef400f8012015ca33800e802b08ec849400f801208cc02b83cf0af616cc9ae800f0016008c1398015176602ac04b84ef058604bc011800b001e015c00a80ab0af60f3c00485b3012e13bc2999461015e054c4f484b7097a1074184843b0d022c6475c8934812f015c1e780230016003c2bd85b304e60054055935d17660d8413880af012e173c14c4097879e15ec04b883d05cd02be00485350a66002c0118487090a02ba04bc3cf0af616cc290800b004603bcafa9441023649c47b894511f0500562bd80230016003c02b83cf001216cc13985350a664d7400a80ab012d02be8c896211c521744759409781fa05743289191129e0c1a02ed6211c5212c47594057802a003c0058009004615ec02e807f07a6453c93382350d7e14349ae852102ce03740578bb313d22d7c04b80d3025e14e402b85df04ba34dc69c86db1a69015e037805716fa0baa069d0930a8e3fc2057c05d002a00248a781670af61afc29a9267023608d41e9935d0a1a01fc007800b004602bc2ab8631060d02be45c94750e5e50a4159824f03fe02bc2e680e0815f02bc06980d483ff425420d909680bb0024119805c818715ec2d58d950762175c2788b810ab60acc300872e815f34e468786df1a6d0176057857b29ce16b400a800f0016002401181ff00ba24c42e382950a1a059c62880c2856321441584295865622e42868167167e094202ec0230016539c004805326a200ac15a8295050622e402e42bb84260ade7d881251f050ad6011800b0a1a059c1288b8b17821b7c5df41c7835a22e40ae825081a7330c0e340998132034c2fb8faf217a11b47ff42b1a1263e84aba93f0850715ec0d9894105050a562bd9235229a039464885e083f33edc0ce821303f102be0048233015d0176286816700ba0942057c1ff00120054007800b052a194405788fd06a60334149824f26ba0a6618388e70cd1033601582c7056a0794a1480cd238d02be0118009001614d449880af0af60a64139827105de034c2868b3e8533008c005859b0c72094214ac0230016003c0ff80090a6a00542bd819b04e609c407e829501a6143402e429596aa2d5c36d8b5881fb00aca3a872f0b6a03f492442938f5215ec1d8859b098902be397893d015d0a3e8498fa11ca64252139d0c31f6e12c48044271a1263e842588ff084c705bc6284251a186432c7298fb683ff003c05541e9a196524c7db419b8af60ec42cd8bf4802b003c0048015033615ec0f4803c83f3430c7db8467219d07a600485350a66002c00a83a7079e003c0c280230b0a02a443f81c50ca246441838b9c838b02a40d488b9127a04e20ddc5ad0b8e4c620d4c0ef02f3430c7a5819d285a40220adc2e3017504e65d08b7517462e2433386df0cf104be47e830681df15e45d040af854a0cb2021ceb31d6e533475c40158012003c772800f00160e9c0548014801f002c00480230af6179411493d1298616b41e793a10a4214d41b38bf50da624c43088043005607ac2868167015e03bc084800f0bb504260048229049609cc21f400f8a66146c2ad81ab058e003c21d858908d103be5a680dda186432ca6690ce815f22e449e832c8087002400583a70bca4f441e7801b8a1a059c6d540158a1a059c5cb400b802a4bbc00540158012002c01580151802010c00d82bf05760af4003810908fa3b2c73b8e57021e056c127891e80370054358801b0086005400480af04661f62057c3ed001601142aa80090056005428f857b0b6e08cc01e946728f214d433a91910f76007417c80ab28d6226444a886b06fa1ccc30f834d113a100c43b401f874a171200dc04307da002c0228555001200ac00a8c01079e125c28f857b0b6e08cc01e86b128ce2da4a3c85350cea46443dd8153015621ec4358895113224944c2861f033a4ed44a985cf1139002e00a80af00ca01fc07780a900160ac415d82bd000e03fc703810f03f2093c40d400b80360054057806500fe03bc054800907da01940098555079e15ec119803d16d206a40aa800a8037002400a80af00ca03bc00f801b00fe02a41e784970af61614119803d16d2037200fc07f015204bc448401b87da005405780650026155400d80090a3e1aac00f40ef87da005405780650026155400d83cf0012147c12d920327a203fc29a801f8d32007a057c015001215ec057812f046651e2057c009002a271c28f83ed0af602bc2f1836d274204e2057c009002a03bc4e383ed0af608cca339479015e055400582b909464ee2005c57b138e00f429a823328f2147c8c8800b0f76128c334415593d222a417490f918a103be00a8c010012010c07782bf05620aec15e8401000e03fc7038ecb1cee05540fc80af03ba04fc58640ef80860054004851f01de178c1b686a511a604e60568535065d03be0218015092e002428f857b0b0a) (ReplayFast.packedGroup 6 0x17e2cc857b26b6017c1e08bf480bf0384a1340158016008c2e4800f002200242d285990b4e1ac4286816700ba2d7c045801480bb02ac5dd40598046002c2e486b1001d005e00583a7004617240078599002202b45ce40139d6652d475c40118046002c2e4800f0b4e1664004801103d60a44145824d049615ec9ad8bf5077a004c02c83c1257e129429a8521138e1a6c28681670086005c1ca81e8802f22e422b844b0cb603f2009c5a70b3207ac95f84a50b922f749549285002e06ac45c80c88023002c1d38023001617240078599138e006a007c00b001215ec00783ef0022004c2f186c5193e2fd402f84f0802700242bd805d0026034a02ec00900264f44008800f07de002c2bd806d0b3a019402e89930156098c334406d8af608cc2d84013801201b402f83b50022003c009814f06fa0d440b084451061004e004800b001e0fbc0088013005601b45b685a300be01ec01183d3079e02ac128814f16420df4399834d06a20a0c18c92f70cee228203dc02b07de193c45c893d0c0617fc3008233051a3a94038c8e7050501b600480130022003c005819b0b521b3403694b100f501b600483b9001e002c0cd86cd0ca2004c364942701c2004429a893d0b3616a42998521079e0f4c01583ef0986008c2bd81090bb6146c3d48b1301ca06ac1a282c7036e0a7c204840d060a0c640a888a103d217bc323865918b630dc62a8bf917b6035c4158b850fe5017e2f282290b59004e004801327a215ec06980090016003c2998535074e06640e281da8027002c0048011001e0fbc2bd801300be17940aa405f8af6195c114826d03c648fc2d6401380160e9c1e980090046004c2f281990b4602a40d688b9037606a2009c00b012d004600780110bc61ee2008c57b0012004c0698139018602cc02f807100de00240f281ed0046002c2bd80130d7e01b4015800f07de0ee41da83cf0b46094406e815d0ca21b342e386c9059a563c219801109ca03c422880b902e90046008814d032e0c0c19540dd9172112c22e963709c902ce004857b0026034c03685a3079e002409c80c303ca07b4011800b0af6004c35f85e5001e02ac12880b302ba194436692a9232a4a12059c0090272030c0f2806d0bca15ec009802b001e0fbc005864f11720cac0d994a10a36577c05985e081870024009857b0186034e11985b28187002c2bd806d0bca003c1f78009002604e401582c900461afc1e785a300a645340558073038e02ce36692a880db002400985ad0452083c2bd85ab0772003c1f793a10d7e04e4005802300da1b3405980c301a6079403784c50ab618e4300866281a7008c00580090af6004c35f85ab0b5a083c11480c3001e0fbc09c83b9005604bc45c80d28187430c80495d31f6d02ce01580c303da0654059919501be4a12061c02b034901b600485ad045215ec2d583cf0d7e002c01180c304a1004e00580130272003c011857b00da166c032805d04e6055c037811280db04e400783ef001600242bd93a117ea0d9c3649427033e003c00485330a6a071400580230af601b42d4815b054501b6004800f07de15ec9d0800b17ea1b24a1385330a6a0714009813900464d741e7817f00da0944069c0ab0c7101b69ae83cf07720fbc2bd93a117ea1b24a13842b03ce14cc29a81c506ce00ac145829100da034c06e95b3053e11440e1814d09c905fe45c84570cb649ea009c009001e002c011857b02fe166c032827300ba004ca3a81a312ce1e8419540658676002429a853307de002c011857b00fe019417384db0916079cb1081ff8abe3aca009c17f0b36179400481390056017400980ab00ed017600485350a66003c1f7800b004615ec17384db091601740f3417f801214d42998139001e0fbc005857b27422fd41b386c9284e07140bf819f833e03841dc935c838b15ec03f83d3054505fe00783ef001615ec1b393a1001204e4015817f034b02ac6fe417f8012003c1f7857b2742002c1b38139005608a4145824b25524a149cc801728d5056e0ab82728273002c1d380090af605fc0d285e503321afc054813904662d2209cc00f0012002c43f806517422e242f283ef030a008c2bd858502b604e42e78b6104be0a3a0adc8b902b62e7c2e786e916c2097c0ce41998bca0024772859b001214d429985e50016003c0c280230b0a02a40cc41a5801215ec0e286bf0349071600783ef0af605fc004800b004614840cf947502de4d742ed83d3079e076c137863903d105fe004800b001e0fbc011857b02fe1afc0d285e5015217f45c48ba110fe06c42d1827305ce0d2c36f84d7174506c65cc81ad1172159c5cf41a58b5a08a40ed417f8012002c007818500461614299853502fe17942cd80ad229e06660e2805b10fe0c1a0bfc0090a6a14cc00783ef001615ec9d08bf50d92509c0cc85210012002c011935d02fe0f4c1e788b9089a02a432d927b03d2114c1a54199846a08a42d480a9017905fe9ae83d30016076c145824b0191003e0048233001d04be9468363036203940bf84c481fb56dc95140d585820d4c1a7846a815f0e9c0ed407ba8520a4a007c009001e178c2d693c1077215eca6193a100160d9c0cd86c1284e02bc070802b01aa0f4c03d8377232a03bc055807281df0b7495440e1805607b40cc8269016501ee004800f0bc615eca6193a10b5a))))) (q (q (q (ReplayFast.packedGroup 6 0x19609f8163141200645f687b1089e116c3f78dd7104e373a011c4f7004642b47d58ffb1dc2051c018806b1e79008e27b806d257e08bc1ec8065004501b61ec84f707ee1f7c8848fc71ef607ec0a393af045a0804699406b877e200481f406587b20fcca5a87df0a4244242d6910d0d064de480c40239e023d6c1e9812b0045017e094807c80b708b41fb93f10fc2046c3e1805080b3051c935405387b20d1a028d51129162bf200ec6b71bc25664458801d169900861f286b70db2002411f821300a60084028847b046640aa02bc23f0041014e1f2817080a320946a140218aea008476740439bc256646c6404184a630aa011c4730ff900863c685c0803b1b5436782b30bfe1cba00dc5092b19005e32a8168802b0f3c5f84013821e03fa008c4f901f1003e10a83ca80170f6caa540098046002c00485c90d4e003a004c0230016172400780090022004c19092668027008c00585c9001e1ac4008802300161724007800900260fbc00a80210056006c00b81e50086168418d8070802f006c01580170b42167c032401b8b4e166406a801b003a51ac1be40218046002c00a801307de172400780110c4a00242bd83a701522e7c43f801b1732159c59682e910e222a432b80bb0d5a1a6c87c859f062a563c02d401b8af614cc29a85990b4a0a8a00ac01307de0044011800b0b92003c004857b0bca08a464f93a1002a00ac0f581090636176c28d81aa802b179400980230016172400780110c4a00241d38015272e0a045ce40158af614cc29a85a514a20a8a009c0510046002c2e4800f00120044009801b0056010400a81e500861684312869b06420c6c185862703660a0c010851b077a045c0298143012e2c0a029c09903f10146011800b0b92003c00480110026006c0158041002a07944ad804384660c6c03d401580820024011800b0b92003c00880130036005c2d080148083008c004800b0b92003c0088013003614842cc80d50086010434d805e8083008c00585c9001e166400880d526b6004c29080430b4e002400d802b01de02ac06680730f5201042ec401b8c4a17241d380a9173e006c5cc85670bfa0ba443888a921f22e6a00dc3a70b322e72009c0110046002c2e4800f001208a400d81eb0026005618d81ac802700240f5802b04521794008802300161724007852101aa4d6c18d81ab0a36176400981088023005402883d30af60fbc03f8009005a004490182c900d50146011800b0b92003c35880230016094402c80090046002c2e4800f00220054029802b00a216842cf806500ae01bc19d84af051e01b40ff8e5480db167c2bd83ef05ce122c16a833b0b421ab4314861b2b1e45544508af115f2097c57940578046002c2e4800f0012004400a805300b200ac02885a10b3e019446a857b00da2e245cf805704a101b6011800b0b92003c0048011002a014c02c802b00a216842cf895b00cb0fbc2bd81ad035e18f4164801d03020b541bf4051801208cc004805900ca0794011800b0b92003c008801507de014c028857b274200ac2d7807b0772065c036806f04a219243668325064e1eca036c05301562e72032c009001600440298059002f08cc00b4051922e2354028405980a6005400880230016172400780090af60e9c0548b8902f202bc2d0859f00ca015c46a8b9e80af21fc37686e3172e0ca45d140538022002c00485e50452006c0f5949b035a146c45c8c5c8037002c2f28056802b0024029914f00220f4c90192670046002c2e4800f002a235400d84b5096611bc056401b80120044029926702360f4c901802300161724007801511aa1a0c286805900360e9c454935b02ce02ca00dc00900a6059c8a7801500de008c00585c9001e1a0c933811b0af6004400d805907a6480c036850d046a235404586051a31016686190cf05a6432a029c059001208cc029408b80de02ca029c08b0046002c2e4800f002a2354029831112b614340b38251070a173c157409789de0ac415d809715e1014e2868052812f04a415b40538016002401185c9001e0054029808b012e00ac00881b30a3623544ad816704a203a405b40b39b5a36243718238812f23540e783a7115202a49ad8b9f17122e8c37190c31e9650bc804408b80a614340b3805c80f748242bd81b30a361312029c00b002a00240f583a70022179401185c9001e235440e89430c2a1804210850d10810056011800900161724007801100a616840d68015064e499a036d093212e0b4c84a401580120044011800b0b92003c02985a1035a22e400a857b007a0944286816701560a3c1c28b4f1716173c6614065874e02a40d88b2c80a715ec004801100360054011800b0b92003c05780ab01b600ac45c8917251a0bcc039401b87a6393a00bc02b0af648242d79235229a0ee402980e50989005600880230016172400780090af6179411492030516482491a914d07720f4c126935b0bae113401580e48023008c00585c9001e00242bd85330a6a16642d2801107de0a8c00a816f0bb606fc26281eb074e294200ac57b0046002c2e4800f0b32169400485330a6a00440e28015015602f200ac0090046002c2e4800f094a169c2bd85990b4a14cc29a8011054600740d5833b038a271c19388a1120d004600580150046172400780170b320044358850d02ce006c0378b6700b9) (ReplayFast.packedGroup 6 0x2e406a80e081cb07447b740e189f20f641fb87e10ff613e402e850b2a763e9206fc1471cf90356010943b017302cc0108fa3015603547f98be9017240da06acfa3213e13d425640b9826a04a458240b381aa02cc01080b901be13e41ec8e611fd62ceca338f7881bf008474180b281bb13e405b40db8032398483840d5816600841ec881481a755947f140cd80323dc2059c0b90042556c87280cd01a6413406a9467016503568078f51221a2fbc3a840b3a0f6034c82680cd201e4dec107823d02fa02cc92d40d3819a122403040cda01e051c1f38fbd12e6403a064c5312abe4c02061c57104f10306022850b05da0fb42aa8276817b149c05dc341047a0f244098003041102e6aad80210172405c74190d681734bac01040b7821a507a059d3070ea102be757903280b301648df400f83aa003a04cc0592169025e3a8809e8117006486340718e961e5c038407b9dfe44347bc407383aa14a40c7407184265122037c78702fa4b4c091937280a70f9c2398ab5000615cc10a823d2381008601080532162572c7fb405380a60084aad901d1cce4224ab8946721d1014e01080531f962cf480e405380424244142401f874a1aa400f837706e20302012c21f0a620092010c05300de519c010406fa1ba149c8508fbb044244f202cc7590f79014e86e90d52142014629380238ae608548e24021a14243742939079003b07543c04017802e0074004802121be3eec850836b047e084c9168a888043014c011801d002e00841e780070d6201440a09461026a083c1198413067a107c229805924a216ac29088e504fa3e9c0e68f9880a7008c00e8021000e00247e68eeb002e01cc02840238012007400b802300421ac413e87e10e8a1e1c3e180531f4e3b3c7cc826b05bd008e2818fcd20b2047c9f883dd203d005e00b8023045e096c07f8065026627e48a3933b06ae0564165806c80cb08bc35895092a22519c09b81df03c2593a02dc3e92569005e00e80171f76002486f8ecd0046019482593ed0e86442480683e9027a49d200bc023003a016c12d80ff0d6208b4a84951102820194a61857f0afa005c32995f50736006475c406584b603fc116806e80b7008c1e7825b01fe0074358822d2a12544402d811b15fa0cf431f9251025238f202dc009003a008c03283db0a0609f402d87df1f123ddc884813d18090196a88852124e23f3202bc08500871d14b14403f879e1ac411695092a361272011c01d0db200240b3850d004600fc86a8043025604c46304043a57e3d3ca7f904b0242090c9509214807f00fc95f813118c204ac7ab93f7202900fe11792bf07a6010c02b812b007d015e8298f571d0e405201fc3db007e27eca8b4043a1d627ec7b0403f95ca1f8413e40238db2059c00e802121aa3eec116812d268244e401f40218012007401080231cd63f0a011c01d0012017c010cfcd21d64d043a287e1136900760118043003a1ac4b2c806d0c9e016200ec0430046007403286b707ca0084358814128c2114c028820f0466016402b810b00e1016636c82b9058a19441be8d9480a351840a086d908a6042c35883cf0012209403786231b29008600e80230086019402883e50d6e0f3c119802100af3e8c02b8f94804315d4010405180ca0f9435b83cf09f651e42b7805900430f9435b84fb00a2008481b4065801242947698ed51f7e0194827806f00e7083c038c141268a0962037c3cf0d62050409a94790b5a0cf431f925080cb571456e93ec8087008c00e825b01fe1ac411695092a2215fc021806d28ce070409b82cb058a077c0068159228e0c0a02cc8051f09014623d813f09a5010e36c800900861adc1e7822d104a0144afa8dc480a3081c0a98caa808754242be857f04b603fc0048ed51f7e24d40a08a2d209d008e36c850d09f60074004805100b21adc01183d3046e20946f04023803a1b6428680510012016435b84fb00860dac84f80231f45016627d800921b24294239836b00b241a47df405988e6002476a83d3046e04aca9d84cd0ff2148488385ad0b5e3f4c356904f026209d41858c3e80a31b6428684fb003a002411680590d6e43640328fbf257e0142032c47309f641a202cc6d9008637841b088b129322d345da828a80a3002486c8f532a761fe4884910d2021008e95294a2803b1b640048007003a096c028836b00b21adc011850d072201b433d82b9058a0df46cc4059803a0dac028825b09ee1b6402c806b0a1901660048bbb1b1a02b44f483bf137e327409f81471fbd014e1e78087010a083c08d85ad2a365232028c01d04b601441b584f70db2002402e80ab171e27a4acc89bf0d621a445e78b1f088e133c5d84051803a1b64004850d152a008c3f086b70e8a1fec915953b1f8d0076029801d00a201ac36c80091f561adc0118f6f01560162028c01d00ca0f6427b83f70fc21f0c117813700a1019600e805309ee1b6400480650d6e01ba011c4f70db2008a037c3cf00121ac41169509298620942b783d900320fdc5e787e7014e208c2e085bd0a86091c18e8f7080cb0f6427b83f70fc21f0c116950900a215bc09a806480db0e4409b8237268a2bf2035c617026e08dc41980ac80cb54fc7c6401d80a61b64004850d0039008e6f080430daa1b5cacc86cf11620d941af8d810cca2d340328c9c803b13dc36c801d0045)) (q (ReplayFast.packedGroup 6 0xf4402e850501ca0fbc52e8195008e04e49d4405da7ee3fe200dc1710a0a00cc00d819d0216140c02e401b8066005c00d807d82aa4ea406a401b82e201f41e8807f01fe120c283801b01d20fbc3df818d0d8a0c5c52e80ed080a11042c094550e3a0b3c1a89178803705c4283848300fa0f4403f80ff096e1a8407483ef062e297400d40e982e201f4019801701cb03fc0a8811e80fb00cc00b80ad0db205c403e8155003e039454c83f529724c8420987e10e8a021408d86a909761c44380871701aa162c5c98bd519c22f4206ac0d5216101f60b8807d031a00cc00b84310272048a03ec033002e044c0ba80e900f9048e00c93a92131047e00c90992a02426a089cfab2a023ea2074c12f1edd01f608f8f6e802f005c019807d015a453c00480e907ea1f7c8848635282e443483140178066002403e80e902e20394089801681cb03947d341138d4a00241fa8b2f0245005e00b819c80fb05c40198417001205c4019807d1f561fd40ce850302263fecaf583f280fb05c424183cf006603fc0c083eb05f20b9c16a857d00fa06240ce85030b2506262418507265a297449a407d9ede1fd4094807c830300647d08ff10fea57ac13e819c80fb01f40ce4171806627ec07b93611fe905b67fb81c91ff505561ee83d91fed005e2f8801681d30f6c1ec90b2816717a4352964d0a1616c4a8d91fb096e14540b6404f98664d52019c0e9009e02cc9fb803328ce05542148a9482ab00240aa901e806703a402780b327ee519c07b803327ae52d2019ce5f1cc640747f48671006502ce074804f0166052628283c481674fdc07f80e9009e120c1e8807f0166141400c80e305ce29740a4816f89b6160449a95488293054480340e387de0fac80340b38b6e0f6c0a8801927524012023c505090624b42e9804702fd013e074804f01c6064400480b3029205bc0b2ca9509f21f840b2893882df0024059901f26aa1f849908165841e1ac4a0a41498062462c10794bf07121484b268ee10012062487995eb27f1038e02780e901f2038c7bb94b5152a13e429087e10fbe1f0c3ed8387082606c47bc80091ef614b47b682292c9a3df435b959502823daa071c04f01f200c49d4820b001206247708fcc809f03a4071819100121fd40278149287240920a4c3cf09064d543f085051041013e0c883cf09060f740189453235204ec05385050c86013c1d38165172d038e07180e902923de400483cf053600647b88a9908264cb40b4c17f0c860954955414981c603a400c818902d20f74a29814882d33ed4004817881c703a424195b12a020064ae58f7b1ee203c428193871ef900ce298913504321e1407187c9261a06e4019878b02e103a64fd8169001205bc80b80e92b224052074c00902de405c0c083ab0a4e44fca7b87c909de140c275901b0b1a179c362837901d1060600493a9202d05be00483dd006205bc1ee80190012572c86380f7256e4cfc8f0905509de06920b7d3a9030105a64fd8169034605bc80c9015296a2a5429087e10fc61d7439e81b3202e08bca6d8fe724ce046ca81416f82d200c40c4816e83033b84874416f9dc243aa0b4c1a3035601fc00c81b302d20f4c117816f203240041f594ad26aa536c29087e10fc63f9c39e802d247615d43d2847105ce15f496b81e3258105be00c816f036e08bc01694b9285e14840e781af258245340c092d6836f505c0c4908483674ea40d5c3dd07b640620d1c1a3035600240c841abaae206aa0d8c0f9275106ae0d180091eea572c7e241a9842e05f488980868347068c0d48e5302ea40620d4c1a32ae23f1a0d1d4cb2ae2068a0d2c13b11b9068e0c48f74833f03fc0a8c18f02a1066e0a3819989f2301ca0f41978aea578a0cac3d100fe0c5c26d85050b0224d4524406f843201ba0c7c13309123af41e883eb086214145ca937114ba4b64167415187a201fc1f5843109061324321817f05ce27441af8ba702a20b1c28c403f8bd2142c01f418b8d6a05fe28293f482f300647d94175abd64eaa0b8c1d7031505be0c490c882d343bc0c4901682270f74089416380323d220aac1551fd105867ef80091fb9057680380092009056e1238575091e291408b813b05ee2e0c60241558a6e4d520a7c4310a7d05369e189291c89048605a8475024213348db91f102ca456a0a1c019212904e61eb93a2825f086c7fc4123aba6047e990811387b63fea087c0090c6902ce1ec80b2821b4244802410b8be600242f8410980323e4a07cc3dd07b23dda06dc3dd01b503c629394f681df00647f840e98d061c7a00dc3c700362b8205cc0191f6902ce1ee961880431d64050401f804202cc0ce801f0172037c8518ff901aa3cec00c909909f20f647518ea701de40f4008880b01d242da077c50b0f6e292206fd2eb2155035685184f901be3fe200fc0210166067405c80d52b22007a074c42301c1007e074909f1fe6007c1d98f3481831d4c39e9290803f0f4428580ff0052007c293847b206e04cc52495530182104c10790a5071a1f1493b401f9fe60f9c07f852701de40dca9f8571003e4292077c3d10a1603fc0998a490182104c852838d0ae257843e040e9ab22427c7f99093028e4bfc3a887c30076142c2b99311206e29242098dd881ab0084059959101aa3fca070c0450ac903562398a810b0502e6059819d0042) (q (ReplayFast.packedGroup 6 0x2ebc20986830186164474482671fc502a600592ef003241747f88247015239ba071c00b25de0064ae58f7081b3002c101829b2751034e05180b787a220b2054d10922824bc49e5407ba6864252019d2ef2111007e21a81ef01cd006e2f3835c802f17b400f4011aaa61e42005c07b0036002c00b80110066399ca338f2e803701ec00d800b07ba004401988c51dfd006e00d807bab96002a02fc69d2a6d006e00b800b07ba004401980e928ce398479740178016572c008803300bd002e01980170022002c08988151e25002e00d807f002e00cc0088f1300163c54ab88f0f07a20c5c2b7807b2af23c1a03dc01b002e096c00895711e1e0f4403f800b1e2a00b405692ed0032011c785401b8066004400b8f1321223bc200bc01b01d208ac0088033002e519c09b8f0722663c4a00bc0112ae23c3a008c017285a0042012c133091210949764011802e096c056807b01520044ab2802507a256447f4802d281a4d8a008c0a9002e01ec019801900160044069810d28ce3dc2054c01700f6002c03e801101e2021e27f84f92029004600c80e3002101f600c9571200101ee00b825b006602b400c800b02ba408402a807d203a0f6454a94b50fbe4424462807b27ae00b49768e7302c101f612d84310a0a0634811810b09710156ab89016804b4ea484880f8802310c482d852703ba00bc2b4400b816e004412d8033015a00940438571027201541ed8f1100162a541e887e100fa23647829531026625f47834025802202a406c8019000e021c09c80550b6e0544702802528ce3ca2054c05501b2006400381390b6e02a206cc0b70017004412d80ad010e04e402a83db0b6e002c78793330fc223648e68131047e2b24129849b15e502deae580878066004409c8f13010e03747af4087810e04e401980191e8e383c02a85b702a100461ed93a9002102a60a88f0a801704e42db803300163c3a008c01900aa006c115813900663d1c789808728ce4f5409b8f2f001a00447919147267604ec17b812e802300cc09c80551e26383470880ff0b6e00440a88f5e810f00cc09c805faae23d6202bc20f0b21015602a8033003203a40808ef71dfe3bc402b805f1c8a1d5c88488230fbe22bc54a86b502fe3bf202fc13b028e190c77e4057823e01561ed8033002e041446280d88087142c5cb4033801201540438163010e015400c8033008602dc77b40438066010c244813500320154043801500be3d2a021c033016e015400c80871e363bdc02193ec8067006402a80871e863c2c01983d301523c6c335813116be0034794857502fa056c02b8f448153015400c80871e8600cc11b83d30012545423a812504c258a2019c0550065021e054808707a60154004816516be3cc40aa946109de396a0b2c0a900aa002404380071e4a059430b94671e6202b403285e902a2118c72d4165815201540048f151d5e3d6a0aac0a900aa0024ab88f5a8153021c05b80a8825f15d41238c0502fa2e0a05bc42926a902a6054825b010e015473580ad229e536c79640a9810e0f6c02a80a907e61f843ef8787221255c47878575048e30143b293cb027604f423880031e3e0834098827e8153006c02a80a904d63aea043c00900aa021c78080e90426002402a80871e02574c78a408781d20154043812f1dfa13e405b8ef0825f03a409793550fce208c1ed818b02bd021e09786b1010d04be02a811f820255c477d4101855a03a2054c4ff2c19021e9aa8b2f2b7d018eab890c880ab005c12d8055082e04bc02a8497010e005c12d80090b0a0f6c9aa810529722a643f087e70a42104c31688230d621a3412980a91c26385c11f857502be54bc3d28b6f0a220ffc33784c680ab021c00b825b00120404031811f00aa00b40aa821121090556004821102a9018e043801704b604147358f7500aa00b40318fe682ab2dcc7f64139802e4d543f1873d1c81040600b8009020227eca169018825f021c00b811f801250b47bd4101802e0f6c9aa94b90fce1e5c411823f2aba54ba043c0170202084c1568009010e1d143f095d3152a407c3fa93f92049040600b82ad04260024ae98e53203103a600d80170202047c09780e91dfa0f649d48efe81d304bc93780e8825f04bc77e8ef1028e00240cc8f00825f1ac41168009282a1f8454a93551ec1048ea0a96288203006c00b811f020214142418009045a0f3c35884b70826048c14d8a9882470024a0a87f50fc24d549fc8f68823f005c0199571023d00ce00495711df604a4019411f9df646647ac411387ba0f64788410183223bc4ae58efe81d3466415540e58ae654fa06ac3d1008d01f678995431e21017695291c880af4e0c8a4400b9e0a3c4c0058f148067015c7ad94a91e29006e00b801b00660f4403e8f190266519c793817d00ba3cec056821925da0254006933b05ee0c4c9b990a72a8901f600b807d250e3ce203ec0170066006c08083d100fe03fc00c8f33008e054202ec017003602b4004914f1e7a536c7934033802e55c479b401b802e00cc00d8f3a8067005c0198f371dea002479e83db00ba059479c405d802e00cc79b83cf00323ccc17c8e0301fe120c1f582d505ce15f435886408067005c77a93410e8e1e3c0198f3d001244fc79d4033802e534477a401bab963c2200bc033002e01f4019801702e203fc241801b00fe) (ReplayFast.packedGroup 6 0x1c83b40b3800e3e52057c00720f902a60038fa28117001c7184087800e404203ec007201901e60038fe480e7001c8054063800e3ffa02ac0071e19013e0038f728087001c8074033800e404a00cc0071fe5002e2ae8265000601cc3c9400780aa001c019800900861614005801902ba4bbca1d901e8087001c02a803300123dec02195712031010e01984a70015001ea65804300c6001c03e808b0066002412d825300164bbc02a9355010e1f9c4118235030a0e94022802907b6161411f952f02be013c6ae8d630a8619bc286839f0e161c5c1d086d929ce354c6b384490cf201e4a418d4c8117002c03e92ef000e0154a6d93551fce569c7f4407d800e015403e4063801600cc02192bf000e01540048ff501de4bbc0b64043800e0f6c02a800b1eea02a497796532b39001e019800b000e096c253800b00aa02ac00c8f7125de0e947bb8b9d09f2010a003c0070172002c01992bf00aa043a003c0550066001c0058f6f1c32018c1248f7d0a0602a41d28bf3011502a602a80cc80c7015470c8033000e3db48fa878f0fc6507c281803f1ef90156a5e80b3015e0154005806325de02e405483dd07ea1f7cab880de8173002c019823526f5018e0198055046a002c054937b00c502ce00580af04b602a40198009017202ac97783a51f9a55c45ce84f91f8e010e021810a815f02a40058055005600cc00480af257e499c11a811b0032426c97790b3152a1f7c556903f2aa655c485640af81520154019800900163eac11480b925de0e947e694b52ae214847e3964d0115018e00c80330012018a054c3dd26aa1f7c884943d0fce1fdc41187e10f0e15d4123804f180a570c2e085bf279604f40a381450cde152c2a28003041a52b454c82970a5615841ff87b50bf6215424087ab0d7a13fc24c83690de5022e0198229001607ac004949b035a336445c8cda80f71484adc405587ba015403d80a90116037405780b3121e036a057ce67015d037e88483dd0066002456890ea81bb00cc00484ff09f243aa057c0a900f600cc004800b1f3a0efc05740a980f60f7404580a91cce036e01980090206422a059c033001250ec85940a99cce01ec01980090016129c7ce408b80f600641ee80330012002c9778e6120e501ee02a83dd0016036c045807b25de4d0c05480b301ba4202054c69328dd01ee04580db00aa00641ee807b01664d0c836407b80320f7403d408ba9b6036c02a8033001602a4014808b01ba037c97790811d5e19ac81740df801600a406d8019006641b4757866b2051036ea6d80db00aa0f74044801900164174977810320c5036ea6d80550066002c25380a98016042497780a88117015400c800b20ba4bbc04540b38ada497c10e874b0e861e5c88480e2811701548318edd011502a67c880dd1f31022e045906280ab0f74019800900aa02a49a180b31cce4212059ce670152015400c83dd0066002400580db20e502a602a800b00664afc0048f9d01724bbc8e88fcc80ab536c054801907ba002c02a934320da4bbc0819080815302cc05440dba5de036c1e6946e81b700cc2f4850b02d502ce0198859041e1ac409140a9a9b60152045c147180901560058033257e0424977819b1f3100e609a8676806f0f3c0594033801602a400c8033006e4014977943b203900de0198b3d006d00ce05480391ef200cca338054807300cc0459467007200dc1ee80a907ea55c43ef90e922122b4201cc00b25de519c054803881170f74054803707ea1f7c884808b1d023f2a045c00b01524bbc0bc4033815200cc7f5800b0152006480292ef23a24072019c08b1cce02a400580371d0600ca045c0a901b500de01b80a900163fe400c9099011604147d4408b806e02a4005801921324bbc85880f128ce037a01bc191001602a401b80f11ef2028c4ff900507ae034c9c69016806f03c400580a9006e028c06989ff007355c4045403780320f7400580f1015238fc7218179008a0e9497792851f96082c07984f9028e2a54a5a803700721f843f387df0fd2148c3e181b50e5644243bc8387180a4ebc0bb8381048a203c393855105ae0b6c2b540f1801602a4078801902023fe484c810587ba4bbc08190b082030644078c0a901e24194005801921324bbc8e890b081e3002c078802903820eec00c80a9001655c4863905525de4a1c87440f18152002c0bc92ef1f963704a5a40a9a33202a2071c2411ce2391206cc5e706e6156439040af815e4212054c0a901b2564407195cb2ab63fda071c0e32b22002c24f83d12ae2572c80a40e3ab22149c00580290382038c907878f0fc658fc4d18fe881c7530480a40d9815206c2039c77b00e502a600580d901524bbcab881430032278480040d98152038c06c957100164bbc051822703d6572c80083d7227e1f243c788230fc60fe480d801b06f24064606828881b3002c07192ef01b258fc293800b077603c47ea80f988320482078ceaf003240a206cc00b25de02a4293801929824002054c00701520fbc06c807f07a20c5c2c0813701d3120c2828a5d166d036606c800b25de00647d0801913c23dc206cc0a90016038c03f802901460f4418b80930ade083c4ee40a981b2038ca3380a9001603a4977801920e607c480340e980160064977909a8153519c00592ef00164dec10783d1026e02a400c85052a92)))) (q (q (ReplayFast.packedGroup 6 0x28c8f6811b0a4e07ac1dd801b009301248db87c7226e106407c92e10271012601d81430ae602d409e838923261f04884872503fa0282023c00f008e2b640828113083211cc2b985270f4e0e32023c0a303d60eec1f181530402006c28681670a4e326c6988c99083205dc0728142808b06fc084818107c615cc02281750a4e0e248ea87c90f8206d427587cd2bb64f840d984230a7d0116aa78108803f007c10181be803f003c00f8203006b58fc0594027843215cc97f875111b2163a00fc0d3021200ec1f185730a4e0e243e091090eca11c404d814702ea0fbc0de400f803e003c03881ab02520334298919c803f01c429d800f004e0694977852d033a007c0cc821d03aa48a44e4401f81c24bbc0ce81a50a5a0bb41d283ed008a15541f38435085a108c75683ed13ea04a40a38be91b2e1d0c6fa815d02f21f6c209801f03361a7409a825d09f631b422384d50db631aa013d199001d007e02485e70a160dcca25846080231064064400f80e2003c0db81ab019a14c400880f1236e1f1c89b8419025603e4a9d92e1025e05c40a780ee802315cc1e8807f002204bc023817107ce54fa008c3d100fe04440e68ebd09123e0420f86af2a8d003e1f680450aaa14ec1c781dd074a4bbc17680e1009210b421a801f001e06fc0ce807f0052098c890801102f1003e29d801f01c210d421683a505da4bbc1c781dd006a0124022802922420fb42aa80270a4e0fb412f8189001e02e2013c53b0a4e0294008c3d10306009c008860f011a017a01ac52701a9007e070843508460fb41d2943500920bb497780450aaa0e3c0ee8035037e06740d2802901460f9c296801f1b7a01d4221844f01b2066c27d880b1b9a057420c942b02f100d62938035074a0124176818301c2108c97780e7016e05d2073c0a501c20114014802707761e4205bc3e7030215cc0a3930a806b149c05283a50092038417692ef008a060c01a81750146039a01ac52707ce02dc05180b30ae6051ca9f80350369039e014942b0bf102de1f383a500920bb40c18527014a03840228573016e1e440138029018f54fc0da40b78a4e50ac0598147006b05f410c848901c210d421682ed25de0e941f680450aaa0e3c0ee869d026a54dc1db80352c7a205c3be878f0326031c980403587da31b45fb8b1b006a0d7c4df84e118de31042f386df036501de2938df480e3039c05b807103564244071407187da0e94977807704be01c203bd2ef033225dc0ce40718056020c0558045074a01dc0e7826500e2504a132c0e1008a020c1d29285088610b405583ed005636f417692ef0aaa0d0c0c4816117d2097409040e7816e039c0db946701e2038c02881aa81cf0fb407383a525de097e12f819d04c72a3c8e4425f8ae6149c8db87c90f8213ac554834102c1039e07381bf031f519c0bc40e7a5de149c06a80e728ce05da073c3e728ce02ec0c440d5815205d41f380ba816f02dc06a91990355035697783ed008a15540f5802b04b603fc04183a526de0bb407080e7009250d49428435089203cc06c80d52332067206ad199033604a44fa814709f645a205bc0b701aa06ac2b9818f02e210c429391b70f9213acaed80ef265e14fc09d91f1025d063e55487c123a5035697789ff014606fc0ba8527067102de05b826104be02dc13092ef036e01fc0c780d484c303c4051818084bf097ca3381b684bf096c07f80d3008a06fc0458175074a0bb4070857307ce4a1421684492a7e110c0da825d8d3a54b205bc0b713fe03c205bc9ff016e06da12cc07f07a20c5a12ac21528b5094603780da8103020424482e6849f07140ad8be902d90936209875a8497019c08f423b82f208ec08242459dde03c2121c12300ce055211dc067017108e691781a2846f2d7c03380de846b056c93c811e844311cc04c421f83c2027a100c13d04010846992875126690656317819480db5964036418f8c5e063a07ac3e101e90046006801081fb0c7c07e420b88322ae20fdc3e903f50826099928b040e083c17b9553001a4cea0e9c03103a648e2103c3e90aea091c0be8b83013d08060a3814483ff04bc0f9c03103e64a420fdc247225616e20fcc241159a07be95c8e2480170754120821f001507b60e9923683d30a1c19a41cb83961d420f3d1bd01b907968df87571046016426588ae800f001c21341e3800e53fa0f0c0071191077600387ae8027001c0094069800e01a20edc0071831075e003950483a3001c87141cd800e38220e4c0071da1071e0038e2a838b001c7df41c3800e38ba0dfc0071f7906ee0038ec68373001c76141b7800e3be20dac0071f0906ce0038fc08363001c72c41ab800e3d420d2c00720f5068e00390be833b001c86e419b800e43920ccc0072145063600390a48313001c84f4181800e3ee20bcc00721ad05de00390d482eb001c7dd4171800e3d3a0b6c00721bd05ae0038f5282cb001c86c4163800e439a0b0c0072141057e0038fd882bb001c826415b800e413a0aac00720550516003904a8287001c8244139800e4142097c0071e39048e00390428243001c81b411f800e4302089c0072179043e0038f40821b001c8354109800e3eba082c0072175040e00390928203001c86140f1800e3d32077c0071ea9038e0038f3481bf001c83c40dd800e417a06dc00720fd03360038f2a8173) (q (ReplayFast.packedGroup 6 0xc0e2857300a60eec028816a80a7003c03a805302d901d603a800f0026056c00181c5012e02c40c64097801e025c1f3816d07c6047c97780210006071412d823d042a094c05682311681025e00780b7031a02f404b40b7801e004c0ad8003038a02c6098931725a205aa052c38b02d5014e029818c812f003c00181c5005a004c0ad866b03a1004e0078003038a025c09280b5002605b41f3814b13da1db43aa80a503a20f4c74c91a902d6127c11e818c814b003c05a8125002605b44f6876d07ce11d42b983ae8027003c23a8013001e04f423a89e50ed61d7c90a816a812f003c0578125016a025c0b689ed0ed61e3c29691b6812f11d4010813d13ca1dac03fc78f290d004e9778013023d01d6010800f015e08642b98531238900be3a8824707d2452c0174021800e01d40d1802102ba01fc96281aa800b03dc0024021801e00840e8407f800e01d40d1800f03a2023496e875710460eec07a819880eb003c00381d1048e0fa497781f3035500d603f8122800f023403a8035000e4bbc04b8575048e0fa49718093077e048a04bd1010205001e003803507d2023405680e3229e03347678b430f0e11c40174007806a091c00782530096001c0464035801e094c046818d047a00d49778006806b003c0c6823d023e00d4888407580ea003c04692bf258e05aa03ac08d257e0fa412385750122024c097848f271200be2ba824707d21d4440f809d25ba027c017810f02760fac21883a30b8601d2049c13d264a025a002c7870eba032c0588005041a0bdc09881168123091c1f481f2800f02b48a7800703ea2ca2046c00327121cec0469291036d02369c4875125de000c084800f25ba0712044c00f0006071405491bf159a020a010c475027a0082041c1b700f74bbc084407587d60b92010c24700420812037c129137901a627d829c8073091c98e4003807202240014039801e27d43a19109144a05ac001922f023e4bbc0b6823d2639000e0078039144a05ac4fa8749243a05943bb87470ebe1d0c884874b0efe04a4041806f049e05b40a389c925fe000c0178001023e0e940348173019613ec20993c702c501a6094808301e64a1405780690a5a064c0628df480df003c01c8a2502d6063490e816525de141411a9461032100e63c1803913ea1d0c884874b0f161d3403a812907d22894037822d048e4c7404f809d027604f4001800100fe15d410687dd05ee11c408a8135011a05c406f807b02ed0236977921d01e101fe09792ef028901be07192ef02c2078498e403993ea1d0c88480750f0600e408181e1222100e611689f50e8644243a5878b02520fa451282470aea4b7498e809f013a043c0868113027604f4001800103d6048c106806f05ee00e40824075931e01d203dc1eb00dd01d64fa8743221201d490581aa80eb003c0e88247263a44440ce92ef034501be04287470ebe1064a49807b019d019e0ec804c80a30f9c8b091ba808f104c6fa4027848a062200fd13f037d003e004801f001e00c40138047243e06fa023c1c9258e4adc0bc819502b9009e00f800f0766067200fc011001d006e1e8813701210046acd9290801f00440d5800f21220044007819101c5004e05a811d027a041a007c011036e0044007955b01c5003e008800f021e004c078802702e20f8c2b9805f025e123c00d80ef0f3e04ec01a92fe8037043c00980f10a021a1c9bc401380fe04440e683d1002605bc12c4013807605c40a380eb07a21da40eb81330e1e01bc06640118022003c0c8919904720662008c00f0036007c009801102f2066497381a2806b4e243a84011801e011c01a8103020a00440864035808e00d2024c53101f100d601a80490476149c97291b6809300ec06e81890a62049c10c817d236e04843e487c1091e04c43c5872525664dca01ac0350476019c02980de808f011c024810300a20412038c0b5023a4f92024d55b0092062202fc475027a4802024c03b07c60fbcb2d812116be123c1db8527236e1f04a3e83930a12042a023c047020604140298112808f00a401a8231008b00ec1f18215108e095405d8751039e14843c381af02f64bca01ac1610312009e2b9954e8027007c0098199034600eca3381a5004e09642b78222804f06940cc819d028e49f43a887550eee1da47e9815d091201840cd92d32aa202fcada4013803e519c00994670a4e0f449bd8137041e009c01a810315b202ea01ac6a90aee142c24484bb0402104c5ff92fe802704dc1e8807f07de120c28282592a92136c52e8baf0b0224d4341801323d60d22013c027020607c40864027804e00d41218201016a0474083827b075a088c06f403580760f8c1e8823724fa1d44128836b0a39009e06e81610a62051c013401f837e556c054401b801e007c00d8035008a05e40d2852d008d011629d80450a4e028c01483bb0456023c049811b076a017c02480f9024501268db87c10f9a4f8421195f30091017eb1f80b8808b149c0518029077608ac0a98201011e322c08d8045236e47c42c387c1028a0f7c0914045817205dc0a190cd23e900d601a81be8037007c0078045014647b4113811b003605e420c83870f8e1d848cf8521008f0eec07c815c8037127c1db80a323da046c113800f008e149c00d8105083246dc2b987c90f8e13ac3b095db233e04042f381a68037) (ReplayFast.packedGroup 6 0x5940108189028e000c00580b90036023c02282608017001400380170042062498b800a8043005400281b90376003c0b283e7004242d404c875108ee11e446c80bb15921494aa6401b841e003c002928b02c9002e1d980f0800f005c0058029002a0f9c0a3946703824dec107801b0ae2078402987510eae1e1c3d2882303ce11c4003814d00c2036a00dc01507ce003c057818d0a6202ea005c015002e0f9c007800b076605ac2b881472a7e04bc1e881330e1e0334007820902d5002e00b80ad0036005c00a800f005a002c0b580e3019a051c0a6400b802e00b400780310016063405780f703da4432005c031002e00b400a85712622002c0908a3d02a9002e0188017005a003405683d107ce130c0078133004a4cec04a813b00160d5c107809b02b21d44076878703ce00540f2824116c5005e00a800f000607142b883e7018e000c00b81b3001e07140a383e7048e012c04f40178006130c00b80a9028e00e4059800500060604285848901160f5400781c506f204d4ade86a9044a0cd42bb8331054a0ec436b82fd22021c74084928114f100e600a800f000637ec0e240178006005400781c50986161412d8021002d00d61e3857d0afe1654ae34021a16a09040254015802a000c0078021038a06fc01a80a90072072c0444039800605d400781c5006a02a40e590b4806f000c018803b010500d60018037036a04f401a81090076003c0e2824701424b543a84037806a00140018181079e022c1ea800f0d62518409a81410a0a0cf420f83f124a2020201ac185000a000c0c083cf01160f54358803f036600d401b81b4806b003c00181c5048e00d201bc00f000607141f48005030201a40ba92ef255609340db40358006022c1ea8005030200fc0d9822d001e07141f48ebd28c20504afa8505083e10f40ba9251028e012cb0591a90a7a06dc28983a0804300540028021006a00e495f80f10062014401b875280a3001401a8039257e03c4007920b02c900e60028035001e05940c4805101e200e401a80050312003c0e5816480a3003c002803502ca03dc0e9403580d608bc12d80ff257e0f4c0078185006a05ac09b809513f21ac40288287066a017c95b815a806f03dc39e8066806b019409b83d3045e02544fc818507d2096c07f86b100a200dc14382f7066a017c123820725ba452c98e813d006901963a882470ed206141f4822f04b603fc95f83d30382185c3588137001a00dc17b807100a20a1c19a81ff00bf1ac40a095c1228e107c2828b1b055101460e0800d026e1ac411783d300da0194a6182cb058a18248a380e902b100de358833103be0a1ca884021801e0054002817903a205f41238575006e01443a887871d9e08340cc82f7038204dc006933b00420572028c0370356003c90581d0806f00140bc8029006e06740a381c1001e074400a818503b64a2a01bc00502f200a400781d10aea005497781a30382088c0cc4021a56e06aa00ac021002a000c0df8005031d005602f8003001e014401b80a904a601d4001800f038a091c002818102ea051c85a8b110eae054c4118489026a065c00a81b280eb000c00781c509ce06dc880807a806f017c00183d5000a060411480370366014400781c50aea091c1f49101021227fc0db8031229650dc025807480a3003c001805f038a091c1ea8005030202ac11480370366029c880810925de01440ba4075831605d202fd2670236453c1e9800f000a000ca33816516be050c05a824700be04f49cd826101e2014c0bb875325de1f3ca218104807300e4423817725de041202fc005001e02440b2405387d2087a028d31d00971d54403875710460fa435b84fb028e34f48cd40218042069400180b3000a052405c4021834a037c00780af000602cc01080dd216a1d443b48fd300820552010c0df001e02bc00280b90692000c05992bf045e033401b910d01b61d5c4118196802703dc065400b86b64be412b400580060014046817508e6004c1f49269000600140468175028e004c1f49274800f15c48cd4005800e004c002800b00410016002804b258e04ba025c005000e130c00983e9009600842b8805f25be00d2003c00500260fa42ba805f00ba0512002c007077601440098575048e0fa40958419000a1dc40b84005806202743a890f50009014600383bb091e004c90787c3005d011601881fa801711d42b883e904221ef4000876f2c21001e00980070482003c005813104a6010409592b0808304c41df81f68017002c0108013000e080472287510ff61da400580210402078c4f2953b0289002e00380410016004a020c013000e09040078051008204ac02281550462094c10a8b40808b04c48e14041825602b4003805100261614120800f008a055409885ed008101160098007044204ac00780070026090412982310052012c10a8045182604c401a4051802615c4003824107d2024a003c01300a2014c098800680a703740099267033215c411881a107d202b40f0805302c246ec3ac931c80a7004c97787d102050146009805101c600a4029866b033216e403f878880a7004c003c12108ea02d4b08876f000e1ef40cc40078242004c003816103c23a62028c051000e0e2c0b04051833200c40fd8013801e000c0e2801302b601d40b6805103a20efc0524051801e01d40b6801302b6))) (q (ReplayFast.packedGroup 5 0xc00a946700e6004400780430016008c00c40158006004400780430016006400e80788023000c00785270085003e0018009010e002c2ba800f00522dec020807302be017423a807d25de018c1f082050eca1d8c3b787f90415003e001800904a60064043823f0aea013c055821303522d0411980788017000c005804f002a01e410b80030016013c0078073025a005407d8078801f000c005804f0022010c00a8079001e0f3c2968009010e06c4287803f0d6200cc00b815f00364aac03e86b707ca13ec402401b8a5a011a00bc1410826085c69d4015800600440218229001e00ac0f580090362143c00a83cf049200cc0ab80172936453491a81ad19b222e462e8c0919b60c9c01e82a716ba53d401a857f083a111407e40178006003c0059481009d00560018073001e002c90d804e802300542938010802b000c005821b009d00460018573001e002c40c804e801f000c0058129009d002e001800b00f24afc021802904564f541dd80730092057a005c003262e046c06980730146089c098841902be483c07c87c70a425772003c00300a900160398003800e000c005825b002a001401340078006002c0038015001e00140bb816525de07e408240038036005c00a80110016001c0078003038a070c0e38037036e15c41209437225a016408c86b50cde1d443a9817f0f861cf43e7810927e64f842a783870712035c1fe852f2239006e00b80150022002c007800325de07140fc8108802f0054008800b000e003c0018fcd07d202f2008c011002e002c00a800f0036519caa48413018604341a481508037002c00a803b20b6002c00a8011002e14141e8813728ce55245d78413159a1a0c0618751019a236402b937a8023005c0058015001e00440b5946725de092c0574017800e003c0b6800700160054a33953301bd002e005801f000e0582005c00b0036080c00f801707d2001c0b880c122f5007e00f803b2466005a00fc01f0042002c00d80110406043a010c00b0036003c0cf401f8016006c007834302a2040a008c0110029006e00d8017002a000c79f81088037000c005800702ea005421883eb0a0a00dc00b857107d216148b187c1003d005e0078003038a003c0c6800b002a003c29383890f961d04101929102d5002e007800502ca002c00280030301002e002800b03120eec0a1813d000a001c0bb92ef020a005412381ef0141002e0058007002a00140bb848f25fa00ba005c00502860014078801500b64bf43a84007802a003c002800702ca005c0058029005a03c402280b88017001c0028015001e05942b883e72a7e050c00b8131000a001c00b8015001e) (q (ReplayFast.packedGroup 4 0x60118005079e0002001c00300460012001c3d10003008c0058005000e002400090ff0029000601180050012061400180010236047400f963f002201ac11689f90d62185c02f81e900d900060118005002e04cc004800b000e03dc006801100d608b44fc814128c2451c20984ef08aa04ec0b98bd70ee61dd43ae873d00260344000818700990036099800900160034056822b22650036099802125da4ddc006800f2676032418984132695005e0118005001206140058007003e02d400b876b0ebe2af4a1884130542552409b852d003a054c09f8bf70a7604dc0358617045a1ac40f48afc802f00247e9801d0a5a002c0039549082623bc55e400980360064a3384130016001c00a81292526021400b8743220e002401280110282007c05a9299003a1fd40b44025a3320052004c129010a1d1c3c78009227e004200cc01b003200240088025002a04a403b40258016001c013801f157a1d843e383868033006c005800701ee00640128027003e2af43b38761003a1cfc0a893f3002d009e016800b2aa64bb411380ac804b01bc00a402380164b44003402187a24d32001c0030361007e001815e803b000c03e401b800601e200cc0030a1d005e0018062802b000c02740118006010a007c0030031002e001800f0086002c8cc804e8017) (ReplayFast.packedGroup 0 0x6005400091990021)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37390 : (runProg 6 (evenMask 217) (s37390,get4 s37390 0) p37390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h34 h36 h38 h52 h56 h71 h74 h80 h85 h94 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s37390 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3749,(R Z7139 u71 71),(R u1 Z9 1)⟩,⟨(R u21 Z1046 21),Z4484,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u57 Z2074 57),Z5076,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2932 121),Z5982,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4012 u8 8) u36 36),Z7552,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1244,Z4622,Z1244,Z1244⟩,⟨Z2299,(R Z5204 u56 56),Z2299,Z2299⟩,⟨Z3155,Z6282,Z3155,Z3155⟩⟩,⟨⟨Z618,Z4166,Z618,Z618⟩,⟨(R u94 Z1483 94),(R Z4762 u8 8),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u16 Z2451 16),Z5418,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3298,Z6729,Z3298,Z3298⟩⟩,⟨⟨(R u65 Z866 65),Z4302,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z4844 u8 8),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2738 101),(R Z5689 u56 56),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3496,Z6920,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R Z7170 u71 71),(R u65 Z31 65)⟩,⟨Z1111,Z4526,Z1111,Z1111⟩,⟨(R (R Z2168 u74 74) u98 98),Z5100,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u57 Z2948 57),Z6046,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z326 u5 5),Z4050,(R Z7662 u104 104),(R Z326 u5 5)⟩,⟨Z1307,Z4662,Z1307,Z1307⟩,⟨Z2345,Z5300,Z2345,Z2345⟩,⟨Z3196,Z6474,Z3196,Z3196⟩⟩,⟨⟨(R u16 Z675 16),Z4200,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u94 Z1542 94),(R Z4781 u8 8),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2541,Z5473,Z2541,Z2541⟩,⟨Z3315,Z6774,Z3315,Z3315⟩⟩,⟨⟨Z923,Z4348,Z923,Z923⟩,⟨Z1815,(R (R Z4866 u8 8) u36 36),Z1815,Z1815⟩,⟨Z2794,(R Z5754 u36 36),Z2794,Z2794⟩,⟨Z3570,Z6973,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,Z7342,(R u65 Z116 65)⟩,⟨Z1158,(R Z4558 u36 36),Z1158,Z1158⟩,⟨(R u108 Z2252 108),Z5142,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2981 121),Z6090,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u10 Z471 10),Z4090,(R Z7774 u104 104),(R u10 Z471 10)⟩,⟨(R u91 Z1387 91),(R Z4696 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2381,Z5331,Z2381,Z2381⟩,⟨Z3239,Z6600,Z3239,Z3239⟩⟩,⟨⟨(R u16 Z729 16),Z4234,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u27 Z1564 27),(R Z4799 u8 8),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z5504 u56 56),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3359,(R Z6848 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u91 Z971 91),(R Z4408 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1897 101),(R Z4888 u8 8),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2830 u56 56),(R (R Z5783 u36 36) u56 56),(R Z2830 u56 56),(R Z2830 u56 56)⟩,⟨Z3632,(R Z7015 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z178,(R Z3980 u8 8),Z7506,Z178⟩,⟨Z1206,Z4590,Z1206,Z1206⟩,⟨(R u108 Z2268 108),(R Z5174 u56 56),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u108 Z3097 108),(R Z6150 u71 71),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u91 Z544 91),Z4126,(R Z7811 u104 104),(R u91 Z544 91)⟩,⟨(R u91 Z1421 91),Z4730,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2427,(R Z5379 u36 36),Z2427,Z2427⟩,⟨Z3270,Z6662,Z3270,Z3270⟩⟩,⟨⟨(R u16 Z781 16),Z4268,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1606,(R (R Z4816 u8 8) u36 36),Z1606,Z1606⟩,⟨(R u52 Z2649 52),(R Z5546 u36 36),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3417,Z6876,Z3417,Z3417⟩⟩,⟨⟨Z1010,Z4446,Z1010,Z1010⟩,⟨(R u37 Z1970 37),Z4947,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2858,(R Z5849 u56 56),Z2858,Z2858⟩,⟨Z3690,(R Z7083 u71 71),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R Z7144 u71 71),(R u65 Z19 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4494,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u121 Z2100 121),Z5082,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2936 121),(R Z6000 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z4024 u8 8),Z7558,(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1248,Z4630,Z1248,Z1248⟩,⟨(R u101 Z2311 101),Z5215,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3179,Z6365,Z3179,Z3179⟩⟩,⟨⟨(R Z642 u5 5),(R Z4176 u56 56),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u94 Z1529 94),(R Z4766 u8 8),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u108 Z2467 108),(R Z5450 u56 56),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3303,(R Z6736 u71 71),Z3303,Z3303⟩⟩,⟨⟨Z896,Z4310,Z896,Z896⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R (R Z4849 u8 8) u36 36),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨Z2762,(R Z5710 u36 36),Z2762,Z2762⟩,⟨Z3521,Z6927,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,Z7311,(R u65 Z62 65)⟩,⟨Z1134,Z4534,Z1134,Z1134⟩,⟨(R Z2194 u44 44),Z5110,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2952 57),Z6068,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z4058,Z7673,(R (R Z402 u71 71) u104 104)⟩,⟨(R Z1357 u74 74),Z4670,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2353 u38 38),(R Z5308 u56 56),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u94 Z3200 94),Z6486,(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨(R u16 (R u10 Z682 10) 16),Z4210,(R u16 (R u10 Z682 10) 16),(R u16 (R u10 Z682 10) 16)⟩,⟨(R u94 Z1546 94),(R Z4785 u8 8),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u52 Z2554 52),Z5479,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3322,Z6797,Z3322,Z3322⟩⟩,⟨⟨Z929,(R Z4356 u56 56),Z929,Z929⟩,⟨(R u37 Z1879 37),(R Z4874 u8 8),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2798,(R Z5769 u36 36),Z2798,Z2798⟩,⟨Z3578,Z6979,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R Z7371 u104 104),(R u65 Z130 65)⟩,⟨Z1173,(R Z4566 u36 36),Z1173,Z1173⟩,⟨(R u108 Z2256 108),(R Z5152 u36 36),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6100,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u10 (R Z480 u2 2) 10),Z4098,Z7785,(R u10 (R Z480 u2 2) 10)⟩,⟨(R u91 Z1391 91),Z4706,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2392,Z5337,Z2392,Z2392⟩,⟨Z3251,(R Z6608 u104 104),Z3251,Z3251⟩⟩,⟨⟨(R u16 Z734 16),Z4244,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u27 Z1571 27),(R (R Z4803 u8 8) u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2600 52),Z5508,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3376,Z6854,Z3376,Z3376⟩⟩,⟨⟨(R u91 Z980 91),Z4416,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1902 101),(R Z4896 u8 8),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2838,(R Z5787 u36 36),Z2838,Z2838⟩,⟨Z3639,Z7026,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z182,(R Z3988 u8 8),Z7511,Z182⟩,⟨(R (R Z1226 u8 8) u56 56),Z4598,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2272 108),(R Z5179 u56 56),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z3111 57),(R Z6162 u71 71),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4138,Z7834,(R u91 Z554 91)⟩,⟨(R u91 Z1425 91),(R Z4744 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2432,Z5388,Z2432,Z2432⟩,⟨Z3277,Z6678,Z3277,Z3277⟩⟩,⟨⟨(R u16 Z789 16),(R Z4276 u36 36),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u16 Z1625 16),(R Z4821 u8 8),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R (R u52 (R Z2670 u36 36) 52) u56 56),(R Z5550 u36 36),(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R u52 (R Z2670 u36 36) 52) u56 56)⟩,⟨Z3443,Z6883,Z3443,Z3443⟩⟩,⟨⟨Z1026,(R Z4454 u56 56),Z1026,Z1026⟩,⟨(R u37 Z1974 37),(R Z4981 u36 36),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2900,(R Z5853 u56 56),Z2900,Z2900⟩,⟨Z3696,(R Z7090 u71 71),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,(R (R Z7150 u71 71) u104 104),(R u65 Z23 65)⟩,⟨(R u21 Z1096 21),Z4506,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2112,Z5086,Z2112,Z2112⟩,⟨(R u121 Z2940 121),Z6019,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z295,(R (R Z4034 u8 8) u56 56),Z7565,Z295⟩,⟨Z1253,Z4646,Z1253,Z1253⟩,⟨(R u101 Z2320 101),Z5221,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3183 u30 30),Z6378,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z665,Z4184,Z665,Z665⟩,⟨(R u94 Z1533 94),(R Z4770 u8 8),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u57 Z2490 57),Z5461,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3307,(R Z6743 u71 71),Z3307,Z3307⟩⟩,⟨⟨(R Z907 u2 2),Z4320,(R Z907 u2 2),(R Z907 u2 2)⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z4856 u8 8),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R (R Z2777 u38 38) u56 56),Z5736,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3545,Z6947,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3841,Z7317,(R u1 Z89 1)⟩,⟨(R u94 Z1138 94),Z4542,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u108 Z2201 108),Z5114,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2973 121),(R Z6072 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z406,Z4070,Z7679,Z406⟩,⟨(R u91 Z1378 91),(R Z4678 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2368,(R Z5317 u36 36),Z2368,Z2368⟩,⟨(R u94 Z3204 94),(R Z6570 u104 104),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨(R u94 Z705 94),Z4218,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1550 94),(R Z4791 u8 8),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u34 Z2560 34),Z5487,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3333,Z6804,Z3333,Z3333⟩⟩,⟨⟨Z933,Z4366,Z933,Z933⟩,⟨(R u101 Z1889 101),(R (R Z4879 u8 8) u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2803,(R Z5773 u36 36),Z2803,Z2803⟩,⟨Z3593,Z7003,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3881,(R Z7376 u104 104),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨(R Z1196 u85 85),(R (R Z4574 u36 36) u56 56),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2260 108),(R Z5156 u36 36),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6124 u71 71),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u10 (R Z485 u2 2) 10),(R Z4106 u56 56),Z7795,(R u10 (R Z485 u2 2) 10)⟩,⟨(R u27 Z1395 27),(R Z4714 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2404,Z5357,Z2404,Z2404⟩,⟨Z3259,(R Z6620 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z4252,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨(R u91 Z1585 91),(R Z4807 u8 8),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2620,Z5529,Z2620,Z2620⟩,⟨Z3384,(R Z6860 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u52 Z999 52),(R Z4430 u36 36),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u101 Z1940 101),(R Z4901 u8 8),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2842,Z5805,Z2842,Z2842⟩,⟨Z3649,Z7034,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z187,(R Z3996 u8 8),Z7536,Z187⟩,⟨Z1234,(R Z4606 u56 56),Z1234,Z1234⟩,⟨Z2276,(R Z5183 u56 56),Z2276,Z2276⟩,⟨(R u57 Z3118 57),Z6246,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z560,Z4148,Z7841,Z560⟩,⟨(R u91 Z1429 91),(R Z4753 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2437,Z5402,Z2437,Z2437⟩,⟨(R Z3288 u56 56),(R Z6713 u71 71),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4284,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u94 Z1636 94),(R Z4825 u8 8),(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨(R u37 Z2703 37),Z5571,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3469,(R Z6892 u71 71),Z3469,Z3469⟩⟩,⟨⟨Z1036,Z4462,Z1036,Z1036⟩,⟨(R (R Z2009 u71 71) u104 104),Z5061,(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨(R (R Z2910 u104 104) u116 116),(R Z5870 u56 56),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩,⟨Z3722,(R Z7109 u71 71),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3816,(R Z7161 u71 71),(R u65 Z27 65)⟩,⟨(R u21 Z1102 21),Z4518,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u34 (R u10 Z2135 10) 34),Z5093,(R u34 (R u10 Z2135 10) 34),(R u34 (R u10 Z2135 10) 34)⟩,⟨(R u121 Z2944 121),(R Z6032 u71 71),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R Z4042 u8 8),Z7657,(R (R Z321 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4654,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2335,Z5278,Z2335,Z2335⟩,⟨Z3192,Z6458,Z3192,Z3192⟩⟩,⟨⟨Z670,Z4192,Z670,Z670⟩,⟨(R u94 Z1538 94),(R Z4776 u8 8),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u121 Z2525 121),(R Z5466 u36 36),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3311,Z6767,Z3311,Z3311⟩⟩,⟨⟨Z913,Z4336,Z913,Z913⟩,⟨Z1801,(R (R Z4862 u8 8) u36 36),Z1801,Z1801⟩,⟨Z2790,(R Z5749 u56 56),Z2790,Z2790⟩,⟨Z3551,Z6954,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3860,Z7337,(R u1 Z100 1)⟩,⟨(R Z1144 u85 85),Z4550,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2211,Z5135,Z2211,Z2211⟩,⟨(R u121 Z2977 121),Z6080,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4082 u36 36),Z7687,(R u65 Z447 65)⟩,⟨(R u91 Z1382 91),Z4686,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2377,(R Z5323 u56 56),Z2377,Z2377⟩,⟨Z3232,Z6584,Z3232,Z3232⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4226,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R u27 Z1554 27),(R (R Z4795 u8 8) u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2589 u116 116),Z5493,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3351,Z6824,Z3351,Z3351⟩⟩,⟨⟨(R u27 Z941 27),(R Z4384 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1893 101),(R Z4884 u8 8),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2821,(R Z5778 u36 36),Z2821,Z2821⟩,⟨Z3615,(R Z7010 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z174,Z3891,Z7390,Z174⟩,⟨(R (R Z1200 u71 71) u85 85),(R Z4582 u36 36),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u108 Z2264 108),Z5165,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u52 Z3070 52),(R (R Z6140 u71 71) u104 104),(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨(R u27 Z528 27),Z4114,(R Z7806 u104 104),(R u27 Z528 27)⟩,⟨(R u27 Z1400 27),Z4722,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2414,Z5372,Z2414,Z2414⟩,⟨Z3264,(R Z6627 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R (R Z775 u71 71) u80 80),Z4260,(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨(R u91 Z1592 91),(R Z4812 u8 8),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2642 u116 116),Z5540,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3390,Z6871,Z3390,Z3390⟩⟩,⟨⟨(R u52 Z1005 52),Z4438,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u37 Z1960 37),(R Z4911 u36 36),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2854,Z5829,Z2854,Z2854⟩,⟨Z3665,(R (R Z7060 u71 71) u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z191,(R Z4004 u8 8),(R Z7541 u104 104),Z191⟩,⟨Z1240,Z4614,Z1240,Z1240⟩,⟨(R u37 Z2290 37),Z5190,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3138 121),(R Z6264 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u16 (R u10 Z577 10) 16),Z4156,(R u16 (R u10 Z577 10) 16),(R u16 (R u10 Z577 10) 16)⟩,⟨(R u21 Z1467 21),(R Z4757 u8 8),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u16 Z2444 16),(R Z5413 u56 56),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3294,(R Z6723 u104 104),Z3294,Z3294⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4292,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u94 Z1647 94),(R (R Z4834 u8 8) u56 56),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z5616 u36 36),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3475,(R Z6898 u71 71),Z3475,Z3475⟩⟩,⟨⟨(R Z1040 u116 116),Z4470,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z5069 u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R u57 Z2924 57),Z5954,(R u57 Z2924 57),(R u57 Z2924 57)⟩,⟨Z3742,(R Z7115 u71 71),Z3742,Z3742⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3750,(R Z7140 u71 71),(R u1 Z10 1)⟩,⟨(R u21 Z1051 21),Z4486,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u57 Z2076 57),(R Z5078 u36 36),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2933 121),Z5984,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z247,(R Z4016 u8 8),Z7554,Z247⟩,⟨Z1245,Z4624,Z1245,Z1245⟩,⟨(R u101 Z2304 101),(R Z5212 u36 36),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3158,Z6286,Z3158,Z3158⟩⟩,⟨⟨Z621,Z4168,Z621,Z621⟩,⟨(R Z1499 u85 85),(R Z4763 u8 8),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u16 Z2455 16),(R Z5421 u36 36),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3299,Z6730,Z3299,Z3299⟩⟩,⟨⟨(R Z878 u85 85),Z4304,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z4845 u8 8) u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2740 101),(R Z5698 u56 56),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3512,Z6923,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3824,(R Z7171 u71 71),(R u65 Z32 65)⟩,⟨Z1114,Z4528,Z1114,Z1114⟩,⟨Z2170,Z5101,Z2170,Z2170⟩,⟨(R u57 Z2949 57),Z6047,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z391,Z4052,(R Z7664 u104 104),Z391⟩,⟨(R Z1329 u30 30),Z4664,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2348,Z5301,Z2348,Z2348⟩,⟨(R u94 Z3197 94),Z6481,(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨(R u10 Z676 10),Z4202,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u94 Z1543 94),(R Z4782 u8 8),(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R u52 (R u34 Z2544 34) 52),Z5474,(R u52 (R u34 Z2544 34) 52),(R u52 (R u34 Z2544 34) 52)⟩,⟨Z3316,Z6776,Z3316,Z3316⟩⟩,⟨⟨Z924,Z4350,Z924,Z924⟩,⟨Z1817,(R (R Z4867 u8 8) u36 36),Z1817,Z1817⟩,⟨Z2795,(R (R Z5757 u36 36) u56 56),Z2795,Z2795⟩,⟨Z3572,(R Z6974 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R Z7362 u104 104),(R u65 Z117 65)⟩,⟨(R u21 Z1160 21),(R Z4560 u36 36),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u108 Z2253 108),(R Z5148 u36 36),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2982 121),Z6091,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u10 Z472 10),Z4092,(R Z7775 u104 104),(R u10 Z472 10)⟩,⟨(R u91 Z1388 91),Z4700,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2382,Z5333,Z2382,Z2382⟩,⟨Z3240,(R Z6605 u104 104),Z3240,Z3240⟩⟩,⟨⟨(R u16 Z731 16),(R Z4238 u56 56),(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u27 Z1565 27),(R Z4800 u8 8),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2594,(R Z5505 u56 56),Z2594,Z2594⟩,⟨Z3372,Z6850,Z3372,Z3372⟩⟩,⟨⟨(R u91 Z973 91),Z4410,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1898 101),(R Z4889 u8 8),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2832,(R (R Z5784 u36 36) u56 56),Z2832,Z2832⟩,⟨Z3633,Z7022,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z179,(R Z3982 u8 8),Z7507,Z179⟩,⟨Z1212,Z4592,Z1212,Z1212⟩,⟨(R u108 Z2269 108),Z5175,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3100 u116 116),(R Z6151 u71 71),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u91 Z546 91),Z4128,(R Z7815 u104 104),(R u91 Z546 91)⟩,⟨(R u91 Z1422 91),Z4732,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2429,(R Z5381 u36 36),Z2429,Z2429⟩,⟨Z3271,Z6664,Z3271,Z3271⟩⟩,⟨⟨(R u16 Z783 16),Z4270,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u16 Z1614 16),(R Z4818 u8 8),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u52 Z2651 52),(R (R Z5547 u36 36) u56 56),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3420,Z6877,Z3420,Z3420⟩⟩,⟨⟨Z1016,Z4448,Z1016,Z1016⟩,⟨(R u37 Z1971 37),Z4949,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2887,Z5850,Z2887,Z2887⟩,⟨Z3691,(R Z7086 u71 71),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3757,(R (R Z7146 u71 71) u104 104),(R u65 Z20 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z4498 u56 56),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u121 Z2102 121),Z5083,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2937 121),Z6006,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),(R Z4026 u8 8),Z7559,(R (R (R Z272 u2 2) u5 5) u38 38)⟩,⟨Z1249,(R Z4634 u56 56),Z1249,Z1249⟩,⟨(R u101 Z2313 101),Z5216,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3180 u30 30),Z6366,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R Z643 u5 5),Z4178,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u94 Z1530 94),(R Z4767 u8 8),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u108 Z2473 108),Z5451,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3304,(R Z6739 u71 71),Z3304,Z3304⟩⟩,⟨⟨Z898,Z4312,Z898,Z898⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u36 36),(R Z4852 u8 8),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u36 36),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u36 36)⟩,⟨Z2771,(R Z5716 u36 36),Z2771,Z2771⟩,⟨Z3524,Z6929,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3835,(R Z7312 u104 104),(R u65 Z64 65)⟩,⟨(R u94 Z1135 94),Z4536,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u108 Z2197 108),(R Z5111 u56 56),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2953 57),(R Z6069 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R (R Z403 u71 71) u80 80) u104 104),Z4060,Z7675,(R (R (R Z403 u71 71) u80 80) u104 104)⟩,⟨(R u27 Z1365 27),Z4672,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2354 u38 38),(R Z5309 u56 56),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3201,Z6489,Z3201,Z3201⟩⟩,⟨⟨(R u16 (R u10 Z684 10) 16),Z4212,(R u16 (R u10 Z684 10) 16),(R u16 (R u10 Z684 10) 16)⟩,⟨(R u94 Z1547 94),(R Z4787 u8 8),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u52 (R u34 Z2555 34) 52),Z5480,(R u52 (R u34 Z2555 34) 52),(R u52 (R u34 Z2555 34) 52)⟩,⟨Z3326,(R Z6798 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z930,Z4358,Z930,Z930⟩,⟨(R u37 Z1880 37),(R Z4875 u8 8),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2800,(R (R Z5770 u36 36) u56 56),Z2800,Z2800⟩,⟨Z3579,Z6980,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z141,Z3876,(R Z7372 u104 104),Z141⟩,⟨Z1181,(R Z4568 u36 36),Z1181,Z1181⟩,⟨(R u108 Z2257 108),(R (R Z5153 u36 36) u56 56),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6106 u71 71),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u10 (R Z481 u2 2) 10),Z4100,Z7786,(R u10 (R Z481 u2 2) 10)⟩,⟨(R u91 Z1392 91),Z4708,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2394,Z5338,Z2394,Z2394⟩,⟨Z3252,(R Z6610 u104 104),Z3252,Z3252⟩⟩,⟨⟨Z739,Z4246,Z739,Z739⟩,⟨(R u27 Z1572 27),(R Z4804 u8 8),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u52 Z2601 52),Z5510,(R u52 Z2601 52),(R u52 Z2601 52)⟩,⟨Z3378,Z6855,Z3378,Z3378⟩⟩,⟨⟨(R u91 Z982 91),Z4420,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1903 101),(R (R Z4898 u8 8) u56 56),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2839,(R Z5788 u36 36),Z2839,Z2839⟩,⟨Z3641,Z7028,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z184,(R Z3990 u8 8),(R Z7531 u104 104),Z184⟩,⟨(R (R Z1227 u8 8) u56 56),Z4600,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2273 108),Z5180,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 Z3112 57),(R Z6166 u71 71),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4140,Z7835,(R u91 Z555 91)⟩,⟨(R u91 Z1426 91),(R (R Z4747 u8 8) u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2433,(R Z5399 u56 56),Z2433,Z2433⟩,⟨Z3280,Z6684,Z3280,Z3280⟩⟩,⟨⟨(R u16 Z790 16),Z4278,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u16 Z1626 16),(R (R Z4822 u8 8) u56 56),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R (R u52 (R Z2672 u36 36) 52) u56 56),(R Z5568 u56 56),(R (R u52 (R Z2672 u36 36) 52) u56 56),(R (R u52 (R Z2672 u36 36) 52) u56 56)⟩,⟨Z3445,(R Z6885 u71 71),Z3445,Z3445⟩⟩,⟨⟨Z1027,(R Z4456 u56 56),Z1027,Z1027⟩,⟨(R u101 Z1995 101),(R Z5020 u36 36),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z5857 u56 56),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3716,(R Z7092 u71 71),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3810,(R (R Z7151 u71 71) u104 104),(R u65 Z24 65)⟩,⟨(R u21 Z1098 21),Z4512,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z2117,Z5088,Z2117,Z2117⟩,⟨(R u121 Z2941 121),(R Z6029 u71 71),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z296,(R (R Z4036 u8 8) u56 56),(R Z7652 u104 104),Z296⟩,⟨Z1254,Z4648,Z1254,Z1254⟩,⟨(R u101 Z2322 101),Z5228,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3184 u30 30),Z6380,(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨Z666,Z4186,Z666,Z666⟩,⟨(R u94 Z1535 94),(R Z4771 u8 8),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u121 Z2516 121),Z5462,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3308,(R Z6745 u71 71),Z3308,Z3308⟩⟩,⟨⟨(R Z908 u2 2),Z4326,(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z4857 u8 8),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R Z2778 u38 38),Z5737,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3546,Z6950,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3854,Z7318,(R u1 Z90 1)⟩,⟨(R u94 Z1139 94),Z4544,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u108 Z2203 108),(R Z5117 u36 36),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2974 121),Z6077,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4072,Z7680,(R u10 (R u1 Z408 1) 10)⟩,⟨(R u91 Z1379 91),(R Z4680 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2371,Z5318,Z2371,Z2371⟩,⟨Z3205,(R Z6572 u104 104),Z3205,Z3205⟩⟩,⟨⟨Z706,Z4220,Z706,Z706⟩,⟨(R u94 Z1551 94),(R Z4792 u8 8),(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2574,(R Z5490 u56 56),Z2574,Z2574⟩,⟨Z3337,Z6820,Z3337,Z3337⟩⟩,⟨⟨Z934,Z4368,Z934,Z934⟩,⟨(R u101 Z1890 101),(R Z4880 u8 8),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2804,(R Z5774 u36 36),Z2804,Z2804⟩,⟨Z3596,Z7006,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3882,Z7383,(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R (R Z1197 u71 71) u85 85),(R (R Z4576 u36 36) u56 56),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u108 Z2261 108),Z5159,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6134 u71 71),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z512,(R Z4108 u56 56),Z7796,Z512⟩,⟨(R u27 Z1396 27),(R Z4716 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2406,(R Z5359 u56 56),Z2406,Z2406⟩,⟨Z3260,(R Z6622 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z4254,(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨(R u91 Z1586 91),(R (R Z4809 u8 8) u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2632,(R Z5532 u36 36),Z2632,Z2632⟩,⟨Z3385,(R Z6861 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z1001,(R Z4432 u36 36),Z1001,Z1001⟩,⟨(R u101 Z1941 101),(R Z4902 u8 8),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2843,(R Z5811 u56 56),Z2843,Z2843⟩,⟨Z3651,Z7035,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z188,(R Z3998 u8 8),Z7537,Z188⟩,⟨Z1235,(R Z4608 u56 56),Z1235,Z1235⟩,⟨(R u37 Z2278 37),Z5184,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3132 121),Z6258,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z565,(R Z4150 u36 36),Z7848,Z565⟩,⟨(R u91 Z1430 91),(R Z4754 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2438,(R Z5404 u56 56),Z2438,Z2438⟩,⟨(R Z3290 u56 56),Z6717,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4286,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1641,(R Z4827 u8 8),Z1641,Z1641⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z5573 u56 56),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3470,(R (R Z6893 u71 71) u104 104),Z3470,Z3470⟩⟩,⟨⟨(R Z1037 u116 116),Z4464,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5065,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R (R Z2911 u104 104) u116 116),(R Z5871 u56 56),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩,⟨Z3724,(R (R Z7110 u71 71) u104 104),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3817,(R Z7162 u71 71),(R u65 Z28 65)⟩,⟨(R u21 Z1105 21),Z4520,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u34 (R u10 Z2137 10) 34),Z5095,(R u34 (R u10 Z2137 10) 34),(R u34 (R u10 Z2137 10) 34)⟩,⟨(R u121 Z2945 121),Z6038,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z4044 u8 8),Z7658,(R (R Z322 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4656,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2339,Z5292,Z2339,Z2339⟩,⟨(R u94 Z3193 94),(R Z6462 u104 104),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨Z671,Z4194,Z671,Z671⟩,⟨(R u94 Z1539 94),(R Z4777 u8 8),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u121 Z2529 121),(R Z5467 u36 36),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3312,Z6770,Z3312,Z3312⟩⟩,⟨⟨Z918,Z4340,Z918,Z918⟩,⟨Z1812,(R (R Z4863 u8 8) u36 36),Z1812,Z1812⟩,⟨Z2791,Z5750,Z2791,Z2791⟩,⟨Z3563,Z6956,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3861,Z7338,(R u1 Z101 1)⟩,⟨Z1148,Z4552,Z1148,Z1148⟩,⟨Z2222,Z5136,Z2222,Z2222⟩,⟨(R u121 Z2978 121),Z6082,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4084 u36 36),(R Z7770 u104 104),(R u65 Z450 65)⟩,⟨(R u91 Z1383 91),Z4688,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2378,Z5326,Z2378,Z2378⟩,⟨Z3233,Z6590,Z3233,Z3233⟩⟩,⟨⟨Z724,Z4228,Z724,Z724⟩,⟨(R u27 Z1558 27),(R Z4796 u8 8),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2590 u98 98) u116 116),Z5494,(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,⟨Z3352,Z6826,Z3352,Z3352⟩⟩,⟨⟨(R u27 Z945 27),Z4398,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1894 101),(R (R Z4885 u8 8) u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2824,(R (R Z5779 u36 36) u56 56),Z2824,Z2824⟩,⟨Z3616,(R Z7011 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z175,(R Z3974 u8 8),Z7396,Z175⟩,⟨Z1201,(R Z4584 u36 36),Z1201,Z1201⟩,⟨(R u108 Z2265 108),(R Z5168 u56 56),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R Z3075 u44 44),(R Z6146 u71 71),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u27 Z531 27),Z4116,(R Z7807 u104 104),(R u27 Z531 27)⟩,⟨(R u27 Z1401 27),Z4724,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2416,(R Z5376 u36 36),Z2416,Z2416⟩,⟨Z3265,(R Z6628 u104 104),Z3265,Z3265⟩⟩,⟨⟨(R Z776 u71 71),Z4262,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u91 Z1596 91),(R Z4813 u8 8),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2644 u116 116),(R Z5542 u36 36),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3412,Z6872,Z3412,Z3412⟩⟩,⟨⟨(R u52 Z1007 52),Z4440,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R u37 Z1961 37),(R Z4917 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2855,Z5841,Z2855,Z2855⟩,⟨Z3666,(R Z7062 u71 71),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z192,(R Z4006 u8 8),(R Z7543 u104 104),Z192⟩,⟨Z1241,Z4616,Z1241,Z1241⟩,⟨(R u37 Z2291 37),Z5191,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3142 121),Z6270,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4160,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1470 u30 30),(R (R Z4758 u8 8) u36 36),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u16 Z2445 16),(R Z5414 u56 56),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3295,Z6725,Z3295,Z3295⟩⟩,⟨⟨Z830,Z4294,Z830,Z830⟩,⟨Z1650,(R Z4838 u8 8),Z1650,Z1650⟩,⟨(R u101 Z2729 101),(R (R Z5668 u36 36) u56 56),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3489,(R Z6899 u71 71),Z3489,Z3489⟩⟩,⟨⟨(R Z1041 u116 116),(R Z4474 u36 36),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z5072,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2929 57),(R Z5958 u71 71),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3743,(R Z7116 u71 71),Z3743,Z3743⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3752,(R Z7142 u71 71),(R u1 Z15 1)⟩,⟨(R u21 Z1053 21),Z4488,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u121 Z2093 121),Z5079,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2934 121),Z5993,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R Z4020 u8 8),Z7555,(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨Z1246,Z4626,Z1246,Z1246⟩,⟨(R u101 Z2307 101),Z5213,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3161,Z6290,Z3161,Z3161⟩⟩,⟨⟨(R Z639 u5 5),Z4170,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u94 Z1527 94),(R (R Z4764 u8 8) u56 56),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u108 Z2462 108),Z5429,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3300,(R Z6732 u71 71),Z3300,Z3300⟩⟩,⟨⟨Z883,Z4306,Z883,Z883⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R Z4846 u8 8),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨Z2753,(R Z5702 u56 56),Z2753,Z2753⟩,⟨Z3517,(R Z6924 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3825,(R Z7172 u71 71),(R u65 Z33 65)⟩,⟨(R u94 Z1132 94),Z4530,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2188,(R Z5105 u36 36),Z2188,Z2188⟩,⟨(R u57 Z2950 57),Z6054,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z400 u71 71) u80 80),Z4054,(R Z7665 u104 104),(R (R Z400 u71 71) u80 80)⟩,⟨(R u94 Z1344 94),Z4666,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R Z2350 u38 38),Z5302,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3198,Z6482,Z3198,Z3198⟩⟩,⟨⟨(R u10 Z678 10),Z4206,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u94 Z1544 94),(R Z4783 u8 8),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u34 Z2547 34),(R Z5477 u56 56),(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨Z3317,Z6777,Z3317,Z3317⟩⟩,⟨⟨Z925,Z4352,Z925,Z925⟩,⟨(R u108 Z1853 108),(R Z4869 u8 8),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2796,(R Z5759 u36 36),Z2796,Z2796⟩,⟨Z3574,Z6976,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,Z7364,(R u65 Z118 65)⟩,⟨(R u21 Z1162 21),(R Z4562 u36 36),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u108 Z2254 108),(R Z5150 u36 36),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z2998,Z6094,Z2998,Z2998⟩⟩,⟨⟨(R u10 Z475 10),Z4094,Z7782,(R u10 Z475 10)⟩,⟨(R u91 Z1389 91),Z4702,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2388,Z5334,Z2388,Z2388⟩,⟨Z3245,(R Z6606 u104 104),Z3245,Z3245⟩⟩,⟨⟨(R u16 Z732 16),(R Z4240 u56 56),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u27 Z1566 27),(R Z4801 u8 8),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2595 52),Z5506,(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3373,Z6851,Z3373,Z3373⟩⟩,⟨⟨(R u91 Z977 91),Z4412,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1899 101),(R (R Z4890 u8 8) u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2834,(R (R Z5785 u36 36) u56 56),Z2834,Z2834⟩,⟨Z3635,Z7024,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z180,(R Z3984 u8 8),Z7509,Z180⟩,⟨(R (R Z1224 u8 8) u56 56),Z4594,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2270 108),Z5177,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3105,(R Z6152 u71 71),Z3105,Z3105⟩⟩,⟨⟨(R u91 Z548 91),Z4130,(R Z7816 u104 104),(R u91 Z548 91)⟩,⟨(R u91 Z1423 91),(R Z4733 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2430,Z5383,Z2430,Z2430⟩,⟨Z3274,Z6670,Z3274,Z3274⟩⟩,⟨⟨(R u16 Z784 16),Z4272,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u16 Z1616 16),(R Z4819 u8 8),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u52 Z2656 52),(R Z5548 u36 36),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3425,Z6881,Z3425,Z3425⟩⟩,⟨⟨Z1018,Z4450,Z1018,Z1018⟩,⟨(R u37 Z1972 37),Z4951,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2889,Z5851,Z2889,Z2889⟩,⟨Z3692,(R (R Z7087 u71 71) u104 104),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R (R Z7147 u71 71) u104 104),(R u65 Z21 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4502,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u121 Z2106 121),(R Z5084 u56 56),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2938 121),Z6017,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z287,(R Z4028 u8 8),Z7560,Z287⟩,⟨Z1250,Z4640,Z1250,Z1250⟩,⟨(R u101 Z2316 101),(R Z5218 u56 56),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3181 u30 30),(R Z6370 u104 104),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z647,Z4180,Z647,Z647⟩,⟨(R u94 Z1531 94),(R Z4768 u8 8),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R (R Z2485 u80 80) u104 104),Z5453,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3305,(R (R Z6740 u71 71) u104 104),Z3305,Z3305⟩⟩,⟨⟨Z901,Z4314,Z901,Z901⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R Z4853 u8 8),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z5734 u56 56),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3525,Z6930,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3837,Z7314,(R u65 Z67 65)⟩,⟨(R u94 Z1136 94),(R Z4538 u56 56),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u108 Z2198 108),Z5112,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2954 57),(R Z6070 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R (R Z404 u71 71) u80 80) u104 104),Z4062,Z7676,(R (R (R Z404 u71 71) u80 80) u104 104)⟩,⟨(R u27 Z1372 27),Z4674,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2355 u38 38),Z5313,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u94 Z3202 94),Z6490,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R u16 Z686 16),(R Z4214 u36 36),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u94 Z1548 94),(R (R Z4789 u8 8) u36 36),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R u52 (R u34 Z2557 34) 52),Z5481,(R u52 (R u34 Z2557 34) 52),(R u52 (R u34 Z2557 34) 52)⟩,⟨Z3327,Z6800,Z3327,Z3327⟩⟩,⟨⟨Z931,Z4360,Z931,Z931⟩,⟨(R u37 Z1885 37),(R Z4876 u8 8),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2801,(R Z5771 u36 36),Z2801,Z2801⟩,⟨Z3589,Z6981,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3879,(R Z7374 u104 104),(R (R Z162 u2 2) u8 8)⟩,⟨Z1183,(R Z4570 u36 36),Z1183,Z1183⟩,⟨(R u108 Z2258 108),(R Z5154 u36 36),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6114 u71 71),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u10 (R Z483 u2 2) 10),Z4102,Z7789,(R u10 (R Z483 u2 2) 10)⟩,⟨(R u91 Z1393 91),(R Z4710 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2398,Z5339,Z2398,Z2398⟩,⟨Z3257,(R Z6612 u104 104),Z3257,Z3257⟩⟩,⟨⟨Z763,Z4248,Z763,Z763⟩,⟨(R u91 Z1580 91),(R Z4805 u8 8),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2604 52),(R Z5511 u36 36),(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3380,(R Z6857 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z985,Z4426,Z985,Z985⟩,⟨(R u101 Z1904 101),(R (R Z4899 u8 8) u56 56),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2840,Z5796,Z2840,Z2840⟩,⟨Z3642,Z7029,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z185,(R Z3992 u8 8),Z7533,Z185⟩,⟨Z1232,Z4602,Z1232,Z1232⟩,⟨(R u108 Z2274 108),Z5181,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z3116 57),(R Z6168 u71 71),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4144,Z7836,(R u91 Z557 91)⟩,⟨(R u91 Z1427 91),(R Z4751 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2434,Z5400,Z2434,Z2434⟩,⟨Z3283,Z6688,Z3283,Z3283⟩⟩,⟨⟨(R u16 Z793 16),Z4280,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1628 u30 30),(R Z4823 u8 8),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R (R u52 (R Z2673 u36 36) 52) u56 56),Z5569,(R (R u52 (R Z2673 u36 36) 52) u56 56),(R (R u52 (R Z2673 u36 36) 52) u56 56)⟩,⟨Z3446,(R Z6887 u71 71),Z3446,Z3446⟩⟩,⟨⟨Z1029,Z4458,Z1029,Z1029⟩,⟨(R u101 Z1996 101),(R Z5038 u56 56),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z5863 u56 56),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩,⟨Z3718,(R Z7093 u71 71),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,(R Z7158 u71 71),(R u65 Z25 65)⟩,⟨(R u21 Z1099 21),(R Z4514 u36 36),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u34 Z2122 34),Z5090,(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R u121 Z2942 121),(R Z6030 u71 71),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z297,(R Z4038 u8 8),Z7654,Z297⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4650,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2325,Z5251,Z2325,Z2325⟩,⟨Z3187,Z6384,Z3187,Z3187⟩⟩,⟨⟨Z668,Z4188,Z668,Z668⟩,⟨(R u94 Z1536 94),(R Z4773 u8 8),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u121 Z2519 121),Z5463,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3309,(R Z6746 u71 71),Z3309,Z3309⟩⟩,⟨⟨Z910,Z4328,Z910,Z910⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z4858 u8 8),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2781,(R Z5747 u56 56),Z2781,Z2781⟩,⟨Z3547,(R Z6951 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3858,Z7334,(R u1 Z92 1)⟩,⟨Z1140,Z4546,Z1140,Z1140⟩,⟨(R u108 Z2205 108),Z5131,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2975 121),Z6078,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4078,Z7681,(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1380 91),Z4682,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2374,Z5320,Z2374,Z2374⟩,⟨Z3211,Z6578,Z3211,Z3211⟩⟩,⟨⟨(R u94 Z707 94),Z4222,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1552 94),(R Z4793 u8 8),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2585,Z5491,Z2585,Z2585⟩,⟨Z3339,(R Z6821 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z935,Z4378,Z935,Z935⟩,⟨(R u101 Z1891 101),(R Z4882 u8 8),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2805,(R (R Z5775 u36 36) u56 56),Z2805,Z2805⟩,⟨Z3613,Z7007,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z172,Z3883,Z7385,Z172⟩,⟨(R (R Z1198 u71 71) u85 85),(R Z4578 u36 36),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u108 Z2262 108),(R Z5161 u56 56),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6136 u71 71),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4110,(R Z7803 u104 104),(R u27 Z518 27)⟩,⟨(R u27 Z1398 27),(R Z4718 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2407,Z5366,Z2407,Z2407⟩,⟨Z3262,(R Z6624 u104 104),Z3262,Z3262⟩⟩,⟨⟨(R Z773 u80 80),Z4256,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1590 91),(R Z4810 u8 8),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2639,Z5533,Z2639,Z2639⟩,⟨Z3386,(R Z6862 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u52 Z1002 52),Z4434,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R (R Z1957 u98 98) u104 104),(R Z4903 u8 8),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2850,(R Z5812 u56 56),Z2850,Z2850⟩,⟨Z3661,(R Z7054 u71 71),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z189,(R Z4000 u8 8),Z7538,Z189⟩,⟨Z1236,Z4610,Z1236,Z1236⟩,⟨(R u37 Z2285 37),(R Z5187 u56 56),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3136 121),Z6260,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u16 (R u10 Z566 10) 16),(R Z4152 u36 36),(R u16 (R u10 Z566 10) 16),(R u16 (R u10 Z566 10) 16)⟩,⟨Z1446,(R Z4755 u8 8),Z1446,Z1446⟩,⟨(R u16 Z2439 16),(R Z5408 u56 56),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3291,Z6719,Z3291,Z3291⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4288,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u94 Z1643 94),(R (R Z4828 u8 8) u36 36),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z5584,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3471,(R Z6895 u71 71),Z3471,Z3471⟩⟩,⟨⟨(R Z1038 u116 116),Z4466,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z5066,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2915 57),Z5907,(R u57 Z2915 57),(R u57 Z2915 57)⟩,⟨Z3735,(R Z7112 u71 71),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3818,(R Z7164 u71 71),(R u65 Z29 65)⟩,⟨Z1107,Z4522,Z1107,Z1107⟩,⟨(R u108 Z2144 108),(R Z5098 u56 56),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2946,Z6040,Z2946,Z2946⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z4046 u8 8),Z7659,(R (R Z323 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4658 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2341,(R Z5294 u56 56),Z2341,Z2341⟩,⟨(R u94 Z3194 94),Z6470,(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨(R u16 (R u10 Z672 10) 16),Z4196,(R u16 (R u10 Z672 10) 16),(R u16 (R u10 Z672 10) 16)⟩,⟨(R u94 Z1540 94),(R Z4778 u8 8),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u121 Z2532 121),(R Z5471 u36 36),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3313,(R Z6771 u104 104),Z3313,Z3313⟩⟩,⟨⟨Z920,Z4342,Z920,Z920⟩,⟨Z1813,(R (R (R Z4864 u8 8) u36 36) u56 56),Z1813,Z1813⟩,⟨Z2792,Z5751,Z2792,Z2792⟩,⟨Z3564,Z6957,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3862,Z7340,(R u1 Z103 1)⟩,⟨(R u21 Z1151 21),(R Z4554 u36 36),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u108 Z2250 108),Z5137,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2979 121),Z6084,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z455 u74 74),Z4086,(R Z7771 u104 104),(R Z455 u74 74)⟩,⟨(R u91 Z1384 91),Z4690,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2379,Z5327,Z2379,Z2379⟩,⟨Z3234,Z6594,Z3234,Z3234⟩⟩,⟨⟨(R u16 Z726 16),Z4230,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u27 Z1559 27),(R Z4797 u8 8),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2591 u98 98) u116 116),Z5496,(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,⟨Z3353,Z6827,Z3353,Z3353⟩⟩,⟨⟨(R u27 Z954 27),Z4402,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1895 101),(R Z4886 u8 8),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2827 u56 56),(R Z5780 u36 36),(R Z2827 u56 56),(R Z2827 u56 56)⟩,⟨Z3619,(R Z7013 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z176,(R Z3976 u8 8),Z7503,Z176⟩,⟨Z1202,(R Z4586 u36 36),Z1202,Z1202⟩,⟨(R u108 Z2266 108),Z5171,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u108 Z3090 108),(R Z6148 u71 71),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z534,Z4118,(R Z7809 u104 104),Z534⟩,⟨(R u27 Z1403 27),Z4726,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2418,(R Z5377 u36 36),Z2418,Z2418⟩,⟨Z3267,Z6654,Z3267,Z3267⟩⟩,⟨⟨(R u16 Z778 16),Z4264,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u91 Z1597 91),(R Z4814 u8 8),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2645 u116 116),(R Z5544 u36 36),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3413,Z6873,Z3413,Z3413⟩⟩,⟨⟨(R u52 Z1008 52),Z4442,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u37 Z1962 37),Z4938,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2856,(R Z5847 u56 56),Z2856,Z2856⟩,⟨Z3670,(R Z7065 u71 71),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z193,(R Z4008 u8 8),(R Z7544 u104 104),Z193⟩,⟨Z1242,Z4618,Z1242,Z1242⟩,⟨(R u37 Z2294 37),Z5193,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3143 121),Z6274,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4162,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u94 Z1476 94),(R Z4759 u8 8),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2449,Z5415,Z2449,Z2449⟩,⟨Z3296,Z6726,Z3296,Z3296⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4298 u56 56),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1657 u80 80),(R Z4840 u8 8),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u101 Z2732 101),(R Z5671 u36 36),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3491,(R Z6900 u71 71),Z3491,Z3491⟩⟩,⟨⟨(R u21 Z1043 21),(R Z4476 u36 36),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u57 Z2067 57),Z5073,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2930 121),Z5966,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3745,(R Z7117 u71 71),Z3745,Z3745⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33),Z3754,(R Z7143 u71 71),(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4490,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u121 Z2096 121),Z5081,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2935 121),(R Z5998 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R Z4022 u8 8),Z7556,(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,⟨Z1247,Z4628,Z1247,Z1247⟩,⟨(R u101 Z2310 101),Z5214,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3172,Z6354,Z3172,Z3172⟩⟩,⟨⟨(R Z640 u5 5),(R Z4174 u56 56),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u94 Z1528 94),(R Z4765 u8 8),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2464,Z5445,Z2464,Z2464⟩,⟨Z3301,(R Z6734 u71 71),Z3301,Z3301⟩⟩,⟨⟨Z894,Z4308,Z894,Z894⟩,⟨(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R Z4847 u8 8),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨Z2760,(R Z5703 u56 56),Z2760,Z2760⟩,⟨Z3519,Z6926,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,Z7308,(R u65 Z34 65)⟩,⟨Z1133,Z4532,Z1133,Z1133⟩,⟨(R Z2193 u44 44),Z5108,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2951 57),Z6066,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R (R Z401 u71 71) u80 80) u104 104),Z4056,(R Z7666 u104 104),(R (R (R Z401 u71 71) u80 80) u104 104)⟩,⟨(R u94 Z1351 94),Z4668,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R Z2351 u38 38),(R Z5307 u56 56),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u94 Z3199 94),Z6483,(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨Z680,Z4208,Z680,Z680⟩,⟨(R u94 Z1545 94),(R Z4784 u8 8),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u52 (R u34 Z2553 34) 52),Z5478,(R u52 (R u34 Z2553 34) 52),(R u52 (R u34 Z2553 34) 52)⟩,⟨Z3319,Z6794,Z3319,Z3319⟩⟩,⟨⟨Z927,(R Z4354 u56 56),Z927,Z927⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R Z4873 u8 8),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨Z2797,(R Z5760 u36 36),Z2797,Z2797⟩,⟨Z3575,Z6977,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3874,Z7369,(R u65 Z129 65)⟩,⟨(R u21 Z1164 21),(R Z4564 u36 36),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u108 Z2255 108),(R Z5151 u36 36),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6098,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u10 Z478 10),Z4096,Z7784,(R u10 Z478 10)⟩,⟨(R u91 Z1390 91),Z4704,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2389,Z5335,Z2389,Z2389⟩,⟨Z3246,(R Z6607 u104 104),Z3246,Z3246⟩⟩,⟨⟨(R u16 Z733 16),Z4242,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u27 Z1570 27),(R Z4802 u8 8),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2597 52),Z5507,(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3375,Z6853,Z3375,Z3375⟩⟩,⟨⟨(R u91 Z979 91),Z4414,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1901 101),(R Z4891 u8 8),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2837,(R Z5786 u36 36),Z2837,Z2837⟩,⟨Z3637,Z7025,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z181,(R Z3986 u8 8),Z7510,Z181⟩,⟨(R (R Z1225 u8 8) u56 56),Z4596,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2271 108),Z5178,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 Z3106 57),(R Z6158 u71 71),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4134,(R Z7817 u104 104),(R u91 Z550 91)⟩,⟨(R u91 Z1424 91),(R (R Z4741 u8 8) u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2431,(R Z5386 u56 56),Z2431,Z2431⟩,⟨Z3276,Z6672,Z3276,Z3276⟩⟩,⟨⟨(R u16 Z787 16),(R Z4274 u36 36),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u16 Z1623 16),(R Z4820 u8 8),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u52 Z2662 52),(R Z5549 u36 36),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3441,Z6882,Z3441,Z3441⟩⟩,⟨⟨Z1021,Z4452,Z1021,Z1021⟩,⟨(R u37 Z1973 37),Z4960,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2894,Z5852,Z2894,Z2894⟩,⟨Z3694,(R Z7089 u71 71),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3786,(R (R Z7149 u71 71) u104 104),(R u65 Z22 65)⟩,⟨Z1095,Z4504,Z1095,Z1095⟩,⟨(R u121 Z2109 121),Z5085,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2939 121),Z6018,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z294,(R Z4032 u8 8),Z7564,Z294⟩,⟨Z1251,Z4642,Z1251,Z1251⟩,⟨(R u101 Z2317 101),Z5219,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3182 u30 30),(R Z6372 u104 104),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨Z657,Z4182,Z657,Z657⟩,⟨(R u94 Z1532 94),(R Z4769 u8 8),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2488,Z5457,Z2488,Z2488⟩,⟨Z3306,(R Z6742 u71 71),Z3306,Z3306⟩⟩,⟨⟨(R Z906 u2 2),Z4316,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨Z1765,(R (R Z4855 u8 8) u56 56),Z1765,Z1765⟩,⟨(R (R Z2776 u38 38) u56 56),Z5735,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3539,Z6931,Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z88,Z3840,Z7315,Z88⟩,⟨Z1137,(R Z4540 u56 56),Z1137,Z1137⟩,⟨(R u108 Z2200 108),Z5113,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 Z2956 57),(R Z6071 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4066,Z7677,(R (R Z405 u80 80) u104 104)⟩,⟨(R u27 Z1377 27),Z4676,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2367,Z5315,Z2367,Z2367⟩,⟨(R u94 Z3203 94),Z6491,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨(R u10 Z689 10),(R Z4216 u36 36),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u94 Z1549 94),(R Z4790 u8 8),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u34 Z2558 34),Z5485,(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3331,Z6803,Z3331,Z3331⟩⟩,⟨⟨Z932,Z4364,Z932,Z932⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R Z4877 u8 8),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨Z2802,(R Z5772 u36 36),Z2802,Z2802⟩,⟨Z3591,(R Z7001 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3880,(R Z7375 u104 104),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R (R Z1195 u71 71) u85 85),(R Z4572 u36 36),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u108 Z2259 108),(R Z5155 u36 36),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6122 u71 71),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u10 (R Z484 u2 2) 10),Z4104,Z7790,(R u10 (R Z484 u2 2) 10)⟩,⟨Z1394,(R Z4712 u56 56),Z1394,Z1394⟩,⟨Z2401,Z5341,Z2401,Z2401⟩,⟨Z3258,(R Z6618 u104 104),Z3258,Z3258⟩⟩,⟨⟨Z766,Z4250,Z766,Z766⟩,⟨(R u91 Z1584 91),(R Z4806 u8 8),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2606,(R Z5528 u56 56),Z2606,Z2606⟩,⟨Z3382,(R Z6858 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z989,Z4428,Z989,Z989⟩,⟨(R u101 Z1939 101),(R (R Z4900 u8 8) u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2841,(R Z5798 u56 56),Z2841,Z2841⟩,⟨Z3645,Z7030,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z186,(R Z3994 u8 8),Z7534,Z186⟩,⟨Z1233,Z4604,Z1233,Z1233⟩,⟨(R u108 Z2275 108),Z5182,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z3117 57),Z6238,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4146,Z7840,(R u91 Z558 91)⟩,⟨(R u91 Z1428 91),(R Z4752 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2435,Z5401,Z2435,Z2435⟩,⟨(R Z3285 u56 56),Z6706,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨(R u16 Z796 16),Z4282,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u94 Z1634 94),(R Z4824 u8 8),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2700,Z5570,Z2700,Z2700⟩,⟨Z3449,(R Z6889 u71 71),Z3449,Z3449⟩⟩,⟨⟨Z1032,Z4460,Z1032,Z1032⟩,⟨(R u101 Z1998 101),Z5058,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2909 u104 104),(R Z5869 u56 56),(R Z2909 u104 104),(R Z2909 u104 104)⟩,⟨Z3719,(R Z7094 u71 71),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3813,(R Z7160 u71 71),(R u65 Z26 65)⟩,⟨(R u21 Z1101 21),(R Z4516 u36 36),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u34 (R u10 Z2126 10) 34),(R Z5092 u36 36),(R u34 (R u10 Z2126 10) 34),(R u34 (R u10 Z2126 10) 34)⟩,⟨(R u121 Z2943 121),(R Z6031 u71 71),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z298,(R Z4040 u8 8),Z7655,Z298⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4652,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2329,(R Z5276 u36 36),Z2329,Z2329⟩,⟨(R u94 Z3188 94),Z6392,(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨Z669,Z4190,Z669,Z669⟩,⟨(R u94 Z1537 94),(R (R Z4774 u8 8) u36 36),(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R u121 Z2523 121),(R Z5465 u36 36),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3310,(R Z6747 u71 71),Z3310,Z3310⟩⟩,⟨⟨Z911,(R Z4332 u36 36),Z911,Z911⟩,⟨Z1799,(R (R Z4861 u8 8) u36 36),Z1799,Z1799⟩,⟨Z2784,(R Z5748 u56 56),Z2784,Z2784⟩,⟨Z3550,Z6953,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3859,(R Z7335 u104 104),(R u1 Z99 1)⟩,⟨(R u94 Z1141 94),Z4548,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2207,(R Z5134 u56 56),Z2207,Z2207⟩,⟨(R u121 Z2976 121),Z6079,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4080,Z7685,(R u65 Z443 65)⟩,⟨(R u91 Z1381 91),Z4684,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2376,Z5321,Z2376,Z2376⟩,⟨Z3219,Z6580,Z3219,Z3219⟩⟩,⟨⟨(R u94 Z717 94),Z4224,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1553,(R Z4794 u8 8),Z1553,Z1553⟩,⟨(R (R Z2588 u98 98) u116 116),Z5492,(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3341,Z6823,Z3341,Z3341⟩⟩,⟨⟨Z936,Z4380,Z936,Z936⟩,⟨(R u101 Z1892 101),(R Z4883 u8 8),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2806,(R Z5776 u36 36),Z2806,Z2806⟩,⟨Z3614,Z7008,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z173,Z3885,Z7387,Z173⟩,⟨(R Z1199 u71 71),(R Z4580 u36 36),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u108 Z2263 108),Z5163,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3052,(R (R Z6138 u71 71) u104 104),Z3052,Z3052⟩⟩,⟨⟨(R u27 Z522 27),Z4112,(R Z7805 u104 104),(R u27 Z522 27)⟩,⟨(R u27 Z1399 27),(R Z4720 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2411,Z5370,Z2411,Z2411⟩,⟨Z3263,(R Z6626 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z4258,(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R u91 Z1591 91),(R Z4811 u8 8),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2641 u116 116),Z5535,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3388,Z6869,Z3388,Z3388⟩⟩,⟨⟨Z1003,Z4436,Z1003,Z1003⟩,⟨(R u37 Z1959 37),Z4906,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2853,(R Z5819 u56 56),Z2853,Z2853⟩,⟨Z3663,(R Z7056 u71 71),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z190,(R Z4002 u8 8),(R Z7540 u104 104),Z190⟩,⟨Z1237,Z4612,Z1237,Z1237⟩,⟨(R u37 Z2287 37),(R Z5188 u56 56),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z3137 121),(R Z6262 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u16 (R u10 Z576 10) 16),Z4154,(R u16 (R u10 Z576 10) 16),(R u16 (R u10 Z576 10) 16)⟩,⟨Z1447,(R Z4756 u8 8),Z1447,Z1447⟩,⟨Z2443,(R Z5412 u56 56),Z2443,Z2443⟩,⟨Z3292,Z6722,Z3292,Z3292⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4290,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u94 Z1645 94),(R Z4831 u8 8),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z5585,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3472,(R Z6896 u71 71),Z3472,Z3472⟩⟩,⟨⟨(R Z1039 u116 116),Z4468,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5067,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2917 57),Z5943,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3737,(R Z7113 u71 71),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3820,(R Z7165 u71 71),(R u65 Z30 65)⟩,⟨Z1108,Z4524,Z1108,Z1108⟩,⟨(R u108 Z2155 108),Z5099,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2947 57),Z6045,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4048 u8 8),(R Z7661 u104 104),(R (R Z324 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4660 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2342,(R Z5299 u56 56),Z2342,Z2342⟩,⟨Z3195,Z6472,Z3195,Z3195⟩⟩,⟨⟨(R u16 Z673 16),Z4198,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u94 Z1541 94),(R (R Z4780 u8 8) u56 56),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2537,(R Z5472 u36 36),Z2537,Z2537⟩,⟨Z3314,Z6773,Z3314,Z3314⟩⟩,⟨⟨Z922,Z4346,Z922,Z922⟩,⟨Z1814,(R (R Z4865 u8 8) u36 36),Z1814,Z1814⟩,⟨Z2793,Z5752,Z2793,Z2793⟩,⟨Z3566,Z6958,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3864,Z7341,(R u1 Z104 1)⟩,⟨(R u21 Z1152 21),(R Z4556 u36 36),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u108 Z2251 108),Z5141,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2980 121),Z6089,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u10 Z460 10),Z4088,(R Z7773 u104 104),(R u10 Z460 10)⟩,⟨(R u91 Z1385 91),Z4692,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2380,(R Z5330 u36 36),Z2380,Z2380⟩,⟨Z3237,Z6598,Z3237,Z3237⟩⟩,⟨⟨(R u16 Z728 16),Z4232,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u27 Z1560 27),(R Z4798 u8 8),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2592 u98 98),(R Z5503 u56 56),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3355,Z6828,Z3355,Z3355⟩⟩,⟨⟨(R u91 Z967 91),(R Z4406 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1896 101),(R Z4887 u8 8),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2829 u56 56),(R Z5782 u36 36),(R Z2829 u56 56),(R Z2829 u56 56)⟩,⟨Z3620,(R Z7014 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z177,(R Z3978 u8 8),(R Z7504 u104 104),Z177⟩,⟨Z1203,(R Z4588 u36 36),Z1203,Z1203⟩,⟨(R u108 Z2267 108),Z5172,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u108 Z3094 108),(R Z6149 u71 71),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u91 Z541 91),Z4120,(R Z7810 u104 104),(R u91 Z541 91)⟩,⟨(R u27 Z1404 27),Z4728,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2420,(R (R Z5378 u36 36) u56 56),Z2420,Z2420⟩,⟨Z3268,Z6656,Z3268,Z3268⟩⟩,⟨⟨(R u16 Z780 16),Z4266,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u91 Z1598 91),(R Z4815 u8 8),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2646,(R Z5545 u36 36),Z2646,Z2646⟩,⟨Z3415,Z6875,Z3415,Z3415⟩⟩,⟨⟨(R u52 Z1009 52),Z4444,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u37 Z1969 37),Z4941,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2857,(R Z5848 u56 56),Z2857,Z2857⟩,⟨Z3689,(R Z7066 u71 71),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4010 u8 8) u36 36),(R Z7545 u104 104),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1243,Z4620,Z1243,Z1243⟩,⟨(R u37 Z2296 37),Z5194,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3144 121),Z6276,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4164,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u94 Z1477 94),(R Z4761 u8 8),(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨(R u16 Z2450 16),Z5417,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3297,Z6728,Z3297,Z3297⟩⟩,⟨⟨(R u65 Z859 65),(R Z4300 u56 56),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z4842 u8 8),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2734 101),(R Z5676 u56 56),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3495,Z6918,Z3495,Z3495⟩⟩,⟨⟨(R u21 Z1044 21),Z4482,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u57 Z2070 57),Z5074,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2931 121),Z5974,(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z3746,(R (R Z7137 u71 71) u104 104),Z3746,Z3746⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37390 ok37390)
