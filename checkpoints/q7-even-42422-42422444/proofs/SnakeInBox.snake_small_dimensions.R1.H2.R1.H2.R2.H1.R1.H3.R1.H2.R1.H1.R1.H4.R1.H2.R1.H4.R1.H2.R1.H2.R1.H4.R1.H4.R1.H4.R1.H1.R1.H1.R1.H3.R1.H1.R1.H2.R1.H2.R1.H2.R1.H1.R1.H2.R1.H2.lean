import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s42209 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195205) (lf 90117) (lf 90117)) (node (lf 1302679) (lf 1117012564556595224) (lf 1302679) (lf 1302679)) (node (lf 35738356244527) (lf 900822184887844922) (lf 35738356244527) (lf 35738356244527)) (node (lf 120410617757850) (lf 7674755336560062316552) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 10268778629) (lf 94567328645164) (lf 10268778629) (lf 10268778629)) (node (lf 56628540203047) (lf 136353132675100) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111747322053) (lf 1053967664244621376) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407143297191) (lf 7453160227091591118868) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879456909) (lf 136352864723016) (lf 11879456909) (lf 11879456909)) (node (lf 97318390243469) (lf 8855419034664868462636) (lf 97318390243469) (lf 97318390243469)) (node (lf 129206375243971) (lf 1117024662674341964) (lf 129206375243971) (lf 129206375243971)) (node (lf 140203773452463) (lf 828750302701420570) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13745439023113) (lf 6862999526919656341528) (lf 13745439023113) (lf 13745439023113)) (node (lf 3557064724) (lf 8634112153373526245428) (lf 3557064724) (lf 3557064724)) (node (lf 123709085573321) (lf 5682227753418909384712) (lf 123709085573321) (lf 123709085573321)) (node (lf 3350935) (lf 8781505954281794551846) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204359) (lf 3342673) (lf 1204359) (lf 1204359)) (node (lf 123705863954585) (lf 1117021360649748504) (lf 123705863954585) (lf 123705863954585)) (node (lf 140200551866551) (lf 8412634134196832010298) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510215200) (lf 5903633720499123699724) (lf 6510215200) (lf 6510215200))) (node (node (lf 42334217707533) (lf 136351521865735) (lf 42334217707533) (lf 42334217707533)) (node (lf 1368229) (lf 136354475016220) (lf 1368229) (lf 1368229)) (node (lf 4899528771) (lf 8633995070778330677320) (lf 4899528771) (lf 4899528771)) (node (lf 16712081609) (lf 7231844334202947633172) (lf 16712081609) (lf 16712081609))) (node (node (lf 10403094675) (lf 136354072715354) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 8486322028001467220020) (lf 11879702695) (lf 11879702695)) (node (lf 43985633099844) (lf 1117021364676280404) (lf 43985633099844) (lf 43985633099844)) (node (lf 16174948529) (lf 8781505947684724785178) (lf 16174948529) (lf 16174948529))) (node (node (lf 101715094446217) (lf 8264961083723387158552) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015777091735) (lf 900819985864589366) (lf 105015777091735) (lf 105015777091735)) (node (lf 8855446076609906966672) (lf 7305577260705321746440) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3260687) (lf 891813893100847152) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483134469) (lf 819738704393715736) (lf 2483134469) (lf 2483134469)) (node (lf 11476983971) (lf 1080962874132037660) (lf 11476983971) (lf 11476983971)) (node (lf 4765294659) (lf 1117021362931449914) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 6051252709085342334988) (lf 15504007363) (lf 15504007363))) (node (node (lf 385055) (lf 136351924568071) (lf 385055) (lf 385055)) (node (lf 58827831861283) (lf 8043600165833586163756) (lf 58827831861283) (lf 58827831861283)) (node (lf 5436416071) (lf 9371927884122838220872) (lf 5436416071) (lf 5436416071)) (node (lf 130857656139978) (lf 5903651740395191353366) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 46732801122309) (lf 136355146186759) (lf 46732801122309) (lf 46732801122309)) (node (lf 11215908654132681342992) (lf 8043681235024925491252) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449747535) (lf 1144050659424714842) (lf 7449747535) (lf 7449747535)) (node (lf 8523800679) (lf 891813892027105312) (lf 8523800679) (lf 8523800679))) (node (node (lf 120407194820755) (lf 1116994972370288664) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416639157) (lf 9371846809433940754486) (lf 12416639157) (lf 12416639157)) (node (lf 1744981) (lf 828750301493461000) (lf 1744981) (lf 1744981)) (node (lf 3326235) (lf 909835988728627270) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1105927) (lf 9328656412) (lf 1105927) (lf 1105927)) (node (lf 11611185315) (lf 119852807749660) (lf 11611185315) (lf 11611185315)) (node (lf 46734412128323) (lf 1035944469373550656) (lf 46734412128323) (lf 46734412128323)) (node (lf 531485236082262086) (lf 855785093665898508) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 1695903) (lf 918844280247222279) (lf 1695903) (lf 1695903)) (node (lf 8633913991695749628042) (lf 8043681230626878980140) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027399305) (lf 9371999941716876279880) (lf 14027399305) (lf 14027399305)) (node (lf 110621361578709332299202606) (lf 6494019608349008805910) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 954862087250813060) (lf 1035911484024258584) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 3959873587) (lf 1117009267900710964) (lf 3959873587) (lf 3959873587)) (node (lf 62127843434573) (lf 1117019166726733924) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523792494) (lf 7231979450987862016036) (lf 8523792494) (lf 8523792494))) (node (node (lf 17594132365324) (lf 8855337958876459368472) (lf 17594132365324) (lf 17594132365324)) (node (lf 32438948806682) (lf 8412724203990356328502) (lf 32438948806682) (lf 32438948806682)) (node (lf 794649) (lf 7305676339897124077576) (lf 794649) (lf 794649)) (lf 3162411)))) (node (node (node (node (lf 155655) (lf 3162439) (lf 155655) (lf 155655)) (node (lf 53330676293663) (lf 8634085116382599184408) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738356211743) (lf 1035930175722225722) (lf 35738356211743) (lf 35738356211743)) (node (lf 17114603727) (lf 6051198665889813790732) (lf 17114603727) (lf 17114603727))) (node (node (lf 13490069641) (lf 136350984929287) (lf 13490069641) (lf 13490069641)) (node (lf 88859811120685952352403462) (lf 1053958868151468060) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111478853765) (lf 1053968763756265536) (lf 117111478853765) (lf 117111478853765)) (node (lf 16711999717) (lf 6272586620770541846548) (lf 16711999717) (lf 16711999717))) (node (node (lf 14026940553) (lf 136353133191244) (lf 14026940553) (lf 14026940553)) (node (lf 1433647) (lf 9371954890327439704108) (lf 1433647) (lf 1433647)) (node (lf 129207314800843) (lf 8412724220483030745172) (lf 129207314800843) (lf 129207314800843)) (node (lf 9372026984762365821102) (lf 7674566195271317061658) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1677910025) (lf 8043591147639215128600) (lf 1677910025) (lf 1677910025)) (node (lf 12416622741) (lf 8855491096656953032756) (lf 12416622741) (lf 12416622741)) (node (lf 132505178579145) (lf 6493884492663606050824) (lf 132505178579145) (lf 132505178579145)) (node (lf 3260681) (lf 8781541983078813581350) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335435) (lf 3309935) (lf 1335435) (lf 1335435)) (node (lf 123156108132504) (lf 819749693805658140) (lf 123156108132504) (lf 123156108132504)) (node (lf 140200551833759) (lf 1117009268303364154) (lf 140200551833759) (lf 140200551833759)) (node (lf 6913040483) (lf 828744804203675660) (lf 6913040483) (lf 6913040483))) (node (node (lf 81000834017446539126980612) (lf 1144013269854748683) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1515687) (lf 1144039658134208540) (lf 1515687) (lf 1515687)) (node (lf 6912794691) (lf 8265096218100487585864) (lf 6912794691) (lf 6912794691)) (node (lf 1117024664420122824) (lf 6493992585651732906004) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 12013723795) (lf 136354475016203) (lf 12013723795) (lf 12013723795)) (node (lf 12819226795) (lf 8264979113515059462196) (lf 12819226795) (lf 12819226795)) (node (lf 114912724082885) (lf 1144050659022061652) (lf 114912724082885) (lf 114912724082885)) (node (lf 811091) (lf 7674755346455666966554) (lf 811091) (lf 811091))) (node (node (lf 828746454143238280) (lf 8855256894083166552088) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015642841239) (lf 1026920777310011446) (lf 105015642841239) (lf 105015642841239)) (node (lf 696403) (lf 6051207670890045292552) (lf 696403) (lf 696403)) (node (lf 3195157) (lf 8781505959779352690736) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630814725) (lf 954846689523597323) (lf 4630814725) (lf 4630814725)) (node (lf 15235113123) (lf 900819985864507420) (lf 15235113123) (lf 15235113123)) (node (lf 13624713411) (lf 954873077803057216) (lf 13624713411) (lf 13624713411)) (node (lf 8634112179769926238370) (lf 7010483400919983849484) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1187979) (lf 109960223064128) (lf 1187979) (lf 1187979)) (node (lf 90068884532267569981440010) (lf 837764092986343468) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535120437257) (lf 9371954905720602493000) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071985919098699946) (lf 7674539171474529533974) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 99516071190675) (lf 136355549110384) (lf 99516071190675) (lf 99516071190675)) (node (lf 132503030849709) (lf 8633977045384704884788) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027448523) (lf 8634112177562782056544) (lf 14027448523) (lf 14027448523)) (node (lf 7986798647) (lf 7305793446681575456800) (lf 7986798647) (lf 7986798647))) (node (node (lf 981871590588432522) (lf 981868287690801176) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 16711622839) (lf 8043735279319965663286) (lf 16711622839) (lf 16711622839)) (node (lf 117112149942421) (lf 7674566185375712411656) (lf 117112149942421) (lf 117112149942421)) (node (lf 3277089) (lf 1071971072872398928) (lf 3277089) (lf 3277089)))) (node (node (node (lf 581639) (lf 119852807454731) (lf 581639) (lf 581639)) (node (lf 125906229436579) (lf 16643522588) (lf 125906229436579) (lf 125906229436579)) (node (lf 55530505183301) (lf 1144030862041055296) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040911075) (lf 936849886958714892) (lf 16040911075) (lf 16040911075))) (node (node (lf 1140957193) (lf 954873077803057163) (lf 1140957193) (lf 1140957193)) (node (lf 24741897609229) (lf 1117002670293975084) (lf 24741897609229) (lf 24741897609229)) (node (lf 58829174317131) (lf 8486457149184428113996) (lf 58829174317131) (lf 58829174317131)) (node (lf 132507192090831) (lf 855785094336987158) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 84022336846697872777953286) (lf 6641602569237720039448) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550840499) (lf 8486484157588052852788) (lf 12550840499) (lf 12550840499)) (node (lf 44535388905489) (lf 9371999957110039068772) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114783983) (lf 7674737337554715590692) (lf 17114783983) (lf 17114783983))) (node (node (lf 4228128799) (lf 1117004867975086104) (lf 4228128799) (lf 4228128799)) (node (lf 12550824107) (lf 8486529194683838267446) (lf 12550824107) (lf 12550824107)) (node (lf 5704851481) (lf 855785093397463048) (lf 5704851481) (lf 5704851481)) (lf 3309867)))) (node (node (node (node (lf 548883) (lf 3195211) (lf 548883) (lf 548883)) (node (lf 53328528777233) (lf 8486529178191163850776) (lf 53328528777233) (lf 53328528777233)) (node (lf 69823216705591) (lf 8265042167208377647162) (lf 69823216705591) (lf 69823216705591)) (node (lf 139653010899150) (lf 828743704692031500) (lf 139653010899150) (lf 139653010899150))) (node (node (lf 221195) (lf 819754091852234763) (lf 221195) (lf 221195)) (node (lf 12282355879) (lf 1035947767908483100) (lf 12282355879) (lf 12282355879)) (node (lf 125908377182341) (lf 136355146186816) (lf 125908377182341) (lf 125908377182341)) (node (lf 2040039) (lf 7305604288900155785236) (lf 2040039) (lf 2040039))) (node (node (lf 7674638256168252833928) (lf 136353669611527) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449485359) (lf 1117019162968637484) (lf 7449485359) (lf 7449485359)) (node (lf 8634058124478226456714) (lf 8634103163766457532500) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 62129856716849) (lf 6494019610548032061466) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214797321) (lf 8633886957998994522136) (lf 2214797321) (lf 2214797321)) (node (lf 34638307680295) (lf 1144050656874577972) (lf 34638307680295) (lf 34638307680295)) (node (lf 132505178579089) (lf 7453115184498247565320) (lf 132505178579089) (lf 132505178579089)) (node (lf 3195149) (lf 1071957877793341482) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 2617548835) (lf 981879282806915100) (lf 2617548835) (lf 2617548835)) (node (lf 1144019321196232862) (lf 8412724206189379584058) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 7181492323) (lf 6125012663782550487052) (lf 7181492323) (lf 7181492323))) (node (node (lf 774698310208405636) (lf 136351656796214) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1515685) (lf 1144046255204073500) (lf 1515685) (lf 1515685)) (node (lf 8486430125394151096454) (lf 8855392028460266979400) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 60480320979018) (lf 855785094202769428) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 7748434236364146507923) (lf 136354743484423) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040583343) (lf 981883680853590068) (lf 16040583343) (lf 16040583343)) (node (lf 114362968260804) (lf 1117015867520712794) (lf 114362968260804) (lf 114362968260804)) (node (lf 2023651) (lf 7674593220167616217120) (lf 2023651) (lf 2023651))) (node (node (lf 50029859676187) (lf 7379535382582227583000) (lf 50029859676187) (lf 50029859676187)) (node (lf 135802505322647) (lf 7822320307239519846454) (lf 135802505322647) (lf 135802505322647)) (node (lf 6107586627) (lf 7231799291609604079624) (lf 6107586627) (lf 6107586627)) (node (lf 3211543) (lf 882809992917844030) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221568645) (lf 1080947482513244184) (lf 13221568645) (lf 13221568645)) (node (lf 55528357404707) (lf 136351656099868) (lf 55528357404707) (lf 55528357404707)) (node (lf 14161600707) (lf 1080973869248479296) (lf 14161600707) (lf 14161600707)) (node (lf 55531914428452) (lf 828752500785184780) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 1695889) (lf 119856096297024) (lf 1695889) (lf 1695889)) (node (lf 129205167038635) (lf 9371783753541599313964) (lf 129205167038635) (lf 129205167038635)) (node (lf 13490512069) (lf 1117018065336041544) (lf 13490512069) (lf 13490512069)) (node (lf 62129856929871) (lf 7231844335302459260950) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 117108257235077) (lf 774702701744455704) (lf 117108257235077) (lf 117108257235077)) (node (lf 132503030833297) (lf 8486421107193269551156) (lf 132503030833297) (lf 132503030833297)) (node (lf 13893198023) (lf 8855491120846208843872) (lf 13893198023) (lf 13893198023)) (node (lf 16712130743) (lf 828753601907441700) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888236565) (lf 136349642915864) (lf 18143888236565) (lf 18143888236565)) (node (lf 136901614280857) (lf 1117009268034928694) (lf 136901614280857) (lf 136901614280857)) (node (lf 117112082825364) (lf 7305649318299359805448) (lf 117112082825364) (lf 117112082825364)) (node (lf 3309861) (lf 8781532989073698357310) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1630343) (lf 16644104220) (lf 1630343) (lf 1630343)) (node (lf 12148056197) (lf 981894675969933340) (lf 12148056197) (lf 12148056197)) (node (lf 55531042021381) (lf 1053962166686400576) (lf 55531042021381) (lf 55531042021381)) (node (lf 16040911015) (lf 7305793435686459179020) (lf 16040911015) (lf 16040911015))) (node (node (lf 2214731785) (lf 1008916277022687304) (lf 2214731785) (lf 2214731785)) (node (lf 24741830492172) (lf 8265096202707324796972) (lf 24741830492172) (lf 24741830492172)) (node (lf 99739700883462732043010058) (lf 1117012568046256204) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140203907735759) (lf 7305766419586253045782) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 100615985488019) (lf 8043555118842196099096) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282388643) (lf 8412724202890844700724) (lf 12282388643) (lf 12282388643)) (node (lf 62128917192777) (lf 1117021365884239974) (lf 62128917192777) (lf 62128917192777)) (node (lf 140204243271870) (lf 7305703377987562766374) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10805829787) (lf 8634031073187070640152) (lf 10805829787) (lf 10805829787)) (node (lf 102816351084699) (lf 9371972910223507357750) (lf 102816351084699) (lf 102816351084699)) (node (lf 6107578442) (lf 1071957875511640072) (lf 6107578442) (lf 6107578442)) (lf 3244337)))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 1138821) (lf 1138821)) (node (lf 87045020344130017658339344) (lf 9371972893730832941080) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 96114251527134608588390430) (lf 8855337977568157040698) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 139653010800798) (lf 7453151215494289850380) (lf 139653010800798) (lf 139653010800798))) (node (node (lf 1269899) (lf 918833289358835764) (lf 1269899) (lf 1269899)) (node (lf 8486322024707295297670) (lf 1026943867054456860) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670170696942895236) (lf 8043699260418551283784) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1974501) (lf 6272613642368306118676) (lf 1974501) (lf 1974501))) (node (node (lf 1812127763) (lf 1008926169741606923) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 1144050656337707052) (lf 4228243495) (lf 4228243495)) (node (lf 44535388921925) (lf 8855473099850629562452) (lf 44535388921925) (lf 44535388921925)) (node (lf 7583957040) (lf 882806692369694746) (lf 7583957040) (lf 7583957040))) (node (node (lf 101715631349911) (lf 6863008534118911098904) (lf 101715631349911) (lf 101715631349911)) (node (lf 531458844581576726) (lf 8264979114614571089974) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 132506252353681) (lf 5903624711100845686792) (lf 132506252353681) (lf 132506252353681)) (node (lf 3326221) (lf 7305793452179133595690) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1409359877) (lf 83571943637016) (lf 1409359877) (lf 1409359877)) (node (lf 3422871587) (lf 1008905279020367900) (lf 3422871587) (lf 3422871587)) (node (lf 4362584096) (lf 1117018064396517434) (lf 4362584096) (lf 4362584096)) (node (lf 15772459235) (lf 7231817308207136849932) (lf 15772459235) (lf 15772459235))) (node (node (lf 918828891447050372) (lf 954865381221548043) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1515657) (lf 1116991675177533484) (lf 1515657) (lf 1515657)) (node (lf 1646665) (lf 8486484168583169130568) (lf 1646665) (lf 1646665)) (node (lf 131407411962059) (lf 8781505944386189901844) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 46731190542357) (lf 136354877718535) (lf 46731190542357) (lf 46731190542357)) (node (lf 62126769446959) (lf 1080962874132135988) (lf 62126769446959) (lf 62126769446959)) (node (lf 114362968211596) (lf 1117019166055645274) (lf 114362968211596) (lf 114362968211596)) (node (lf 1859763) (lf 7453277327278972731424) (lf 1859763) (lf 1859763))) (node (node (lf 50031738707987) (lf 8412553050711841521688) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076653869361651925142) (lf 8486403093894271664182) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295916691) (lf 828747002958528520) (lf 14295916691) (lf 14295916691)) (node (lf 3195163) (lf 891820490707484740) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074183301) (lf 94560953008139) (lf 11074183301) (lf 11074183301)) (node (lf 55528357404677) (lf 1035930175722176540) (lf 55528357404677) (lf 55528357404677)) (node (lf 8338874188302428700867) (lf 1035940071326974016) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369543845) (lf 7305676342096147333132) (lf 15369543845) (lf 15369543845))) (node (node (lf 1302663) (lf 16643522567) (lf 1302663) (lf 1302663)) (node (lf 6862972516324592599178) (lf 136350985093164) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13490512009) (lf 1117019164847685704) (lf 13490512009) (lf 13490512009)) (node (lf 69826572574767) (lf 828752501456273430) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 954846693886673028) (lf 900803493189877784) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3691421747) (lf 8412670159695316156468) (lf 3691421747) (lf 3691421747)) (node (lf 16040714439) (lf 9372026976508780085344) (lf 16040714439) (lf 16040714439)) (node (lf 1144050661371723958) (lf 882806693040783396) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 144131132739452940) (lf 8265042148516679974936) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 34638576050203) (lf 8486484158687564480566) (lf 34638576050203) (lf 34638576050203)) (node (lf 794709) (lf 7305658325498614562824) (lf 794709) (lf 794709)) (node (lf 3227943) (lf 7453376426261984362564) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9740205138888510980100) (lf 810742494416699403) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125906229436549) (lf 1053952271081603100) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111478853827) (lf 1035951066443415616) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407143526567) (lf 6493929535256949604372) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5436088337) (lf 1035937874518523976) (lf 5436088337) (lf 5436088337)) (node (lf 97318390292621) (lf 9371900847131911159852) (lf 97318390292621) (lf 97318390292621)) (node (lf 113813212455107) (lf 1117018065604477004) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407411994799) (lf 7674755344256643710998) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 819742003801809030) (lf 8855211858086892765208) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 6863008549520194945170) (lf 9371954894725486215220) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 101553901350691461298454544) (lf 1144050660498456682) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3227907) (lf 909828290939273254) (lf 3227907) (lf 3227907))) (node (node (lf 10671579287) (lf 8265123213309972791320) (lf 10671579287) (lf 10671579287)) (node (lf 1482925) (lf 1117021362663014454) (lf 1482925) (lf 1482925)) (node (lf 14698569931) (lf 8781505937789120135176) (lf 14698569931) (lf 14698569931)) (lf 3244351))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 155653) (lf 155653)) (node (lf 1564831) (lf 9371927857734559154200) (lf 1564831) (lf 1564831)) (node (lf 35738356244511) (lf 954865381221597242) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101288655) (lf 5534689831825006821388) (lf 15101288655) (lf 15101288655))) (node (node (lf 110511187370117) (lf 900814492802809900) (lf 110511187370117) (lf 110511187370117)) (node (lf 10846928735012479320070) (lf 1008922871206674460) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125907840344261) (lf 1080989262411497536) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805189808295) (lf 7674521155976508391444) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14026940557) (lf 136352864755784) (lf 14026940557) (lf 14026940557)) (node (lf 11879686285) (lf 1117012565898772524) (lf 11879686285) (lf 11879686285)) (node (lf 129207314784459) (lf 1144050658485190732) (lf 129207314784459) (lf 129207314784459)) (node (lf 9372026984762366017742) (lf 7010483408616565243930) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1677910037) (lf 810731500105793560) (lf 1677910037) (lf 1677910037)) (node (lf 12416622771) (lf 8855473082258443518004) (lf 12416622771) (lf 12416622771)) (node (lf 132505178595529) (lf 5903588682303826657288) (lf 132505178595529) (lf 132505178595529)) (node (lf 3178761) (lf 7305793449980110340134) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 123705863905425) (lf 1117024659184680984) (lf 123705863905425) (lf 123705863905425)) (node (lf 140200551866543) (lf 1117004870256787514) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101206689) (lf 6051207673089068548108) (lf 15101206689) (lf 15101206689))) (node (node (lf 42334217805837) (lf 136351522545716) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416589991) (lf 1035953265466703900) (lf 12416589991) (lf 12416589991)) (node (lf 5302198343) (lf 8855355999663247949896) (lf 5302198343) (lf 5302198343)) (node (lf 2040049) (lf 7305631310497920057364) (lf 2040049) (lf 2040049))) (node (node (lf 12013707411) (lf 1144034160575987723) (lf 12013707411) (lf 12013707411)) (node (lf 12819243183) (lf 8855256909476329340980) (lf 12819243183) (lf 12819243183)) (node (lf 43985633099788) (lf 9371999948313946046548) (lf 43985633099788) (lf 43985633099788)) (node (lf 132507124760752) (lf 7305793443383040573466) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 6789122479188201341064) (lf 8412535036313332006936) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101717107859607) (lf 954863182198341686) (lf 101717107859607) (lf 101717107859607)) (node (lf 8855446076609906933904) (lf 7453151213295266594824) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3293455) (lf 936849889374634032) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630618117) (lf 837753102903230488) (lf 4630618117) (lf 4630618117)) (node (lf 12013854883) (lf 136351521865756) (lf 12013854883) (lf 12013854883)) (node (lf 5033730115) (lf 1117024661466382394) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 6125039685380314759180) (lf 15504007331) (lf 15504007331))) (node (node (lf 647199) (lf 136351925198906) (lf 647199) (lf 647199)) (node (lf 90067113590792198824411146) (lf 8855256905078282829868) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120453641) (lf 8486511190180933402696) (lf 44535120453641) (lf 44535120453641)) (node (lf 130857656139946) (lf 6272586621870053474326) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 83417800140907063963435012) (lf 136355146457194) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124826914795126800) (lf 8265042163909842763828) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5302214727) (lf 8634103170363527299168) (lf 5302214727) (lf 5302214727)) (node (lf 1040503) (lf 936849888300892192) (lf 1040503) (lf 1040503))) (node (node (lf 120409073901723) (lf 9371783742546483036184) (lf 120409073901723) (lf 120409073901723)) (node (lf 101717107974297) (lf 7822338321638029361206) (lf 101717107974297) (lf 101717107974297)) (node (lf 5704933445) (lf 7010483398720960593928) (lf 5704933445) (lf 5704933445)) (node (lf 3178785) (lf 936857586492899398) (lf 3178785) (lf 3178785)))) (node (node (node (lf 73735) (lf 109960223064092) (lf 73735) (lf 73735)) (node (lf 12148056227) (lf 125351036977180) (lf 12148056227) (lf 12148056227)) (node (lf 55530505150531) (lf 1053958868151468096) (lf 55530505150531) (lf 55530505150531)) (node (lf 531485236082262054) (lf 882806691430170636) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 1695919) (lf 918844280247222283) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 8412616112101741101100) (lf 1417261) (lf 1417261)) (node (lf 936859236700815496) (lf 1117024662405906504) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 110621361574202983892762670) (lf 828755799991205910) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1237015) (lf 1053925882802176024) (lf 1237015) (lf 1237015)) (node (lf 3691405347) (lf 9371900851529957670964) (lf 3691405347) (lf 3691405347)) (node (lf 62127843434569) (lf 9371981942711529554020) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826908110910) (lf 7305766427282834440228) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 1302559) (lf 1117002668951797784) (lf 1302559) (lf 1302559)) (node (lf 12819325107) (lf 8486511180285328752694) (lf 12819325107) (lf 12819325107)) (node (lf 598041) (lf 828759097586614280) (lf 598041) (lf 598041)) (lf 3195179)))) (node (node (node (node (lf 286731) (lf 3227975) (lf 286731) (lf 286731)) (node (lf 35736342732825) (lf 8855446045267516456984) (lf 35736342732825) (lf 35736342732825)) (node (lf 69823350956087) (lf 136351924617274) (lf 69823350956087) (lf 69823350956087)) (node (lf 17114603679) (lf 6124985642184786214924) (lf 17114603679) (lf 17114603679))) (node (node (lf 13490135177) (lf 136350985674796) (lf 13490135177) (lf 13490135177)) (node (lf 11745419427) (lf 1080980466318344220) (lf 11745419427) (lf 11745419427)) (node (lf 125908377247941) (lf 136354877718592) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892581) (lf 828747003763834900) (lf 1892581) (lf 1892581))) (node (node (lf 11879587985) (lf 981901273039798283) (lf 11879587985) (lf 11879587985)) (node (lf 3288719403) (lf 8855464070661142249516) (lf 3288719403) (lf 3288719403)) (node (lf 129207314768067) (lf 8486511196778003169364) (lf 129207314768067) (lf 129207314768067)) (node (lf 9372026984762097385646) (lf 7305649328194964455450) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 18143619751945) (lf 8264952076524132401176) (lf 18143619751945) (lf 18143619751945)) (node (lf 12148056213) (lf 1117021362528796724) (lf 12148056213) (lf 12148056213)) (node (lf 114912724066449) (lf 828739306377019400) (lf 114912724066449) (lf 114912724066449)) (node (lf 3293449) (lf 7305703380186586021930) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597579) (lf 3342703) (lf 1597579) (lf 1597579)) (node (lf 123156108132496) (lf 837764092583575580) (lf 123156108132496) (lf 123156108132496)) (node (lf 860289795624386718) (lf 9371900854828492554298) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7181475939) (lf 7305586270103599759372) (lf 7181475939) (lf 7181475939))) (node (node (lf 112709673787525) (lf 900819990092513334) (lf 112709673787525) (lf 112709673787525)) (node (lf 1368201) (lf 136354877718556) (lf 1368201) (lf 1368201)) (node (lf 6912860231) (lf 8412670170690432434248) (lf 6912860231) (lf 6912860231)) (node (lf 1925227) (lf 828753600833699860) (lf 1925227) (lf 1925227))) (node (node (lf 14161207443) (lf 136354475368544) (lf 14161207443) (lf 14161207443)) (node (lf 16040452267) (lf 1116994974249336884) (lf 16040452267) (lf 16040452267)) (node (lf 114912724082829) (lf 8412724223781565628506) (lf 114912724082829) (lf 114912724082829)) (node (lf 811059) (lf 7305649331493499338784) (lf 811059) (lf 811059))) (node (node (lf 828750302635278472) (lf 1116992773347000344) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 100617327796375) (lf 1035927976698970166) (lf 100617327796375) (lf 100617327796375)) (node (lf 6107603027) (lf 6493929528659879837704) (lf 6107603027) (lf 6107603027)) (node (lf 3227925) (lf 7305793455477668479024) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9463472261) (lf 1008889888475185176) (lf 9463472261) (lf 9463472261)) (node (lf 8338730055520019054755) (lf 954863182198259740) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 981894675969933376) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 7231844329804901122060) (lf 1876069) (lf 1876069))) (node (node (lf 1187975) (lf 112159514787904) (lf 1187975) (lf 1187975)) (node (lf 96218878664867) (lf 7379535393577343860780) (lf 96218878664867) (lf 96218878664867)) (node (lf 4899512329) (lf 8486529204579442917448) (lf 4899512329) (lf 4899512329)) (node (lf 1957999) (lf 6493974572352735019030) (lf 1957999) (lf 1957999))) (node (node (lf 117108257235091) (lf 139654620758023) (lf 117108257235091) (lf 117108257235091)) (node (lf 16174686383) (lf 8855337974269622157364) (lf 16174686383) (lf 16174686383)) (node (lf 14027448519) (lf 8855473106447699329120) (lf 14027448519) (lf 14027448519)) (node (lf 974903) (lf 7674728328156437577760) (lf 974903) (lf 974903))) (node (node (lf 981886983952621706) (lf 1026904284635594776) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 136901614297241) (lf 8412670160794827784246) (lf 136901614297241) (lf 136901614297241)) (node (lf 14295908548) (lf 6272631650169745866760) (lf 14295908548) (lf 14295908548)) (node (lf 3178789) (lf 7305793463174249873470) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122439) (lf 125351036682251) (lf 1122439) (lf 1122439)) (node (lf 12148121765) (lf 139646432968732) (lf 12148121765) (lf 12148121765)) (node (lf 55531042054213) (lf 1008926169741606976) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007367) (lf 7231979437793722482700) (lf 15504007367) (lf 15504007367))) (node (node (lf 2214731789) (lf 981894679258415176) (lf 2214731789) (lf 2214731789)) (node (lf 26941055082509) (lf 9371846803936382615596) (lf 26941055082509) (lf 26941055082509)) (node (lf 50032947060803) (lf 8634031101774372962380) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507192090799) (lf 882806692101259286) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 87421443301523) (lf 6715389545532692463640) (lf 87421443301523) (lf 87421443301523)) (node (lf 12148170915) (lf 8855419039062914973748) (lf 12148170915) (lf 12148170915)) (node (lf 62128917192781) (lf 1117024664284954724) (lf 62128917192781) (lf 62128917192781)) (node (lf 140204310388927) (lf 8781541981979301953572) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 2080595991) (lf 8265096191712208519192) (lf 2080595991) (lf 2080595991)) (node (lf 12550758555) (lf 8634103147273783115830) (lf 12550758555) (lf 12550758555)) (node (lf 6510157849) (lf 882806691161735176) (lf 6510157849) (lf 6510157849)) (lf 3326251)))) (node (node (node (node (lf 548899) (lf 3244363) (lf 548899) (lf 548899)) (node (lf 53330676293661) (lf 8634103130781108699160) (lf 53330676293661) (lf 53330676293661)) (node (lf 69823216705567) (lf 8412616119798322495546) (lf 69823216705567) (lf 69823216705567)) (node (lf 123159933730974) (lf 7010429357724455305228) (lf 123159933730974) (lf 123159933730974))) (node (node (lf 352267) (lf 837768490630152203) (lf 352267) (lf 352267)) (node (lf 15503581351) (lf 1080983764853276700) (lf 15503581351) (lf 15503581351)) (node (lf 8412670172896167502018) (lf 136355548889152) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892553) (lf 7674539170375017906196) (lf 1892553) (lf 1892553))) (node (node (lf 1204243) (lf 136353670029396) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 1117021361991925804) (lf 3154468903) (lf 3154468903)) (node (lf 8634058123378647646346) (lf 1117018066141347924) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584202832) (lf 7305676349792728727578) (lf 7584202832) (lf 7584202832))) (node (node (lf 88520954929301) (lf 8855247886883911794712) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638307581975) (lf 7379535399074901999670) (lf 34638307581975) (lf 34638307581975)) (node (lf 132506252353737) (lf 7674476113383164837896) (lf 132506252353737) (lf 132506252353737)) (node (lf 3244301) (lf 7231979454286396899370) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 9328361479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2885984291) (lf 1035922479140667420) (lf 2885984291) (lf 2885984291)) (node (lf 1144019320927797406) (lf 8486511182484352008250) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6913024067) (lf 6272586616372495335436) (lf 6913024067) (lf 6913024067))) (node (node (lf 918813498284261508) (lf 102258876825611) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1351817) (lf 139654620758044) (lf 1351817) (lf 1351817)) (node (lf 1035937878814244998) (lf 1117009269242888264) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 60480320978986) (lf 882806691967041556) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1220629) (lf 136354743771236) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715651750) (lf 1008905279020466228) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 936861435992506508) (lf 8855464095949909688410) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023635) (lf 6494019613846566944800) (lf 2023635) (lf 2023635))) (node (node (lf 50029725442067) (lf 7527109335172172431384) (lf 50029725442067) (lf 50029725442067)) (node (lf 135801968320663) (lf 8043681236124437119030) (lf 135801968320663) (lf 135801968320663)) (node (lf 6107586579) (lf 7305586267904576503816) (lf 6107586579) (lf 6107586579)) (node (lf 3277079) (lf 891817192172601406) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10000375941) (lf 136349643497496) (lf 10000375941) (lf 10000375941)) (node (lf 55528894275619) (lf 1144014369366392860) (lf 55528894275619) (lf 55528894275619)) (node (lf 15235342531) (lf 136352864206912) (lf 15235342531) (lf 15235342531)) (node (lf 6778552356) (lf 7305649320498383061004) (lf 6778552356) (lf 6778552356))) (node (node (lf 1302667) (lf 125351036977163) (lf 1302667) (lf 1302667)) (node (lf 129204361715875) (lf 900814488306450476) (lf 129204361715875) (lf 129204361715875)) (node (lf 110514274869385) (lf 9371972920119112007752) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826572574823) (lf 7305631311597431685142) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117110136316053) (lf 810731499300290584) (lf 117110136316053) (lf 117110136316053)) (node (lf 16174686353) (lf 8855355988668131672116) (lf 16174686353) (lf 16174686353)) (node (lf 1695947) (lf 1117021365481586784) (lf 1695947) (lf 1695947)) (node (lf 17114783975) (lf 7305676355290286866468) (lf 17114783975) (lf 17114783975))) (node (node (lf 18143888236557) (lf 1143997876692058136) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622809) (lf 9371900852629469298742) (lf 16711622809) (lf 16711622809)) (node (lf 14295793812) (lf 7674584199774221926408) (lf 14295793812) (lf 14295793812)) (node (lf 3326245) (lf 7674737351848366751806) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1122313) (lf 16643227659) (lf 1122313) (lf 1122313)) (node (lf 15369412773) (lf 1008916274136809500) (lf 15369412773) (lf 15369412773)) (node (lf 97926090784102505085681668) (lf 1080983764853276736) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577781959) (lf 7674737324360576057356) (lf 16577781959) (lf 16577781959))) (node (node (lf 3288473609) (lf 1026930672914726919) (lf 3288473609) (lf 3288473609)) (node (lf 26391299260428) (lf 8412670155297269645356) (lf 26391299260428) (lf 26391299260428)) (node (lf 99740291179273090748661770) (lf 1117015866581188684) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203907735727) (lf 7305793441184017317910) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 6715326495144419672198) (lf 8264916047727113371672) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282388627) (lf 8486511179185817124916) (lf 12282388627) (lf 12282388627)) (node (lf 101553310987325458780586000) (lf 1117024664419172454) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3162371) (lf 855785095410728998) (lf 3162371) (lf 3162371))) (node (node (lf 10805829783) (lf 8855392002071987912728) (lf 10805829783) (lf 10805829783)) (node (lf 855786745484361882) (lf 8855473083357955145782) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6107578394) (lf 7231979435594699227144) (lf 6107578394) (lf 6107578394)) (lf 3260721)))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 1204357) (lf 1204357)) (node (lf 87046200935750735069642768) (lf 8634112137980363456536) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 96114251522628260181950494) (lf 1117002671233499194) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 139652608147614) (lf 7674512144379207122956) (lf 139652608147614) (lf 139652608147614))) (node (node (lf 1400971) (lf 981883680853491723) (lf 1400971) (lf 1400971)) (node (lf 11879637157) (lf 1035951066443415580) (lf 11879637157) (lf 11879637157)) (node (lf 8412670172895966150788) (lf 8265060189303468556360) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16711983305) (lf 6493974571253223391252) (lf 16711983305) (lf 16711983305))) (node (node (lf 3422740499) (lf 1080983764853276679) (lf 3422740499) (lf 3422740499)) (node (lf 7449468967) (lf 7379517383576880857140) (lf 7449468967) (lf 7449468967)) (node (lf 44535388921869) (lf 1117019165652992084) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194321) (lf 891813891624452122) (lf 16175194321) (lf 16175194321))) (node (node (lf 101715094462601) (lf 819738699360550936) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015777091763) (lf 8412553067204515938358) (lf 105015777091763) (lf 105015777091763)) (node (lf 8855446076609906966728) (lf 6493920521460625080328) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3162383) (lf 8781541985277836836906) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483101701) (lf 83572212072472) (lf 2483101701) (lf 2483101701)) (node (lf 11476967587) (lf 1026919677798285340) (lf 11476967587) (lf 11476967587)) (node (lf 35738289045536) (lf 9371972912422530613306) (lf 35738289045536) (lf 35738289045536)) (node (lf 15369789635) (lf 7305604284502109274124) (lf 15369789635) (lf 15369789635))) (node (node (lf 253969) (lf 981886979388424203) (lf 253969) (lf 253969)) (node (lf 828759099600830600) (lf 6863008545114027376684) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535120453701) (lf 8634058121173113978952) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411962027) (lf 7305793440084505690132) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 46732801155093) (lf 136354877988966) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416605713) (lf 136351521964084) (lf 35737416605713) (lf 35737416605713)) (node (lf 1695823) (lf 9371981937213971415130) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 8781442900588476366880) (lf 1728691) (lf 1728691))) (node (node (lf 85231410240267290920763402) (lf 8486340027006813945880) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076626847213796245654) (lf 8633977046484216512566) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14698569923) (lf 7305604282303086018568) (lf 14698569923) (lf 14698569923)) (node (lf 3244315) (lf 909834889216999492) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221666949) (lf 98959536390155) (lf 13221666949) (lf 13221666949)) (node (lf 55528894275589) (lf 136351924568092) (lf 55528894275589) (lf 55528894275589)) (node (lf 1613893) (lf 136353132675136) (lf 1613893) (lf 1613893)) (node (lf 125909249589412) (lf 7453250294686092181516) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1433735) (lf 16644104256) (lf 1433735) (lf 1433735)) (node (lf 8633859947400709554314) (lf 1144008871808335916) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027399365) (lf 9371981927318366765128) (lf 14027399365) (lf 14027399365)) (node (lf 69826438324327) (lf 7305649325995941199894) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 954862087250813074) (lf 954846689523630104) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3959857203) (lf 8486457135990288580660) (lf 3959857203) (lf 3959857203)) (node (lf 1958095) (lf 1144050659827368032) (lf 1958095) (lf 1958095)) (node (lf 16712130745) (lf 891813892295540772) (lf 16712130745) (lf 16712130745))) (node (node (lf 17594132414484) (lf 8412616101106624823320) (lf 17594132414484) (lf 17594132414484)) (node (lf 34088820293674) (lf 8855419040162426601526) (lf 34088820293674) (lf 34088820293674)) (node (lf 696393) (lf 7674593206973476683784) (lf 696393) (lf 696393)) (node (lf 3260711) (lf 7674737355146901635140) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9740205143286557491204) (lf 819749699241558060) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8412526040113556504708) (lf 1080973869248479260) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747289283) (lf 1053965465221333056) (lf 117111747289283) (lf 117111747289283)) (node (lf 127008828350631) (lf 828744804740546580) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5436219409) (lf 1053952273028038728) (lf 5436219409) (lf 5436219409)) (node (lf 11611234469) (lf 8265123224305089069100) (lf 11611234469) (lf 11611234469)) (node (lf 120410416455883) (lf 9371972922318135263308) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203773485263) (lf 6051252716781923729434) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 819742003734659206) (lf 1116987275788779544) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1482805) (lf 8855464075059188760628) (lf 1482805) (lf 1482805)) (node (lf 114912858317001) (lf 1144050660901109872) (lf 114912858317001) (lf 114912858317001)) (node (lf 3293443) (lf 936849888703545382) (lf 3293443) (lf 3293443))) (node (node (lf 12819095707) (lf 8412697165899917639704) (lf 12819095707) (lf 12819095707)) (node (lf 12483723436) (lf 9371999931821271629878) (lf 12483723436) (lf 12483723436)) (node (lf 14698569883) (lf 7305793433487435923464) (lf 14698569883) (lf 14698569883)) (lf 3277119))))) (node (node (node (node (node (lf 286725) (lf 3260741) (lf 286725) (lf 286725)) (node (lf 1318945) (lf 8412724187497681911832) (lf 1318945) (lf 1318945)) (node (lf 69823350956091) (lf 981886979388473402) (lf 69823350956091) (lf 69823350956091)) (node (lf 17114603739) (lf 5682263784414951669772) (lf 17114603739) (lf 17114603739))) (node (node (lf 10268844169) (lf 1035922479140667403) (lf 10268844169) (lf 10268844169)) (node (lf 10847144907794593103878) (lf 1026937269984591900) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713432342661) (lf 136354743484480) (lf 112713432342661) (lf 112713432342661)) (node (lf 9076870067985174806694) (lf 6051225691885624573972) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10805715081) (lf 1144024265575612488) (lf 10805715081) (lf 10805715081)) (node (lf 11611185293) (lf 8412724198492798189612) (lf 11611185293) (lf 11611185293)) (node (lf 120410416439491) (lf 1117012568583127124) (lf 120410416439491) (lf 120410416439491)) (node (lf 9372026984762366017710) (lf 7231844337501482516506) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 18143619768329) (lf 7379508360984463310872) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148170917) (lf 1117019163505508404) (lf 12148170917) (lf 12148170917)) (node (lf 132506252353743) (lf 6051162634893771505672) (lf 132506252353743) (lf 132506252353743)) (node (lf 3211529) (lf 7453376409769309945894) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597575) (lf 3162479) (lf 1597575) (lf 1597575)) (node (lf 88521290481808) (lf 9372026936926361485336) (lf 88521290481808) (lf 88521290481808)) (node (lf 140200551866527) (lf 8265096210403906191418) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101198496) (lf 6272568601973985820684) (lf 15101198496) (lf 15101198496))) (node (node (lf 80999653353768227677749252) (lf 136351521865739) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450151) (lf 1080989262411497500) (lf 1450151) (lf 1450151)) (node (lf 56630151028807) (lf 1117004871196311624) (lf 56630151028807) (lf 56630151028807)) (node (lf 1974473) (lf 7674566191972782178324) (lf 1974473) (lf 1974473))) (node (node (lf 14161191059) (lf 136354475016199) (lf 14161191059) (lf 14161191059)) (node (lf 16040468655) (lf 1116992775226048564) (lf 16040468655) (lf 16040468655)) (node (lf 42336164282380) (lf 1117024663211212884) (lf 42336164282380) (lf 42336164282380)) (node (lf 974947) (lf 7453376403172240179226) (lf 974947) (lf 974947))) (node (node (lf 720660063086346376) (lf 8486322012608304431128) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 135802102669463) (lf 981884780365217846) (lf 135802102669463) (lf 135802102669463)) (node (lf 8855446076609772716176) (lf 7674512142180183867400) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3326223) (lf 7231979457584931782704) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483200005) (lf 900803497418096664) (lf 2483200005) (lf 2483200005)) (node (lf 15235080355) (lf 837769590141796380) (lf 15235080355) (lf 15235080355)) (node (lf 5033746499) (lf 1144050657277231162) (lf 5033746499) (lf 5033746499)) (node (lf 15772442819) (lf 6272613637970259607564) (lf 15772442819) (lf 15772442819))) (node (node (lf 647215) (lf 136351925231674) (lf 647215) (lf 647215)) (node (lf 90068884478223274941366282) (lf 1116992774689177644) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 4899528713) (lf 8634085142770878251080) (lf 4899528713) (lf 4899528713)) (node (lf 130857655943338) (lf 7010456384819777716246) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 83418980732527781374738436) (lf 136355548889095) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11216124835161333678096) (lf 8412616116499787612212) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7449731147) (lf 1117018066946654304) (lf 7449731147) (lf 7449731147)) (node (lf 8523800631) (lf 7231979448788838760480) (lf 8523800631) (lf 8523800631))) (node (node (lf 120409073868947) (lf 900803493190172696) (lf 120409073868947) (lf 120409073868947)) (node (lf 136901614297269) (lf 8412634131997808754742) (lf 136901614297269) (lf 136901614297269)) (node (lf 5704818709) (lf 7231844327605877866504) (lf 5704818709) (lf 5704818709)) (node (lf 3211553) (lf 1071965575314260038) (lf 3211553) (lf 3211553)))) (node (node (node (lf 188423) (lf 109960491499548) (lf 188423) (lf 188423)) (node (lf 15369281699) (lf 126450682822684) (lf 15369281699) (lf 15369281699)) (node (lf 55531042021443) (lf 1080980466318344256) (lf 55531042021443) (lf 55531042021443)) (node (lf 495452590436827174) (lf 891813890684928012) (lf 495452590436827174) (lf 495452590436827174))) (node (node (lf 7600842271574581133446) (lf 918844284475113544) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26941055131685) (lf 8486403088396713525292) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 9372026963314640552008) (lf 1663051) (lf 1663051)) (node (lf 132507192090855) (lf 828759098526138390) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 30238650343447) (lf 1080947480969052184) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691405331) (lf 8265123228703135580212) (lf 3691405331) (lf 3691405331)) (node (lf 53331750395977) (lf 8855491123045232099428) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523792446) (lf 8781505953182282924068) (lf 8523792446) (lf 8523792446))) (node (node (lf 2214846491) (lf 9371846792941266337816) (lf 2214846491) (lf 2214846491)) (node (lf 12819325099) (lf 8634085132875273601078) (lf 12819325099) (lf 12819325099)) (node (lf 6510256201) (lf 7231916385199915925512) (lf 6510256201) (lf 6510256201)) (lf 3244331)))) (node (node (node (node (lf 548875) (lf 3293511) (lf 548875) (lf 548875)) (node (lf 53328528777241) (lf 1117015863091527704) (lf 53328528777241) (lf 53328528777241)) (node (lf 69823350956079) (lf 7527172404258653405242) (lf 69823350956079) (lf 69823350956079)) (node (lf 17114554575) (lf 6272559594774731063308) (lf 17114554575) (lf 17114554575))) (node (node (lf 7379382255801213173892) (lf 136350985707564) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12282290339) (lf 136353669611548) (lf 12282290339) (lf 12282290339)) (node (lf 117111747289221) (lf 1144040757645852736) (lf 117111747289221) (lf 117111747289221)) (node (lf 1974503) (lf 7010456383720266088468) (lf 1974503) (lf 1974503))) (node (node (lf 14027071633) (lf 1008922871206674439) (lf 14027071633) (lf 14027071633)) (node (lf 3288719399) (lf 1117018063456993324) (lf 3288719399) (lf 3288719399)) (node (lf 8043708269824413548682) (lf 8855446078252865290324) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9372022478413690945710) (lf 828753601236353050) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 2214797333) (lf 8412526029114077249560) (lf 2214797333) (lf 2214797333)) (node (lf 828761849185206420) (lf 9371999930721760002100) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 132506252353741) (lf 7231754255613330292744) (lf 132506252353741) (lf 132506252353741)) (node (lf 3326217) (lf 891813892698193962) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 1008894837821472912) (lf 94562295316508) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1144019321196298414) (lf 8855419042361449857082) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 6778806339) (lf 7674521151578461880332) (lf 6778806339) (lf 6778806339))) (node (node (lf 112711552868493) (lf 136351656099847) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879620745) (lf 136355146186780) (lf 11879620745) (lf 11879620745)) (node (lf 98531217785703672605851654) (lf 8486457146985404858440) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076801099) (lf 6494019607249497178132) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 12013756563) (lf 1144037459983581280) (lf 12013756563) (lf 12013756563)) (node (lf 12819226791) (lf 900818886352961588) (lf 12819226791) (lf 12819226791)) (node (lf 112713566560397) (lf 8486511200076538052698) (lf 112713566560397) (lf 112713566560397)) (node (lf 679987) (lf 828753601639006240) (lf 679987) (lf 679987))) (node (node (lf 828750302635262088) (lf 9371765728147973521432) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 105015642742935) (lf 1080963973643763766) (lf 105015642742935) (lf 105015642742935)) (node (lf 745555) (lf 828744803935240200) (lf 745555) (lf 745555)) (node (lf 3277077) (lf 7453376415266868084784) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000343173) (lf 1026904287253135384) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 981884780365135900) (lf 1351717) (lf 1351717)) (node (lf 15235326147) (lf 1026930672914726976) (lf 15235326147) (lf 15235326147)) (node (lf 6778798148) (lf 7305631306099873546252) (lf 6778798148) (lf 6778798148))) (node (node (lf 1302673) (lf 116553870213131) (lf 1302673) (lf 1302673)) (node (lf 129204361732267) (lf 7822257251347178405932) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436416009) (lf 8634103157169387765832) (lf 5436416009) (lf 5436416009)) (node (lf 62129856929895) (lf 828750302432985110) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 117110136283283) (lf 139654620831870) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879686289) (lf 1117002670830846004) (lf 11879686289) (lf 11879686289)) (node (lf 1712335) (lf 1117019166458298464) (lf 1712335) (lf 1712335)) (node (lf 17114800375) (lf 7453376406470775062560) (lf 17114800375) (lf 17114800375))) (node (node (lf 981886983751221386) (lf 1035911484024553496) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12416622745) (lf 8486457137089800208438) (lf 12416622745) (lf 12416622745)) (node (lf 14295908500) (lf 6493992579054663139336) (lf 14295908500) (lf 14295908500)) (node (lf 3195173) (lf 7453367415764194721854) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1237127) (lf 131948911755275) (lf 1237127) (lf 1237127)) (node (lf 11611185285) (lf 918844280247222300) (lf 11611185285) (lf 11611185285)) (node (lf 55531042086981) (lf 1026940568519524416) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577847527) (lf 7305766414088694906892) (lf 16577847527) (lf 16577847527))) (node (node (lf 3288473613) (lf 1008916276754251848) (lf 3288473613) (lf 3288473613)) (node (lf 26391299309604) (lf 8412634126500250615852) (lf 26391299309604) (lf 26391299309604)) (node (lf 58829979623499) (lf 1117009269511323724) (lf 58829979623499) (lf 58829979623499)) (node (lf 140203907735783) (lf 891813891356016662) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 100615582834835) (lf 7379472332187444281368) (lf 100615582834835) (lf 100615582834835)) (node (lf 12148170899) (lf 1117012566435643444) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395921) (lf 9372026978707803340900) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114783935) (lf 828755801064947750) (lf 17114783935) (lf 17114783935))) (node (node (lf 4228112411) (lf 8412670144302153367576) (lf 4228112411) (lf 4228112411)) (node (lf 105015911276715) (lf 8855464076158700388406) (lf 105015911276715) (lf 105015911276715)) (node (lf 1794139) (lf 891813890416492552) (lf 1794139) (lf 1794139)) (lf 3178801)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53330676293657) (lf 8855464059666025971736) (lf 53330676293657) (lf 53330676293657)) (node (lf 96114251527134608856891422) (lf 8486403096093294919738) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 139653010899102) (lf 7231790286609372577804) (lf 139653010899102) (lf 139653010899102))) (node (node (lf 614411) (lf 98960341893131) (lf 614411) (lf 614411)) (node (lf 15503646887) (lf 136354072313884) (lf 15503646887) (lf 15503646887)) (node (lf 7822338331541218279556) (lf 139654620758080) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16712081637) (lf 6051252713483388846100) (lf 16712081637) (lf 16712081637))) (node (node (lf 1543675923) (lf 136353669611531) (lf 1543675923) (lf 1543675923)) (node (lf 4228243499) (lf 1117024660526858284) (lf 4228243499) (lf 4228243499)) (node (lf 8634058124478159274122) (lf 9371972926716181774420) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584202800) (lf 7305703371390492999706) (lf 7584202800) (lf 7584202800))) (node (node (lf 84122774184073) (lf 1116991673835356184) (lf 84122774184073) (lf 84122774184073)) (node (lf 65425170161703) (lf 7822257256844736544822) (lf 65425170161703) (lf 65425170161703)) (node (lf 123709085524113) (lf 5534689829625983565832) (lf 123709085524113) (lf 123709085524113)) (node (lf 3260685) (lf 7674701312056231444522) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1089541) (lf 109960223064075) (lf 1089541) (lf 1089541)) (node (lf 3422855203) (lf 136350984929308) (lf 3422855203) (lf 3422855203)) (node (lf 35738356162593) (lf 1117015865373229114) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913024035) (lf 828747003226963980) (lf 6913024035) (lf 6913024035))) (node (node (lf 7527046280383705464964) (lf 102263910039610) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1515697) (lf 7379508371979579588652) (lf 1515697) (lf 1515697)) (node (lf 1035941177416278150) (lf 9371900862525073948744) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 60480320782378) (lf 891813891221798932) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 29139004465171) (lf 136354743804004) (lf 29139004465171) (lf 29139004465171)) (node (lf 1450033) (lf 1026919677798383668) (lf 1450033) (lf 1450033)) (node (lf 114362968260748) (lf 1117018066544001114) (lf 114362968260748) (lf 114362968260748)) (node (lf 2023603) (lf 7305676353091263610912) (lf 2023603) (lf 2023603))) (node (node (lf 50031738724379) (lf 7822257240352062128152) (lf 50031738724379) (lf 50031738724379)) (node (lf 7010591510958326464662) (lf 8265042165009354391606) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14698586323) (lf 7674521149379438624776) (lf 14698586323) (lf 14698586323)) (node (lf 3293463) (lf 936853188446388286) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074117765) (lf 136349643530264) (lf 11074117765) (lf 11074117765)) (node (lf 29140078338053) (lf 102258876825628) (lf 29140078338053) (lf 29140078338053)) (node (lf 14161633475) (lf 1144024264971190336) (lf 14161633475) (lf 14161633475)) (node (lf 15369789637) (lf 828753600296828940) (lf 15369789637) (lf 15369789637))) (node (node (lf 1433739) (lf 126450682822667) (lf 1433739) (lf 1433739)) (node (lf 129205167055019) (lf 954857684640202796) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027399367) (lf 8634112164368642523208) (lf 14027399367) (lf 14027399367)) (node (lf 62129856897071) (lf 6272631657866327261206) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117110136283269) (lf 819738698689249304) (lf 117110136283269) (lf 117110136283269)) (node (lf 1080961229026328720) (lf 1117004869854134324) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16040714443) (lf 9371999954911015813216) (lf 16040714443) (lf 16040714443)) (node (lf 17114783927) (lf 7305703376888051138596) (lf 17114783927) (lf 17114783927))) (node (node (lf 15944730714125) (lf 7822320290746845429784) (lf 15944730714125) (lf 15944730714125)) (node (lf 1116994424628740248) (lf 8265123229802647207990) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 581655) (lf 828753600028393480) (lf 581655) (lf 581655)) (node (lf 3162407) (lf 8781541996272953114686) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9739988966106397196292) (lf 16644136988) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15369281669) (lf 1026930672914726940) (lf 15369281669) (lf 15369281669)) (node (lf 97926681079912863791333380) (lf 136354072313920) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15503777959) (lf 5682272796012252938260) (lf 15503777959) (lf 15503777959))) (node (node (lf 5435957257) (lf 1026930675263766600) (lf 5435957257) (lf 5435957257)) (node (lf 97318390292645) (lf 8486457131592242069548) (lf 97318390292645) (lf 97318390292645)) (node (lf 99740291233317385855918090) (lf 8486529206778466173004) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 140203773485287) (lf 7674728322658879438870) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 711652314142883974) (lf 8412490000317058220056) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12550824099) (lf 8855446060660679245876) (lf 12550824099) (lf 12550824099)) (node (lf 101553901283135817486237712) (lf 1144050660230021222) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3187075) (lf 882806693175001126) (lf 3187075) (lf 3187075))) (node (node (lf 12819112095) (lf 1117009266021662744) (lf 12819112095) (lf 12819112095)) (node (lf 1532085) (lf 1117019163639726134) (lf 1532085) (lf 1532085)) (node (lf 6107512858) (lf 7305766411889671651336) (lf 6107512858) (lf 6107512858)) (lf 3309873)))) (node (node (node (node (lf 1335429) (lf 3260753) (lf 1335429) (lf 1335429)) (node (lf 87046201075363972919820304) (lf 1117019161626460184) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 105015911309487) (lf 9371846811632964010042) (lf 105015911309487) (lf 105015911309487)) (node (lf 1843297) (lf 8781316788803793485836) (lf 1843297) (lf 1843297))) (node (node (lf 1663115) (lf 1035926877187244043) (lf 1663115) (lf 1663115)) (node (lf 12416508069) (lf 1053965465221333020) (lf 12416508069) (lf 12416508069)) (node (lf 8412670172896167501956) (lf 8412634141893413404744) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 2040037) (lf 828750302298767380) (lf 2040037) (lf 2040037))) (node (node (lf 5570224147) (lf 136354072682586) (lf 5570224147) (lf 5570224147)) (node (lf 7449600047) (lf 8043600170231632674868) (lf 7449600047) (lf 7449600047)) (node (lf 42336231399437) (lf 9371981933915436531796) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194289) (lf 936849887898239002) (lf 16175194289) (lf 16175194289))) (node (node (lf 88520954912905) (lf 7379517368183718068248) (lf 88520954912905) (lf 88520954912905)) (node (lf 101717107957911) (lf 8486340043499488362550) (lf 101717107957911) (lf 101717107957911)) (node (lf 8265082710607389065360) (lf 828743704423596040) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3211535) (lf 855785096081817648) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630585349) (lf 774702701744422923) (lf 4630585349) (lf 4630585349)) (node (lf 12013838499) (lf 1035926877187244060) (lf 12013838499) (lf 12013838499)) (node (lf 4362469408) (lf 1117019163908161594) (lf 4362469408) (lf 4362469408)) (node (lf 15369789603) (lf 7453178237092054122508) (lf 15369789603) (lf 15369789603))) (node (node (lf 647185) (lf 1035930175722176523) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 819749694476828716) (lf 1400875) (lf 1400875)) (node (lf 4899528773) (lf 8855419050058031251528) (lf 4899528773) (lf 4899528773)) (node (lf 131407411765419) (lf 7674737328758622568468) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 29139004465157) (lf 136354877718539) (lf 29139004465157) (lf 29139004465157)) (node (lf 62126769446957) (lf 7527172400960118521908) (lf 62126769446957) (lf 62126769446957)) (node (lf 5436465227) (lf 1117021365078933594) (lf 5436465227) (lf 5436465227)) (node (lf 135255098540210) (lf 855785095008075808) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 85232590831888008332066826) (lf 8633913979596758794264) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653869361651826838) (lf 8855337975369133785142) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14698569875) (lf 7453178234893030866952) (lf 14698569875) (lf 14698569875)) (node (lf 3277083) (lf 936856486981271620) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221798021) (lf 102258473926667) (lf 13221798021) (lf 13221798021)) (node (lf 10773132750418740527108) (lf 1144016568389681180) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 46734143692867) (lf 1008922871206674496) (lf 46734143692867) (lf 46734143692867)) (node (lf 1892455) (lf 828759097855049740) (lf 1892455) (lf 1892455))) (node (node (lf 1695879) (lf 16643522571) (lf 1695879) (lf 1695879)) (node (lf 8633913991695816810634) (lf 7527172396562072010796) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114912455598217) (lf 8855491107652069310536) (lf 114912455598217) (lf 114912455598217)) (node (lf 110620845065368920025317422) (lf 828753600967917590) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7822230218758660702340) (lf 1008889885857382424) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3557187619) (lf 8634031088580233429044) (lf 3557187619) (lf 3557187619)) (node (lf 1712209) (lf 8634112179761805312100) (lf 1712209) (lf 1712209)) (node (lf 16712122552) (lf 936849888569327652) (lf 16712122552) (lf 16712122552))) (node (node (lf 17594132414476) (lf 8486403077401597247512) (lf 17594132414476) (lf 17594132414476)) (node (lf 34088820293658) (lf 1117012566569861174) (lf 34088820293658) (lf 34088820293658)) (node (lf 696345) (lf 6494019600652427411464) (lf 696345) (lf 696345)) (node (lf 3309863) (lf 8781541999571487998020) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740205143287027277830) (lf 819749693805658123) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1368103) (lf 136352864206876) (lf 1368103) (lf 1368103)) (node (lf 125907840311491) (lf 1080987063388209216) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941383) (lf 7231799298206673846292) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 9731940489) (lf 1053952273296474184) (lf 9731940489) (lf 9731940489)) (node (lf 95119232770189) (lf 8412697176895033917484) (lf 95119232770189) (lf 95119232770189)) (node (lf 129206509478091) (lf 1117019165116121164) (lf 129206509478091) (lf 129206509478091)) (node (lf 140203773485231) (lf 6125039693076896153626) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1253401) (lf 9371720692151699734552) (lf 1253401) (lf 1253401)) (node (lf 3557179428) (lf 1117018063993864244) (lf 3557179428) (lf 3557179428)) (node (lf 123709085573325) (lf 5460866824533992112136) (lf 123709085573325) (lf 123709085573325)) (node (lf 3318163) (lf 1071957877524906022) (lf 3318163) (lf 3318163))) (node (node (lf 1302683) (lf 8486484142194890063896) (lf 1302683) (lf 1302683)) (node (lf 1564735) (lf 1117024661197946934) (lf 1564735) (lf 1564735)) (node (lf 14698504347) (lf 7674728314962298044424) (lf 14698504347) (lf 14698504347)) (lf 3350935))))) (node (node (node (node (node (lf 548869) (lf 3342661) (lf 548869) (lf 548869)) (node (lf 35736342749213) (lf 8486511163792654336024) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738356211759) (lf 1026922976333267002) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101288607) (lf 5903624713299868942348) (lf 15101288607) (lf 15101288607))) (node (node (lf 110511187435657) (lf 1080958476085461003) (lf 110511187435657) (lf 110511187435657)) (node (lf 10847144912193109417990) (lf 1035944469373550620) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125908377215173) (lf 1144039658134208576) (lf 125908377215173) (lf 125908377215173)) (node (lf 16175128805) (lf 6125012668180596998164) (lf 16175128805) (lf 16175128805))) (node (node (lf 11879456905) (lf 136353132675079) (lf 11879456905) (lf 11879456905)) (node (lf 792728653582860428) (lf 1117015864433705004) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 129206509461699) (lf 9371927890719907987540) (lf 129206509461699) (lf 129206509461699)) (node (lf 8855513644349823500462) (lf 7305631313796454940698) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2214797335) (lf 7822230218754297856024) (lf 2214797335) (lf 2214797335)) (node (lf 12148170901) (lf 9371981916323250487348) (lf 12148170901) (lf 12148170901)) (node (lf 123709085556937) (lf 6272523563778688778248) (lf 123709085556937) (lf 123709085556937)) (node (lf 3227913) (lf 7674737338654227218470) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 1008894837821472912) (lf 1144050654995529752) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 140200551833775) (lf 8412670162993851039802) (lf 140200551833775) (lf 140200551833775)) (node (lf 1859683) (lf 6493929530858903093260) (lf 1859683) (lf 1859683))) (node (node (lf 81000833945388945089052676) (lf 136351522578484) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416508041) (lf 136354743484444) (lf 12416508041) (lf 12416508041)) (node (lf 6912811079) (lf 8043735289215570313288) (lf 6912811079) (lf 6912811079)) (node (lf 2040009) (lf 6272631656766815633428) (lf 2040009) (lf 2040009))) (node (node (lf 10403111059) (lf 136354475335776) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 7379535397975390371892) (lf 11745452199) (lf 11745452199)) (node (lf 43985633050636) (lf 9372026969911710318676) (lf 43985633050636) (lf 43985633050636)) (node (lf 974899) (lf 7674737332057157451802) (lf 974899) (lf 974899))) (node (node (lf 828750302635278484) (lf 8633895965198249279512) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 105015642841255) (lf 1008906378532094006) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728595) (lf 5903633718300100444168) (lf 1728595) (lf 1728595)) (node (lf 3178773) (lf 7305766433879904206896) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630683653) (lf 954846692946640920) (lf 4630683653) (lf 4630683653)) (node (lf 12013887651) (lf 100059853537308) (lf 12013887651) (lf 12013887651)) (node (lf 13356277955) (lf 918844280247222336) (lf 13356277955) (lf 13356277955)) (node (lf 15772442787) (lf 828750301761896460) (lf 15772442787) (lf 15772442787))) (node (node (lf 81605370723245044590002182) (lf 1144016568389681163) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884532267570048622602) (lf 9371765739143089799212) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436416069) (lf 1117015866312753224) (lf 5436416069) (lf 5436416069)) (node (lf 129207784521898) (lf 7305604289999667413014) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 83418980840614172431630340) (lf 136355549077616) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11879702701) (lf 8486403092794760036404) (lf 11879702701) (lf 11879702701)) (node (lf 7449731143) (lf 9371972933313251541088) (lf 7449731143) (lf 7449731143)) (node (lf 974951) (lf 7305766425083811184672) (lf 974951) (lf 974951))) (node (node (lf 837756402512576650) (lf 954846689523925016) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12416639129) (lf 1117004869988352054) (lf 12416639129) (lf 12416639129)) (node (lf 46734747664404) (lf 7305631303900850290696) (lf 46734747664404) (lf 46734747664404)) (node (lf 3244321) (lf 936859785516154954) (lf 3244321) (lf 3244321)))) (node (node (node (lf 319495) (lf 116553869918219) (lf 319495) (lf 319495)) (node (lf 125905692565667) (lf 131948912050204) (lf 125905692565667) (lf 125905692565667)) (node (lf 46734412161093) (lf 136353669611584) (lf 46734412161093) (lf 46734412161093)) (node (lf 531481387455791142) (lf 909828289194442764) (lf 531481387455791142) (lf 531481387455791142))) (node (node (lf 1187857) (lf 954873077803057159) (lf 1187857) (lf 1187857)) (node (lf 26941055131661) (lf 8855337969871575646252) (lf 26941055131661) (lf 26941055131661)) (node (lf 50033081294923) (lf 1144050658216755272) (lf 50033081294923) (lf 50033081294923)) (node (lf 140203907735787) (lf 7305703369191469744150) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3691192343) (lf 136349642620952) (lf 3691192343) (lf 3691192343)) (node (lf 12282405043) (lf 8412697181293080428596) (lf 12282405043) (lf 12282405043)) (node (lf 62127843418185) (lf 1117021365750022244) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523726910) (lf 7305793448880598712356) (lf 8523726910) (lf 8523726910))) (node (node (lf 2214846487) (lf 8043699234030272217112) (lf 2214846487) (lf 2214846487)) (node (lf 12819325083) (lf 1117015865104793654) (lf 12819325083) (lf 12819325083)) (node (lf 6510256153) (lf 7305703361494888349704) (lf 6510256153) (lf 6510256153)) (lf 3260715)))) (node (node (node (node (lf 286739) (lf 3162443) (lf 286739) (lf 286739)) (node (lf 35736342732817) (lf 9371954879332323426328) (lf 35736342732817) (lf 35736342732817)) (node (lf 69823350956063) (lf 7822320309438543102010) (lf 69823350956063) (lf 69823350956063)) (node (lf 17114554527) (lf 6493920523659648335884) (lf 17114554527) (lf 17114554527))) (node (node (lf 106507) (lf 1144008871808172043) (lf 106507) (lf 106507)) (node (lf 15503515811) (lf 1026940568519524380) (lf 15503515811) (lf 15503515811)) (node (lf 125907840311429) (lf 1080992560946430016) (lf 125907840311429) (lf 125907840311429)) (node (lf 16711999689) (lf 7231817312605183361044) (lf 16711999689) (lf 16711999689))) (node (node (lf 14027202705) (lf 1008922871206674443) (lf 14027202705) (lf 14027202705)) (node (lf 4228259887) (lf 8634112148975479734316) (lf 4228259887) (lf 4228259887)) (node (lf 8634004080183119200394) (lf 1117015867118059604) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1974385) (lf 7305658335394219212826) (lf 1974385) (lf 1974385))) (node (node (lf 1677893641) (lf 8486313005409049673752) (lf 1677893641) (lf 1677893641)) (node (lf 1499191) (lf 1117024661063729204) (lf 1499191) (lf 1499191)) (node (lf 123709085556881) (lf 7305541231908302716936) (lf 123709085556881) (lf 123709085556881)) (node (lf 3178765) (lf 936849888971980842) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 123156108083344) (lf 900814488306286620) (lf 123156108083344) (lf 123156108083344)) (node (lf 1144019321196298398) (lf 1117012566838296634) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 6778806307) (lf 6051225687487578062860) (lf 6778806307) (lf 6778806307))) (node (node (lf 112711552835717) (lf 136351656763446) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450149) (lf 136355548889116) (lf 1450149) (lf 1450149)) (node (lf 927851487757353094) (lf 8634031099575349706824) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 61030076604459) (lf 828759098391920660) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14161240211) (lf 1080989262411497483) (lf 14161240211) (lf 14161240211)) (node (lf 16040452263) (lf 954862082686713908) (lf 16040452263) (lf 16040452263)) (node (lf 114912724033677) (lf 8855446081551400173658) (lf 114912724033677) (lf 114912724033677)) (node (lf 64877763379250) (lf 7305658338692754096160) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1269787) (lf 837753097870065688) (lf 1269787) (lf 1269787)) (node (lf 135802505322663) (lf 136351656181814) (lf 135802505322663) (lf 135802505322663)) (node (lf 680003) (lf 7010438362724686807048) (lf 680003) (lf 680003)) (node (lf 3162391) (lf 7674737344151785357360) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074084997) (lf 1035911486239457304) (lf 11074084997) (lf 11074084997)) (node (lf 29140078338083) (lf 1026920777309929500) (lf 29140078338083) (lf 29140078338083)) (node (lf 13624729795) (lf 1035937872303685696) (lf 13624729795) (lf 13624729795)) (node (lf 6778798116) (lf 7674566187574735667212) (lf 6778798116) (lf 6778798116))) (node (node (lf 1433745) (lf 119852807749643) (lf 1433745) (lf 1433745)) (node (lf 129204227498147) (lf 1116994973712465964) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912455614661) (lf 8855464086054305038408) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826572574827) (lf 7010483406417541988374) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 99516071190661) (lf 139654620864638) (lf 99516071190661) (lf 99516071190661)) (node (lf 16174686381) (lf 9371846808334429126708) (lf 16174686381) (lf 16174686381)) (node (lf 16040730831) (lf 9371981940512506298464) (lf 16040730831) (lf 16040730831)) (node (lf 16712130791) (lf 7674737335355692335136) (lf 16712130791) (lf 16712130791))) (node (node (lf 8043618172539877081226) (lf 1080947480969347096) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622837) (lf 8855392018564662329398) (lf 16711622837) (lf 16711622837)) (node (lf 117112082825364) (lf 7231862342004387381256) (lf 117112082825364) (lf 117112082825364)) (node (lf 3227941) (lf 7674728344649111994430) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1368199) (lf 16643227655) (lf 1368199) (lf 1368199)) (node (lf 15369347237) (lf 954873077803057180) (lf 15369347237) (lf 15369347237)) (node (lf 46734412128261) (lf 1035947767908483136) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040911047) (lf 8781505939988143390732) (lf 16040911047) (lf 16040911047))) (node (node (lf 5435957261) (lf 1008916274136809483) (lf 5435957261) (lf 5435957261)) (node (lf 26391299309580) (lf 1117004869317263404) (lf 26391299309580) (lf 26391299309580)) (node (lf 58829979639883) (lf 9371900864724097204300) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507192058031) (lf 936849887629803542) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 100615985504407) (lf 7527046284777389129752) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550856883) (lf 9371927873127721943092) (lf 12550856883) (lf 12550856883)) (node (lf 62127843418129) (lf 1144050660095803492) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114718399) (lf 828759099599880230) (lf 17114718399) (lf 17114718399))) (node (node (lf 4228112407) (lf 8486457120597125791768) (lf 4228112407) (lf 4228112407)) (node (lf 105015911211163) (lf 1117018064128081974) (lf 105015911211163) (lf 105015911211163)) (node (lf 50033349713947) (lf 936849886690279432) (lf 50033349713947) (lf 50033349713947)) (lf 3211569)))) (node (node (node (node (lf 1106053) (lf 3178833) (lf 1106053) (lf 1106053)) (node (lf 53330676293649) (lf 1117018062114816024) (lf 53330676293649) (lf 53330676293649)) (node (lf 96114251527134608856825886) (lf 8633977048683239768122) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1144037465285836958) (lf 7305577262904345001996) (lf 1144037465285836958) (lf 1144037465285836958))) (node (node (lf 1155211) (lf 900818890580885556) (lf 1155211) (lf 1155211)) (node (lf 127005875298467) (lf 1144034160575987740) (lf 127005875298467) (lf 127005875298467)) (node (lf 8412634141899923931268) (lf 7822338331533634011208) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175112393) (lf 6125039689778361270292) (lf 16175112393) (lf 16175112393))) (node (node (lf 1812111379) (lf 136353670062164) (lf 1812111379) (lf 1812111379)) (node (lf 7449468971) (lf 9372026947921477763116) (lf 7449468971) (lf 7449468971)) (node (lf 1679437) (lf 8634112170965712289876) (lf 1679437) (lf 1679437)) (node (lf 62129789599792) (lf 855785094605422618) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 88520954929289) (lf 9371756720948718764056) (lf 88520954929289) (lf 88520954929289)) (node (lf 531458844581576742) (lf 8043618185729653817398) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 132505178546321) (lf 5682263782215928414216) (lf 132505178546321) (lf 132505178546321)) (node (lf 3293453) (lf 8781505956480817807402) (lf 3293453) (lf 3293453)))) (node (node (node (lf 872488965) (lf 112159246352395) (lf 872488965) (lf 872488965)) (node (lf 2886000675) (lf 900818886352863260) (lf 2886000675) (lf 2886000675)) (node (lf 4362584112) (lf 8855464078357723643962) (lf 4362584112) (lf 4362584112)) (node (lf 15504023779) (lf 7010456379322219577356) (lf 15504023779) (lf 15504023779))) (node (node (lf 918828891648401546) (lf 900822189384204346) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1450121) (lf 8264952087519248678956) (lf 1450121) (lf 1450121)) (node (lf 1035941177349128326) (lf 8412697192288196706376) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 58830449360938) (lf 936849887495585812) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 29139004497941) (lf 1080990361923141643) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416622125) (lf 1035926877187342388) (lf 35737416622125) (lf 35737416622125)) (node (lf 112713499443340) (lf 9371972930014716657754) (lf 112713499443340) (lf 112713499443340)) (node (lf 1859795) (lf 7305703374689027883040) (lf 1859795) (lf 1859795))) (node (node (lf 50031738740763) (lf 8043618169236979400728) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651925158) (lf 8412616117599299239990) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14295916739) (lf 5903651732698609958920) (lf 14295916739) (lf 14295916739)) (node (lf 3162395) (lf 1071961177267748926) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221601413) (lf 1143997877296545816) (lf 13221601413) (lf 13221601413)) (node (lf 55528894341157) (lf 900822184887795740) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235375299) (lf 954875276826345536) (lf 15235375299) (lf 15235375299)) (node (lf 125909316706469) (lf 7305658327697637818380) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695883) (lf 128652189450304) (lf 1695883) (lf 1695883)) (node (lf 129205167022243) (lf 981879282807078956) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912455614601) (lf 8855473093253559795784) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826572574799) (lf 6493992586751244533782) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 810731505810817156) (lf 83567178907672) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1466419) (lf 8265096207105371308084) (lf 1466419) (lf 1466419)) (node (lf 1695943) (lf 1117024664016519264) (lf 1695943) (lf 1695943)) (node (lf 16577781943) (lf 855785095276511268) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143888187405) (lf 8043681219631762702360) (lf 18143888187405) (lf 18143888187405)) (node (lf 1531963) (lf 8412697182392592056374) (lf 1531963) (lf 1531963)) (node (lf 64876689539094) (lf 7231871349203642138632) (lf 64876689539094) (lf 64876689539094)) (node (lf 3211559) (lf 8781587032269226901566) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760533807327459983364) (lf 810742499986800684) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125905692565637) (lf 1035937872303685660) (lf 125905692565637) (lf 125905692565637)) (node (lf 112713432342723) (lf 1026943867054456896) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407143526599) (lf 5903633724897170210836) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3288604689) (lf 1026930672914726923) (lf 3288604689) (lf 3288604689)) (node (lf 11879686315) (lf 1117009267363840044) (lf 11879686315) (lf 11879686315)) (node (lf 99740291233317385788735498) (lf 8634103159368411021388) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411994831) (lf 7674737329858134196246) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 819738705199775878) (lf 8486276976612030644248) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12550824083) (lf 1117015864970575924) (lf 12550824083) (lf 12550824083)) (node (lf 101553901350691461298487312) (lf 1117024664687607914) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3195139) (lf 891813892429758502) (lf 3195139) (lf 3195139))) (node (node (lf 1319071) (lf 9371900836136794882072) (lf 1319071) (lf 1319071)) (node (lf 1532077) (lf 9371981917422762115126) (lf 1532077) (lf 1532077)) (node (lf 50033282596890) (lf 7674701293364533772296) (lf 50033282596890) (lf 50033282596890)) (lf 3162431)))) (node (node (node (node (lf 1597573) (lf 3293521) (lf 1597573) (lf 1597573)) (node (lf 87046201075363972919787536) (lf 9371981900930087698456) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 105015911309471) (lf 7822338323837052616762) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510223393) (lf 5682272791614206427148) (lf 6510223393) (lf 6510223393))) (node (node (lf 1155085) (lf 1080962874132037643) (lf 1155085) (lf 1155085)) (node (lf 11208532105) (lf 1080987063388209180) (lf 11208532105) (lf 11208532105)) (node (lf 1630279) (lf 8486421118188385828936) (lf 1630279) (lf 1630279)) (node (lf 1876169) (lf 7010483405318030360596) (lf 1876169) (lf 1876169))) (node (node (lf 10134659219) (lf 136354072313867) (lf 10134659219) (lf 10134659219)) (node (lf 11879702699) (lf 8264961099116549947444) (lf 11879702699) (lf 11879702699)) (node (lf 44535388872717) (lf 8855491114249139077204) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507191877809) (lf 7231979445490303877146) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 101715631349909) (lf 8043600154838469885976) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015777091751) (lf 1116994974383554614) (lf 105015777091751) (lf 105015777091751)) (node (lf 8855378520966094717072) (lf 7231790284410349322248) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3244303) (lf 882806693846089776) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409392645) (lf 774702708119928856) (lf 1409392645) (lf 1409392645)) (node (lf 15235063971) (lf 1053941275965161500) (lf 15235063971) (lf 15235063971)) (node (lf 1597507) (lf 9371981919621785370682) (lf 1597507) (lf 1597507)) (node (lf 15772475619) (lf 7674539165976971395084) (lf 15772475619) (lf 15772475619))) (node (node (lf 253963) (lf 1053944576715079738) (lf 253963) (lf 253963)) (node (lf 58827831877675) (lf 7379517379178834346028) (lf 58827831877675) (lf 58827831877675)) (node (lf 40136939708425) (lf 1117012567777820744) (lf 40136939708425) (lf 40136939708425)) (node (lf 129207851638955) (lf 7674755343157132083220) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 46732801187861) (lf 136354878021734) (lf 46732801187861) (lf 46732801187861)) (node (lf 62126769446929) (lf 7822320306140008218676) (lf 62126769446929) (lf 62126769446929)) (node (lf 5436465223) (lf 1117024663613866074) (lf 5436465223) (lf 5436465223)) (node (lf 2023543) (lf 882806692772347936) (lf 2023543) (lf 2023543))) (node (node (lf 85232590957989897410068490) (lf 8855274908481676066840) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653868811560468630) (lf 1117002670965063734) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 981901281160872082) (lf 6493974564656153624584) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3293467) (lf 1071964475802632260) (lf 3293467) (lf 3293467)))) (node (node (node (lf 7231862348606289805445) (lf 4295196683) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10773348923200854310916) (lf 109955995140124) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55530236715075) (lf 1026937269984591936) (lf 55530236715075) (lf 55530236715075)) (node (lf 61029808136231) (lf 7305703363693911605260) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433759) (lf 16644137024) (lf 1433759) (lf 1433759)) (node (lf 8633913990596238000266) (lf 7822320301741961707564) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13490495625) (lf 1117021363870974024) (lf 13490495625) (lf 13490495625)) (node (lf 110621361578709332567638062) (lf 7305658333195195957270) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 954862087049461892) (lf 1026904284635299864) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3557187603) (lf 8855392017465150701620) (lf 3557187603) (lf 3557187603)) (node (lf 53331750412365) (lf 8855473108646722584676) (lf 53331750412365) (lf 53331750412365)) (node (lf 2089087) (lf 1071957877390688292) (lf 2089087) (lf 2089087))) (node (node (lf 15944663597068) (lf 8633977029991542095896) (lf 15944663597068) (lf 15944663597068)) (node (lf 34088820228122) (lf 9371927874227233570870) (lf 34088820228122) (lf 34088820228122)) (node (lf 794697) (lf 7231889363602151653384) (lf 794697) (lf 794697)) (node (lf 3326247) (lf 7674755370644922777670) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9731907717) (lf 94562295316491) (lf 9731907717) (lf 9731907717)) (node (lf 56628540137507) (lf 1144024264971190300) (lf 56628540137507) (lf 56628540137507)) (node (lf 125908377182403) (lf 136354475016256) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941351) (lf 7305586274501646270484) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10805715085) (lf 1080973870792310856) (lf 10805715085) (lf 10805715085)) (node (lf 11611234445) (lf 8486484153190006341676) (lf 11611234445) (lf 11611234445)) (node (lf 120410282221763) (lf 1117021364139409484) (lf 120410282221763) (lf 120410282221763)) (node (lf 140203773452495) (lf 6272613645666841002010) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 18143619768341) (lf 6715425574329711493144) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557179412) (lf 9371972909123995729972) (lf 3557179412) (lf 3557179412)) (node (lf 132505178595533) (lf 5534653800828964536328) (lf 132505178595533) (lf 132505178595533)) (node (lf 3326211) (lf 7231979452087373643814) (lf 3326211) (lf 3326211))) (node (node (lf 12819095703) (lf 8855419023669752184856) (lf 12819095703) (lf 12819095703)) (node (lf 35738356244535) (lf 1144050657008795702) (lf 35738356244535) (lf 35738356244535)) (node (lf 120410684874907) (lf 7674737322161552801800) (lf 120410684874907) (lf 120410684874907)) (lf 3178821))))))
set_option maxRecDepth 524288 in
private def p42209 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40927f4c06f1fd1451619890c08fc31f8416251438e921cba6d1c06d03e606640b94d919b4607546c851418122045c0e881baa27f1914019513d823e05de0368176a27714bc2cf51398dfa0cca858c0f3216144de07f822482f301b40bc513580da07cc0cb8172a1330c3c07b843506811ef604981ed07b21ef40dd47e3a1321f8a86bc1ed00ce0e4c86b50198c46406225bc071096d44ce0fb861a8f7b1ef416450af83ee18623ded0af0f79437e086859e8fbb437c3ee48158ffa20523dbc82f0f6d44c62a78534a25f023c07682eb00820292867c015219e1f72896c11502fe05a2895c02f093544a61ad872ea24f07cc07251258062126a891c16d026142e685c82c89ff7026c7fd500180a24002851c32b0e1917be2f7872e850b019c14247a180d6428a063c7a1018d4486087854b01c9447e2d68ffca23b043c848c54d01c9295684880a8948b29142058a54a2370d2c07247ad904e1eb288cc7110ae9445e21a8218a22b20243c15113878e0eda87bc06f09aa43da84ad095018d41be189906e902320c4408511181360c7c0724511813a14423cdc063018e1e6c417878300f20014839435186a20392887c10b044d145604e8514a21b01bc19080e4a21713242b951098a9a186a883c393210144162ad861aa2071d2c39750f9a1f21452880c037015143fe1528722a1fb14f40318445098612b287dc8170ae943e601280e4a1ef19d425a47a58f4a031a87ac0c70f3620bc3c18078a1e71abc27b50f18f0e206a877c79b018d41ce8398284a1d3018c87450ed8f0e1fc2875c0f100fb018c03e50e9807601d2873c18501e20c34840509f886a0d12840c063213e208c3ee8283001e0014840509f80c61e2c3da909ea12b425414347fb904e1fea842c015018e42143bb47e990461fa2872c1ff076d438e08f90e180da08040ba4803905a200a86fc8230f7d424684880c68f3b1e7406350dd8072018c07881d100ee1ea40a150db80c603a4052807721b31e1c3c950d7823205a2161c3d9058543561918430a1a7024c16150d1880a10da857c8270fcd2d7641087fd0f312a263f488230f2d28fe04b8101060242ba3bec77d1041258e4b1899116ba04e451f496392c604dc09d8a8892c727c409f8962a19f208c3bd47a38f46031a819c35b06fd1f863f09033068143362c68722a1971d0c3b250c985520efa863c36108220f72862c0ff20d11ea63d488310f09430e1ad83dca183153c072478181fa1e0285fc105044942f61ad837ca1770b1485cc0c7210a1f8a85bc82f0fc11f6641687d8a16b1f1c3c3c82d0f0d42c603390b0a1671f8c84c8342a05b013481650b1807201d23c8c8310f2141b68368342a15f015405850a58126019c11b90a5058a1f5c856c8310fc5425684a87d8a157019c85250a983ca074c06380a721231e6c417878e8fab03b417583428f03025c02580b08efb031c3c087a48eeb1f543ee87750efa1e0c40690908f3f1e7c0635091a12201e2853c0c7095a1e7c405c82d1015429611b8284a147138404650a18232424a84fc075000605a284ec0a50682426e3c8909990621fba84bc09d0a920392849d093018d4256416879ea1271e8481581688feb1df43fa5091800e12b2834c09720d11ebe41787aea11f01d4835c0c720d61e0a846c8270f7941fe83f87d4a11707ac0b45089905e1f523dcc8310f71421e2a9861a901320bc404508590621e72841c7c30435072e04c81ca8f671ecc41387daa10305a403a87af20ff20bc3c1507d8432050c83dc7c520f320c43d45071813641c2811c09d204541de3be87dca0eb18ac35850738fba031c3be87a2a0e30ca416e41cf8132073a837c2370505073e09381cea0db031c3f6906b905e1e6a834c0530161419e3a08762a0cb1574298442f8132073a216c42f01be10b2831c0e108611bb63768770a0c312042e542438486091439e505f836a076a82ec335086d416e0718618a0b3409c01950578e8a1d9282ac2150871414e2d685f2a0a3084c21c504f82ce0e62826c5910e45412e3a68770a09300b40178648a08f092419582daa08b0ca416c5043864e0b6a820c48b0a6116ce2d585b308e600543ff882f0ee5169628185308b37166c06885a4a07f006c0178494a07b08ec17d82d8a077155c80b4fff889e3ffa81cc09d0aa2113c28a5037823e055a81ac3430faa40ce41787eca06303340688612a05f155c10086128fef20bc3fb44af80e212ba816c06b020a0674046502b904e1eca339c4b10cd719ac339873ca053035c06e8032a04f08f411f873ca04b01c42a884aea047154c28a5021962a0fdc621501f820a07cc0cb8224a03b156c072501b824a16fa80cc54d202f07dc30950158a7a15da809c193023e0562117c0cb01b208aa114c22f019a08a2808c3f71815403e3a6875ca01b188c805c54d0b45402606f822aa00f042c1aa50058e9a1d4c3545003864a1c2a7ffc09d0aa2143230ac09d08923ffa308c61501c21842800c06b021213740464fff8a52152428642798a96135c257426984f209a40194ffd89da17c27fdc32b05b93fe612082d89fef13b435a4ff589da17da2c0c5810b2a03927f9c3cb0eb93fc609781c89fdf16dc2dc80329fdb0cf438c4feb86c20ffc1ed4fe984820c9c14c4fe78b5a17c27f2cc7f0bbe314a7f1c33d05d93f862b3857119e5) (q (ReplayFast.packedGroup 6 0x19043ab873ca4eb110c2208fac8fc70c2c1a087e321a549ce185823305ca0b12938c51b05d602a484dd09b068549be0fc812702f523562a888d4a4db07ec1f78329085549ae1f79044878b1d441e2875ca4d3040405a5267857e1b3c7cb52658c521cba931c6290c9d058609081c682b7058400d815aa4c31b3c3b1525f8902174a92ec5b520c1496e2da85ca927b0cac81e49378ab61c2a46ac44f096122162d485c686a323541a8888491ab24f4047809305de2354351833d126d127612b82f08927124c00f849ca4b3015c29684490929495e1ac837ca4ab1ce432d52538b6a1732928c72b0c99493e2da85d0a49b10141ef524b811e024c91652498e361b02923c2730719491624385d2a487022c0d652418b26189291fc367071948f6245865aa47718e4360523988b6172a91bc091012a485a91ac329086148ce3e68818a4631c94326489d8c7a18ec01943518122024c1fb83f911390d261a48350a45f1bcc072522d867a0bba915c13f03bd48a604880950b5a17da45ec3fd08710b4616886c2913b22f444e922786b60f82912c23b05b5488e04a808f244315ac291521f8122023c90ec21303b9486e2a6859901c9486631586b6a42f16ac2fb480d80ce203440590770f3e002c1425215812a15144125213812e03fc072521180ae02ca907c3d9083548362888515089214e2905c10d236d4456256911500f148260f891f6a40f075c05252058c7e1b02901c0ed0a3a010c0545201807a12fc256911500ed47fe26284cb1f5547f602580b2a3f700840e451f983f2049c0e351f78bf63fc28fac71d06a9467e052919f043547ce1e3817aa3e307bc1c98168a3df19642e6849aa3db04848f5c1f1038d42ce1728233216547a6071859ea3cf07fc0ba513f8c8e44fa8f2c5ed0c25478e2a686188cfb00bc0918125096e19de33b867d0e794786324873c9d03063c0c48e80a3bf0c8c1aa51dd83ea08928edc45308a21cf285cc093062a0f6485c50d7a0fe0a123d9c39321ae1ecc14151d98726045483787b302d1475e8808494a3ab006c0ba51d38a9612c28e8c11f032a05d28e7c5ab0be1473611890e920fe0a0a8e5c06d03fe0392116c6230459472601b84c90a3e471e03b91c5a1b2029a8e1c1990449470637386c4a24f01b489351bf8c5219428dec0e9006e01d28ddc3170f3d46e6071859ca36f188c11551b5840610aa8d9c3d903da06ea8d8c323040644728d7c203203946b631f86c6a357187c2b951a98dd203928d3c11f02f545160ff806d2289469632e84b0a34700bc25751a18436029c8cfc7910f8946768808498a30f156c8c3519b87620ea439e51998aae12da80ec3312039465e2ab84b4a32b18e43635193814a050c8c8c7ab0f25463e03e90f10ae546360ff83bca317111c8c4c557095d461e3b7916ea2e345c40a1510b8f0e1eac8858076a24303dc0eb803f224146161ad83daa307152c8ba51818a3e029a890c2e7224145fe29a8494a2fb06640bc517b8a9612ba8bcc61f043545de1b083dca2eb111c25751738062125a8b8c7af0f4d420e4129082a1f7209487d516f86621c2a8b6c02d04f545ae2e28144a2d3080c3095167888e12da8b2c237211242dc14182c9071e45328b1c65d096d4586813827aa2bf1e1c03c515d888e12c2879c0f3099a43ca8adc0e3085542ce18590b30589456622384d10931455e40b8572a2ab015407f9153860a02c28a8c76f066210ca8a7c659093145361eb842aa2971e1c03e51498f0e01d28a3c1030a5e02d2896c447093144860528a8905891f8604982e504661f82885c5db02894406226844b0e7943ce38885410ae943be0cf9136a13b03b402082eb213942a6086859c877b047c0ba43b5876a1cd41de47e186161f8284ec08f213929560478a54a0e7019c839509580ce42522d9c0eb215116c62d885b28ce701c4339477580d21dd23dec3150f790b0e04982c2a1cf03d4885509f861e427a86ec09521e5436e08b90dca14b023c86d483183ce44b2417c071224120b60f390e69057023c88048298626429203cc06300f101d6031807480f7018c03d407780c601da0ddc09103750a0e03382828153023c05442c581260b120dec091037906fe04881be895b01a425640a5811e0292279c09509e50a260338288850f019c143416980ca05a2278c09509e113d604a84f4814f023c05348278ad61482164c093059113de04a84f6858f024c1634779905a1de23e7c82d0f9d1eae41687aa904b20bc8774773905e1dca411c82f1049203e417880e8ffb1ff441548218ffa2082403c7fd100d200641188288fa3208c3e847c9904e1f223bbc8310eed1f3641888008eff20c43e640158efe00523bdc77b00291de63bc80148eef1ddc00a47738ee60052837c06720dd422e08c8065211545060f29140a1ef152c87b50478136411a821c09b2085411604d9044a07b026c81e427980e209e2806c10d2019143604e850c8173025c05c40b5812e02d2287c09d0a1d144e04e8512853301bc14c42e181360b8216cc09b05b10b6e04d82da85bb026c16e4ff981363fe216fc09b05bd12c603884b082e701b40b9417b80da05ea046c06b011902ce04b80b28163025c05840b7812e02da0bac06d02e93fc604c8ff0839302640e441c78132071a0e6c099039912ce03884b2896b01c425a5025889e) (ReplayFast.packedGroup 6 0x129652a80a9094a1e4c3ec828490f73aec9c4887b0562188c038806d00d64e1c6d98dc7030e01ac03882b51bce01bc6ec830d1ba208c41c4938d00d601c415a8de70196008400b81570162363c1758876a71b0e24037807100d637640368db301b60364010801707ee05840ab8dbb078e1ecc2158df4a70f01b403584bd1b5317546d8487b9d760ac4297807100da01ac0108017056a0e249c383f702ae4e3443b939105d637442ea8da890ef21dc1e392e310f54e1e75d93890a520e24297858d0042005c9c3938f0916057a9c7cebb056a0ac425c938f0712008400b83d302ad4e3e802938f0d514e46038806d00d6363c2ea8d7ea71f0e2406d80d90042005c011815707f60f1c183842b05c21bd43b8538d80e201b40358de70baa36aa9c3c0d902c203749c385c90c02186a9c3c021002e057a9aac75526a93d2e7a484c31e954e16393837ea6bf01c4037935f1f0d3af62668f689d774e14038806b1b423aec2668ebc9d7701ac03893851b4201b473f80cb002e4e2431181a50312132c75d85db108e494c8fd9387271714bc059538780e23a4475193871c2d4e262ef88ed91da249a9c2c4c527094e1e0e98838a70b01ac03685d51b2916ce2a3831b012201042d95383812216ca9c0c319220d4dfe25f8fbca29f009400b914ea323075c8c8537da6fa3c1c0ea8e4ca6fb075c0e88e3aa6f71a6424b537980e201b476981811d454dde28186c0a6eb08c49a75373888a13c28fdc0d923f54dc606d80d908654dbe15a87229b2f36046cc8d7d03a6365a6c0cd811b0607546db4d8183ae07446c0536d84ae194a8c8c0a7232205129b5d3651bd94456009800522294da601e807726cf11d43e687849b3f368425d8d9ea6cb130c2648fb8850343a43c18281104948062209200a6bf01c4037806b098213346ec48eda6be0f4c35393650bc2178c47653659096177c42253638f9a11ca9b0c7410da61d829afc0dd01b21d743a68618a6bb061c6d6535ba6b606140c58e7aa6b73a740c08ecca6b303640658226a6af102c82b535580de01b4210836f077d4d4e038806d00d63bb46f681851e814d463a39264a69f0c3483947758eea0a129a6c7370e76092a9a5c2e107ee0b6a9a4c31b05094d1e2b9915fa2be206a9a2c04b01fa02329a1c01f004a00ac01885cf9fde173a9a0d02909614cfe2ac84b0a67b0344067876f0e194cee224850ca67306a41125337822e07540de4a898eaa1dc23dfc31101da1e7a3cac5fb085d000e1ec82e70f2a06ec001800f15111e563df908d0fd21e54161800501492a261858a88a66b03fc058533388ae1cf2998c0cb0192112402d8032a65f064c0ba532d8bfa3ffa144c31305114cae095817aa6531ff436e53278922016432d53258aaa1ae422b850e9dff483429a4a85836a3bfa51dca3b264a257c09d8a84a64b04dc09f89ec9477263451d813916b1490601280170c4a49042c68496a64706d42f953218146078298fc5cd0ba616dc24b531d8ea24c6e1e4875ca63311ac98bc62b0c994c56234864ca62707d494153118be21ca4358493d8c72465449e86c0a61f140c29b530d8c521932985c0a30a4d4946928837ea6131b3431886b0a60f0f3404581a8a257006c895530580ae02e2981c09d013646b2980cfbf1be212fc7e252ff9eda3de43578f7ca1af435c03c4ec3857e059c76152fd813a025c29a52fb8e9218c439746ed8ea61bb297cc73f25ef0ff43b852f586c2104495f52f38ace1c4a978c44521094bbe399875ca5db161c3124e75813a026c8ca80970056006473a52eb8822499a974c46d0c994b9e36587629d173a7474581d31c2139d629b85350b0e1262722ce451d1a0f6473a52e586b24b82971c35906fd4b8609b837ea5bf095c85e52dd9d2a074c7044e9989ce13ac8424e379c3e38c41c98e369ceb025c04c8e751d193a2604e80970b1a14d2722c09b1d1239140e981d51d3139167448097013638340e88e44a5b713b435852d3813a0264969504f8e96413a96cc13f06fd4b5e31582bf09da1ada969c5b50c0139d696983931cea3b040eb8e1ea5ab19a439e52d3812e026477e8e8703ae38c2968c55d0e253bfe15f83e09d13025c04d80991c663bfc0eb8e88a5870d8496852c1813a026c8e04f178c56193a74fd2c11e2d3a3604b80991c933a349618e9f03aa3922746ce8d1e054b460da83dca59f0ba41f052cd8b4614d2965c03700ee436441552c987fe10e2963c02701a605ea71fc1d703a238fa962c6e70e453a3674681d71c6d4b0e0e881d31c254b0673081d31e794afe15f83daa57b091c124873ca577186406685a0a573043c2d0477380ce08c43b952b79e8a074c78f52b581da03dc6c152b384620972958c10105f202d2957c1fb07de071a956c10b255707d407252a982164a9e0fb80e4a54b156425a42f5863e0bd4951c23b05b14a860fa9286a53f013c046529d8da6338a94dc5ab0be54a663158650a52f146c28c8e14a52b0cf421b52938e821d92948c1891c051ea60a187a900ed4a3e08680ff1c3542ce35790b2a51b00dc28d80a695130b9c0528a8921a54a2e35784f2a51307ac08c81baa4e301049385287864610aa942d0d9014945ae023916aa507026c19480e4a50303cc03a527f8996171403b87a9028949f6173823721a549ee02e8032a4f308cc17490d2a4ef))) (q (ReplayFast.packedGroup 6 0xf4c354422f8a5218549298494804738ac0c080f3007212e4038822f26be42c43c187850f5e1e443bf82b11d7a008c2668e72804708c4012801700460bac28b825f0c96125a011c0710046029c05481d5271a0b8c17388371e1649ac7a94e2b81e600e403884b900da13340c78ef700ea1e143c587910fea249c7158e3b0a2e02a417582b11db538ee036807100de3b7c18680dd0196009400b859f092e1c3c32c834305d63b6a493c0cb002e4e2a48ec2eb014920de038806d1db63d8c08a91f088bb0b0c0388061045e11723b9c33d087908be311822e88bb13342658fda80c301c40308f4108ba0ad479b445d909e01c403680611da604540378f2f1e8204cc161937901b20084858830d0f0642dc3d791f11e8e11743b98e4d26fa4abc0e38f3507ae49f23b9c84f05860184038806d1da60454099937900de3cbc85887830f5e47c43c587f5061a03cc065801701620b8c21c834088bb01c40368ed3022a04cc9bc806f1e5e42c43c187850efe41e43c880f3007212e40a285c1123a3d3c4938f4908ce11740538e4d05623cac3b98095106e14ac7a6492780e2009400b84950a2e14bc0538e4c923b01bc0388f2f01e612e40658025002e15742648f4b229e125424c8f2b0a2e192c11880a704be395c726484b840e0d02423c07100420c3418c83131f4e4abc7c5406180c2189442382c3109e062c2ef89271095211e161884f031604cc036806b0346177c425406181b201c4036802100c2079c0f281e91d8e4c7c77840618972037406588470b3a145c2d182c3109e2474390870f031603c401c80db01b201c4036806100ea1e0c3c2878b0f5e1edc3c887f50f6238ac72f8831213e0e3c736842b07ce0f5c8a08e3a923b037406584b9108e168c2ce82c3109e062c0788039002e14bc29580750f061e2c3fa91530e422472787c31b06263e6a48ec70f01e200e4038806f00c21c6c48e8f0f1f0a3e2418892149e1f03c40658017061a0d0c72bc2e3016124760388fad012a01c4037806d1ee23b9c7d58f55022a49d43b948478586213c0c580f10072211c8a487c6908f1874161884f031603c406c807100de01b4010821b03ae211c72b937d1c56071c1f383eb1cda476472c48478196005c059852f0a56032c00b80b103a2062c078803901b201c4037806d00c2008417f830507ee071c7928f0b1e263c8c7878ec7088643a408a88470f091ec60eb87b0908f024c11b87768f6303ac05342c3909e01ac038806d1b6637b409984b901b2032c0128021002e4e244238dff0306176c2638dfb0c4a24746fa82c31b7647ec0e392530bfa0fdc058917e858701ac038806d1b6604540378dd923e21ec483c90ad0632032c00b92891b1e455405882ff1ba20b8c6f0823105854a2601f81d502892476035807101b603649cc8dbb251210ac218860501b2032c11283cb123a21c40da88c2a51301ac038806d1b660454065801707ae0fdc0588d8f007e075494481450f561eea9ccc0d900424c7e1f381c6a343075c8d04847909e01ac038806d1b664e243118dc702fe045409984b901ba032c98f859f0a2e06942ed88470ba614bc6c79191807e03ac8c8531f909e01ac038806d1b664e243118dc702fe04cc2c6862300d601b425c8017034a176c42988470d2a4c7a9cbc7370ba137166e28dc90976371a9cac4bb1b694e4e1c9882ca71f1e0c03a538d85d602a29bdc38f212915de3be8576a6e308c41415353880a499a95ac2bf1fd549063698660a1571b4c2059066924f0f4c493487b898a13347e1484f90f613144274fd98042005c75dc3f902ad21de11b907290af095c1c0484f9d764e2443d8071109e13349c78fc290a30c4c855484fa71221ec31184b901ba036c038806d00d6132c43b8fb903564d4c95a858d10a2214c3ae874f0e9a1c2c42788570da63f1252ad37b0b3d21de43d84cb2712188c43b924114aa03cc38d858d0c46037406d80d900e201bc03680251e923bcc7c18fdd030a20b41c9830d270e0e3c7e58e7126e210ac01b860507ca01d42868f990f063f643579164a4831c8403891ff14ab1a64920487790f6132c9c48ebb0c4601c49c68f4910ee0ad48ff487780e201b4779806f1f0620b41c783931f96036c06c842b00e2008400b838907ee0f940ab8a5510ee3e641738e70a71b032c25c80dd0b3e145c9c48ebb10f6188c15885290a5e4e3425c8ebb066a0e241588021002e057c0ab85c909160f4c354939310ee251c19e88daa727037406d80d900460fdc183816105c2180490286f50c354e4615e8feaa71b0e24038806d056a3b9c79b8e5f1eaa0624078803721d21e143c8882b014e0b8c17481d31f160fec1f58f1490f74e2475d887b271a4e3e312819f0042005c1c48156a71b01c40358da99bda13046f7487b80e201b4035887b1bda17546d6487ba7123aec2ef887b097201c40358da9256a4e1c6c784bd1b1936a606584b901ba167c9c78da88fdf1dfc3f752b581964e326f3c2eb20d936a6311807100d61c841c48da91bcb379425e8de69b5301c4036806b256a36a46fd52b580d6027c95a807100da12f40218db31b8e061c0f39391233e0bac1588dd0a7230364038806b0042005c0e9815f1b7647dc2e5538f819612e49c6c0dd0b3e009400b937aa70f032c00b80b2894b0c3411882eb0949295606580170161) (q (ReplayFast.packedGroup 6 0x1c52a4ec33d2929526e2b580a30a45526619e8714a92f15ac38c4f158ea63c52a4ac2130879524e1758380a483129c92054918b5a4f4aa47c34b057552369718ac4a91718c46b0548989ca3f9aa43c213087552165ee8c7508163502a41c7572903190c39e547f80a6040405842978e6e1ccc14b8684a8fb16d42e5925328f71124a3cc05b092d51de1e39426a8eb0a3c321824aa8e748e43265471894e059c776546fa7d6172aa36c13324a551ae09985cca8d316d402e80590ba1519e2058436a8cb0dbc1f9546388da11ac6505461803e4cd2a2fc05d0931517636d87410ec1509e14a9426a8b711b42e3545984ae4eaaa2bc13f08da4de2a2ad2e317dd514e98c86a51699514631886db2785513e21e82f303ae0e02a26c40b0ec9512e3ab83baa89309341c0544781be0892a22c68d1555510e2ec8d52a883027c0f0543f835e0fcaa1ec46b0b8d50ee3518b8aa2370d4c88d54398426082c4c55437852a444aa1ad2e3178d50ce02a80b8a863095c78b542f84ae495a999c455266550b62368884a85718c436d86b0a85311b498b54278eae45faa12c0a305e1508e0518524a8431a5c24a48ab804622aaa0fc055016550761ac9418a837115c3245419849a0df29e4c5492791505e1268652a6f34de42e354158bb23512a09c44f0aa2143aa08c5ad0e5d503e04f921ca81b115409790290a29502e29485490b9616dc2da8514a81315242d154078e9e1a12a02c0d10a29500e109820b1409500628a85490a714e8e9d18a62a7ff038421953fd8242055a252c0ed094924160118904a7f7008c48048c9804623229fcc1b5244d4fde0fd8430a7eb0d6c9a853f382660dfa9f8c58b01c94fbe1028438a7db1d142058762a7d7116c98b53e988ae14529f3c58d279d4f961a48722a7c704fc81953df8aaa0cac9ef53e18ea61a129efc2e1006214529eec1f9024e07229edc10d0b454f663148838a7af04fc9eac21303c14f4e314914386b2450a68fd3d31a3d323e64786d319114f4e3698d1699af1b3c36d8cd69a971b3c36d8d4aa7a31b3c36d8d18a79f0d3c39153cda0361cf29e5c0fb21f54f262aa8722a78f410c0d553c58d9a34729e1c4a70cc14f063a3872ea77f101461c4f719ee233729dec4d5095d4eee3528498a773161c29c53b7827e4b8a9dac48f276709dc32d53b1955e04fc69253af8da6419a9d6c1f101c94eae09f8380a753129c4e653a784de196a44bc023112d4e962f28cdea74708344e548638046218a9d0c3b50eb14e7e10981daa73b08544a9539b84820c9c170538d819e0334170802d038d4e2e1098c92a7131a947d6538783e208aa9bcc72d06fd4d7e1958708a68f03d49a34003861e000a8f7c05d23dd467e075919ea6b708040bd50b983da42e28a7c047229d247607b891c94ab03ac52a52418e8249023dfc08f0f7d4d66234930ca577153495d520f862a483a8ecc1ef23b11ece18c87b28cfb156433e5121861644828a4c73922913d2e04b8f4aa69301049c653118d9e4c42959c03b256546060779180a55b0c8c9565207807e481a8e4c0ef2391427e07b909ea1bb151486e50db8316436a852c03721493c2e29e8f0aa65f07f44234e4d820239323d8c03f0f614c7e0f9932ea2a3080c8a85289820602ca905c1f7241520c60328830905703a4415479583fa1e5241bc329106d47de0fe91f6a08f1aec8234ff9864e3fe2942c05504f54a0634686a5096149f6288850f0b6a11242e852758cbe1dd2919c0910126489a8fec0cf01a20b6c018850ea3f7156c8d0c32b01c91ade31886b6a2ff0dbc1db51538e861d828a7c5c5028d45261f983f7208d445639d83baa08705e48d381aca03b040c05b4faf85ca42627d6c55506561af43834775a22a1dd2144c23705113eae3a387431ae93e269ad8dad26b6061c6e04f859ee2336c3668ce09ee31b4c3678cd49ec72d14655813f14e93d3668d846d19f93b1e01b8ec68f2b04bc3ca4f4b80d603f480e4f4984620c641414f4781fa47f279ac04d023e06540ac4f2383fa058278ac73d22023c4e32180329e17110c28c84f09dbf19bc99f47a182121e8276dc24120853b1e074928500e93af632285010d81395e01c92808757027403683b30756090c39e845700651c160ff84328e071c0c07187049c9b0be471dc057016138ae29f8441098e147c02180ef0bba178423992330ae535fe048811903d64212493c5dd0bc2343a427c05109be023241cc3590e5d018632f93488047213c0118061098a01b403584c1097a36d46d889271afe4e24036806b0266188c0d28da7031a075c41c491d83ae24723e7c7930f9e097a52ac03f2341211e2fe81c8906f0f9481e47d1871e49b222ec5bf0e790b0e1fb80b081bb1ccc39d83be80c3175401140258fa2097a011c2c3109e01b4038802300c201ac099887b0352188c9ac40238586213c25c80dd019601c40128017056a1174011818f099a3ebc52a8071124e397c07480390a2e20dc3c28074906f03a4038806d1dce01bc7b8803900421e4405380a9056207547aa8f1505d2211c7c591cd255e0e4c7d3402389721174030884f058600e403880cb004a005c0798e2b0302008c493935f061a42c43c187850f1642243bf87f505623af411882850cba20dc24c864b1cae097a41bd38701b2032c00b848b01620b8c1a1870f044a) (ReplayFast.packedGroup 6 0x154c28656338a321c4ab18cfef0b9558be2d184fd0a6d58b612a90bcac570174ad1562983e2071c0109212a23303ec88c50f580c643d2b13c039022e074407881bd2b9601da848c10900d6080c8485625820a1892b11c09b064e0392267c4cf2315588608b81e50379471e265851d238d092616e82d904921b02b0fc127265d49fe01c927eac3b110425e85c508e54d7e35e935eac37040c2a4852b0166007c2864e798316061473c56198c721b0ab0bc56b0c41585637386c2ac2703cc03c5611a066230ab07c401086d0b4631f82d0ac1b4b8c457560b89ca1b02b04c6bd0a1d581e12b9262ac0b1aac38350b581e2086485a8076ac071ce439883baac03375432f8decabff4e5c32d50cf8462433c7a4491d807e2472907c1ed241d4f7e35e93de9e97080c7a5534981da4d22903c0eb240d4c7e08f931e9fe71d447f9428180ce0a02252c06909493a6604a8e98a217060c885509380ca424a8fac32523e945961899164abfb132401e8076a927524c21e55f780b640fc0ac55f5809a02325ddc6cb0e25269e5fc86a7134e178c5dd49a7abea57dc4d355fb8ea61c043b855f98b5a4c8aafbc3d317f157d68078bf8abe7016c24a50c1821a4302af8c2230de14b8619e843aa45f0d6c97046f18de248baaf7c325255157b606780d10e1157ae3618ff90d0957a604b809d0a6d579e04c809d0c01579646a91d30a61578e1dc829d077d57860b683baabbf0ee4aeec29127ed576e39987350261576607e80b4ab7b56f463355d7ab461802001c0ed000557560c5817f1b55574e31e8265051a0dc412555d18e721cc41dc55cf8c7a0994ae6c28d0495572e3dc8784ab93034c30c467f8cfe1cf2ae3c5ab0b8d57162028998ab87080c218556d9fde55b2ae0c5b50b7210baacad595192956feab98722ab7b176c62955bb86ce49daadcc6eb0d8556de276942aab6b0b9421b55b388fe4d0aad8c6e50d85568e04e95a29577102c2028abaab5f0c7c16e55ad863e0c9436155ab863e0b62ad4c1f902e93d5e7ce8e6105d63d5a8c0c0432301569e11d82deab4b07e40938172ab47112401955a188924f2428645138a2618ec224865aab3f038c16c557daafa2ae2acec6af0589566e22a850ca3cf0eec8f383b6ab331cdc32d555f8eca415caaf5523819a548aacbc3310e1955eeabd8b18ab2b31141ff8bfeab27101421c5591a98e1802ac7c5ad0b523412ac6c7572adb55c439e5553aaa655b2ac5c40517254d6e9ad81a2ab130d6c95f558798ce101461455858776560e095873cab03033c0668430aaff55c41db557d96560afc5c5557b9af20afc62255798d8e1bac16c557786d60db4019557186e255c28a3c057228d55d610081aaaae7033c068870caae30dcc019556f8a9a1672ab6cc0b08222ebaab4c3bb2ad20edaab5c4050ec955a619481ff0861559e0b683b4aacb1cec1db556399ce34a42f28d5aaac33fac614555f8e822fd2aaecc2f1fd62f72aadc40507b555661ff89c2a9bb1764a6e55578eb21cf2aaacc0308222e8aaa9c40b080a2e7aaa8c123024a1cf2aa7c1f50861553611b90b8aa9710149d755498ace1c62aa3c431076927de4fb85e31969271e4e385db2a81271e62485e3138d550eaa18c66aa8317744e2553f8d9e1d82a9ed5412a7d3bd6a9e85dd1de9551669285dd1445550e2ee89d089f314d490684f9204555062ee85db13bd54fe4f885e3195d54f64fa85e319653bd62ed89e29de72bdc2ee897a9b633bd46d884c31de554ee1758ec6aa731ccc2e5553782660e02a9ac355057554ce18f82baaa63033c0668432aa5f2c4412b8b84aa5b023415d552b888e12ca87cc55521f1547e236951ea7871b349e15529962a095c5c7552790222062a92c62b1071548e068861aaa43102c94a551f88d63292a8cc46d2a31547621186f30ee1546e9318c8aaa3311ac64c55178d9a53c2a8ac58f0afa0392a89c6310d6554461ac93f2aa1f04cc97153f3a7e61732789c6411e255436a418032aa1711ec2e855098266540aa83c2572a0b0e041be81330e5653ec2e8550388b6174aa80c26304e200caa78cf170e2a0b94a7854ff8a9a184aa7ec45b0c4e1942a65d4ef0c2543e604e90f89a97352ca658d58a2070d6488154fb88b619429c2d3850ec953e62f9872d06f953de12b94f586fa1cac32754f3867a4a541fe949f209553c631586b2a9df156c82554ed8aa6184aa75c555266614529f8c57b27e153a601885bea9cf095c1be54e588d24c5aa71c13b25c553868ed84b6a9bf159c29054dd8bbe17844ea54db8bb617744ec54b7a96e1802a6cc5e91685534e19e94d2a9af1d4c3b854d581c21682a69d4d1086e1b2c1fe904aa0cb139483254d1867a1c5aa67c4ed261153363669498a9971b346a754c981a21862a63c5530a1d531600e803109294b3604b809d0192035c966484580462112a60c571130952fea6085d9297d530ea6085d9124e27d2a60cd0f0bb6331aa5fc5df196552f60ba83b4a97718f4132865aa97318c436686b2a96f154c30c437786ea0ddc01954b58c7a092aa00d4010a6d52ce08185a2a9630c7c16d54af81c6184a83dc14520f6086aa56c4490a1d52ae34e8d40a143019485054a38b4e1cb4a5154378eae50daa54c6891a59529e3678712a94b1b4c38954a3a7e61742a50c6cf0d621c943b1549f8d96)))) (q (q (ReplayFast.packedGroup 6 0x35f40d683a3074a0e74705907f1c2e476cb8dc4d522f55a1e8449686a0ff02f4062853b098a150c2a38e191c3a0274072832b1c1a08dc141907f00f95c662278278810f14ec04e853f0a82385c70e844f095e021c8d757179c220e8c705527ba20249eab8ac2e51c195c4e07a8078ae230b941a1570f8746384222ac55308a95c360b783b8ae170e7c7084877812621dab84ce0d2e0f49b47025705824e4aba9c7c287212a4224000938eae07197c2a3880b0fb212b4009c01300c15c0607d831b098649d2b2cc5292cb15bfe1728828a6eb0c348399375046e382441b8e0ca1af000400590d6a20f380c9489106ab2b1d7c30c5559980e3842aa9c29d1c214efe707831101f6130c93a92d59c1645f61548e109d1707fc61fc17918773844604c19b098a35f2603c1e3180e45f47034c0783ca49bc7024bf780c2385a5f8c2b91c212ea60cd8e108cdb19b496a4b9d89a23b7a5cdc1610b992b6e71a8e8a95a34efc6424ac9981230fc1ff8bf6958f2fc464383ff18752af655e8ba90822301a55ec40b080a2e6a55dcc09081610145ce49d393a62af4564841115b5274e55d8ac707fe2b424d6c99b2ab2274a4cdc99b13593b5e6e081891d9939deaa995949c4f06240c781911ced388e71182e905ca389a711ce2305ce3b5a757cc6714d204fc59d4e9d9c923abc71a8e9c9d5f10d471a8eae9d7f5bfc75f851d1c355bfe28f85191c31457e07a915f2c795bf60f981749e9b3d346b056fb8a7e187c2608578adf3045484952cb81d24b2ab7bc05302bd5bd628c963d0d5e206440884f2ade7016c0af563d8a3258f2b78c0f5099a15e48788076addf07ec0984b5d96ba15d2b73c44909315716acd850d2dce1cf2543c961150e04ec51e499bab8a266aa03c63f280d5bb608495f4ab17063c6c0537d8816562a8f9cbd318560ffc6344e5b87ce5602719d5010719235e00e80310931234609f9378919718c496d4881835a47cc0d2486190c2220245ac20b03b5218643088d711a2232c45a88bf857e027404b809b0132028c72d8e3309da06d445f52f1891657a296ec7370d8d3aa617482e71d513cf612683069df73cf40c28ee89d2b06047584e85a5ba3a12720ce411df6075474a4e918a864bc2721d2cd090657a26e6c1d51c8536269be8e909b0f42340df4d859b0e37346c282e51b11373617382e91b995bae06a80d308555ba604d809908425192ae4c09d01361b1a6eec1d30435372e06b95c89b0f361c6e582eb1bb9474e46a91d30a695b9e018802f06f14e5e2459397247952063a99480adcb00bc2dd96e3abaa1802b70c09b013a46529d9c49127655b7e31e826724795b76137923cadb70d7c09a837eadb31a4c81256d786621b0ab6aca0d0ad627a286cd0d910554a7e082929eada713f43604239846208e41be56d18e560df2b56d6ad140d5b3e29581030a92167ab66c30d05095b2e4068530ad9314bc90856c785320aeaafec0f52bf95b1635294bead87069415c81a6ad832a8409f8d0ead7f1664b5c56bd932a095c50b56bb951a04ec52145958b2a5ae61118624ac3b011cb0e56b78eae0efab5ac74508221d8ab59c63f0d8558ce366963326115ac631f96af8dea1b0ab56c69114195aaead483bead530ffc21b56a7857e3f8ab52c42902e9115622a85f90a295a8eaa88032ad430edc1dd81ff2b0a05d2b4fc421284d4bde79186009ed31b2c97b4dd39ba613147b45173803a45cab4ec0f321d15a6e02980b8ad33041411356978916172aaf7c55b2bdd5a562ad855324095a361ae837e8fdf03cc185823300760b941a087ef04b9427621a830f213943b687690e8a0f704540f3907aabb3012caec55b180b6172a780c63f2b6138d6b468f011c695a4e1758013000e1f5c3c8877f2692097c31684630c995a462c68530ad1f1b9490250c181360cac860568d83ae38d2718c1d703a238c2b45d3af144d5a2650e85dd1a355a1e18c8286aacb1cccab24c09991a30242088baaa4eb151c93a5367807a110c28e93672d0b03a403c568383d203e43d256818ab61c1ab3fc32b05c13c162a584b49c973c140ea81d11c953c1671c81d71e093a467488e169d0f3a1c7054e979d1e074c7504e919d46074c7484e879d0e074c74b4e359c8e074471a4f0183aa3c023e7c04105d61f3c9a4567d8f921fca9aec19126b936ae0c881871b5559ee01681569dcf36ac2628ee6acf300ac24b5677806e0292b3ac4db0c4959be31c966eace755440ab56718df20b4c361566fab5a4472b36c17d02e959ae95e82d8acd3154c2fe933aaccf154c99d5665840217342dc8174acc717b40e4444d889a125ab30d2bd208943b687683409d8b07a4762565f888a150c256565d806e01dab2dc0cd01c2167ab2cc5492959595e1028624acab4c5c5105653814625eab28c01b2ca157560fe81c69cf308040bc4d9b9cf257546cd47e384660b943f15651805e125ab27c031005e0de4880564d9eee0e4c7d9564b900e1e6254dc6a72689299654d8961042a29928bcc0f922f1592651f82f9049556a609395a8a06f013481b5647809a0572b22c17902ee033400d808c901b154422784b6801b2034256800d002641ca8d5c4c12355590e22494c6ac8316bc3bc563f8a061802892c05d224a09eab1ec53d0ae958ee02e827aac731cdc3008457298d58de15e86c4ac6b) (q (ReplayFast.packedGroup 6 0xe560738bf1251e130493a8d7c8337009c01097490026039407380071c260a9c7058067024e3814048812b025219fc01784ad0fce1aac3f98e190cf6066c371873d0d7610cc706838f046e41bc3eb87d9215a20443cf82c9036e0e520cdd749000e066c709467bae9204a409580071c261f9c3f98e190cba19dc33d8e168fe71ae40cd873c8fcf12b400980071c2604ac094866d2b2d19ee01380212e92004c07280e7000e384c1538e0b024e381433f8543001a07947038bf1251e13043ba8d7c801b024484a800d071e3a2a256c0070ede384a1cac6ab0c7e44321c8c3a11c21066e3b583b10865004e0098bf11afa03ccb974013800e384c0098e110742301a009c53b054e382c03381271c0a024433f87a30f3e41dc405855b1c3a066c2a885491c2e386c32f80130a761304256419b824e3814048867f0a760a9c70580670ab638743cf880b01a2001c709801b1c32155c2a68e171c36197c22290fd095a35f425c8e8b02da0232003c0070ab619ec84680070336049c70282a71c1604ac094802d2e920e4432e86771c2e17bc1ca8e0c8bdf07b433f8113005e08dc1ec887710a206fc2a187d70bda386485685150d560b221cad34b0d761af439e860126f50e4601380212e92039433d908d000e066c0938e0503da0a9c705812b0252044c017802d0dc60e4470c87f32696408c70685ed2e550e4601780072e76385c0cd81271c0a024433f81ed054e382c03381290256009c010974901ca1b8c3d288150cf61fec8468113005a11143f3934b0e1a38343af876907b2483c39e81bf072a0e4431385ee8fcf019cba486ab09ee17b49bd873d0d761f9a9bdc7690c35443627b84450fb51fce03386ab0d7a1f9eaa68e0c8fb75cec70b46e3ae925cec70b853f1c361b8c2a18e188dc71b8c2c88599298e1b9c30c467b800e066c0938e0503da0a9c7058067012204ac094867f018e19ec29f853d1c2e386433b880c8cf700bc094812b000e1e240938e0503da024433f82a71c16019c0cd80c7004e0084ba4853b01ca1fcc3ed802d1c364a3c88e8e071c1e10d41a2870f0cf6385c2a18e190dc619744288e0d0d7a4d2a371c7070e161ae4341c7690e7919ee33b9727267d066e01080272e92039cba980e50a9e386a003c021004e5d2400380e72ea603942a68e1a800f387433d8683005e466470b8e11054e382c32f8067024e3814048867f03da1e7c3c3880b0dc639e40be819b1812001c6be46e3854e382c32f81271c0a024433f81ed26f51a0e2a385452e5119ee70e82a71c16019c093802f0042009cba4865d0d061d4c3ab81790cf61b8c29d85410a8e386c70b86190b0245ea371c6ab0cba387470281ed012219fc3d180c7100242343e486e32d2a05f40f681130042009cba480e50c3618642f6861d044606fc7038405043d19ee0938e0503da0a9c70580670cfe00b433d46838cba38740938e0503da0a9c7058067025604a433f802d0e7a18fc33dd34b1c1a08dc1ec867b05921abc70c8877005e008401397490a7615042a3850f1c36385c9f8917a8cf7024433f81130fce42b4846879d037e151c2a285ed1c2e40e470c42a7ae1e04ac094802d05320a9c70b86798cf61a0c39e42a7825604a401682990cf2387488682a71afa153470d82a5277d4436ba1802700425d2407280e7025604a401682990cf238742a38069024e3814048867f221a5c2cb9b908eae17009c010974901ca0794703928f25524efa886d74902fa05e233fc3090cfe3874016910d2e1619c414c570ba21a5cfc707830f2e155cc6017973c8cff5cc488646798cf219faba0c3f71db60fca886ce0b06320c4c7098e0d07ca382cba483191c260c4c706831b1c3a1dbc91a44198ed61aec39e429786e20a5ca41439f8a82151c2a28e1b1c2e386404e882e853b1d7c70381e7071e039c0648e0f2e9201cc0c281111c220e7c709910d086a10643fc8787053a5d02badc541063a1e7abacc0f1032201daacec3172b395d5600f808caea703d4ba5400780ee001c2565749ae965d241018e12ae935d241008e02ae9b1c4c84f5749ae9245f4705839306325d54ba68e0701e24e4c8e69752aeaf0abc70457558f6a41dc8be8e0b0726078c9c08f4901e65d4e70482af1c1d5d4695e82e0ae9f03ccba5574d83e607c4701908b1c095c2eb858e12ae972fc46be5749a52206440f98e06ae8f0aa4705574588a21742ba1c2a71af95cc61889730ae8343a4704573f85463842b9ec6812e77156425b573983fe05eab9bc03b2e414436187831d1c1e3874087854f22195cd60859126ae6714f422184f2ae630a9470742a7854e3842b97ce0f2e5b0ad4708572b87b206fa9e5c7112795560e0949582ae5338644068e16a29b05cc70150d386160b948a690d2ae4f12e40738e1b251e04247038d7d2e4b064403e57238e220d0ab90ce11053a3822abfc06b020e039283fc1e9061e20925d4c093062a1e7a041c08320fe021e0cc8e108107065c0418ba91c35020e0cd806d0a7e14f42a08e171c32387404e844f101a409404387570d02020cabf507f835a0e8c83f8e0aae3f4a3cb8ec53f0a7a150470b8e191c3a5a1e337880ca0ff35f40be838f017a14ec0d683a5073a0e847098ba91c3614fc2668e1700fa53843c1865d2d0d2ea60b6816f175204244404ba982de01b40be838f1752) (ReplayFast.packedGroup 6 0x1e7c87a87830fb2001403e8167050513de0f787db1c250e568be8e0b17e235f4b97830d0a7e5d3c26187750cba5c0470e849f0bde08dc3da8e1306620e543ed8e032396026404e8e051c3211143b79597095a1aac3f28813059206dc27b47db86625d240f58e0501324e640724395a2fa382c11b80930a7e2fc46be84c32e5e0c34ba78063000e5d24412879f0f061f6403e828302fa059c1ca47b5a2fa382c11b80930a7e2fc46be84c32e5e0c34ba78063000e5d243da88250f3e1e0c3ec807d050605f41c983948f6b2fc46be84c32e5e45f4705830d2e9e001cba481ef1c061ed414190890f0659b403e47b583de380c1c795588f371b4441246e386165c42370c5290b3d13ce2ae84c91d7e457c22197130d9a1e0c40784f28cff05f40b9467b86221e7a33cc1c71c0917be70b8e0b0ab63874b80974a80f35cfc2ab8e0f096e111c70a803d089e386426685572ea601e48af87111c3a0cbc2f744ad861a5d3c00397490f0e1f6403e84ad02fa4a441c781728cef380c0f791068bdf1e344108783101e14f48b38e15252e00f48af8443223213cc38796051c39114e31c865a885f19bc8b38edf0d52114c32d439582ea380a0b4ce112e8e5cb47078e1102d2381cba7871b0d96157418682b9056235f47048231032243a43c1878b21121fd4142974d0cba461c70940c583d203120b4c10d2e9e1c6c2a7842f02d238343c190b70bde382c197839482d32fc46be854f000e5d2433b816900f919de26584c51c2a385c33791668bdf001cba4908910a241bc32e838f1b46380c1c98e1306621c1c3559164885f04342a7974901360cac860912700e2380c2ea8e16872b5d2403786712c460a843838e0d1c121aac9394321888e2e72153c42f1c0905a60be81752521031621a821e817b381c6be8185017a030c062816900de382c1538e1322a20e3c84042a7817a030c03793811c1505a60df974902d20a76192911c837f001c01480190056027470c85431c2e19bc26a934082d3381c6be8e0f02d214ecba480e5037e382c1538321053a0e5490d86710e150e5629d97490c310c8670984351afa061405e80c52aa6382433890ed1fd25c52153ce071afa06fc705853b2e9205a43b786192e92486c3389186837f20b49c9838f22a2384a0b4c32f0662382c9c98e1281771dbca9140078176385c00385d51c0502ee0df80bb0cea382a05dcbf11afa06fc32e8169071e001c701802f07260a9c70980bb03d60594702855724da383442890890f060e52153c027000e380c0b483931c2619fc0df865d054e0c841c797490bde383c4178e1b2ea621dc706926d1c0a02448398231106e38222f7c67f2e9e0a9c0df865d10ee38340038e0302d20e4c709838f26ea0244b83432186460ca47078e0d2e9e21da153c2a72e3a386a153c02f0a764ef2144ce13250638320dfc02f233105a62ab802f095e001c25c816920561e245f88d7d0512382c0df8e0f25225d3c03e41bfae9206fc190839f054d0a265f88d7d02d240ac3c487b520ee12e433f84ad0512383c05e81be851312e433f828900f112b6b098289800a0a0a0b4c4b9000e380c0b480bb018607ac702812d025e0a2470584ad09aa386a256c1bf1c1e19fc0179749096e197433b82871c3a1f7c38888210ffa15e4370861d2b2905a60038e03022605a45f892911af9105e86b9094837f001c70180650cfe00bc20b832106460c7c7058e131c1a07bc04981bf0f3e5d4c9de8e1a882f001c701867f022600bc01080272e920394abf80e7021635f4703818503ce05a4849902b012200043c48e0500ee04b409784b90ce50a260038e03005e079c0f58e071c0a48240968288854f5cc470e42898cf212da0dfc7d922c60a220cdc3930505001e01782a71c3a17bc3ed8007054e38741928e0f065e382c03381271c0a0cc4709832b1c1a0f6411b974f0336024433f81131c220ae46be84ad02fa30240cc807d1c0e1e0c3c58435216e1fdc3db88250fea0d1420b82c9037e150c98844ad800e0a9c70e832f1c1612b41958e0d20de0e3cba48178895b001c1538e1d065e382c03381271c0a0cc4709832b1c1a0f6411b83251c1e5d3c0cd80e3012219fc089802f0fae1f6485687b90f3e0b240df85430d5612b22f7c007054e38741978e0b0656383411b83251c1e5d3c1988e1301c6049c702812b025219fc32e86771c2e17bc3ee8284854f001c1538e0f063e0c847068e0b0cf61f5c371865d10a11b8e33d87d7000e0a9c70783211c160c7c706823717ee001c071802f096d19ee0938e05000e0a9c70783231c260c7c70683d90642382c11b819b01c619fc089802f215a1ee416481bf0d561abc256c5ed0a2a3862153c2a71c16049c7028007065a384c1938e0d07b2033cba484ad086a381c8e18e10895b5d3c3f19720872b01f425c84ae854f00bc15385410a8e386cb8d8e16854f5d3cba5819b00ce049c70280910cfe1e7c00380e3005e5d241538e170cbe5c0c84a838f187d0a9e25b84af0cba12e43cd419b800e038c06781271c0a04ac094867f005e008401380bb03da384c8d78bf1065a38746be8e0b0336385c009c4c524e9001e0958129005e004c0038e17033719ac25b400d9c32197440640078336387401380212e92004c07280e7000e384c1538e0b024e381433f865f0a8e0e5470381e50019))) (q (ReplayFast.packedGroup 6 0x2fc606480d304552e7615f94b895170f340a985cd0e7616dc2dc8e3294830d9cadd950c935b014c944499b824207c40e4487781fe214602980b2906b476c259482f80620b6416f832b1d7920b628191c09017191c14247fd8ad61c4a3f9c6e70ee11f9e37591a88fc712342e847df86ce0f0c0a7838c8fbb0af41ed47db841610e23e8c059009e06a23dac30707ee4f7c29a47758892145238fc02f003e055a340c681027204ec5204681951604dc5af467b962a2c1c2b58aee8cf302742a992a68cef2abc09b8b8e8b4b3bbc75b81811bdd13d650684f38bb227d2256c02f0a19127e0fe94ec889b113473d818f1b5911360c481831b39105e399873b07710e9631f86390d510e8e91d844d0d810e8630496bf01c90e7e3c787830fda20acb42856706850e769ae8ed6872b1b3438943918d965862153c7ab02890a8e1018618850f00cc32382d7050b140c363428184160cf479c8f3b0d5e3cca0dfc0b1019e040c2d282da82d314dc0b2c1030161030e39c8731076d02fe19892aa817b04840e4408781ee19ea041c99b135a102c20889ae80fb075c84e4079822a0e4c8674013864a1c7c1aa400d88864a2a005c7030e161554363400789fa4812002d2d51c22001418682b51c1d0016002800b2e3e002c5f88079000a04440038e190026127a003c0071c062fc42a2800c80f301f400580c3000e380c00280e7019e2fc46be9749021e042c1cf8e1b1c0e387403c81851c1645449c08e1280fb002c1c7807d1c165c740038e03000a2fc46be8e1b251e043c703882d1c1d01f60098e1700f243dc70d40798026385c5f88d7d0a82387434080788027001c701800517e214fc2a38e1b251e003605e8e1c80174b545f88d7d2e92020c7048231000a039c0678013010e1e0c8448283071e002c85b800d1c1e434c7068285000e380c03e926d050207ac702400b8106382411880870f0642241418013000a039c5f88d7d00c605940058824810f020c7048bf11afa00ec003800501ce4a4403a408385623842005c0930122002c7068e050fa20a0a03ec0071c0600140738bf11afa024c04880bf1c1a38143e89080801b004c0038e03000a039c5f88d7d0216381c0f39081071e003404980912e1100360038e03000a042c70381e7021e386c0738bf11afa018c41287830019004e0038e13000a039c5f88d7d22fa19dc705400d899a5c92003c0072e9205ecb8b80131c1e003470b80072e9205ec0ba808302fa0e3c00280e701a22fc46be806304fa0c34043865f072a387470d81110986088c0cc807d095a1e0c84482830c32002c3b787550f3e384c8bf81ed0cf1021e0098e0f061a2fc46be800d1c2e001cba4817b02ea020c00280e718761dd2009c0072e9205ec00983911c25004e00280072e9205ec0ba817d071e039c5f88d7d0026382c18c91cd2ead004e00397492e1e05ea006c0072e9205ec0ba808302fa0e3c00280e701a22fc46be800d1c364a3c0878e07035a383c1d183a1074a0e747058e1329c20c340f4865d271d0036003974902f605d4041838f000a039c0688bf11afa13340068e0f0216381c0d682a307420e941ce8e0b1c26538418c81e90cba105a006cbf10aba001cba48175000a0cd40438110800b004c70b855717e235f400292910026385cb97917d1c1600340028e0303de384cba481eb1c0a026403891af1c3a05a470d871125063834186974f054e1e2c3fa97111c220ac4704400582d2386c0df80131c2e01c4b97917d1c160c345f88d7d000e5d240bd8175071e05f41538783211241bc14182871c1a001432e809b101a459c0728e191c2a0cac2798e1c854f05a470d80131c2e2fc46be972f2e9e0a2403e8e15097245d2006c1691c3606fc0098e172e5e45f4705830d17e235f4ba782a71c2a00f426490f521ae025400642a7837e004c70b972f22fa382c1868bf11afa5d3c0318447054e1e7c04a8e1909ea197486b867f8972409227ac0131c2e025470c855122cd0a9e0098e17054e12bc15381bf0026385cb97917d1c165d3c2a88e19012a12cc32e867f26ea384a153cbf11afa5cbc8be8e0b097212b2144c03d09925c4a0b4c1690fb6004c70b87e30f6a386470e80131c2e152cba480710fb60a243ee92831c1a1abc8be8e0b046e06fcb97830d000e21443eb87df215a20443fe82c90dba0f5c387859f0a2e13d42f681b7054d0a263da8e19012a004c70b854b037e01c4b97917d1c160c34ba797490fce21dc33f82888fcf004c70b87db0fc71974782467f837e5cbc8be8e0b061a2fc46be974f00c6001cba49073212a00141c78393211e19fc70147dd9c26152cba481e91c0e465c80686230dda18623edc01309aa385a3dac013093f17bc70b41bf893e06fc70d449fae5e45f4705830d2e9e2fc46be849f0cee384c0098e1700e2150429e8e1d1c3202748d741bf8026385c0df8e1d0a8a38642f7c4d5204906feb97917d1c160c34ba78bf11afa127c33b8e130026385c03881bf235d13de33792a4893f001cba48175010605ea0b2c38f000e5d240be816522990e5632f849e80270e5470d8013093f05a470e401397e235f4b97917d1c160c34ba78012872b127cb97917d1c160c345f88d7d2e9e5d24b8085ef098614fc70e87750cba0e54706809b065603940368e0309ee1ed404a8835271238623dac063104a) (q (ReplayFast.packedGroup 6 0xfdc3cd8aaf0d1a1a945558a7d0e8e129c21c8aab154e296c1fe83ff080a29445598a8924431b2c8af479b954e1e6c1048aa107f2290c1fb8a5b06b64e44910935115554e4652186210ae229f424094a2a44329a41fb8a5b15420fe45218e33156648843cd820906b6440c52887dd155a4e44365907509ca18842ae85710a62120453e5391917a2a22910c3f914860fdc52d835b14d2189c3158aad0fba1bd4361939114a11e6e1048aa115021e6c55392212c2e2aba910d44526b25b223cdca8104122a84b0b8699155d082655096bf0d16488434683f914860fdc52d8aa7155e42f412d903314d20854099925f14fa15c410b82090b820fdc52d83f9148621bc4398a690e321c4c19c84350d96430c8c28117057a0514b5987a70f362ab2910d2210d1a2aba910caa1150215ac1fc8a4307ee296c5348217042a08242e0835b10de0dfc85e824d008a1c643fe8335067210d48619185022e0af40a283070f4e027c90a9220adcb0b3c323824aad7f2aacb7283f92d7e290ab7dc48b24b55b961fb8a5b07f2290c099946d0e8e2a841ad8a950b5a177c53e92452dbb499455356c98d4a29f2b5fc3f72d7740cc52d54d98c725b724c3d5512de517ae4c385eb29b22d5a4c3c985131617944c34f07836a56522f5c5eb0bce2cfa6dbcf07098a36dab52c1fd03955a4e0da929aad0b4b8c5cf525985fe0c1432d92590d8d3cf604f8f3cacfb4df460e56798dea4812b3bc0192cf159c652f813713891f7637a8a890fba5acaa07d40f060d59b652b8137136159762aa850ca18f06d48634d95830e3652b25c097060d3a367468874ab770fdc86a95baac4f04cc8195623804e055ab10c20b1c4e3662886c02f003e057a523c017004201ac5234a6b836a4432529c6f9240929162088a44948f057c0d4426d84c209b4019434181ee0d04b3e821e8823294c5358411148d584e0da813703b55816b0296bb027204dc5b0560593ea259c09f8994abaf04c478955bba46a0c1a33bc677144556561ff917694a710141ff8a52ab0b3ed47ce87111f6d55fe2818534aab335346a9945d1ab5554e32d84532c7155360578156aa1b0b8418354edaca25b8aa6ec319062a3db29c6d38d060d536e1fc93b32ce54e2e6ab938b155d29ce4ac8a5f042a29ca84dc1d32135520e7f48299065e5862a23d3a51aa52b1e0e89592957b2af4563543b880a430aa06c7350e765d429dfc1292e714ef609681cca7331d0c3a58bfea727052c0a880329bbb07946ee4e1583ca38520cdc31903354e3e07c96faa71313fcb72422d83ee08b288cc5412231000e0f68002a6e7150c9b94da38a325cca61fc06b1b450eb61d68c3e8027043c0095037832a40da9c0c6432ce14dee074965ca6eb00dcb42536b8646553a9afc55526bd4d760e89620a68301bcb1153118ebe3eaa0e7c1f9039d4b5608196c8a217045488552ab86e656126bfc0651afd49c60769270a54f0dc4a4145ff8bfe503294bc4472e89460e81291830a69468636086c70ab24682948c0ff2421127e2fe849ea0b3016482c4ddd81d63772947c15702b6016c92d41a183425bb2945c2e72ced4a2603281ef0f4549b602b84490a5a125a370c5490dc1379e0768de6a41f17f4811511586561af4912509b81da426c0524dfd8e6644526fdcdfb098a130425e8dfc9bf737ec26584c71bfd37ee7ed84cd1bf548269b58fc2a39b1cc439c88348907161c2418530971b139429843e19c460f8236ac3390daa1c525c5c3ff209d2e06805854d019a18625a4c411219526468e68b4917162e045c68b890bc626425c4c3d3201d2e065c5869128762e249b08b80a39b1a9c5c5504f86c2413a8e1c1751fe605ea8d4d32b234e17328bec4790b9545e614882950e0d45960fd81caa2c7015c99a515f8c5219828a8c0ad09f1453609c9320a23b1cec1b78371038e575a886c13f03b5441e249849900ae14d287ed0fd1ae61b6c6bb50fd8d9e1b4c6b850f79aea35ec3668d789df73bec6f450ed8462019c1758041011e1f5cb4987910efe1ddc89796db04b9435e30680e4a1a7028c17950c18eaa0edcb5283baa17718fc32182e0a15b140c97b85bd02b2016c029930ea13b1b1c3608e2586561c2a4f5d4dd29b632a42f189ea9c47024c85d4e0f9c1e388c7124ee1a63a2afc770950f1569425616b824aa11f0f2c8074ee18d463b82840cf2d1dba06146ea50559eda0f647b9502b865a0a6279dc3ff20a93b867708f3b0bba2b7a79dcae715a625b41e8900f15d63fcc3ae8abf0e9e42ac5724f398416417a770c3c5157e054c4b68ee107ea0e24569874d15960ffc216913d02ce3ba2799c7331dc30e243ae4ed78c524ba23eec3fd0fb93b5638886209d7f010c239964b014d3a46313872525ce1b0a745c2850e6e58fa73dc3d325dd38ce20290ca9c3b44fc3634e1b83ce086a70cc18d22f1385e0c6916a9c2b062cb134e138e3e1924824801d02ad38460858224837f18e41428453261e08ec02a82fd037d1dd62a98774801b15140064e0f813e388c76a82eb1dc138368ed84ae9c17007401681589c130cb48da4e07819e511a702c05b23392a1e5438e05027204fc4c74e0593de04dc5ad4e0381fe02da6d6c0572339368e08293129afb3ffc60484e2987f07fc196842a98770ffc2088c54981315242864c07822e49fa5fbc0951d21) (ReplayFast.packedGroup 6 0x7b43df8545266e3f1c2f6963483770fd409791f91e3a3adc0dd81d11e8607cc0bd41bb825e05dc0be83f91d6e0fd409791f91e3a045c1bd826b071a20c4734803f02861e9c3db817b01be078c0ff92a303763ed41ec8f8e85370bd47c791b3250e3ed2135c3f91d6e0fd409791f91e3a045c1bd838506d63d7402281430f4e1eb43db878904d639a43c08def2d3a3e8cad58f8f23663ed40ff928684d73adc1bd83f5025e47e478e81171eba01140a187ab0f260fe413587ef028d09ae07580e91e8644d46f74147822e07548c9412f828e3e8c09787a91d6e3bbc08a837b07f2455499a87811eba015c6f785a51f7a5a743c29079229d051e09787a91dde0fd475b8a3f071a48fc1fc836b0f0256ac2d28f8f25423ed48ec82a51ef504be3d483f51d6e39a40978f5d071a48fc1fc836d06d647ac78e81d5028e3e8cad58f8f05d228a45158a2d07fe4a847da41479d6e39a43d483f5025e0e341b691eb1e3a075439a873b07f248fc7ae8eef06f60bacb898a29145628b44ec83ff03ea3ed2097c26b1d6e1ea477783f5025e3e8c17a829b1f1e3dec0a3865723b23ed232bc1f506464dac21583670eaa0eea0a3c2ad0b4904be75b8e69007e023c3d48eef07ea0dec076812f04763fe4951904506563dec06f83091f6a3f240f78393028e3c740ea89d9022a45c484541478f523adc777811507ea072c4ec90930a8a42c2097ce691d6e1ea477783f506f63e3c4ad81d51e3a47ac0f8801b005e072c4ec8e5705661e4c3d48eb706f63e3c4ad81d51e3a07c41fa91eb13b2072c076803f1dde04546f7812f097201dc3c29079028e17042fe8f8f05ce3adc01f80ed0152145c7e392031f7a09cc895412f9f1e0b9c75b803f01da1e4c054851706f61ea44ad81d51e3a0fd48f5812d03e2072c097802f00360c2c047907d1f86436c4e985fd1f8e480c7de8657092d274e3d489d91d6e3bbc08a83f50e7a274c1c78755212607bc7da95812671436e2a190b18bfa3f1a4e9cf8f00ca42c47da81ef13a62ea42a387691f9142c63b6842ca0fb04b4097802f0aae19ca72bc78720fa395c6f7507d8f5639a401f8115028e17048a785fd1f7a14d424a84d30baa3f0a4ecc17d217e16924adc2e701da3adc01f8eef022a02943c987ab0306050a3d4ceb71dde04541bd8f4302fe079c1fc87a91cd200fc0eb80eb028641f43d58793014a1fbc4ec8fb5086e20dc1738f8e8fdf0fd47ae838d225e0ba41b58fa32b563e3a3d4c3f91e860fd41bd87811bde20c47ae838d247e0dac3d480cf019a040416c842b1f463e3c7da84350fdd1ea61fc8831071a0db439c873b1e861e046f780f103463adc777817f016202dc3f180572d5e3ef432d87a903a24cbc78e47a99d6e37bc01c837b12be1ea4235895a9063015441880b093b307a408a814320fa1e9c21a87af1f4647c414d8f7a906303fc7a18eb701fa37bc0c5803902023e8c07383f506f620c477791f91e3a045c0e881e5028641f43d684350f123ed485883ad1ef520c607f8f431d6e03f46f7818b007204047d180e7019a033c1fa837b022a079c4ec84b900ee1e0c3c287890f5e41e43e48831028e0e3c2158fb5086a176410f49d9819e03340808fa301fe3d0c75b80fd1bde062c0b181a307ea0decb8b8959138a436c10984351e3a27647da81cb0c0a4fdab8bc0ff01fa3d0c75b81151bde062c01c81011f46039c06880cd019e0fd41bd903d1f1e024c18597171e3a07440a187ad0f12395ab8bc063038e00bcb8b87832e295c5e0f38825094612bc7e15715807203c40c580748f5337bc75b8eef0b4a04543d45713822a03b401f81430f4e1eac3d78793014a0b9c7c78ff92cc23dec8f88fb4ae23024c185879eae0f331c2f089e2a1ef43f487b56dd8f2a3c8c2e656af8a6a38ec298556d88d619323eec5db14f908261048a8d0fba2a9c2ed869f14f91f763ee8aab0e8e082454685a907f2290c1fb8a5b06b649923eec209151a176c3498a7c841308241fc8a4307ee5abc52d4209ae2216b4b8383f914860fdc52d835b0412189c31f872f0e8e2aaa104c2092e2217b4b33971314a216b4b8383f914860fdc52d835b10e221d453486c7057a0b3c1ed840515661d543ee8aab2ada1d1cb6e556d88fe1244ab65713ae2216b42f6970704120fe452183f714b60d6c534874b0e5e3fac31382bd0d861b1c2aa933aae232a542da85cd07ee296c1fc962714855c3e16786472b995c2e2da9708ae0f08241fc83f714b6290cb839709ac4e1732b83caad150216d488f8a94a7234c7c3124bbb810a0aea104d391154e08245dd834f0d4a16343918a7d0d1a1b2c55597038e8e5c06253915e97770fdc52d8a69177638cc55956c98a064812b57d0330266174a5ddd391154e2abc1fc8a4307ee296c1ad8bbb15561d1c932930d2947116ca514bbbad5e2eeaafdc4272bf55abe3a99391154e0824438887507ee189c3158aad0dea1dc4361860b05fe0ca4a8a842b0a720a5424091830d092eee1049391154e21c443a96af0aba161c2c7864d08b62eec3a986090ee2182c2e580e50e6e1cec19696bf9c1a1a12b57c2090c124e44553864d08b614e429882ff0b961cdc2da85b72d5e1452aa6c5b902ad51162dc954ca7230fdc52d83f9148609bcb1393968f375a5c39b923c8413082434f8aa10bbe29f2104c20914d2))))) (q (q (q (ReplayFast.packedGroup 6 0xf7e15e83df2cf225343a6904b257a1bf435d82d90e7a0fe41ab893392663264606893b967a4fe45364933927624cc4e989470b5611b498693231829274e5378a770b524d42499c93314e92536b3c86a8927732dc65384199972546498643df857a0ff420c83df0e9a59841fc96791276326460693f9167924ee4a68cb71276329a4a6c9331276251e60793f9167d24ee236930d182a46145a3493398264fe45a243df88320ca415e83df05b2091ca4086a887bf0ff41ef83f92cf224cc65b8ca71dae32e2499cb4d12664fe460749338b5604fca2d8cd087bf326460681b507bd1066194893305b20924123841892670ff415e83f914ae461451b41bf92661ccc0df49338a0618e436383eb2c7d0fbe00b963f038a140c1f78e1d0d8a46bc2c880ab815614d2489c491264e1742482c0b9260a01542294901ab5a04041aa48ff91f20fbcb1f48f98a060a14362863f230d23d63a6875d07a627aa0dfc0172dc218e40df8285091e0b5c1f491b291db32cca8f8cd0919328dc12b8a74850f005c24b963f038a0a1a461c73d117b005c89f42d18dea0b42457c01704c6540432291b2912f108c37e877091171914b1a4391857a0e42438c017012e5bdc0198fef10c711ec2e54853ab0605d2422c6312785036618d89d281971104239407188b64c32037c56d210901b66c281891c1d01ae2f6850c804717b40de40218e76174200bc02300de211443188530d4a0ad44a38017115e222a00bc863108a01c4464802310a60364065806d00d6008400b822510e202cc1fb81c71fb2562cb1040718046214c46480d9019601c40358021002e0894438889702b2120427185870bc223b244bc06d00d6497c48981392c41218e353884580de4fec1e788970046211446480d9019601b40358021002e218a457c8c900da01ac19e8dab0ee522ae1ff95b51fd5218e112886302ae04dcb10402380de0f1c01140db8d9a2642011c06f0046036c1e9890091471b2ca4c40db9156036c03783cd07a601b403581a502664b8c45148ab80de067c45592450ba6116c03783d30d2624ec9868932915722ac03783d3122522ae06d806f07a621c403783cd276e228a06dc8af07a601be45588f910a601bc455806d00d6244c9e581ab0266054c10288a301b658340a988a302664d54b0840db915623244a680db117a22ba037c8f911562324036806b11ea228c429806f27de06aa037c06f00da0ff41da88af07fe0fd446148f5915623e41bd85c100da291c42940db9192036c06c838f081610cc47a48f980da01ac1ce80d9019605f411248bd80da01bc45e83b491eb01b476985d51dd122ae46488ab00da01bc01183b507fa01ac34e86a70d2223d447c9263049a417415d48fb8c5255b2455c6a311561a9c4648905004623fc9f6807100de1b2c36986cf11f2501c47d4ed380e201bc0368ed2920b403c353890491571a9c4554ed3ac9a3bc246dcda7097e3b4a464c8c90d4e236aa0bc63f0dea4f82a06c5b51fe10fc639e83f12cd54fde80186c2a79701ac03681a8a75b1cec2e6536b8d821b1c195966aa6730ca4a0652a188b6505a58fc36106b62c7a2d2c5a50e253a96aa885c920b13a1621087f29c5f38bc7424e4f9c9e07540e98ea49c9f00140e88e4e9cbb14c47a34e4181324eb2717ce4103ae074471740ed81da39a407d8e5c81db03b40778fa29fbf111c26980d1095d3f6e2ed8c669ce739cc7ef851d1fb538f604780951c79428604890a0a50f17e42a9959aa4eb034c1fa8430a4071b3c68149278882429a27ac92709e93b367728ecca14f01a42a390a6a3f7072c09851f1805e4cba772cee9086a3b928d9c73d232716f42dd8032a2e32ff464983ff1885453e39b95d6a26b1dc430d50db8a821c442bc50b183ee189283ec5c920353c763a8875c9e0703842864ec58c724e9a760c08504460442754c5990e453a566ab85d91a49395e2538d8899eb4d74ae5971499d3191c16786c2987f30fc0f581e703de3c0a61fcc3f03ca07b47674c3f9d8a3b0252ecfe90d85291674a8de8947f07241f94a2d9ff241c41db4a2b8aaa5822514c09b23f5276664f8ce908d633d24e9c0e924e9259606680e10b451046522841114b9256e32286472725169628c86b0875b01ac02696a28537014424d426b835e0a6c03583ad032e169406a832906621fbc4ad873704d5256e2d2883186525b5a3f7c6450a161b223d4c1f50455195e04586a884d71ce4323826a8b4b04140fa822b020a07d40358603187e039404e92dd2bcd0eb608291dc85eb1a044b2813f13250a6e08281f5033a0892135c131010200ca0ddc5412795051e7548004825f34a42f38d5a80073adc1bd83f5025e47e478e811707f2051c1c7923f106239a401f81d50006050c3d387b7211209ac41b83ad03763e3a135c1d5022e3ed40f691b3266e3e3c2f692a30656037c0718a890c35000e8fc8f1d03aa05f40018f4303160acc6f74003a3f23c740f9901f1c0e08946f792a301ce042c7c78fa300064a2c7da8793075a1f640ddd06f1ef5051e1fc83f5025e47e478e837b1d6e06ec016802f02520e344188e69028e05f473c414783aa00fc08b81430f4e1edc0a38fa305ea0a6c7c781ff23663ed20a3c1d5022e00fc0a187ab0f261e9c3db80ed028e029c17385171f1e3fe4951904506563dec7da8fc900ce) (q (ReplayFast.packedGroup 6 0x2ece1058bb294e73cec1ff835b08720dfc53981d1218546ce10194af085540266298cc714fa402482851b1819e47a28d7c347069a0392804cc1b18a60ffc5df4ee3819e4022334c6710cd25a8276cc0d101c208921d3c3a7057538a67148ed905d23b8a7ddc8bd0d91399e8d78e670a3614647314e679f76147c73351af9cd23f1c28e8fbca3430a3c9f04f3b96862c6c79d8984a32736ac1dd5185851e4d3259fcb3f1699454639b873b2d7d2cfe12b8ae885830b043518b3f19653a9608080b6967f2cfc35182c0802f005c75245cf802e173a514c0171451390600b8e40a29f005c8d9513f802e464a88ec017229d256e00b895aa0b3005c82c426d802e09b288dc0172725444600b91a0a1af005c88e5097802e446a70ec0171c392a2e00b8a8a8cf3005c33c4f13802e3c4a520c01714810e8600b83a08fcf005c3f3508f802e425a82ec01724f5413600b962a853b005c14e40bf802e02fa7f7c0172b19227600b889c9fb3005cb374f63802e58c278ac0172bdd3bc600b95a29da7005cabb4e09802e54526d5c0172ae132f600b93f09977005ca804377802e0dda65bc0171e2932ae00b9312994f005c8884ca3802e4aa2650c0172505327600b92ac8693005c1a44c99802e484a625c0172435311e00b91ae982f005c8d84269802e09a2072c01701c9160600b85808067005c0194add802e3fba4ead2e3177d1bc6157872285831bc462482c119662b745c489d495bb32c4537820b0ee60fdc56f46f18de22cfc5c495408de32cfc37885dd17122782378cb3f05821bc456e83f7171217744c2896d04ae498c34889dc8de329d43788b451ec64b8c5db8ff30bba276a378c3d113b6082c3b986f087a30f4480743df87be1b1a606d5a907712ece3b98b4187ee2ba259fc2c119a20fd41fb8a7d169a51645744add87ea0b02416c0170dce4b044168add167a183c1668349209a435a59ec6e70a0620b49bb82490e620ca43f94ae1a04a1a1256ec01701c6034407090d694e31a4466548f5857e1aca160ca710582181447a4acb8c0a52fa53cc4e520e929c6a5f860505811bc61fc8ae28b63005c744858d0c160d2439186e722a21bc2160c2c10d4616c2523c7350e720dac3f990452c290b0616094be91c30b84b3f83290ee10b062d882c111c223a44e9c58d0c4a13e407f93352d5e007c81148e9802e3a242c686e70e46182c304911a91c718fcaf548e1858216c400b8e890b1a42c4312860906923bd4af88722916b50bc4b645b1916a0b0428b88e1194e303c6588cab11c62cfc53788e711d21a446569323261a498c02482530b61238e1fc8adf29e63122470c8b511c2238a49dd0252bd52386470893b16824f8c538493b91c224ec2d59693146e0d6c348935114ed24ee6268f63168a29d49718bb71276423c4ed493b841629aa470c3f911c232f46258ae1078a2ecc1ff929491c324ec4708c51078a2ef41ff92c314f523862d5932313a616ac1b08a2f14be52642f888e11fd61b2c272963714f1274e2d59323078a292249dcccf189a53cc57148f387fe4142471cc191802238c59388f3027e295a479d2e317260f2480748e387f253cc56548e18c5653c495f872f0d964be245accb3197e306c2d5932314f9222e00b860924364f9222bc32904924a1cb3042c188ae1a8c160456fa382222cb0a4457994a32cc160868d08ad106627285f087bf4a1c39e42c187be10642b78c99181a32846238c970d22328c64e88e311c2327c366930d0daa4c24a5c87130e2a119423884ef058203ec479929a8adf0f7c2b7893b194e546445a493ba23e15bc1ef8419195e518c986869119a915be1ef893b0ade32aa49dcc17182650a46074419994a0f7c20c8ca7223e32ba479c1b70372421245ad317197510661ef84190ade11b498b8cde8adf333465b85ab1fea06d453a4419982e50a460943df87be4a1cb3c83df250e1cdc20c8c99181a311c65186c10d8e1b2c15e949915ba0fe449d4419916a0f7c2d38419194e32c46558cad0c5215bc56f8c49261a534c28c85f0883322d41ef85a7083211b46d58ef0883322d44798cb708323132499c02d29d123ce60989d3181d22d61ef88b5250e59e245acca51966115e668846d261a336220ccb8914ea276c0da813911690f7e1ef84e511e61d342a9850d08ae1cf41ab8691083232648e78c968833154c2868457126610646588cab195a18a42b78adf0d861b2ca4c8c488adf0fe452344198ade106465b456f967a15bc23685ab1da636ae1fc8daa8adf154c3a68ccf1c122b8c2b78c4c9c13143422b83f9263a5712499c5530a1a00c415e86bd209641141fc8932967b304c4e9ced7182923ce1ef8fff0d5218fc37a93e1052a1d4c704877087bf0f7c4a389d3167a23cc6518add1fb2311a479c947167a251c4798ef119622b7c6248fd9a9321b2c3624ef188da3b4e47b930d15ca4db45a348f7879e403a479ced315c515be66594d30ad615bc2b085ab11ee23cca4c86d50d96412c1fe92e125364c8c0f285dd21053b4e36286cb199e52646264b3d87f21b1c3138a471932303464b8c9d193e2cf42d593f4948f291c65b8ca72a3216a46d54a47948e3b4c6078cad167e0d6c2d693c09da716ac2368daba61a2d1c53b8a6d827e171a523cc131956332c5a285ab06b64f024e9c3df0d52251e31f86f50d91) (ReplayFast.packedGroup 6 0x11442e551c781d2471a52bc41f14ad16c630285b0a1b703ec86d528b81d24a2a8d5c0f923554a6e969929aab83163429c507d889641f2a85c323200d4efe0cf8228845b04341164cd383b6334a71ec0911c794ce61f6933887530ea49df539d8b6e542a08ec11d2c810e7e077839e80f3019c03c50d78a7a5bd2867c067219d0dce1b990d697ef01a45fb442f8ab210ba0ddc3110375471e02191c6894b0104252510b8072442a603c18f180d41fe07b907e973757045cd51ab8a7e46aa93fc18f24fd3f66b708fd8908b1d1c4224a9994c6257c10a8a9894734e7451c566f8ace3fb2a40c28f0495143ea0394810a1d59b602d849aa7f71d4c9fd4cb78b9232dab35c73d22021724af956378e7616e42db8cbb07195886b1085ca983f11ac2348c1e9bcf023c6f353fb9e264fea93ac0d524e958c639d950b06d64ab43f18ed2ac57189427a50d1867a4342b04c03301ca0884b045621891211e4956927aa4d31b3c8a95243879a490a615cd23185631a495a8af884d305342db8268a1eb03cc87a4301860249a2b08c177227a16e42e6560da4b6497430195e108f2143a6b1c6cf1ac558260d6811f0355268e50c89a30816272aaf8cee9031237a28bec54f0e113bf624085389d0f17348be911a9c631cdc39c820102612b260e1860095772aec5644dcd9d0e38c46e68efcabdf309c5e58d1115e64ad462f55cb8146572aaf5c5b904d12a161b08a84abc3501c92955d783ae0dfaae5c139000930de97a8c36a95f037ca5743a1ab16182c1d055c588525c32adad619232a56c637d850cab47182447b558d8eaa0efc1488958ab17109c3798a88ab0716e4132557782922272ab8c32b2545099613a82650065550656e9354aa3f18ec31e92acaa3b08840d1551982de107c1da551582de0ed2532c80d0a65281e532820b0426281aa80c63d223553f62a996aea9d316442bf80e4a9a70344070822aa9934124aa8529ba4a64a6c92d45838852160aa40c553280d384e7099672a853092436254078b6a4bda9fdcadd0e794fd606694c8a7e310a42138582a7df16d439e53ed836a3fd29f2d3510065165e02685d08b07160c2cb80e4a1770ca485d53cb884e039220ec41d083e03929e1c5cd255b055495653c1a72617342e5847b22354e4e2db8add223612342e946418c8619029bec61903fa1802320c7370c824d5688d85cc981b0dbc8bf8c0d2e8136b62988dad0a694d46ad885cca64f472c0d5521b8b6a486a52aca5505e54c4e10180e4a5f30a4447b52e18242073205fc223017d4ab60a68032a5530dbc21083bf0c1656a40ba83f3005a4d2a47bc60b0b0223da520c757052a0f1c94191b314814a6e23c911aa5070dccaf05271888a429a380c60b0b011bfe38086ff01c9486ea349160a427047c1dd51fb82da00ca8d9c2710fbd41ee6d5873ca01304840ac4c3b95ba218a600c17f20f52ece2ae930a97434b646594b9383b6339c60d8b49177d2d2e2c68624967f142c3604b2782a6494a37cc6f70df2039258dc2b303452b8655f8ba1157e30ec6004abfacfa0ffc9be8bc094f72b849024a73a57a0b7a52bc36f040207f4ba083be945f084c99049d5aca2173a45ad1b30dd9076e45a86a303b515be2d6935087871d343f982030b621b9c96087f30ade0ca444542c1836a17da0edc3c319a2076c4f18c53116a0b0452b8b4d13aa331c53e821307ee2ba459f942f177e1d542108a890fe61b2c66f862120ea4a642ae84e508b614642988ca493ab240c1ee8a4902661d544ea43dd8b9a1ccc52443c399a222d41ee83c3145d297e85e8c1a945f2d346298c1b198e29f4109870f2012525485e90510eaa0ff4200868d0fe62a2466c8cdf0d9618a483a86b30c420f64938921c87870f740ed89e319a20b040a9890320121d541e18a2e87bb22d40ed89e30c0a29f465f8a5718362d341ad81b50c16314c4819595177e0f74913860907420ff415e90970de60a441994a578582076c4f1890315152926305951d074116c630485b0946f05b48fd4a2f86ce48fc126827104c62b742e794fd0e79275ea4981e083b7076c0be970683b729f46688a2f03b60fdc59f8b4d026e0e020edca2f14fa314c5a68c1b041604dc4eb81da945f0fd490944578fe6115c2b749d7836a181465f493b8dea18fcb3c875312752566b408770916b22d44ac900f14be275c59683d3079227149728ba0916b22d45c4895993ae33444ac8b4d29ea0fdc59f48f7ad72039245aca49201e22d44f08a7b079e2d2c97283c9177922d65248959201e2afc47b8a5707920fdc517899d116a2612517c20b0ee629ca47bc8f7146e53d446483f7145d2afe53a89db079e0f245a292e5176d29ce55a92e5157d295e47b8a4999c6256453e8bb313c5275e1fa895992b22e244eb495992b230045248b2d2ce240ca524c8f713af314c4acd21b201e0f4c90d900f07922c6c4ac921b0e9a0b043488a4913ae16d4929925b251e554409096512c7e384a524ca5714e6292258dc8f72435256690d88f70c0a403c4ac83c913af2c9c58d83ff2b2a10e40da820b13ad2c6e4ce922f16352c9e5938b932cda4b8a4acd00f14ae0f244ac8b8b149149ee56e85cca4370b049098c1b19c6331c53e9495067a2ba41fc8b4d23d30d6c1bf813324a647a2909c60514fa306c8f4d5f9197d3cee0da85ad1fe9))) (q (ReplayFast.packedGroup 6 0x352478b8bc49a93193c931862b1a9217944f94bc397862b82bcec7312af15e6e6ad85d91a514afe61c8bef1ace0d8495f5799a27e5b8abcbd7912e77498c94c8d70ae530acc6cf4f958926166c7f08fcf1f2a5cecbc897932e515e5636388e50d815e4e233846b19f15e46234846b19d94afe61c92bf16195d7ebaf8af6ae5f3f84b97578f88a63bc49b5527da73a5d4cb71850524f93a365f88e8cae835d0458c578d8106432c513568b94465a2c50e57778e065ddabc5ca211382288c4bd9267144d5e26703900705761a4c14c420d841a082c63f412f99ba04bc9d78c36af0f037c06696c6af0b2b74b1057838e6e572456e5781941a084c4e8577fab921f9c45b576da5a65db2bbeccd71f6d059e0b38bfcaebf348495f8c2898af10b4baf4bc3957a2aec314864d26b211ac60f8bc307fe315abbdc7032ef339dcbbbd0f71f6d399e7339775aeca2a02bb9cb930bc65d22bb8c4bf1e815dbeb2d859f01c60b644d8576d81ae034c30b576ba58e025c04c8f890106392441d5769a8fa501abb3c65315795d966118cf11e72316abb1cabd24c62aeabb0c0cf05315d7e5708efb11f95d0e1b48ed3105e5d0abaec2b31bf550a6258933f11aa038ca145579aaf21b02babcef12af20e8a4d0c5df13415d4e017955eaea3037c0668354ae9f10b473f84111b3d47d606f80cd05b23c04361829923ea0aeab63c3552d8d5d36361959f9ff20aea364c4b52b3e1b22ba5cf1724c635c2ba4ca211402270450b89e925ae25ea4edca8d18522bdc6768d0513b6387e05181b51c3d5d1e2859406ae8b12dc271548b962a522c51157438e72140476957419a065094559492b922e1764495570785b223aa96dcd0525b633b28a6cb13155a34848a68cfeaabf142cb71548b9a0234948a68aaea5d7557c513520997fa2abc69f92c31885431e6818d29229a2aca774d07529161ac2751c2b309c5358e32288b720521c2a280c5010d8d350e15083b499f71b346b14cf7a4c6285a670d2091445337650e8d1b0bce353266ac46d1a4932be7518d6e986f349451185e71aad30865578c432bf234fa607cb151aee310c5fe92f51af52f1666a8cdd275e3382576cc21178a33dc57692f519f52f865d88cb5195e4bac6074a45948a3ba2585cc3716152c165f08c311a862c149758d46986f30dc5f64ae795ce337261bcd6d186e35927b8d2cd11793a8e5538d351872431c5f746758cea0aea750cf7117f13a3e7778fb507263dea6e2c54d0b3d36c66cb8da5898a36226cfcd9f2e0e12fc2648fd29b3f3f3c6f984c31f9505fe6d88da51b8a05fc6cf4e7f9b12365c25f8e4b000a39fc0e98e8e9937146464d4e7da67642726d2c1811cfa39fa6cfcd9f1b4939fe75084bf1d4539f60c581851cfa12fc73f573f805e1262b98d73116255cf616e824aae5f338c652856b198d5cae0b38e0eae0f37d425d8df6ad6b076ca9153958ce20aea952c4c11b651b2681286c89ee335e45568c41218e34f26d8cdb12e5e4e546d949df80ba125a4b6c96d13bd3766b95970699af335c7b84dd783123b724f0cdd9097a375a47ec9e113ba279436988fc9f77114c77891949363167c2a7908f01ae3eea364d2a50d9123f64d8899d2d6a2792475c00b0d85239619582d8916f1b0c362809d1179220e02d849890cb23f447288b71106219445f88ea9f0f3d4472a82e91ed9376e7c38ddb098237627c3c4c5099a3e1a6f1cfa11f3e12fc6f1573b9a42119c67f5739805e007c0ac57378eae444ab98caf726322c327c2c039006e001266bcf8519ad25b64b689e0ae5f132425f8ef6ae5b178c4bd537f8bc62152904d4a7144d38a65118b1517fa059c7144c19a41230649bf8deeae57177c2f18a0c9b533f247e386af1f1d21ee43d8da8ad9b08c487696cc93b7059c5e8496d93ba25b4a8b89daae53309c15f8af2ae4f1a740ed4cd799ae3392b92c2bf15ed5c865538c3917de4b0c69a53658aca340260cd365097637aa573cce5177a306497a8ae6ae3f0c94383571d99be176c6905717a1963382504c9df0bbe28227b8cf7119c141069cb92f1091656cca0080550b9e5b7c05880d102061454820543996961634a1c9137a16244dab5fc08b0b0e5afab8ac69310194e8e24093a2a87728544228a10a873163427c52778b6a50e422486009fdf49dc7898fee958f50ec5639032ae274314058970d8b1e1892b7ac32f0ee15b2e1c6814f27724cd497656bf89c61a4cb6556a3a5e24e5c91e814b02a2227292ac27324aa491a13bc2772bfd532697881532991118e24395fe80df118c037569da72e122cb6f827784ee173ab40c08100bd59fe5a590c52b8140e62c392ed218a067430290390a65491e1e69246acfb0db41b5865b08fa123c0195393a5e25b7c9c99696ace34bc4245969729764e4aaf5c80d09c540e681c84e2ab2317340d681a90b7208840bd551f8916493aa64c48b153e4e74af585d0a10f17f40fe9086a87316d4ac84269a5e21e6cb4b848b04d2174a533c20b14cd500e23f8ed28ccf129c3334ceb9aca35748558d68915722ac93149f39a2e33ac9ac8cae8d0353240ac42f585ea1a044f94c0395aa31946308b9d180532d60ed8cb4a747161c2e584550a6128e6a1c8a38953f48f4978951f272d299e5338215153d2fae5f68be9108a2faa54cca9928064e8c63b56418966) (q (ReplayFast.packedGroup 6 0x10b43818b0b18923edc67d8beb19d63202554c7032ef923f61fc807f04e6293c1fa824d172623f468b86531e2e5eb247ec07f04c62194966827111f92a9661c82bf16192a8e94c8d16949f219403f838504e209cc131838b07f20fd45768b05149e4674531c4990e621402527c24d149e31249318c1517722d2466d4a4f849a2f0c364842d2e5225940b294f1261e033c086810903965c1c73f86270c9e2a8c5548a4f14c642ac5524bc395c22af48f9846b2ecd2c1603f826304e20e2c579d7830b992bb634894bf259a09c413188fd871649ea432c07f04e209cc131838b049a0fd421683f90b3623f416f8bc30e065d8c43284931a922c2c6248b0515e615c457684671f9d21961fa83f900fe09cc47e838b04c609c45e188652cee49ea432d4330b36174492785cf0b6e16e40e680d717e2219425b82b32e9d2f0e1fc83f505be10b43488b931cee303c7468add0b9e125cb28927d0c2123f61fc807f04e6166c1388263071609341fa842d11fa25b468f8bc30d925ca44ec46c9a85219143644d1faf0617424b6c4972ca23bc432297a691fb09cc138826307160fd434893030c7e52fc2e796511de21b1c529903c80ff23f4966896d071a1ce4b3e807f12da0e341ab88fd259a58c468f87350eba1aa268fc3f507f21a443458b931a2e39dcbaf9319288d01fe4b6838d06d61ce447e92cd07f20fd4ba1807f1a3e352ebd897070d8656b4acf4d1f91fa4b344b6838d2c621a44a5f407f8f02014403f94f098574e543614a09ab5a19d24b6c96d1a3e58bc50483f512da04cc1fc979f1a96116c4428c2a9a97352c47e83f91ee21e040428539281214da7b8c3f52c5e25b450483f92f3e23f42168f710a625b1c2728cd72e2e41d46244f7187f2352c0a7814911fa25940bd81650a6e15249ed81aa9df7176c8f94d4b92da27aa504c96d11fa4b341fa83f913d605240a788bd14121e0404294f10a02220c68fc69d297d282647e962f07f225b44f5814f02923dc496688bd05765d44ad6817b200e06aa4b6d62f11fa0fd421683f902a62a7c0aa814d045244f4be487031f2a5f2c77d896d2f9a54ac30894072cb2347c50485df1a955f362168b812d8d5f2e041913d04520e72be4d2cd117a3dc47ca82bb2b5a4fd41aa57bfab5a416abddc7812dda14e27abc7811ead3dc67f48f71116e0cbc475562f8d225efaa78d62f0a71416ea3f8355021e14e247ed7c911fa315a573c41115c2395c55d48fdaf921a4447e83f90d3a0fd482d979f2f762b9cb8b8ee11892335ca7857bb87ea5f24348869d20b65e7c249859b085a465cbe756c79b3e12d425980e301a200c4b63505baf921a741fa97690c213cce79985ca91fb5f2447e8c57871a1cd43ae48fd87ea0fe4be4869d0d225f2c21688fd2fa63b84be68c5720b6053c05c97bb1eaf0adc7ab57bb8c8e5f540d58ee3200e5eec47557d58402469a62bc229227a05640268c56afa75f2434e88fd09260fd41fc86912f96166c21697cd20b600c425997cfaf9e5f467e784c11f955f3e25e84c71fa55f360a489eaa0b75f2447e83f507f21a444f5814f1ac65c1c06f905a91fb0fd41fc97c90d3a1a44be5842d02a60554114913d01725f3477088fd1df602340838f56af9b05540a9859b2f9a00c48b984b31f2a367abe6c14d02aa054c6b195c90d925c1c95680cf01c65d1c0468e7d1b3d358e45e8d63013622dabe5c41115c22aec25397cb071a1ce41b5836d0d925c1c06780df1dc602dc0e38d88af972b8455d84a7157a18a43a3859b2f3e054c0aa814d0cc24c34365845b116e026c45e86c1204a30647cad3f50119303e7ca8c0eaf935efc1c6873b0b9a52fabe3c17b03455f16345845329065e3cb8380512f8756b415d57c1a9065e3c04082baaf7f52fc0a98dd8af7b038c06888eb06aa5eee12082baa7a34f446115029a3b640a4a705771a57e3ec2b45d68b1356289c20589d09da33704bb88f3e91b7236c76857b982220392bdbc42d2ef15ed67c98f6105d239aabd9d5ab05755ec6bd297aeae572ebc4e8972b15b15ebe69196c7065e0aeab92d6ed0c49499e83a8d788e131c2493349b1936230629ffc0e327fd499e04d842d12862234462894f129239dc93353d198b62f1c57792b519fd4bd661e8b111ae235d497a8bf49faf11ac6134d1f9faa3f5c2618df89a234c34658d3171ae1309e690972518512bce6138d151a22499c5794c2b97c230aa56fcadf196132d67db8be1996a4f4468f4adf97c22b7abd6c46b1a415eae126864eaf5309cc2294c2b8ece30aa417c6450a0320bc28057a7a13a038cb8357a5819e03443854d638e0622f435d80d51ac54f1632994629a4f1914abc4d23864a0d522cec59d215202140d64c2b98562f4a667cea32eba2e4a65acd27278a348a656c085044606aa5d8cc9f15ca509453b49d997622764624cccb199e334c5db90ab18992766329926308da27625d8ccad196232d462490ab17615e8e6878d250ad633b2bd0c1b524395e7e8f985db15c15e4e69286cf1a5157be61e8c8b1fd62fd212ec03b00f61e143bf825d256608cc7c08fe91f2d4afebc897931a25345e73b92be999b57bc2ed8ccb199a304c5718b9d199d2f1678b86530c9e2f1423586291a2d518e61c8d6b190a35bcaa58d6093e73c5c329946313e547ce8f99555aaaa10142058b949a93) (ReplayFast.packedGroup 6 0x1e0435c85370cea2c1235cd02d0f02235435c8b05021215242cf851705563c8c2d9c5b3097a3eca2d9cfcb1fa23d847358f1f1efe3d1403485b28d73235404e804d2f4a1ae4338808d02925f3c01985012edd20be77d842d2d8e20bc47e86c51ff254cc12448fdaf62153c323909c905f10b477d96c708ce152441487310eb920a636187091ff2167c08782ba8e131b0c7fc97bf0575119e35c86712f6105ae0ac83f5085a05ac120977a885f1244a01424187f20fd4217863904820e3439d873506d60db4be24241885e18e40ac824124760a3e2ad909c8483016c1c3842f051e056403f83f907ea112424a852909fa140c582863908ce19c4361824105765d44a918ca68ce34d7c005828b0495119e31c94832f865c1a217c1590d510e964178882851f05641d286a92b92124423f8ed3071a1724aab416b82b20fd421683f9051e05ac38190f71cee3f44354865b297618ec16f8f97184e55ec23384bd1faa579467e8c5b1a0242ac5e3428f82b20fd41fc802102aa05340b5828f0d520a4e44e865a82d70564bd486a882b30fd434881590d162e4a0acc42f0d220fe41fa8159049a09cc1388709052605ac22d849927122a8c750416b87ea0fe4348842f02b209341398709052609c40b584a582d214c2149d2bf0ca6345a0b5c1590566056413183f507f201fc348842f051e09c412682730e121394252913f085a39dc41485492b4e0e141c588fd0ce24e242c78cbb05260abc336833302d63822252cea1195e12947eb921891fb1a443848ef490534094b94470987ea1a4421783f9051e05641c58864894b39dc3298d671ad652846b7428f81aa035c384415980fe1a441fa842f0d1612940ac845b051e23f41c6873b06da5b8c41448fd8926116c1fa8883271220a67509317195d0a3e22488830932006c0288ef526b608840bd81a882b31a2c34884a507ea10bc73b83f9051e05641c6873b06ae0db4b7188fc82b30a3c3458691094a0fd42178e7707f210b40ac87810a6e4afc7e68e6b27a2146c7e78675821237120acc3870d161a441fc83f50cea05640a781650a6e5dc20acc68b1c160b7c0ac80530a6e4afc41441599c160b7c0ac811f024a57c4336978a8ceb1a2c2988d9f257e19d4a3f95af10535ed4b98428f8d161a4425283f5085e39dc1fc809d051e1e04414838d06ae2f0c2a481090b3e303c0408beb1da5303e34884a51de92f0e73b842d0a724afca0997d09053129434883f5085e39dc216838708aa19b4b8e8fb70bb65e4a147c09d0d161a4425283f5085e39dc1fc842d051e0e341ab88292d9e017c769844f17862fae27f88fd9d4232bc98c975e905340946cf428f813a1394252868b0d220fd42178e77085a0fe40998387105223f40a4814f1e2640945e18beb271200cc147824b2b5e0aea5f5cea1195e486461385a928792f0e73b842d257e294e7e584c51be523f62ae8e77085a44f452948299b3e504c33a947f0a711296345842f00fe1a4441488fd094a2c2c5dcd3ad07192c2e0a98aeda05a5c92252c3f51cee10b41fc84a5071a564439d836d2dc605dc522974910aa58c2252c3f51cee0fe4216815502a644f4a0397732e2657c429a855d094923f604e965908922bb447e8b05a05a1892576c09d071a58c4b2148fd95164ab48588625051e384415d48298d1610bc34883f5105200840aa8153280e23f4a91808c804300841c648fd87ea39dc1fc842d026605540a9913d280e23f42ae8a53abe2129247ec5310172399cba448298d220fd42178e7707f210b404e9025151620a447e8a09ac6e174247ed6450f0239dc21681552f765bb404695ed23fa041cac28e289053367c2ae84a51cf257c2252cce1144110be34883f507f218fc345842f094a0e2c1388a530ce2140424c88fd07ea1a4473b882885270a4c14f80e502d705aca8e48fd894a0acc1fa842d0d221a2c5c984a507f2294c8128e7711cb132c25e8df48ce32e4c73b9025085a124cb9485490b3e437c08481ad1de91296345842f07ea01fc348863f26060fe4252838d0e761cd41b6936b0ce25d0c27e8ef501024d6c11082230df2039450488e2905310b47d8467187ea0fe431f84a5071a1cd41b5868b085e1a44355865d085a124c73b867111fa3dfc41488e514f523f61fa8aec8ce318fc7fc86710d8520a67b08f9310525bfc7528fa4894b1a2c21783f50d222e4c31f9303085a0fe473b8b050a2e140444188fd0292053c0199381051e416c15d87811e6a40b4987853725c230fc8128fb3097a3d847358f7f094a3e9247ec63f2f7623f41498ff920b630aa47ed7bb2f8623f2582c3f50d221a2c2178e77085a124c5828fb090535ed44148f92960b0fd4348868b15db4afc5c94a538c7e294c95186c6885f10bc9818865ac6e1732217c3f900fe0e1c1c583f526062a2c0aa886527020a3c585842d085e2bb45824b0ba6062a2c31f88fd0b9219b4902937709fa14a48998624960b45cc7d84aed87ea1a4473b442fa6062a2c1c5815507ea0fe41c38865051e4e043488b9308b623f42174a4f99f235ac586966f190910be22d8e77085d23f682d97bb057510be31f842d0b961ccc2da8a7b0dee10bcbe7965b0c35219631f930315ba19b43618ff905b256ac067952c80ff0fd41fc807f049a0e2c131827304e221949668a4f11fa1a4493d8bc3178a)))) (q (q (ReplayFast.packedGroup 6 0x3bd403f825d055a1b2474488648d93097436442ad80fe1a9415646c9aeda2192156c2ad04ba01fc34c967710ca124a30bd05d07190ab603f86a500fe1a643518617048201fc1fa842d1726530c15686c90b1a5a4446a97ce8d932e4c156842d2ee11ae62c6969111aa367a338cea5203a02e43918d9f003e4cfa30bc5d304bb01fc352807f0d46097403f8699074a3764585807f0482097434c8dd9070e0fe41fa8b9300b6185c01891730b1a5c4c8e9887a8c2f053402d87592202125c7448032874b5ce4441425d80fe1a9403f86a304ba5ce403f869904820fd42168b93074a5bb425982ad1f6a3ec425d8fb2874b0fd403f869917260974b9c8241085a0ab425988e4855b2aec8f988fb157909760a6825d02ee090479983f500fe1a9434c8155085a0fe41d28e77055a59fc92d95f12e910e9612e807f0d4a2bb41208f3307ea01fc3528699172610b41fc8e770b9623942db9428855b5bb415b95bf0119097603f86a50d463762120c68d00fd04be028808c80ff0fd421683f906f601fc25c82ad025e05f404582410d4e09740d681a923f20e9438190f71cee37e475c8f210072045c03d878520f2050c0ea91631cdd0e961fa807f025e0e94045825d035247e40d682211546090434f82ad07f21b24131827122aa298c895812b0b0e14d4b1f84fd0c35097603f812f074a1654353808b048205f415684b907ea10b41fc837b070e0e2c02d81490162185c38190f71cee37e47b28e6f04ba0ba41758f972b5e3ea230bc82907b65ef484e816b0ce21ae21d2c07f025e022c120869f055a116c1fa83f90d4e0e9430b824d0716098c1388e7714c606b40d491f903e604aca5b86532e41185e1fa83f9048201fc097808b15461a9c34f83a5055a1b241c3805b029220a41ed80312f7a427424d86710a061b0c7fc82bb2ea2185a551c153035a06a447ac1f3235104be03f83f5085a1a9c120812f2ef5119e2d997892ce904be03f82ad025e16cc35383f511ea119a531d04d07b65e9a233c07f0d3e119c12082ad025e16cc1fc86c900b65ce4705849b2f124bb2233c24100fe1a9c1fa842d2ef60ab403f848908ce0e2c1318af288cf0ab403f848904821a9c23386c88b6702248008aa8825f01fc353812e874b43dc1d2412f8b6609041fa8e77025e5a2a364c2ad00fe137c36445b384820fd42168e772eee0fd4156807f045210b42d984df2ed62192522d2c710c916ce156824100fe1224233c387029a17242d942ad80fe1a9c12082ad0e060fd4bdb42ad80fe0fd421683f908ce0e2c4ec8e77148a022c1568aa2948b0fd41fc807f0d3e0904233824d07160e141318a4503521d6453186270c9e518a522c3f508ce23d61c58a4488cf090447a807f08ce2b7c364446791ea01fc2338adf811602242708aa9a16208943124467870e090447a807f07f20fd43ac8467155205240a796cb105200c432397bd213a1cf42fc850c955344f47059789073a020c9754467870e09041fc83f502aa05342e5925b10521cdc2db97bd213a119c384850c95473bccaa18eb11f623e742e2833d1a49291673b8e79085a2914bc64a5d82aa5e1247ac3f5085a090447a977a874b39dc97a9067074923d603f88f513b2297412088f513b201fc36483850eb213d492181a917e2534c771912729c204347514a63ae0e1cf406f932a8d930fe41fa86c893b300842e8826304e25e0a47ac07f11ea276452ec08b09e92766120875911ea0e2c1c3807f07f20fd427a8149029e20a401886472f7a1cf425b909d2036138c233937725725d3247ad25b0c2120a66b18d4a8b671d6439e83db8c8e358a1d2cb191af2311464a92b517fd0906349807e82d756b41aa415982aa3d8a03fc3f5085a01fc0ac816b15c20f6c1208aa90d3a0fe41fa83a50eba1ccc39a85cd071a09c447e43a587160e92120c3db07ea05ac0ac83f9172609cc1208cdf19ae33645748c1b0c6223d21edc3f502d62b840ac842d07f216cc34e8829049a0e2c13182710ba61d74398873f07b61c0cad38cd715be3f442e28eb887b7174c5709707019e02c44ec86cb0d860af45708c490c9e1cac31483db182927664ec855d0e261d8c67249d98a722762414c16b07ea2b840ac842d155205ac1fc85b307ea2b840ac807f085a1d7439a838d1dc23d5c3ae87310e6a352cbde909d08ce1b0c4148ff905a61894529d00705751b261c6873906d6352a2d9c3f502d605641fc8b9304e6114c66b8c5315d25264671416b82b20fd41fc816b049a09cc2d986c91df62f1466646c98b6605ac1c2827104e6098c0ac83f5085a0fe436488fd1df60acc47248fda33a298c24945b382d609cc1c581590d524bbc2e6416b82d616cc62b46759de214d22d9c07f02d605642d9869d07ea10b41d287030cea3bec2ed8cb48ceb0fd422d842d02a62c2cb0886752be223f4a1d8a1291fb4c5c9868a1a874b1a741fc83f511fa0e9424948fd8d3a0fe41fa815316161d7439888fd1c0e23ac803959e91fb18942a6909d0c2a14a4a3e46758bc6020a2d9c16b18ae056433a870300fe05ac1fa842d07f23ccc77d88fd0f0240b45828f0502120aac791854d0b3e145c2d948fd87ea0fe40ac816b1e663bec21696c71e0a23964728a52905f55d49e3467582d619d462b46b994ba0aea33ac07f02d605641fa842d07f20e1c7998efb105e) (q (ReplayFast.packedGroup 6 0x425c15d4ee19dc2572270ec0330a16387259fc8b7013622f459f8032849348fc3aa87f325821b9cac583f506ce46cc0a98149116e3e4c7fc9661049200c45dd85bea5eb1a9477a52ef9ff21b9c35292eb2b5600c4b1a52eb8e465bb415d52b98dce4ae422b87230e6256acb0a52dd8ce21b9c378859d22d2115c39896152546037c159920b278d45a62c6857f25ba585439891690fe54b7695180df0c2516761318b3d0b3a142c693459d8c0a1b9c37892c119760524306920b2486167295cc45718125e725ddd2c10a12183c84b8bbb01c94ade06992752b9205d4ae852b3851a030c8f386a905761ccc93ec4df0b9548662da925b2dc61124735850e97872f0c14696a104961ccc2e58e7d01c248d4a5e4bc382aa05341ed95c902b22f0c4b651fd829a0554019910102b147d615091e6a3a70d9c78f8add029a17328a8d2d324a65d1c95650c786ce0edc91f83f521aa3e7223bc58708ee299475150ad8c4a138c2ab91328caf0a3432b80c3aea256bc86a80c30495413e2c08ea2853f0d9c0a4829f0719109e3aa842705220eda81ec2912b5a195e32b82ba9faf098c89f955f19753f4604585952a693f3e8a7828d2ad2092a7e6c60509e90a7e0b69283053e06a27d2c8bd1f261cf4018901a9f3b0eec7cbcf3505753e4e45e803326661b0436386fd05b1240604591b306ce48fc0a488bd229e00c414682bb120205ac068810f096e138cabf849a9eaf3d5c32480330e7a1724af44f7faa462aa27b8d23f02a60d9c28092ad051a5a84354873320c1185eb1b85cf0e7a412430b4f63a5a64fbc927904920b93d8691f8153029a05543aa83671eae4ab414690c09eaf11ec99984a49e8b16d428192f724a53cce3aa8add0b9e41740b69123077210a40e54f1f8eaa22f439e96a1051a2b72670d2d319c123e61b390ad0a060e3413197950e6e1cc4b1f91f911f13bee314866298c71b4ca4c4c038d26454257acc0318c52b365f09499159a2bd4aa58af89dc31cdcaf34ecf8a06098cbca91b306ce22bc89f816d11f35744b3088f89d6357ac2984bc99516054c04d809d25ba17325cac6050ce1292e3a986f50c7e535c758860b0d0a10ac34990250652251a160cbc9172a0b045254eb19ff25ac26a5d5951a963faa750c1531d1b497c3544aa381162a8a735c4810d51399e2da975325a619c43a9863f27de0dac9e14e29878219c437386050d4a238c1fa838908ae1ccc39885d12c2a1b048b995ab2b4138461c492529b875e1435448ab8ea61bd4455920488af1b9c22b48e38b1a4dba455d6d911c519c633886991155085610a820b154122ae45583f500fe0f3c73b48ab87f222ac6e1807f079e38443ed8a509c2322ac6e1807f07ea0f3c82787db14b522ae03f83cd079e0fd46e18671138226ac50b897b0d1a22ac50e4dc380fe0f3c64a9057175d15b62b6855f20d936be5678b8b12f5367e50b8bef171630e26a5c2bd035e3a2a6a4d47d2bc108361068ccd042a2a8268fcd6719f235846b795b71a69345eab98ea899d7337c36d8cd899c322f49f74ccd93a208345344cb599be32942768cbe8ce301fc1e783cd07ea19c4658ca23192635ec621959304162aba657c63904963eea338c3f500fe0f3c73b8671192a4a541fc8b188ce301fc1e783f50ce21a2c1e68cb11cee0fe494a8b11195e28d2658ce77275e322a657d0ab13562b14105877294f73244a8b8ad88ce319c403f83cf07ea0fe46578a7b1af532be73b8a7b178a2c6253dce7714f632bc9d78b1519262ff44558c42995f322c6b98bf52a422c42640c05b00a64ee2338c6930ce1315e51385dd1a51312650b85dd1a2530fe6908af718522f4495a8c669857082c51a4c2781460bba607cc0f0322061c6d74c0f9b8606247674bff94b627043ed8c0a97d7432c64a4bc5a52a32525e1c47925592b7e5138ab31632325410590c694f72c3453d8c8517de102c6b74a7b9ad64a5464249f38eea548cb5746b98c7e29ea0b3c167144519c603f83cf079a0fd45c983f50bc65e32197c06d2e590ab65108a230d9e289a12ed78112cd0906b2194ec80ff01fc352807f0d3201fc12e8adf055a0fe4120878101020214197834b8b1a14e4b7396ae865f0fd403f82ad0d4639dc5c9842d09265dc2120c07f04ba2b7c35182410eb20fd41fc82ad1cee2e4c21686710b1a2f0c35c834b0e4655ccb5793c908921c3424c832f04e2523a1a5c2ad00fe097456f86a304821d641fa842d17260fe473b86710d7227cc2c682af06960d4c1c696af06da19e49ad4bc387f20fd447d8d9f13e62af4138838511f927ce1c38e048ce309041fa83f900fe097415686a31cee2e4c0be842d06f6124c3388bc3257e345c7358df3237a1e143c8877f178a3e9465889f326b24d225e2c2af054a56bc7b08f7f2f6a4aca5e1c3f5085a0fe403f82ad0d4639dc5c98241092623ec4724b05a05a2d2c95f84931e4639ac95b8aed8bb62a3256fc07f0d460ab4a5f4abd871a1cec39a873906d60db428095c926d600cc27e808123ea425c15d8fe92b720a6247dc8d5285200c469342ad84ba01fc15686a311f6298e7448a8a91f70ab412e815307ea23ec53182b30719298e21696311cee3a3247dc25d02a62194414d2c717e2068a364d5e914110ab603f825d02a61a64156967710c90ab60a985d284bb01fc352807f0d46) (ReplayFast.packedGroup 6 0x6061fc81809b3f28344b394f120a1366e4e0897b1356274495a8a208ed7035406b887510aa237c446894312921c1c140418187ea059c1e08671079a0f3c1c181810ed6308692984f497ff1a7c77a476b9c1e30820e6cd9f1909060615c82a9056a0ac40c082b9056a0ac4aa28ef50d3e3bcc016801b05be02e473c8bff2e55060630281cd0d5217342e987370b6e16e42448180839b57fc32a95b309220604b528e790b7204c20c0d30502ee07340c0824b00665bac3b54181839a05dc98282dd20e2381c70f81811b362b620c0d52d030253c46e6552d867a2bbc589911f1605059e1fc8166999b333456c4f039e063732a90caef15ee3b5c5864dcda52a3732a8ad7a90d3e57ca707ce0f29db2744a61c5e118fd383e70793df92f617845834e0f9c1e3fb295cc713293219ea904c47f2f5143d66218a2319262e2c5fe504585b2411406f80e30dfa44d2781cf031d95411e16c9045208e037c07191349e070854a784ef382ee551471b8bff9d962ffc10284351de52ffe94a8bff12f62e2c5624ef3830253c271bce3719093b2e21c8773159e0ffc5624e2f90ea215446288df1e722482666ca6918b633349904e1195b22b3c4bd8a351e722c0a707d6d5042a1dca0b3c2a9079a0f3c1e083f50712059c06480d3258e5bac43a88c511620894722416787120fd415c82a9056a0ac41e08671079a0f3c0b38e2f1c22383c0b383c1079a0fd433883cf05620ad415482b9071238bc00e8ecb0ee2181482296190d5213d4244924e9d97383c0b3801b07820f341fa8671079e0ac415a82a905720e24717801d07061bf416c8ecb0e6e17e43634ecb8e7a4c94b714e0f82ce0ac41c482b907ea007439883c1079e0f3433882b5055238bc3b486c305b2033c05b805f0c0a383c24484f49c5f007c00e92b91c5e3b2c3b89635208a1b12765c6fd030a1cdc73c801d05b2006c0e691870ed64c1480e8e030ba258aa74dd171241138de6458c5b1dae319a717c01f0e62523a0c2c01f003a1bf437d82d90a1a1b1a0b3c3f5078219c41e683cf030a059c22b8e118d4a384477a41678712059c92983c1079a0f3c5ca84f482cf06141fa83c10ce2059c3b882030856038c1948dbf8d861b14322850c82cf0f041e68e7902cd30ae1b0926482cf0f0433886fb0dfa0fd40c296a501720e241c182b905520ad415883cd079e059c3b5842b18561cf4acd86c6985738c445e476bae5630ac6df416787ea4f7c1e086710df60e0ca7086fd0d960f3c1fa838905720aa415a82b1079a0b6401681cd1c7a1dac35484b91d360ff421581f503c6059c56c8dcd92f61f6c51a41679b9a52645578d0102ce288c051820b1c4137365348c8513a2322c6e68d971c5e362412c818109560c3487a476b87ea0f0433886fd05b200b40e686cb07120aa41e683cf0d3e461c6df82051c3e38dcb968ae8830b02e41c483f505720aa415a82b1078219c41e683cf0e66383c35281850c0a173427a41858e62061436186c11b0a39e43b54d85a08a0ca421580311e051dae39886c3057a1b043999667291e1744018802f05b207347038e1f1de6366c19e818113823fac4d541858e621bec3b58ecb0d8e14340178177039a3614b958dbf030a2b3c51a81b51605383e3998389079e1734a614d859f5a5caca768c2b985606166c28e0f02ce061494a94f193820ffc4d554eda9da2b3caca8ac4a9db383c3b981669d971b2c37e876b05b200b40bb81cd1d3736fc1028e1f1c6e2b64615cc2b12f538dea4c8d9a9c3f2abc8b88e489b37366c62d4dbf9b7e2b645678ac5146a3c1c5814dbf9b7e34043b98c5a9b7f366c3b98aaf1a7e059c70f8c429b3729a45d78c0b18ea028c71b41819b363a6c6df81811d954e063ef9380a7d350040298165016214c406893e89f771d5439e85bf0c0a4b34ae680329b8b548c6e28aa89c9b016c39e9551267e0a347ce824b0b7e05ac726810f2afd39f613983c1247e5ea402d869f07ea39f40a98149298a3e5c7dd4e7d86ce09cc1e0923f2f521a7c31c966b0eaa016c34c96e12bee4e5423f92ad1cfa034404697bc9c6f06d471b4ea7828e3a9aa61c3cd1de91176880845ca97b1cec39a936b29431814b33548f8ed2520eb1a86c0a88f3bc416c86fd24754e1e7448a8b270d50f6a47973c9877055461d92aca70f0d9c3aa93db051a3d5c150923e9eaf05540a68f569637054c91f8263273a46cc1b38add197605b489193870b222c6a9c3c6f12ae62c6e9c38b1aa8771c8415d541386a6345aa04c0b10202345aa01d4030e665b8c0b681a8a8070d9c1db928324ea5e629edc75521824124b5053cd8c924f329e4d2b7267d45966fe813122ca0ed272dd35f267e05b494195db076a1cc472d81fb24d61f9c3614d27892e59447788d26a09b09c477095c32ace3f5a60fd12b093641346934bb18c9e194c39586292ab6307c5d853c385761e0429a50e58d8a302487f50c786ce0eec87290c6a72b48fc0a68155117a0d9c1fa85b52ea64ab4146824b05a6570ca5e820107694e06ae190e12ba14dbe8f382bb0e621c7436148fd91fa4f7c9dd853091fb1c8ca3f86a511fa14e29afc02b013a0324af496af0b12126299fc8bd0a0200ca7fcd5230c36311ca8a4f979ff24114ad58f9707694cae77088bd1f9e1ccc97b850b0a1200cc146824b05a6570c1da8f3502de))) (q (q (ReplayFast.packedGroup 6 0x5e1c8ef94ca85bb059c1fc82292af636bc41d97492aae0854abf80a3177250cc723406d80da05fe0b3900e80db01b40bf818502ce0b741b3875527b60a3428985b3ae724f32289c2dd06ce059c0c2817f0a250b76036817f030a0b7409983f918925d24abd9775285a573216ec17f00da06141fc82dd25ea551216ed57b2b9a5d24a8b914d041604e4a20406d82fe06140b3900f00da0fe4ba486a503b60b742d983670eaa4f6c213860b0c1220d41de828d06ce0aacb4d870101ca08944308875111a360c4844701819216649569101183116ce16e813302fe01b435281db02ce403c0c283f92e923ce4bba84690b660934b9d45b385ba0e1c16e813302fe059c807818500da0fe4ba486a51c2255ecb4d81550e0220d4585900f02665dd479c8e2f227a1a940ed8e210b66381c83e860b189637ea380c6a503b6403c39985b3011a0d4c3b48ea88b6704ccbba8f39227a1a947108e070b9645cc14c82bb0e420d4c55442dd82fe01b43528167030a0b741b38513a47e113615093da85bb1c040bf8167201e06141fc85d302ce0accba4965102ee1132036c3f9030a05fc0b3900f05ba04cc0aa838b070e38bc03693db051a370a036d00f02665a6cba4913d1c223ce4af5806d01121e84554406d873a381c803806c85bb05fc0c281670a260d9c91f87550c16098c13895a70c2e027416e451382fe0614ba481670a26174c52285b30899144e0ed8a7b149d119e1c6802106d6119c354417f82fe144a3b5c69d1de9144e34e8bfe82ff0fe434c82730d3a06140b3817f06ce48fc3aa860b029a28b428990c1051a47f416ec0c9044a1daa0bfc18502ce20ec89e869d0d3e09cc58582dd073a05fa16ec1331c5e0b740bf483b84e61c060b38bb8830b1c041c3883b02ce06143028841a01e13d20c2c16707f220ec38083671082059c1fc870106d61cd48228a2f13b64ef4523883b06da0d9c0bb87390d8640c40c280b52f5e26c4353808c945f5ea4ada84492329276e380816707f220ec1b388410e020dac1b3873502ce0fe482293bd10760db40bb8739297a1b0c22981850172403c4d8cc492abe57dc4ed95912aad20ee380836b22a220ea421d1df209520ee38083870e020dac39c87350e76059c1fc9045070a4dac36180210df64cea380c167201e20ec7e68700893709c4895849b00563f5a41dc70102ce0fe4969883b026605340aa8ce11e3e1d343028ccd1b5e28bcaab959f2afd20ee38085b52ea6059c1c691ef249d1c060b3883b0266210cb9c95152cda26c48078167084e38bc6249689261a5e440ed84f50e02182c11290192332474a4d8c83b10865ce4a8a816707f24b84b4d8133227a403c62495f713b650b4bba4843907604cc0b383f9029a055476588430eaa109c78f90c108ae00a404d80c901a640a471786a70556076cb3b89b09087059c807883b071620ec0a68155026638bc45e816707f2210c373961525de1b02421c83b026638bc1fc8e111d96210c0a68155117a0fe452e8f930e7a00c483e92871f121b04169860b233228a435485818b02474e04484e29f1322dcad886c694bb05340aa88bd0d522974018948e9d9720ec34f863924125ea4a47966a90873334ad08a2e9077059c1c6824d04e620ec42183c51c8b3124931968899ef522c511484382ce20ec1c6827104c60a84860802723a520ee0b383f9071a20ec420d00f286609cc12692f52abe551467b955704163b2a41dc167071a0a84159827104e6098c12683f92bfe08a4b10874d1cf25a947c4962f2dd6210441d8e45108558be1c6827104c60fe4b1b81311f2558860b395b9839a56e4327845b0c5224fc50455ffabfe3bcc22b900f0d5157fe2e984db2f0a032455455f793d2287476b89f4aa5b54b450b55ed88723b2c8b84cf799ee2872aafd55f13a157ae53d81da9d2f4b1c74b476b819203541aa876a9d2f5bac43a88c51c8a22c2725ce4b1d2e0012aedcb9f17de2b145ee92d717f157365e88d2115ee4ad461455cb8bba319aadcc653039956de4f48a01223e2882815c29920565bd2ad7c5e1154156ae51789d09b5f36bc56255a1aeea555cacfc215264138862348d83262e2ab26c1c20b014638840c48d8293ab2b74b1089d4a29b557c1059591229a34146768f3b1851564609c80051c22028cbb2557f98462e2c5e3557b94d2316c6058c751e763242ab4c20b2aad545e51a8aad1556545c553548b955e082ca45556787fe2b3aaafcad914d2316cae58c6685bb18247038ca3205a0b72517c97b13d2259c5178a0c9e732a9c6428d351e7230e2aabca511716296aa9acd771a022abc69f8f3b188554ce01980d52dd625620b3c38902cd54b668985e71a891c06380962a935b324462d911f18e921de43b89ad0c49387e305842a85bb5a6c099806d0c0a3842036ce0705ba01b253dd3d1262a4d643158d708de7324c6428a7b19150cbe6bb93171ad506065899317161905fe511897b13a227a4b3789e282cf0fe40c086a5079a0f3c77a81810d4a0f341e78dd9078219c4302838305620fd40b383cf03021a641e69749078219c435281db05720ad47798e79106a3fec70f860903b6182c0bf901d065d05fe0ed872302fe1bccb3b93052f713fee7fd90710ee1387e7018e0705ba4064b958dfb08b6387a779c7330b99387e6888e0f9a6a2a9c61c8f0717dd) (ReplayFast.packedGroup 6 0xf440c2815502a6053495b88bd0e66126cbab85ca8bcf1d84673459d95a235ba24dd1730b950f46010818502aa059c03f8153029a4adc45e83f91cfa01fc1b383f903465a843a886a883470a341489706830b059c03f83f91cfa48fc131827113b2349c4b6416bab5630dca968cdd2a4218a47f697a30bce4ba4679402182ce403c1fc8021030a054c0d196c503460614b4d816b0042054c0b3869909360d9c2138605070a0f4224dc6a503b604cc30292bf2af62214ae641a382d600840c2815303461e8474a8a5d25721b34a218d20853f554c32d809911390a4e39987310cb64bdca628ef0834706140b5802102ce068c1b384270c0a0e14ad1875506ce05240a9814f23ae1aa41398292834705ac010818502a6068c34f8b9510c1068e0b58021030a054c30295352af6126cb8e86450d9a30f45558d391e7633f20b5c3f902d505fe8da87f282d705fc010818502ce068c0b58605053e1674124429f8eaa39f41b3814902a6053c0b394bf07be22bc480416b834600840c28149029e059c0b586e725824b7445b8b3f117a3fa41698bbb0d8105ae0d18021030a054c14f869f172a293c52e9263049a05240a781530d3e2e541ef88bd0116059c52287a11d2a4ae436588b70d823fa40b5880d0576043c2714a5d9a3617646a64a4fa82a344a522d66d0896142c97b429f834600840c281531595068e010818502a605240a781a3053e0d9c3aa83df1f490a7e14f86a5148a008414f808b030a054c0a781490346059c3d088bf1d2a291c93192b90d96293c12688b71fd25eca527c15300620dac323901b291e1cf2523cc3d155634e47838bf4948b0a7c010818502a6053c0a481a30266059c45f89ad049a26c638089b0945f335468049db9a7e2abc6808b151886028c0da8e389363194439486290b8e346a4d6c6a50292053c045859502d622dc37e86fb2f5e00a447b416b81363fa445e816a917f383c642429f804206140a781530292068cb4d816703b61aa422b86e725ba1cc436088b709ca36147ed94bf1fd2076c95f860b234e18246568ca705761c8c582855d053e20a6986852119f90a7e61c83ff17dd068e34f97a9145e5314a2341858042059c1fc818503460d9c91f9247053e2c9c8078605049a52fc352882910831c04b9d48299ace35ac6b0883b29710a7e01081a302ce0d9c213829f030a0fe435383852b460854921429f804206140d183670eaa46cc0b3923f04c60a7c1fc80b9248e109c80783850d5252fc1e8c60b0c12425c07285991d810a7e923816707f20f441c286168347059c80781a30d4a0a7a288c82919090a7e010829f164e1444a5f483b954a359a288c605053d11662ed95cc8347059c0108185053e116459383f90a22022c5ca87a127a257340d1824d105211b4b9d482990822fba0d1c82907f20e3439a836b06da40acbc382bb02f6068c3068ee3194514460108185053e1aa422cc273248e1cec39c836d0cb6590cb71429f90761a8c14f96c507f2061441d86a30d320a7c288838500421a9424981db08b20934bcb451199f2359c61c8aa71e7634d222cc6a502ce0fe41c6873b0e6a1ce41b5836d0c1240ac28884b508b200cc040805f1d4a0aea41dc18502ce0fe414f883b201e2186abd95352b9a545c9e895db108211b49868c3d1e0e34e2420cd6718724ad4586483b853e0fe40c2869d0d3e55eca9a849b2e3a19143668c3d16220afcaf746458bb6144e68d863125b5126e66c8ae9299a337a14fc18507f200841e88385151506160b383f9030a1d540108e7d179248fc13191b306ce3fcc14f8f9307bf245c49f89091dae24d20c2c167201e061210ad4d3202d06162898215030a059c010842f297e022c41483df0c8a09c4921930709363f5c77194d3005e449c25b810d199d1e8663f85d918cd19161fc838d0e761cd439c836b06da40ac9b59787057614240bd95ad1946068a1efc021030a08542898167085e52fc04583f91c6e0f7c322824d0ca61c069318f4c8c8b0fe41c687350e720dac815903102d705ac15d4513972a059c0108185201e10bc10a83f90d52022c921930704460884963817b005a00bc1b6912b071a35f42898731208e1b1430486fd11ed144e88886c10dfa413a217c3f9148e4b741c64215830a059c1fc802104e61a7c31c86992f52491ca62903f0e761cd4be0816b2ea20adc0858880830b494c0b38021154606141fc8215148e00841e881850d510f7e67c8c39154e351469a8b0d01465e8210ac3f9071a098c1388215208a0f7c16ec7370c8a125c2e842158e661cc42e896511de21b1c36086fd25450616bd496e1085e491a036c50f2666501a010c167201e01b427a8215004206142da850f029a0554a0380311de2172a10ac167201e0084610806d8c0a00860b3900f00da13d40c2802107f20e1416e81330eaa059c1b3806d029a0554860828d20524ab456e93332202116431d82150d4a3762226c75521c20ee210ad7490de60854ad793df03c2028c6808cfd18462e7467f4385928621d4462888d121222fc49042dd82ce00841b38185247e09cc2264021804201b40c28167201e04ccadb83f9135a5684708402180da059c420816700da061416e869d0d461a9c3a6919703b6166c818802104c60acc60c96512cee0e1482e40218e9a1a8c1fc838d06d640ac010884f0576)) (q (ReplayFast.packedGroup 6 0xa4428283b9095a047c1b392f70e7a4e041d544ad8e6e12b214fc29307160a4c0b3802102d6090403f83f90e664bdc2848731030a0a7c25683b5023e3cd415d90e10402186435295ad1fa112b635281a2853f1cc441895c28527059c010807f247e0a7c126827302d6061414986a50959144e39f87332dc6139435290f70a0e1d94933429f82ce008403f923f0542059c010816b053e144c03f923f05260fe4138826306ce16cc1db95e707fa3f5c0b68adf26221d92289c07f06ce0eec1dc85058522570a14fc167004201fc91f816b05260fe4a1982710e661cc439f95e71fae0a7c6a1816d2abe2b7c3b284052b0e17744e0429fab8620dcb6b4293a5a62192120c07f0b6a4b4c0a99753029a32ec9ca418582ce008403f931d004205ac0b3807f07f206148d980b904820a4c430829f0292185c282824d04c6569c2ce96e3054216ca282c617030a0a7c0a481330482059c010807f02d60a4c43083f923660d9c322828d0522570c28283b923f258e48a7873d122e169c2e345059db60a4414686a901721ccc97b95e709ca203401985130a0a1c3487f855d10c220a2322c167004201fc0b5818504820a4c43086170d520a7c1fc91b30172431c39992f72bce13944068645076a3cd40b782bb0aa6425a322d5c306520cc419185130e4615744144617830a0a7c0a48167004201fc1fc816b04820a4c8d98617049a098c3228b3f0d961bac9518e1d120624fc49a8fab2e01185e0c2829f0292059c010807f02d6090414991b306ce4cac35445e79e6a0ed214fc167004201fc1fc816b030a09041498861236602e491f824d04c6191414f95a70542167415994028b6744fc93a95648b3b2034b9d8512853f01fc91f826323660d9c7708fd7227e448c0b6829f0e625744aee9282853f01fc770923f23663f5c0b682a100fe41341da86eb106e1b0a149d1b306ce09cc9238149053e0a4c8eb4241964e05aa0c2cef502d6061412097688a2733e45538b0d1ac220ec66880a3094e3962283cd671ac220ec35b424182aa05340b58167004201fc1fc82731cfa143c23f829e830b05ac2da8167004201fc91f81850ba209cc12043c5987a2aac82f8d3887670d9c91f826304e609c430b416b82ce008403f931d02d50ebe70585b282d700841d783b304e605ac68f824d0e021ba21d9c16b00420f141d986a50042059c1fc816b075e0f141d98d1f0e0643dc2838e370116144c7df8a2f25721c4c2ae90ac8a27347c1e8c45b1a210ece1d98d111a3d0f1634f869902ce008403f83af02d60fe41c283c502660f4422d865b0ed646ccabb43d1a1ee5c744428512875f05ac1fc8385078a05541d782632f0a00840b583af04e609341d986e8875f0f4435283c502a63764010816700fe0fe40b58385078a0f441d7859d051a05622cec3c502a605540b3802102d6504c046943b15510ece68f88ed26220ecc2348cfd28a233fa1d9d31119d6179a1d7c3c502a637640b3802100fe05ac1fc8385078a0f4434c917306ce054c8fe845b2e92504c5858aa928760ecc1d795f11a221672476cd0319ce4d646ba48419af232442028c4087a3059c010807f078a05540a9814d02d60fe41c2836707a21aa4959978487a3054c34f8dc51bb10f160b3802100fe0f140b58167004201fc91f827307a22104352824d0dd2218695f88ec9083059c010807f02d648fc1fc838504e609c4131824d0b9e116c374d73b1a3d0f460b58167004201fc91f8273049a0f44256c84128c50f460b3802100fe0fe491f827302d60e1413882631b8505ae0b586a702d612b409983d102ce008403f83f91cfa1ba412687df8d4a26c4a3146e982d61a940b3802100fe0fe473e83d112da05ac25685072366052445e81a3207a3f4474a979b26c22972283ce3715be33dcb44954b0da65264567416b895a0e2c0b3802100fe0fe4256813307a239f41b38507003a006c00f87df009a3e5c1e2942909262b7c988816b26de4394365871b1bf6179a0b5c16b1c6d141e0b3802100fe0f140b3802100fe0fe473e83d1092612b41b3896d0dd223ec77a8149117a21847cb80332af222dc28393330d961cfc2f38ff905561c6c60c486180fe0a341b3896d1dea052445e824b05a6218479a95c30769218603f828d006225b477a8149117a0aec38e94828dd3059c010807f07f239f4354416b9b8a05aa256c8610d4a00840b3807f06ce48fc13884ad07a225b477a86e90e6e1cc445e816d2506577c891496d929e22be4628e3311bd1ba64308167004201fc91f826306ce0fe4abc88af2666143460486e90de122be0b3802100fe0fe491f826310c255e41e8836704e212b477a8733115e00bc891850d01c2072a457c167004201fc1fc923f04c6218473e83d106ce09c42568c1f049a3bd415981ad035207cc1d894bf11f6088cbbf82bd2e8222bc95f88e50ca61672457ccd11762314a430c3d102ce008403f83f91cfa0d9c91f8271095a093432244ad8ea20a841dd83b7106e07fc21880e3066222dc25686c48c8b4f147a6926328c50f461e886a502ce008403f864502a605540a692b7117a0f4443082632f0921860a9814d02ce01fc1fc8e7d06ce2f0a322c167004201fc24dd23f04c609c457943d182ce008403f8367030a05340a98155256e22f41e896a10e7a0a34bc143d182ce008403f83f91cfa) (ReplayFast.packedGroup 6 0x59c03f816b0eaa07340108215048a0d9c5168249075e05240a7838b02d10dae3aa95c482d31d541b3935f0d4a46741b58033266605a46d6436b80620a349f4824a84931a6403f424586ce00840a9814d0716479c54f828d1ead08561b384270eaa1b9c96087f308520914a74824921fe0ef41dd41cd82ce05ac1b38755004201fc91f869904c609c410a81cc848b1b9c96094e90de1085659e93891ec619249af914e839b05ac0b3923f04e201fc34c875506ce0084b528215039a1a948ce81db106a5d740b29401266614da0e6c6990eaa0d9c35281db106a07341d9809710ea24fc5f88e56839b1a6491f80210b1a4e1c37386f082d705ac0e696c500fd05ae0b5815324a605ac01094c902ce01fc0a982450d92116c6888510848b008455e82158dce45a437841cd82d6008403f81670d4a18147448699151616340e683870c16182484b87230dce1da4a758dac839b10bc0e696912b821e04811802f003e4cd49ad41cd9d121a64545858d039a00bc22485350f02458c9ad41cda046441a0b5c24509ea01fc34c81cd004205ac59e83d124b505ae1b5913d0266091403f80210d4a059c34c81db039a08a40b58e2f187600c425982150712116cbdd839d12ce26ac7838a0087134c34523436b848a08a40b38bb90b9a098c399963720563a5a122c07f0c0a00842c689d315521b9c1a98ea8842b30f45cf9471138101fe1fc807f042a059c1b384270eaa008412293890c0a0dac0a481530712293c354892b1976054c0a48021271246cc1b38033051a3e7482d845b120234421c4c153029246cc3aa8367004209cc34f8e43113a196c7268a2d1f750dae03f8215048a181401093890eaa0d9c0b3924706d624ac91f826306ce491c8d98021229e32ec767904886d748fc131875506ce00847a28f62848b08543aa807f06d605240a983ab048a01fc1b58153042a1d540a483ab02ce0d9c213838907be054c0998367084e1d5422e845b1c0a221448b95a288bb0084b6586a8871323141dc95a307110eae8d9836704e60eac31c889d1286223449f88df299a25221d5c45d0cb50e2661485db18350dae0b3821506ce01fc91f9247048b09341c4824524c62aac160d5f91a71091655395f91a690856160824d00420854122836b07560e2423b84ad24c635ca256d26315562fd45888d4d07fe0cf4a43447797de352c2884389987a498c61c436b8c0a0852160c07f0042059c14f82150c0a1e841dc82c106d617646ab436b8bb235345838be7299a352c6a942c197a2352cae64215848a08540998389058209341b5438995b229a46428baf1916302c63a8361036a498c96781de85830e2416083b907bf0f7c233ca8d0bb22a821efc3c52d26176469843c5abf234121dccc290bb230d2160c2150712091403f81670582076c1dc8fda858304cc01089ad2072116c16043b9948e076c57683b9261a11ac6148bd11e0e341210ac245042a09341b583abaa3632121b6d17117fa4b0c69f436b948e0f149318aa6842b0eac122807f02ce0e341b5836d042a1aa404597872f8d0eae1c4824500fe059c01083ab049a09c41ef858725da4cd43048477096e3a8c22d8653117d0f7e0ed8aed1fb60f165239263077330e45f78f071a690eae010838d06d60db4354858707be1654b5784851de10e26122807f1d42008214fc1531771091603f802129921a7c565807f0042532434f8273048a053c0a4829f0cb657a444e429f8266116c14f82c1910a30fa14fc45b07120a7c09995bd29321b2c91d961909ca0af4aae85ad0b8e558416043899a4a176c671429f95d2176c57b4245804209cc92392550e761cd439c836b06da11f4247978f2a6501fe122824d04e63914122816700fe0d9c3aa802104e639ac364814d23e909160b3807f06ce109c010923f048a0a7c7e697390eaa406c39e862709ea3124326845b2bd2182c7048c490c9a116c29c90c52c550a7e03f8167247e04cc0108f6125a638ba122c3ab004101fe14f84f5053e01fc0b38021048a0934131838927124b4c95692528713073432795b90c5204cc6458a0707890916010807f048a4974354424582ce0a7c5dc8155004201fc87a83890d521204a76802129323fb4365855d0a6214e43c0947f08ce02c415d8031048a03443848514853f0ee414f44678f0251fc02982bb2ec202c21efc021071a1cd41b593b920561e0415d81011a46477c3b843b980fe00841ef82710d520ee492f43df80fe059c010846702aa1aa41dcc4812e264ee21d5ca9f17fd0e266d78ad880ff008434f827300fd059e1fc82b102ce0f341e0802109ea0a7c47186e70c0a50e214fd5452a860a4eaf68dcd2ad253c20c2cd9f2bda3c0c53341678042059c1e681850d4a0e249298dd91c52274a0c2c021030a0e2492f418582ce1aa20b5c5e313a1059e010869f079a01fe54f8ef480db0cc4ae1402187ea06143538293026600840c2816b02ce01fc1b3829f075601b41dc824d04e61f7a1dcc16b053e059c010807f06ce0a4c1d5806d030a0fe4863828d0d3e0ee439b84ad23660f7c7e744ad8d4a2b7c98890f718921d8cafb85dd2b0d0ee697b941b0e790eae0b582930e664bdc14f83ab005e13940c2802107f21a7c35290f70a0e41d442085128757531c97b429f85260e2c1498167004201fc1b383f902d6090414f8185218e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46cc9418605218e49d4131913f1fdd02e60b8802102921d5c1b3814f052a0edca2581ff030a46cc94180b9218e49d42188cbb1e260cc48ed8684817300840b5868d017105ae0108149052a053c1b3944b0eae0edc0b881852506090430484270d160fe456c8c8511be302c63a8c9102d64b5c62d40b98292053c1fc80210eae0d9c14a944b076e05c40c29283048228b430484272366073c34580b902d6032443a888d118a250c490894923be06d415f833d1e2105ae0ff91cb1c125ae205cc2950eae0e1405c8fef1e2616fc22584510d261a1443081db0d96276ca4c816b1619090631f86f523364f8422885be830b05c401081490eae0d9c0a78295076e512c0ff868b2d420ef491f824d1892189c3274171829e05241b38021052a512c3ab83b703fe05c459383bd2cc905c60a48021029e1a2c0b88a8b02a624d42e992a1247d05c60a480210eae0d9c0a78295076e512c0ff83fd0d160fe4b5091e7077a1cdc321863f2176009c00d923f0ba22754126845b0eea0614ac090d5086227cc11283310b1a05c45f541858eae0a541db944b03fe109c304868d239601fc08093350cd205c43298c8482e3194c0c0832f154e359c1408a1682930524010867107f21a2c0c28605115605c456c8a69175e302c63a8a85192105c634688ab1d361444ae68241048a4c640b84245934e2ab47838d3c84832b3c2ed833d03b610f410292ec830b008433883f911561a340a7818515160a7c44688c511be25244a1824d2d4d08561aa8e9c830b008433887531cf2052434583f911561814b528ffb0d1a053c288818508b61b240998e11042a29a44e88baf181631d464881b51d8508561498e9a839b0084789875327f61cf4131918483471bd4b5994d7059a387a0a4c3f90291061698b8c911882269c5c58a20829319c430280210ce2292cabd838502922a2c061845902e1052601086710d1a05220b8c69303b5053e1c1814e82d71c4c98b856719fd053e010868d029d05a634994be829f0f040a783cd0ce2056601083f911560614a618d9a829f008434682b1078219c43028021078219c41fc88ab079a366c0a795450526572a0a7c3c10ce200843a996a5029e0fe44558ffb01860f3473c869317264dfc0b485d30b96056439b948082d300842468169029a32da0b4c5cd223a520456e414f80420f041e6867107f2052652586052af60a4ca9a40c38d160086061931d0041030e01083cf201e19c203fce090a6900861fa81a3029205a4061807f039a5b141fc80210d4a05c40a7816a839b1a6406141a3829205a401080c300fe19c41fc83c1247e1a6413896c502d7504ca0486a5069505260b5838b02d605a401080c300fe19c41fc836707821a640d18149029e4cac9af933f117a00c4146824b11fa1634b6241a382d2030c34c816b07f20084b6286a502e30e94b3f416b82d20084061807f0ce20f041fc923f0d32098c13886a51dea0a8472d416982d60e2c0b480c300fe19c41e080210d92116c0b88a6300fe19c4010826901860f0458d8d11126905c603f867102d605a41e082a10042098c134939d0c920d9c77996a082d705a403f867107f2030c01086a506ce0f0491f814d02aa054c122873102d605c40d18291039a4e2496992ac839b1a940e690ff0b1a37620e6d5730e1a1c6cb5780e121f1068e15d943b06a651fcb578ef10a7105c6146943c82d7054c0aa8b0b1f2905a603f867107f2030c01086a506ce0f040b4814d02aa054c12092b7279222f4131828d049605ac97587211efe37620b5c71b0d7a1c749e1416980fe19c41e0849a82cf129c67340c380fe059c0b4817102d601fc0b387030ce20d9c1e083f90042030c0d19389039a05240a7865700660b7c93a888d129e231446f894926a6250a0e6cc57262243dc3b041a382e2030c03f867102d6059c87b83f906ce0f0401086f3034605240a786570d521844b6595230b0e3bc4b5741a3aa8a5a2462b94992a962b3a061c07f0ce205c40b5816721ee0fe41b383c100421a7c0d193891dea05240a780c30066223446f94991291030e146863d0186092c15d90710bcd068e34f807f0ce205c40b5813302ce0fe477a814907561cc432d845b110a2bd45668d2482e30084134816b029a059c90c807f02ce00840b893a30c2105c601082690d5105ae0b3807f0ce20f0491f8169849a09ccba5946282cf008403f867107f20f040b3813302d205ac0b88149029e0f6cae481a30a0232ec99f903d0d523f4404582bb2f7a400c82d845b26ee0ee42338885078905c6aa28c5726c25a220b5c07f02ce05a4010867106ce0f041fc82730d3e5ea431c96e1091e3bd40d18149195e4cfc16994bf034605ac070909d0a5242c20b5ce09246a4e441da4169804219c41e083f902a605340aa92b707b64f241318a9f1ee1059e03f867107820fe4010923f04c605a40b388f90a065e5439b87312bce3b3a0b3c16900fe19c41e0923f04e609c4131824d06ce39140b587370e62358c0b38a3682d719c41e0923f00420d9c1fc95c90346140465d816d22c905a603f8671078248fc13980211cd61b220b3c1712dde578a03fc3f9039a059c0b58367084e1d54010807f042a09140b493890c1a0e2c12483870292053c1b5935f212e00cc1468f9c870f1d54340801b00b6014c22685390a6e10a42c8908e82d3) (q (ReplayFast.packedGroup 6 0xf403b95fd01e23cc257ace2715ea060c0c68da695eb389c6ca8d9895e7476c8cc4aed9bea13046fb4189831e13340c48e8295bf40c4ab74ad180365cfa566c0cf23712af625a84b301a25d5220bc0e5224e07d420b4abb9cca362c25f8e62954b3ad46ce84bf1d652a8e4f284a7143d2a7e38f81571b56484a545cf1d1bb12a1635f830694f710841fd454f8a9e1c2a476d6bd12f505d639988ec825705d4095931f0b9908de03382368b2f023442785968627298c52e85ca846f08dc1898e2294e7393c7848e4f1c7e3a4a533c5cb08fe446a531c63d04ce196a52ec73727662b72525c26d060d0f36305860507990d2e31c93b5069523eeaa08add08fe172a341c5870d0642c447d861a948f503405e85cc948b121c2e54a41810200cc23e82b30cb528fe4068f052a5614c251bccd9162235ccb378cfc945f43dc6ba8d7902ce3eac3188660945b116c504c24d08a50e363aa838c940f055c92949f3a9d214d21c6c36f08420e324edc4ad0f36560cb4b42e985d23e2a4ecc63926ed0f062da925b26a211fc6d583c0891f11f42478daa93ab1b4c6b449b18b4e51aa4d6caad027e34824b6cd1b027e2aaa0a3caf7027e28d2002c005028e0bac75649438e3e4a5a49dca35026e25ea481c1b516d924060da90c291ff214c824817491fb1c7c9ce426186e2098247dc0d109fa15f4b5748f9a4be320438448ed8e6e1cecb50416580aa059245fd025230614da45acb770ed717645b045858eaa1daa1cec5850739222e9a685ca910b5cbc6ab936519c50986130970e850b4ddc142963f27ea07f4514416782ce35d243ac7551d0a115a438d3170ca64c344c88257161d219612b936d2a120e02431c1d120a521063aa8421181920ee2c384190a61162e068858b2e8920de2c780ad069a3b0241ac42929d1017e040805e906302bc24293b8905b006401584992bd105bea8c816f076a553c0d5482982de54723efc16f2d8607d41da468581c60cc4257868480bf02bc0a8848d00bd0bf617e85368f433c5c4c8476b884245fa38ec09b2c951c26830954d24bd1c0656e8e868dfb000c240906124be4ee4b5f94448df7014424c46f3a3e63eca147c28f0d811ba675e86c305ae00ca372c1712da51b2615e96b08d6f163437293ce87df4b04373882d26ee1cdc39883ef0fe51a0e2c384810b96174c3128455218a14ca340c9a717f519c640791568cd301648b681568a030dd428043b38e6e0eca331ced50e25195ead180cf0c8b182c0b88a890c124f2a321c5b5254e4a6a30bc7550dea0a5434986b88bcf1d5474245bf8c161b9c960958b11150b462f68ffe83470b440d145b3857a556a2cec6a503b5144e12b90d28a2318a436986628a1f18a492045078212167a282c5cd26a2172cb2881568a03191c84a44ad8b6e218a08ec0650239126e001916088ef014c438445d8c7249621cfc037073d01e6022807888b3110c86b43ef87de23fa226c1eb214110be276899087bf1b4c97943db8a9a18921e8d2f329be1b2cb0543cfa19257421e6c75506de1084544958d12b205b41958a3e878b56642e543c18e7a54042e643bb8b5244a21d9d2870d810ebe071906287575784929925b0892143a1c5c5b507150e161c2924e874b18648f1839d8ab61c8a1c6c42712b10e2e5cd94b687131824b3c860526750e1e2538e64870b1c7c28743838a060a3c9bb434b8a064ddc14282cf006644fc300812d0d050d0686c91bc865f0c3c21a834086032b842538aba85bf088411187e6853f08c43e74293846243b4030428189ca1b2c91d4273819a5352138c71b1bf5098e131873c84d3382403f8c990c49098e1258adc8493380c80e8624848b280427689e884831b9c59f421599f234d42768d66839b108c16a9138830b409c8f041718dfa1bec072416b80aa0c020b4d2bd11c1056615e815589ca46520a7caf70bb22c1a0a6c5d919e500860108bd082931d2c3a38bf48187547c82040b99a8a2a9c1098c84804317645f3400387ea00843488021029e02e400180c30ce20d9c3ab829528960edc0ff92750862038c1988149180629020a4c36728961d5c1db81ff02ea56a42de94b68187030c0a480b90006056401085b525a629020a4c14f01860d9c010829528961d4c1db81ff0d16000c42983bd0c4e48fc12692530c9e3122061c16b07f2000c92980030b6a00843a9814914e64b4c061814d02aa501c0e68ed327121a4ca3e41498006399c0104003829e00840a480030ce20d9c3ab829528965cdc0b792750862290407183311805000e0108003017205a2001c149000646cc1b383f90172053c01081530d2648fc34682631e664c0c96683848007000c0b5c0b902b305a40104003829e05240a983f9004202e445a80030132025c06480d52dd621d446f8bf10429000e0a7814901722a8c0a9815901862e4c01088b502d658c4a9a859b1fc2000a0b5c14902a6053cb1b80b91546030c1fc80210ea60e3439e82711e2640c4b528a091c625944309854d29f905661fc893b0041052605c814f0042052433883670eae0a54a2583b723ce49d408f886509e9052605c814f00421d4c0ac814906ce0a54a2590c10d165a8408f952d0c4e5eac91f41598042053c0a48367052a4304013814d10c9052605c8021116a056405cc14f004205241b38757052a0edc0b880b9030a) (ReplayFast.packedGroup 6 0xc1c1938fe90606196c15d829f109e4004b12429f82de0c9c181800b0d320b2c345826f060e3fa415d83f70e3a196c23e869d0a2e192c1d6834b0c0a1c0c2168e7721ee3d947d48e6f053e3e021d6c837075a0ede6508a2922690eb61fb96a503ee08041d6907d2d850eb695e83ad15b60822165c303106e1a2c137816f060e0c9c7f482bb0016196c1fb871d08fa48f49da869d0d3e1a6439987350eb20edc247902d0442407c07282cb006604c430281ca891f0c1c15e83f70e3a182c07282cd0582082430281cb1d3e5c74a5c9170876f1d643058ca0864f0c0c137816f060e002c32d83f70e3a11f491e93b50d3a1a7c0018ef5078e20dc1db96f3023e55440168755091e0aec1939608891f0f1c15583b50652570a1dbc3c70e3a0edc15587df194203941da82cb23f50ede1e382bb10524d02181c26f076d002e137816f0e3a48f434e869f00160c0ca5f80e101c6382430184f8860713f4898923a80170384068826f0cb61a2c34f923d0d3a1a64001845d0a5e002c18183c7044a58aa181c52f07ee52fc07080e30856189410290ef0ab6182473b90f706063ae2005c26f0cb614bc0b782ff247a1a7c22e80e101a2038c34583f70e3a11f49da869d0d32123c42782ab0b9e10ac2ff822b0c12002a2ffc625297d002e00597788b9f03840718dab2b9e2904955816d0eaa551a247c26f0cb61a2ca95869d000621ec1a3c3f704122d3465993e318350c0e21c8eae83ff4ec45c7416f84de0d1c0b7830301ae03840ff83b7a47a1a741a6c69f297d0c0e19a869d0d320c0c8d792fd0aba1c644a4430382de0ad413782b7247a1a7434f83030a6a482c10081ab1de907fe181807e82df0d3415282b504de196c15b8347247a1a7434f86990d16027429482f702de23ac3618171216252fa0b7c6990d1605bc2aa971e82df09bc32d82f70d3e1a2c296809d068e11f491e93b503fe1cd4a5a8033076e1d6477a816d076a05bcadd43b7813a1dd42a9860f235d07fe13782f707ee02741a386990d1607fc4ac8553040646ba0ffc65b0a5a027423e93b5076e56ec21681ff23250ede32d852d013a4ed41db848f2ef10ede04e865b0e7a52d41db913f0bfe41f487b8e770412149675c8f2103aa39ba1c6c1e910490b061608c3d07ee000c5c28b1119162aac292896d13ae2c4455585251a36000c5c2896d28b2358464582c1187a082c50e85cf25c62fd41e38699071a35cc87b94988b9f2aac58885251a36000c5c2896d28b235842c9d379145a4eaa292cc8b1622149419e8d73199a000c5c2952f29e914960018b851622322c55585251ac254bca2745258a4a33f40018b85127e122ca5d8593049a09d4a9b85ce8b27149467e8003170a2c446458aab2d464e5c50e81330adb082c4eb452580062c446458aab0a2e434ca978d610d3e1a6451b42c195560b046b88cb71aea000c5c2835b0a4a33f41bf813312da15b46a686050b9a34e42d393ec8adb000c5c2835b058214942b68d7306fe25b455583d710c60eac69c456d8a4a33f45558ce105c6322c49c83510e1e164c6a6821320a2525420084030ada1882292cce10a4a164c6a68003170a0d6c1bf813319b225b2292caab0582000c5c2835b25b20dfc68d813301863a32160c2c100062e141ad8aab244e06bc0da8d3925b20dfc68d813303aa16d492786012c7e116c272852519f90b066458cd715560b048288d4c858332dc6ba86050581335e15e83d9191633840018b851556335c6a690bd292a093419a940e90c7322c109905f19c633f42b5886299c7322c109905f0266336692f85df19b1335e66b90531a7133860018b8519c23584a9790bc99c31a6465b8d751622322c6b9929507fa0ffc5fa8cdd91462a2266bccb70c0a35d265bccdd196d164e1fb8cd70b26322c61e84051aea18143738d391ae216c42d68cfd27da2aaa66bc59307fa322c1fb8c3d07fe10145fa8a891ae9164e2c983f719ae0fe45c24cd7987a2aac36590c3036a34e430287671ae9164e1fb834f187a1c8c2ae85930b1a336467e8003170a1a646b0846919ad33765558ac71915335e1ad8cfd19162aac21c95d70a4d33560e28e1c999f0af40aa85f6999b1a646b04cbb8d661cac1bf4cb780062e1261dc5290c2a1b848b984932ca24cc492946958d2a076a576cc3b15d932be528813f17a132b6001899098af17f4b1a4c518a9a4c4a002c0051d4d312e00e967a9893024c8dd4c3f987e13142608dc8987f3d3c2668dc6987713342628fd2986f0adc6f8865f054a3752610c5ed0c21307e67e8d0126c2340a0a3c147157130361018ca0977b338c606931d17793036b938ce50e8a1d94b938ce5263a2ef42058c5098131a2466b4c03a53a33625ffc3c9284d1a162108770865b0cb43424bc389862f0a5fdcdd3099a13046e84bf1898236840c18db297d713046dd4a5f94be2d325e4cce718a6101460d4bc39f0a01da5ddc37707e505360a68cec9773197c2a3934e976301a404a85430f3d2e561869370890b162434b8b8b090a015429c40d99ee637a47d98e6101b23eda5c5c23b000609ea59fd033173d218e43186208b671cac2d98e90967b095c59e46b18e264194358434b9d8a11f4345863906960e0a59ec00316492c9e58795271e152c6e06780cd08552c3e29e851921cd2c2e07d906d21f60b8c28b95d8960b))) (q (ReplayFast.packedGroup 6 0xa7e0be8dd7031e0a7a036c0c901a2033c0c58f2d19463dbc0838dd5011e018c19380171ef6039c28b851b0a3e3de47ba84492c86315c3558f0d00da3df42a083110e220b1c9bd87831046209436f86dd03da4a4a163c107047f37540be8dd7031e08fc755406d8a2e005c7bd851b1ef2147c7ba844918ae3c34b2186ab250e032406880cf03163cb46518f6f020e37541d693251eda1cf418582e70ed201b416390b7073d08fe06683bc80db0f5c1ec806d1ee5062e0838dd5006e0c9c00b8f7b0c3e5d640c887850f121e343c887c91042377478683031eea08fc28b851b031508fe19380171ef6039c06687b1014e15cc755853d047d0c0e0838dd5006e0c9cbac878d10421e143c880171ef6187c066851f23022c3c3d88302843b0d1c7554107864e005c7bd80e7019a03f40828e551e5a187c22e8f750a3e041c0eb81d31d563c341a380bd1ef217b429e86711e15041e07e8e55002e3dec22e8f750a3e08747bb81071ede0c9c8c08799104244647be84d909ed117610e8fdf1eed087607e8e55011e041479681071ede005c7bd80e708ba3dd429285170a363de4224966718ae17b478681d303ca08749ae81bd1d56044c08c8edd032a438210ec53f00d2187c3e0908d0f6e208406387c3271e0ce410e4525802e3dec0828f2d01fa395406691ab10321e443d88eab0baa474476e448f83a617b405e8f0c88bb041479680fd1caa0c9c00b8f7b0a3e010c8d5881b10061754065961d1dba170479a8eaa87db3c340c5d6691ef1021e07f8f2d02023dbc07e8dd5002e3dec7bb853f00d20c9c07380d1019e00f490080770cba1e0c3c68787101e2084043870f0e223df48c387071ee61aac0f48ba91b463db435e8f78810f005c7bd80ff1e5a04047b7853f00d20c9c073963d0af23de430e849f1e1a02440f2907f010e5c447b98f7d03163db21d2c2e305d60b9c7a88f6d00ba0e921d6c5170a3e28ac2248f74874b19645c5436d8f0e4dd21a5c1d31e190c9e00b8f7b01a212e426384c11eea45d47bb43039d5608fe1a38f7883171af499c84550cda4cf200bc103021239546ea818b237a08fc7be81091baa043c00b42cb97163db210cc4b909ed043e26584c51eea0c847bb40178f0a1e443c190b7021237540818e55006e0434796810f1ede039c10c80c103d207940f38f731e1a3b748fc9705024e587c1eb8f6d064e3de493c851d1ea2005c7ba42198f121f243c287910f061edc0c581091baa043479681031caa043c7b780e7019e0b2c75581d7123a481c10c928b1ea20b8c21a8f6d254608ec7b983d724d6450478642cb8f0a1e4411f8f7d021237540818e55006e0434796810f1ede039c06682cb068e0294897928b05c60c0a1a3c1d31e1a04844234341a5964d2417182e706073d4488a8f6c85973de41818f7709aa3de418182cb1eed0c0e3c18809047e3df40848dd500c6040c72a808f021a3cb40878f6f019a150cb2f907f0cba3dcc8c3876f0b320e92165cf79047e3df40848dd502063954190871b0cde3dd4bd293670c96076a0c5c1091baa043479680cd02fa42040c5829e847f039c0878109020639540868f2d047e3dd46ea803709965d6416587890f921e143c887870322018c7b780d1019e0c0c78681d303ca471c94580a7014a08643df8f791eda145c17184350a8e4a1c9518f731eee0fb422784d50ce50c0e3c287910f0608fc7ba810f1ede0c440848dd500c6040c72a8037011e043479680e7060641fc4128f7303ce3b7409383270a3a587c7bc432781520b9c9578f6c8607033406780c90a8e15147bb8f79265a17f4704903085971e143c88f6f1ea224749a4912f1d5614740e98f791e1a0484997423f821e3dbc18881091baa018c0818e55006e023c0868f2d01ce133c7bb8547098a5d643c187850f1641fc41287910fea3dcc0f281e71e1a3b7400b8f51225e0bac42540178212043400b81ad2b51005e0938109021a0334064904307520ec482e9101047e409c00b85fb12650a7e1de8eaa85071d348da8770834b348c421416f8402478a098ced91c0e390489381308017002c13781a52d46189c34e869f0d16000c0b786cb068e0b0414f87470cc105be005863904de0694b51868b0d3a0b0434f869900060d1c0b785db1a421b34692416f801618ec345869f0e6205bc25983f70c7218f4470826f034a5a8c34e80030582195431382e30c960d1c14f8fdd1ed63e6c024823304be1f2c84486610cca1d247878282853f129c160416f87ee09bc0d2869d0d16002c32a863b0c721cc439c869f0d32145c171864b21ee1c0caf28a2f26221d8c1fe8e7722260e3c1e3939b02dd069634e869f04de1e6c77a416f9f7e3e447af8fc504660124220825f0f961f4c844880720de11d47be82ab2601002e137800b247a1a7c22e868b0d3a1a6400183472e3a0b042ed88451a49002e005816f0d3a0c0c193829f0572000c137865b07aa20dc345830707ee1c7423e8699034a088465580e5059a0cac10482cb20323bfa165c19f059618149078e7721ee1492165c6230a69069641b817d04de0c1c32d83f70e3a48f434f86990d16000c28b82e30c4a14a40d2834b0c0a1c0c2168e7721ee39bc1a08df8834b0af41fb82e3034a1d643b4923b0582082416594b92e390b2e1b69020834b0edc100898703490a7e345826f02de) (q (ReplayFast.packedGroup 6 0x2d0c144925b0b6a0dcc7f78cc3058e18641c58cc90aa6156c7be86db198a0e8c1fb96ae858f076c3aa83c0851318442c29033182108fe0218f7b047e3dd492d82891eee138c14fc5d5031e065476e4289809e13646ea95fd0f1a20840c68b0f1ef220347ff866f0a2e3df42a090e6847f12e40218f7b0002120423c84df09a237547bb821f047b214472a421f809e4dec3c4878d0f9220842ea8edd263e3cb430f8ddd23563c3428d8c571ef1064641781f70455063630f903b1e5905be8128f78817757f428c844326c61e12021c001017655bc0b78f75031a3de422180bb0b82013c00084b90322054c4288e550086147423988070f1a4dec6ea84d7206e08760948f76832305bc0c68f7924b63dd405d804f0c22403c0c88e550a3a27a20c8c0bb000221420c7d0e30251063605d854902de496cacd85ca82df136c05d80012add02ee05d8f77095a5c6a05dc4ad02de496c05d857b0c260804094416f8902122c09481831baa13140ed816e8307065480041298baa3b7205dd17b1eee175476e820129fd023626a8f76809f02ec7968129009e3dec270804f1ef602ec796817d00025bb40468eab0036060cb7e8edc83174754046415d82b6055c09285ca809f05f400080bb1e5a062c112804f02fa05749a28f470f021a9c37e80032c0a056c755415d81763cb40f9815c831702ec796817d045105766eb8dd4809f013c7ba817d0002213c0ae418781de2d74053415d81763cb4094cdd51bae063c98f8eaa809f3954077817d0002147c02784b9097613247bb8dd50566023415b8f51003e3dbc17593491dbe1e5c7be87f506225c8a027ce550a3e010c22d855d009e04a40c3818b013a3de4299844308e6000c2e08027003205f444c815d02763aaa0c5c3351baa018c28f804301de023c05d8f2d02fa046414493470f0a1e343c3861d0f222084415857505c61c3c887950b03c63dccbad8714830f013c6ea8e55002f201c00b4129809e37547b78e5506da147c3c98813103620ac9a4911905c60b9c7a88f7d1eda08ec88a832b05b63de43559732809f39540c5801f009e3d4428f8187056e3dbc9a48799104244647be8edf0251062e72a817d000202340c3c4d9025338ac7bb41198a823c547be40bb8176061c76e41078a3e3afa05dc0bb031a3aaa05dc11f02fa06446ea804d0002000cb23808d231a05dcab2927c810f000c0ad406d8a3615ca00bc78d26e900060008327002e3dec073806d1e5a08f40948f75020e375411f8b05007a1e0c3c287890f6e1e443e4829f1e1a021c8c090b50436395430e810120623dbc2f68435037a3dcc08c821c810f04a47ba8327002e01b4083823f1baa2c143c688210f121f240008f2d047a3dec073818b1caa04047b780872062187486d821f1efa10d405d8f72810f062c72a806d1e5a0a7c78681d11d56014c000812302523dd4083823f010e0c9c00b8dd5160a1e0c4078f7b019217b47858f79089e3b4c92d96f6853f04a47ba8327002e01b4083823f1baa2c143c1880f00023dec066812d03924cbc163418b82523dd4193801700da041c11f8dd5160a1e0c4078f2d00023dec06681d303163c347bc812d0392091e2f68f0a825304a422e8dd4847b07a40f38f73043b0ea476e412981a204a476e85d5053e3dda0c5c1d7043904a6039806d000204a487081ad00020334094817b06ce0dc41b783270192016c9988dab2de611e423f95e12d6901b600087390e6a03340828dd5073e01b47ba80c901a2033c6518f6f019a326472a81051baa000439a873b064e005c7bd937b0f0642dc0c585170a363de42248c57298e3c34355823d214a0754755812300b600cc82c82471ea249cc7b6423d8002033c06482e305d60b9c7a88f6d047a01741bb82d883170c9c9bd87850f2200dc00087350e76039c06780c925964d2405382e305ce062c7a88f6d1e1a08f402e849b05b207541bb847f06d24434755406d819203440678ca31ede033464c8e55020a375400087350e760c9c00b8f7b01ce147c0368f0d074a472496581d505c60bac7558f510246016482c849b087e192c9b443a5819a04146ea80010e721cd41cfc17d10a6375a036c0cd019e034464c8e55002e3dec28f80c919463dbc0828dd500020c9c0c5806d25950b1e2f682c680db01b46eb418b80021ce439a873b019e0b8c173818a8617266c2f685fd058f3c2c7bc418b87e23db2062c00302bd01b60be818f2b4a3aac1b791ec8003062c7ba81071baa01b472a80ff1e5a064400b8f7b0c3e04047b78063064e039c06680c9058e3ddc29f80c51efa0c4438890db0baa5bc440b8edd000200e401d907f104a410c7558f511ee6079408f83b11e1a440482c85fb017903160368e55020e375407f8f2d03220c9c87580171ef601b472a81071baa03fc79681910c3e04047b780e70f121f2418580c51ee50c2e068876f0c4a0a8a163c18b1eea034414fc44709a212ba0c5c1071baa01b472a80ff1e5a064400b8f7b0c3e04047b78327010e2c143c6882121b62c3c7be96871ef101b60838dd5019a0a7c1638f7500da032406880cf03163cb46518f6f020e375419380171ef64dec96587830f1a0b8c17582e7101e20847a88f6d21e648947be86ab0d7a368c7bc42c780da032406880cf03163cb46518f6f020e375419382c7074a4b2a181c53d1ef1) (ReplayFast.packedGroup 6 0x3ddc08f8f75044e150433e8f7c810f01cc08f81250b96021c04581531eee155c8d140bd824a048c01781531eee047c7ba84b9098e0c9a039c1531eee047c7ba8073098e132c7bd8dd5009a000c0af85cb0b6e5c6a039c16302a63ddc08f80bd1e1a03140398dd5009a000c0ab815f0b961ccc39d855701163832039cf2d023e3dd4021861d009e0004039818f03561e243e48ddd1caa014c75d9068818b047c7ba8043000207dc3118f7b032603146ea8119044e39542a0906910a23df41fc830514525bdc4458476818b01340ce800302ad02f60b1811f03fa4cbc8fb8f23017a3de42e585ed02b606440d5804d0189064608f8f7500861874311819d1ef62c9c6ea415b87ea056a0c7c03d2eb1054e094804302a6047c2e5812524b617047ba84bd0c3a013c000931f27ba3cb478690e1032a375401e80f100ee1e143c487cd0f92032c6ee85170479054e0a98e550baa0b6476e41538252063c08f809f02a614da0c7c11f1eea12f4027800110a239540c78f790a3a175476e8f351baa471c9bd8783101e4c7c9b98f2d0402123a0c7c00110a239540948153823e3dd479a8dd52c3e054a08fc0430c3a013c00083471eee01a410f8f7b25aa3954047811f1ef2150c0fd81911baa4dec07487830f1217540c787c91dba153431182011e5a20bc6ee8f0d01320584072841d06120e347b94191868e3ddc10f81911ef507ee1a38f77043e3dec96a8e550086187402784b9098a37540c1902d05660adc76e8f2d1ea23dbc0f3804105d60cbc8cf8f7303a63c340fd83e702c1047e10f8f7b068e3ddc000823f1baa1314000821f1ef608fc6ea92d51caa0d1c7bb804f26f61e243e480430c3a013c2ea8edd023e4c7c9978340847f1124294861509ba57cca3e86990dc1087e1a38f77043e08fc40d421f868e3ddc10f829f098214fc021861d009e0b1c6ea80f50696091c2b98e551ef2145c9bd87890f92175476e8c57263e0d067868ddd1e590b1e1a38f77043e0a7c043819d1e5a46ac28b808b2be50a7e001910c848f010c30e80f50696091c2b9423f8982010c30e804f0f0e175414f8edd1baa4c7c9bd8f2d058e395210fc001043e00bc22484ad1ef2484472a851b02320d046ea421f9eee13041a08dd501ea08fc07a84c10a7e010c30e834b0ae6395428b821e86830a7c7bb4119809e13349bd878d10421e243e487850f2203a4021861d0ae6150429e8f7d1ef24cbc04e83411e1a3dbc6ee81191e590d2e96a8f7b00022144021861d01ea13341814347888e13448c443279ef6152c339423f847e206a113c0430c3a013c11343038a2e14b4181857286173db49458f6e8323060c09441539e1a010c30e804f09964dec3c487c91bba4c7c796406da6f603a48e24043832201b400080430a562142021c15300860c2c6ea808b010d0c2e0a9806d09723954027937b0f161fd43c2879103221524000830b1ea20c9c2d0851725964d241718f871ede5d4465343278e1e1c8438d8f6f1efa0c443ea430b82a601b402781910a92010c00080590972000c34f86a502be1684016851704f60b8c96542d9823e000cb7b419180860b6479a8dd503223dd47bc844300da054c25c804f09aa3ddc2a1830b1caa4dec28e8783101e13c42a6820123c90c2e029804305b2047c06242d980da054c76e84d5061501ee6ea804f00f5064603684db02a501b60218f7b03223dd402d806d0c3e3cb480982d8861717547bb42db89a23dd2036c06d263e0b6676e81911eea054c2ea84d11eed091e28d8e5480db054c16c8f7b1e5a03e40c88f7500b6054c25c804f1baa0b1c72a824726f600dc0d5878d040220841a38f790a7a01b2163c0f9009e000442885170a5a3de429e918e806f03e4027803726f61e143c487910f92029c9468ddd0a2e0fb2123c043009e40241a5895c844f57f43c688210326439a0c8c2471e5a07dc0c8819d2d31064600082471e5a4c7c76e81f71ef6013c6ea95fd044e1e0c3d7880f06163c34845838f0321091e22d8f7b02a6010c027861f058e3b741008f351baa138cafe902f0aae1e0c3c485ed0c32203c8d387c9164e403c1238f7912563c34227880d0bf237743358e5500a636aa163c153058e375416cc08b0086021a163c163040a010c03981ab010d091e2ab849f03fa3de41238612847f3754027914a8327000428b851f0479054e02194bf02a63dd40218001201e27ac11f8f7b03260a7c7bb82898d22465a0c9c6110bda013c6ea95fd0f06203c7858f790aa642bcaba861882a7010ca5f89eb02a63ddc14f85d51dba064c78e882e847f1a8c805418d8caa55420a9c05b008644b40a9952b0c6e55443a794be82a7000cb794043847e054c7bb918b051237540218f7b047e054c7bb8f7524b606340b7c04f2bfa1e344108b0f02dd0a260218f7b047e054c7bb82891dba0b1c032902d1e5a03e430f81e711de0b6c7ba82d9089e12b464d8f7885b7010c7bd823f02a63ddc1448edd058e40b4796861f11de079c07c8065088e0b6615b8edf1ede3df486d854106221df2163c0650002131c2668f751baa0acc15b8321205a3d447b78f7d1e5a03ec2a083110e22187c0f38de71caa484428b852d0aee02547bc4289847e054c7bb918b24b640ba0a9c0431ef6130411f8133000217540c78edd02a2052c0a9931f0402469c796861f11e2)))) (q (q (ReplayFast.packedGroup 6 0x3e430f8e55012e311c7be807d1baa00e403d84cd2eb25bc47ba87830f1a1c4402b90b710423dbc18180b5256205ac1718f6d1ea208ccace407d802239547bd861f01f2008c7bc803d1d56030405b8f77018a3dd428c807d01d1031626f80c481d31464b0e40c5856e004472a80031ef603e430f80c1016e3ddc0348001012e311c7be80231ef202547b790db06221c44585881f177a1fd41a2834305661a6410388c91ea102de0008097188e3df410180231ef2155c05b80e519420c241918f6d1ede436c388881f08b220047ba86dd088e134c8d240c18972131c2608f75017b462c7bb40b7804600047a5820319424bfa059d09f20fe1fb2008c03d1d56075c00840758f9a204428c8f0b08ea17b432581db0c2101ce9be861080ab17b428a4043856e3dba011c03d1d5602f4786811700463954027800100aa145c295852d1ef63dd40218dd52bfa03d43c2927f0f9a0744b0e8f2d1eee19e40398ee2808701540118e550a5a3dd42958f7b0a2e00f475580431eee5874401881b0baa46ac76e901f1e59010e02a80231caa00f4755852d1eea17142958f7b098e174c05e8f0d089e010c7ba8f7b098e145c048803d1d5600040e88f2d03ee08940cb8edd00ca07ac26c82b71dbe3dbc0dd8f7c80ab008c72a8001016e00f475580c11eea011c2a980bd1e1a045c04880231caa013c00082e30166007c02580550a1a531c6ea8f510bda1aac03184cb1c2a3cb433c8309059a3db411982c50fca1e1c3bc95fd088201d47bd40b38046395400080b28183008c72a8001242102f60118e55000217f40fe932f0396006c161407d9006206c8d54023807a3aac01f807d1e5a03ac0eb801100463c342fe86151eea1714b0f8edd1802187424f402380fa3cb401e8eab03ae004408b81e5017a080406087ab1c2e04647ba87c50c2a1ee401140c18f8e048203ec09d007a3aac02780c11baa03a40778f77098a4dec03e8f0d03aa301c08f8011018a3dd203ec0ef00fa3dda077c0c103ee00046ea809d007a03bc78685fd1fe20724b0f812d035204c2077c44f007a3aac0ea867f02a50306060844f04f203040b78551013e00f4755801103aa3c34812932d0bfa4ee480b40c19eee0304094800103e6065c0c540c189c23ddc01e8eab00220754786807dac3e04a203ac5ef1eed01b62678f76806f3d441758f6f013e3e1c00880010e420c7c1718354802301d47b7806d1baa004401b805d009e196403e90a505c60b9c165407d9baa13347bd4075855e00da036c2b3006f01b47a8803d1d5600dc08b8f0d0132045476e80111ef603bc01f804f00020adc4278f6f032e0bac8978f2d0f2e187c8cf807d0fea03047b98343188e061a036c06d1baa013c763406d8246375401e8eab006e045476e81171e1a07e47bd80ef007e027c02780011f0e329c03a87850f224a342a98f78806f004401b8f7b007a3aac01f809f009e0004083815b024a3754036937b214a145c3c282e320f205140a185c106f606440918f87063e0d520c8c65922490496008810702de0044083803d1d5600fc02781250a2e06440a287a70f6e112401e8eab18ae599ca638f0d0bda4d7499b8f2d03da09ac7b94191824a145c0088051020e11242e084df092904967bd8f770a7e041c0ad80ef007a3aac01f804f014e1e4c3cc87ab104204940a2415b898219fc7bb410780223dec077803d1d5600fc0278f790a36029c3c987990f5620840a281071baa056c26085e51eee405415b83211ede061e3888f7c82b700f4755803f1ef63de428d80ef014e1e64410853d024b17642b94107899a01b2008cf7b1eea131c7bd8f75009e00f475591810f261eac07785c522d6004408340379ef603bc01e8eab007e013c01b8f75098e17148c081070f26004415340378e1e3dec01e8eab007e049422380371ef2146c29e818709721a342594037824a19fc7bd815b1e5a187c01b8dd502df134c812415b824a19fc22381531baa134c34688d482a7027401e8eab007e013c9bd806d0a2e3ffc62b85ed023e3c32092c70f1ef603bc01e8eab007e027c0278f77098214fc0c385170a363de404e8449024a3cb462b92872cce3c342e685ed02a6375408f8bc282a7112402894210535049629f803d1d5600fc26081870a363de428b804f0c3e4e3c40e87c91bba315c78641239baa3d44027953b1edd047e01e8eab03aa045c3c187850f6e1e440de803d1d56075400081ed1ee6154c6558c9d0615046601e8eab03a2045c027811922d6375408f8f74824300048478549007a3aac3dd914102423dbc653832320a9048601e8eab022e07943dd81bd0bda013c07b821b0c3a1524309411f8892014426e822e823300f475581e51c323dec0788c071eea133c30a8f770bda131470a40bd83ca00f475581171dba02f46ea80f12216301c3dd8f75037a03162f68614817b3b742ea97191eed023607b9116810f00f4755804f040207dc0fe8edd1e5a3c340e88e1a80f757f48788b0e80e73dd47bd861d009e3754afe816f0f1a208458797151ef1010e26c8a6e807b010c01e8edd2722054c7bb854b00e612bc0a98f77023e11442e5829e80e7054c046403d82a63ddc08f8f7500861874027800100e600bc0908f0d017a021c6ea803d018a3dec03d87890f9246242c3862310a23cb46ee8e54818b021c6ea807302a6) (q (ReplayFast.packedGroup 6 0x4e94690407d80fa123492d407d8d46052403e858d0c0a181c84b87230d963ba43b08d7880fb1a8cb62407b80f6140c27f845507d21a3403e873d257a192203ec3f700f6140c27d845507ca01f435186a50d1a021c30287690e4614a492d94be810f13ec28190a30e46163476d91e30eb208041da83c7281613d203ec6a30d1a3b6c04d94b1212e0ad495e860f04024e8203dc3e507d618042da85bb00f614d429b858d0b1215fc24c801d00f901ee1fb83eb07ca01ec05896af003a16342bf807d8e36180439b873326ee1dc49a580df0c3101ee1f586010b6a1ccc1f485910d4a36b203bcc951ab6084c559407580062c8a031d25d0d05013e8f88c56809709348694047a80202c4a0284a48087014c9fe403f8d46264a01ed58b0e4620d454440398d22263a01bc031003e09ea011d6011be1004e01b8d0f0046342c001801316ad00de3488d0e80471a746844013802634343518d0e80273174a7a930d04ae2bc436a8d0f0026008c1fb8c248047096c1298629121a243c81986a71952117c54181350eee1f5c9b887470ccd004ea7a825b04ae0d643a492e3002630941ff9177086e10e41cc833f03a23002009c3f715e100460be89ea801353d43d040018002004416d803d1d56171402780131baa008c7bc8011000200e425c80bb09aa3dea000c0091e5a000401b8f7b03ee46da01bc0231ef200dc7ba8443007a3aac0098dd50072013c26495fd00f61e1430e8074806f462c0084013802202d400884d9007a3aac7ba80231ef2004c7bd85190b8a131c01b8c971cba14ca01bc03d0ba5004e004920b1e5900460048f2d043a07cc000822b1eee0024796821d00463de42a1861d0c463dec26080131baa065c008401380123cb40118f79007a3aac027803901ea01ec03b8f750f1a20842b985170a364a4472a401180123cb40f98001044900362ad876f2b2d00260118f790012150c29e8f771ef600342678f74801b008c7bc80090a863ddc29e8f7b0a8a3df410c803d1d5600346ea80392eb21e143e68783216e00042e2844308e6145c28e84e909ce395470a80971e1a07f4514829d1eda3dbc939941f1ea100360118f790012150c7bb853d1ef615147be84d709ed0026004800d01823dea006c0371efa00240878dd5014a12e40068f7303d208140118f79012a00f400080111eea40040d38201231628a47bb8f6d29ba01a43d187f505660adc7a88faf1edd004601b8f7d001212e425e84f71eed002601b8f7d001a3dcc0f480231ef2025401e8eab000200246ea803901e25d6403187850f120c3ca6e87910f923dbc5148011010e07f472a861f1e1a0be47bd81d1180e451c7ba4009801a3dcc052800900260c3c021400980463de401e8eab00ca00240348edd1eee00fc7bd80b51eea171428c8046807f01a47bb803d1d56133c26b917b1eea4d0c2e288e6802700dc7be855b001a3dcc0f480231ef2025401e8eab00021e743d188250f221fd43e180111caa025c025801303a202c478682e303fa039419290991edd004e0f480231ef2025441287c3009e0234021401183d200f4755804f03ae0044903808d05c6004c7b74037801a3dcc0f480231ef2025401e8eab009e1b2c18e807d1eea02dc72a803f01d6075c008803700c6133c7bb8069088a429c90a8c370f8602347b7406380c603a201bc07d1eea12e401b8dd5098a02f201bc0b71caa004401e8eab03ae03ac03e8f75001a3dcc18e81e900463de404a84cf1eee01a43ce8791056600dc90340b780fa3dd405b80c1018902de0068f73063a07a40118f79012a00f475580b71baa018c01c80f101d341acbac40b780fa3dd40068f73063a02d47bb8069016e031696a8f7a816f008c7bc8095000203e430f968310420c0c90840b589a6462a03ec00d1ee60c740f480231ef2025401e8eab08b617140368dd500fa019400480691dba3ddc05a80470a323dec2e984d711cd011e0118f79088600f47558047009e11cc3ff8805101e1eb427881450bda07449ee8f0c816b116c05a407d80463de404a800d1ee607a418e806d1baa116c03e84bd1eee02d625c8f73007a0adc2e98f6f232e10d43488fda80fb008c7bc8095001a3dcc0f4831d00da375403e80a581ee010a03ec0231ef202540f4831d00da3754221803d1d561714023879f100611cc28b851d1e8e3952036c063099603c4835818e801b08140118f79007a3aac000820300fa15346508f6d00da3dd402385c5088600346ea81ad00c6132c078818f0f061e143c3880f0f9a11cc28e8e55012e311c7be8c4921ba07940f385ed1e1a3b740e78127083a05da006c03d1d5601b47ba85c500463de40278001001a3df47a58c471caa026428e9191022e3c32006c03d1d5601b47ba80470406000403e854d19423db410280231ef20c5c0068c170132025c7868adb1caa20cc28e9382801b008c7bc8f6d0d5e3dd401e8eab1ede0acc7a8823324e644843f58e55102a003428b8f4680db01f40368dd509ba080c000854d19423db401182b3056e3d447b780a51efa1c6c198876f22fa46b48c340a581ee08cc0118f79007a3aac00086af21664484387913b1ca901b603e80a5098a01b2052c0f1007a3aac01c8203000201f42a68ca11eda5d643c2879125aa39540eb80a525163e1c1578f6e80fb008c7bc803d1d56013c0008f7b0022) (ReplayFast.packedGroup 6 0x30c3cd8059044d08d612182351371090e1218003007e086c122825710ae194c099845b08d6174c4da424593821a8c10f89be848726cc10d82451372090c4e086a3030e26fa122c21b136608fc4e189c10d3226fc2b394a50d1226ea121c9b3047e270c4de94e513721a644df86cf25e508fe4e0823f0d4626fa11fc23f0436090c2ed89b4848708fc10d824302a618144db89c1000616b401f82451366072c4dc8865043d09164db8ffd0ace17c44de871309ca1b2c91d81871371090e4e086a70bbe086a11fc6a7138108f6a18803e846b1a744e0422f80060f52115c5b520c20eaa113c15d0ba5087e10f822707ee08ac98e842c84571a441fb821b201e0f2458d837b0c0a1d3415a82b1155215742be860b0ede0edc18380af25aa14ac0ae86c50ba608bc389930d0d9a11ac4f84227843e089c807822a845f26ec4f793e312c108ae1fb8691147e3c74041821b1f662a8c9d493af26ae2692113c21f07ee0f24113808304360ae4348919711ca116c0419317261a19344dd89cd143e16cc50d42278e9a181482594ef0d96182c15a82b1044e02b49688aa8844f0c1c3da858f076d087e10d86a312f21a4498e897712d60d643a386290a1e25f4302941112e108761588bfa8437087410d8bbc843b278c4e2821d2e4e279434890ab13b9087698e899c84371a8c4f142198a0601ca0c6c05b0e3e055c0c6947883f7381c76c858d03ee186c6518aa904d2140c68b41f9890e0c4a0f5c605078507963aa8684839f4bc4b4e41cba5e2276a003c6f7000d01be2af806e8393014cb8941c58c720b720e1c755255106fe5318276837b0bac9ea41ab8356063a0d6cc53067a2ba20d5c69d03561a6467381bd177a0fdc0d68ae8837b1a2c60141ada932314a0d5c69d0327306c53e819186b647a45d0418f99a21a8c6268cd114e2063c6698bb721562ef20c7c003168a334c0c78c13158e29d20c7c19107fa334c5de93af031e332a0c8ccd1189a334c5de83f715c652643698bff1995063e3488cd083172f8c6a7840b18f1061e98a84690c4e0f420b5c16b030e2dca0c2c3f702a50606214834882d705ac0c28b7082d718a40c0815303162d0c986845b08d6004c5bb874724b62d942d6816b163e1cba0c0c3f70301062e3538b7683032ccc0c08b75030e2dcc55b818b031e318c5bc418f97122dda0c5cb3303022dd455b8a390ee5061e3488b76830b1a745bb41818d462dda0b7cfe3072252620b5cff302cb0f243538a8a82b7095c19e82f30702075c3b94153986a1a9c61a815307923fcc54541538d221a7461886a7182230cc0018b2917324c3422d846b00260516a8785d2828735ec2028c9282632b14ab38ad881b7036c5c74129a4c60492093d2e317cd049634982c0816b02d45624123826e2a82090c6ab2b6d047eb27947881eb213442b883e81df00e407a403f823e263401cc0ef132a00e401f411f8d3a265208cc733021f01c42e540ef932a03bc348931d12fe263c4c989972156260a083c2050203157431240f58d3a2632077c6a3132900e607789951306040419e896907ee260407a89972a9600e207ac9950d4e03d2080c7190aba595c21e40f59306040407a898e820326544c2865d0c521d1c2539197201e18144c4931d0b5a0ae473c864f261a499426384cb0be2012422f82350e321c4c6d985450be61b5419f8d7e81df26544c5898301de26041fb8969067a1c6435394c081df262c077897f13060ffc828895281eb1a444ca4043a61e16d492780432c7d03c679e921c81df1d5498d899481d3159429340c595722bdc0a393788183091451040bd80062d3205dc2bd287d02de88291090e4502c64c886db172102ae6578b24814b339c6299593183502367d984c51bd1021e31d865a80fb0b541fd407b93d2594c4b34037959e2c642028ad8801b00341fa83f700fa140c05581bf1716121401b946900f501f600683f507ee1a6401b807d09f6483c22a868d0d4a1a8c1599281010e18140468185014a2e2ca3494be811b076c39a837507c61dc4b1d8270810f0fdc00683f50d321a8c352868d010e0dd404692852c765702043c3f7001a0fd434c803700fa483c15786a30d1a115427d8185014a0f94043408d87ee0fd400687352436023203ec3f70d3202c400683f5006e1a3435282af054201ec2da946924362b243008b8b07ce01f438d833329d101f603e87690de101ee03d945f0a6101ee2c4945f02ca14da006c69900f60034055c5031dc23a2c40586c519aa070c37587e729d202aa058c01925a64d7a03ec53501765aba006c68d001a0fdc03e85350a62015c05b80b101770404adf40b78d461a94565868d001a01f429886a52a56076c307853500ae116c97e83f70d460fd42da860d08f618143c093350c02425c1bb81c507ce1c8c50380330ed2090c889926f1fca2fec5768ddb187e10d40c08ee7072602d659e8bee80fb1a8c352800d00f61c8438d807d0c1e02d496985b529d2180421181c506660a2c25693e4816b1634a5f407d8b1a1a8c352807d297d02361609559011a5174ab1407d8b1a15fc2da8072801b01ec04e84fb09fe17f4052807d003a0dd4a3a8bbb001a080c84b87230b1a53a421191e2814b027439a83f304061db484b868d001a1c8c2c691e280fb1a34a0d845509fe13ec04e84e50e7a0dbc03e8376811b))) (q (ReplayFast.packedGroup 6 0x89a0cdc19b231107ce8fb935127fa17320f5c4d514c9066e3479198831306242f189a08313086c2f08bb4825700fc06cd03302c902960998da51b0102363538bbc804f009cb28406d93c2132c2628f8280770234052902d04520fe476c806d0076381c06c81f70e9a089464c8623019201fc0c68dfa81b33b641fb808d2bc244ca046c1f7014a08a41fc8ed900da00ec0468e0707ee089464c810d02160364095824481b30fdc06c8f7f02573d1434e8d4881b30fe438f86050e9a143429c805b02ae55441588a84814b0fe476c806d007602342e692530ba61ccc39d875d03ee089406480a52cce123456e82b105525b92052c3f91db201b401d82290b9a02940fb8691044a043407387330eba02340f590bf02560fdc2dc91eb0e6e1b04363918705f60b3c12f81db263a2bb410e902b1bb603640c48db5098a3bda0c4c4cd25490366118831903de066c3ec90890f0603640c48bf10f662faa0c4cdff1762380206cc18921d1029611485cd0e6e174c929808d1c0e3dfc30a86c10d221c6c2a7406d928612ba01dc08d045200ec052968f01b201b474481fa80db0fdc06c803b045201b401d80a50e361a6404683f90d821cdc28240d9811a00ec05282290dce4f9c0f940a581b2002c046803b129a029206cc08d00760294b3c83f701b224f435440d9807602940f986cb045218141fb83f905c6081410480d904d2085469f90210cee417a134c1f31db2437c12fc08d04522aa43b480c901fe042c18382cf0d76536c52e85cc842b4bcc0ed41f3811a0fe491d83b30a0903664f48b5519e2584c61140a5807608a41fb822d00db57847bf403b811a381c76c822907ee0fe417180a50c961a64762826f0d16002c99d82c121be1814ae1806d01b208bc154838f0076064c5a6403b95da4a445fd8ddb04623d243eb877f04be00ec02084a71b1d03661fb80a504521a6476c800b011a3b1499d860519621a2c31c80d91c0e1c2c86f806d2b86561443d8bc881b30bdc1a793f6814b08a476c8e07011a036435e82ff03e60bdc16780a5013a0fdc13482a904ee0a540d1954f042909de7038ed904520fe435482991d524f9c20b850484d308a476c808d0d7a0bfc0f982f7057608bc13886a911c651f413442718eae1ae2134c08d0d7a3b6411483f911c6566c28241f3820a165c155884f0e6616d4acd86b92b821aa206cc0a501b24d1415b830681b308b4052809d01b20c1c07f8aa9045103667038ed907ee5cd464e82b5054a0ed443d8b92814b08a41fb83f9253e0ac4311824d10f6297a046c0d9045202342e685b70b7208b455480c904d90236114862307f2036402c82271db202340999155049a081405283f707f21a9c104838116da417c59540a587f21c7c28a853504de51e2046c0d922aa381c76c822907ee0814b068623253e0fdc1d5960d0c0a570c15888bf07ee029478e869105421c3404640a5917e0fdc43d80a481b3381c76c822907ee0fe406c92d30c0e328c64c830724a60b84016928e83330adc15a8c1881b308b406c81f31c0e08a41fb83f91552089c085801d2a190366114862303310236041808d01b1020e04185e315c108565c98e770119066622d81f307ee3b64703819904520fe410284f9241a01b4134848709122aa4085830727360b8401690e102ae17343538209057608bc34980dd05820ff413b8271261a085213bc43913a109c67408d911b7909a603681f307ee3b6470381990452483427c820522ea09a47bf8aa90e9a042c18388e10d3a45ca134c3f707f20824134827704e22db49178a0084ef178c4e04271836a417c13880c1026e10bc5aa42719b7a3ca42618f2484d3086c5a6922f183509168078f7e80db01b411441f39c0e3b640fb8c9883333904b14810b271904ae0f981990255011e9c980468433088cb864047895a030c245815124b6011a108d503262d046e0018b8e822740cc0a9406d820a2aa2032c13b26f1003e3a1875f0c3a1c3c10c856b2a7e454c36986d70db21d945a486210bc2177c20982112446145c1eb92bb27ea003c30c85530aae01940e9852708b601b44938e731e8e37fa032c065022647e479492711e4d044e77c92711ded01962ea90931e4e044c0e3400f8a2e07f410082451d920194b7c909303be003c08d80a307c109160e881d3089a3a0c4288e2c843349a412282191c6657e4638424584d20864122870f0e861d7c30e8dcb0ec22d2436785e104e21a442da82ad17f24a9c9e042718e861d84367821904e2176469042718d2209a671982190e1e1d0c3b086cf191d08669b08245043209c4719826924ba1764630427184e21a3c10cc27104321a449b08e3304d357e4637421984e20914134870f0ebe1874281827707061cdc10c93f52016156cb57853505fe1b1213bc5030c7e001c3a782850e7616d46d693f50b4509c61229361058209ac13896c90d96454a138d5f90bbe32fa135d361024909a634f85df048a1c3c3a1875f26c21d8493486cb04d22764afc8cbf0d1232e2134cc0919bd091e86181d1206509161229361048e38cc3478c58848b09143488247a6c22d24afc82c1178e33c42f089e90bb233b432185df194909162ef9361193d08fe0018b5a846b47fc6f24027805a009c9e08ad082cb26bc11a89c1047e05944cc423f847e4d5c4e1423593821a9c11a42438916) (q (ReplayFast.packedGroup 6 0x2344b882570d22498c4fe429d850e05140018b89007d0a2e2ef807a850f178c03d428180f602342f189fe811b2e240a2407b80f60a040468d3e850305142ce86970d2a32fa094c0a327ad01ee0a28281197e04a4143828b07ee30bc1ad837f18ea248414f82cf04120a7409b813f00f634142448700853f1a7c69a96b105824c3422d829d8266082409f85d31a090a2e0a2812905020a1c65f828b1a6a34f4315869305824c3436693090e26116c2d284e50aba14c4678428b85160fdc617428b86b642f41bf824d02662a549f184631a0904a60a28287050232fc34f8d351606095c09442878502000c5b642818d4e5c9a0a2cd41028a1a9c6604145828a52ac69b4145828a178c5014145850205145ef42819fe635020a2cd4100062dbc34882811a76341c986845b02890a066a086a70502000c5b74281998211ac4688a9684f30b9c1758f5284ef0ca404d8cab264d08f6353822e843b2abc55686cf1565070e22d95c6830b2e740ec413986b65064090c56b08a6116c41382810e250306b0382c0812b01ec4e8407fab16210415481c280f701ec500807f12ce0fdcafc816480ff0254511818500fe28844bd800304790256001803f012a285c09080c112f6056c4b3412180fe288403d8120818301fc5108095142e18ac03d8a01000600fc1fb816512ce06d491393170b5a116c2fb86af0d6102560018139012a030409583f70271030609981cf2c09025603f8a2100f6030404a413992f601fc510868b299a0b0204ad30903b101fe10e82c1000602544e0807f142e498c1fb88ec80ff01fc4f48139144602544e083f70d3e25ecb37821a843b09e403f8139144627a43498187043504e634682c1012a27041fb869912f6000c01f9607142d025609c8003007e025485e88ed0412000c03d803f140206d456392270d92289a09cc003007e01fc4f48095142e40cc09982c1261a3b5c22d85d313e9025603f89e90c720874126845308b61a6451183d10d3e278a03fc967012a059403d8a01000600fc03f820d14d6417c4fa813324be376203fc09502ca04e4a78800300fe0fea09cc07b1402259c0da8003218600fa03fc09502ca04e4513807b14022154322860b019e02b4a44807e843b000c10e4095800600fc4b38277144602541458a16812b09dc511809513ea18e41fb923d12f60a16126816e84f31a2c50b4277800600fc1fb8699142e23b4a7a409592ce000c01f8095142e516413c4095800600fc09f859280f709dc5138fcd012a01ecb7d8a16812b0a14143800301290a16142828784ee3f345134285850a270403d8a170c72000c42a85b512260a6c1bb93ef28da0a1a14dc71f2b650a1e13b8a27000600fc3aa92e313550a16001803f2e16000c01f903301b3000cb02407b84ee289c3028a0d09e6259c1428277144e18145068003007e494c09993d500f60fdc06c4285800600fc14282872e160592143c5b50c96215492e925b095a4d4422d82872ca90a16001803f13ea259cb02945904f204aa13bc003007e04e44e0827714460a1450b89670517056c13c4285827227041fb827714460a144f4868b0d3e0b041ef821a850b09dc511897b000600fc4b3875f2df627d4b0293ab26f2093422d949908a60ab213bc6990272270413b827987ee25ea13bca17000600fc12b8381000600fc12b96050b6a54120ecc68b0581061634c8a168273000c01f8ac712cd025651081210b6a494c92d927726a24ff2049cb551486028c55c40918e760d5c1bf8133273a1f8c1bb408f8122025443f8277011e024c0018895093a0a12048c095030a024400188788123061404a8091055e221a048c18502720254048808f04f220f4105813703b109e60c2809504ee3fcc43e8b890d22223c8558350830b061413b808f0126492c24e8278830b000c145827682730a9c42f809510b204e404a8859011e024c34c849d10d504e6925886c812b02540c281391fce21a209cc139030a48a448c921f119d04e6001813904ee0fdc0c28091011e0a7414d92332b2a216c44881dd1fe6082c01f429b8122023c42e81dd03be081414f413980060614048808f053604e4434889b2456242a14dc091011e217c44a922b119904e60018091011e0a6c15281dd0272082c42442a5a46e219a14dc29b171209da14dc29b030a48a4491429f82660a9214dc1850122024c91488cf07ee493445d4185853e061414d83f7118d061614d8605030a0b0c14d83f7243e22ca161c29b07ee217214dc29b000648cc42d429b853e0a6c161923307f222a2161c0030c0a48cc0b5429ba43e000c14d42a78006216a14fc29f07ee0a9a14fc3f7053e21741fc88930122023c91588b928da077a157c6a304ed0a9e459923307f2225213bc2a710e6024404781df0266494c13b42a790e62374048808f123e077490f8929040a077c0999237054a245213bc915245609da152c6250ba6173496a861523ee38f214fc0910126493214ec8b3053748cc44a428ba4961a8c44f42858d3a234a13cc6a30d3a24ba09cc091011e48ac0ef8139007d09de00188a484d30064b114113822605aa0d5c1ab1699049e093816a84bf2a0462d821319e509764818b2a848b00c432382cf0d86597436340f381e60c3481a8b94843b42f401f420d841a097210acfa11f6610d47a041fb92762ae2026c5d3009a) (ReplayFast.packedGroup 6 0x313c10d8a77017a0a1410d8193031e53dc57283f7158e305205ec0bd04361a7434881db19b50a1610d81ad168d086e16e828506460b240018b4f017a0b6c7f9821a86470b741428bc118aa0b240018b4f07ee29fc60e8abf05ff091c96442c98326063c14282c905ba581c57542dd817a1a8c9b08bbc85930b240018285169e2ad405e86a318c62ef2164cad30326063c001960716590a16b9380bc835b1a4405e41938d3a02f20c8d025222218fc8e640bd817a29f40c88192835716b4163419398362d046298193177a056c0d68bbf06f606ac2108cdc835b064c5de83f715d206b4a0e8193177a314ca4e8cc706b24b64659815b031e1e6c1e28ca508b6508ca33831d196a181467341bbac4e030a0c9c003169a1a640c7819315d2095c53e9459070232cc099837d0e5653ec2e9406f8426095c828862107020df4207840d027a04d4395872706ba10f4328876100de06ea0c9c0bd07ee064a0bfcd131712344c35381db0bc627b206dc0db0026348432586a70bbe076a06dd4430006264432586a703b611ac2f288d11539030607d82dc80fb1fcc0bf86a506460ca496291c1159a140ca5740258c6a18cc01282fe8083000c3a6807d06d201045be85db0d3e2d32020c07d00061d340208b550ea60b0476b8368808301f40608369004218143a687311cea563c02086e70d82433427e860b212d01063a687530582000c0208b7d0c521d5459288a10d561cfc5c785db169a161c59d872f261a0d941b0836308b611c423286d505fe2cac29c87e907ee027c164922d157101063a6869900062cec0018b8f00161a7c55c8b4d050a010203ec07d0182036c229845b0d3e1d3401086052b1e0da453687dc81b701f434f874d049a0da49d587dc80fb01f435280da80fb40143a6875305820da4010875500fa2fbc98685dd1dae116c04a96bf178d01f61b480210c0a1d34ac787530582030439f873100060d3473a94e3012a182c2ca834700f90d361ac834d1dae4b64553434da7b233e206dc1db0bb60da2060c75506e60084302874d2b1e1d4c16080030e7e03043878367164a2df459d80db29322ae41fb834c86cf0b041b3838310722fba1c1c2c106ce4f64302875f0d022f7436694cf261a2f1c22d86b081831d343aa837306d203041c183f7041204fc9718b3e87071d343a9875506d20dcc06082c106ce0e0c0ed956d17de4edc553438386d21d343aa837301821a941c140c180062df40608b8e870735ac5fe942f16290dce34c874d0ea60b041b98d770c621d3401086990c0a000c5c787530582563c3aa914317f90dce1c18373071600843a6875305824c24272848300162114574438b8e9a002c58943738e9a0da43aa80030716269c4c8835906e50e2e3a680210c0a563c3a982c10eaa1cfc302838b071a2f74a678bc6871b18c441c438b8d9a1814001838d16d90e0e3a6875305821a64001838301b60e2a1c6c8cb16a90e2e001949916750e0e3a6875305821d543af83830d021b34a4c8bae87070084302874d2b1e1d4c160836906b24bec1b9d2d915590da63a6875306e61a641608d2507063484422836887070dcc3a6875517a20e0c57b86991a4a02cc0018b6124ae093434f804119650e0e3a6800316c200841b9875517a20d6430286991a4a563c3a982c10e624e9c005845b19da1a7c65992fb07a234821b9c0210c0a000c3a687550ea61cfc160958f16c22f449ec8d1280fb05c407286c3059a01f21b6c6991aed0da634f8cb286cf18a43188d66869b30ac59540c1a8a62642010c74d0182053c3aa8021069a02cc00983f707720ffc8288208869b1d341a68a4f0ea60b04986874d069a293c00188b50eaa00841ac875305821cfc2e1926481831d341a68a4f000622d43a980c0869b1d341a64123824605aa169c2d3116d0d46b5d8a42869730e412b8b2a868f038437243458ab61dc218ec453067a1c3c18e94990e321b2c91d868b05821b4c34f8ce72942221218ec041068a05bea4c86d303b1010619e8639068e145c91e94990e321b2c2a0961926ee05bc15e82ef00820cf43659619057a0bbc91d84e52b1e176c4888d05252a1dcc2fb831d27050d1e229833d29321c643658fe1294248ea1a2c33d068a5524681434588a6116c19e8639247a34a4a4c86cb247658649bb84e5057a350490b82ef2b8e0754559434394aa0e020dec1bd07010d063a383ba807b1c8438d803c864f1c7401e41819512060439140b398ce4c745d1834318be02cc1fb8ad5000650bc59740b398ce0d04630832718ca0d146348b8901650d16aaa93ae86871a7463343418d22319a193c6a318cd02ce35389c6811f023c0594325811e5be2190c08f177101be047806e863f023c8414317811e4a2203cc08f00f106ee04781ba823b023c08e4313811e433a185c08f21090c260479092802b023c00a4305811e1dda181c08f0f49031e04780c685ff023c3bd42f9811e1de2170c08f20e50b76047906c85b729fc09b903307ee307216ccf1b1e3212fc6dc42d5891a2b72165c609076d0b1e0da8ccf244d0b16a0e81208587297453385cc855f2f9c2ef8bbe855b5acc16042a3a7fe0a8a153c75f0d460a1a152c28718d90a7e34e89fa853b1a446964287828a2e241408287053a0a7c17182a5051627e2152c07b0972087c4f393590d2227f214fc29d050e))))) (q (q (q (ReplayFast.packedGroup 6 0x51545be4043a4ba120402185cb012a497c1fb85a702a2003c20c84a48087000c0be88f90d260fdc16080030c96005c02185e1160e50bc0b54043816a498c5f74017830e000c240808911f2010c029925f002e061c04484812bd252bc8719031009a172c75882a918a20372026c0890006120402640538006061c044861700c6184200bc4810ba6000c0c3808909021a9c2e085170972172c384804d02ea00d40298c81052a083411481eb1e7e3d047238dc1002e032a044c4812bd2022c1e3925f12b605449e085cb095a022414682612aca37f483484a51dfa13f48a282770d85061e24095e9030e022c1e3925b24be05440a593c10b9612b404494011b560a3439b90692c9209b415d41878902174c001925d090223f4a008053044d022624080890d26162a015c031005623ea0a2c8bf0a9652ca05bc50f0179027e36789908073000c01c408dada2194203dc46903b501be2ed80bc80971b2c36982ac801f0a04046804b17ba003c9ab82a700f5003e0468287001e34d4b38809f011a003c69a804b17ba2484140828700064d5c0a2824507f6241403788fb0922054413a968080df00c416b95b4801f027c046804b17ba02dc69f8a9500de0a040ad8b03001e33c49ab818700f5003e046804b17ba003c3a5809f050e24849e0828519d20514a4292e6813f01bc046804b17ba0d6454a8d3d25b2341404f8d350e964b8c4d89524813f0a1c04680b7152a01bc0258bdd06b24b646828d3d1a7e0a040238cf126ae4b8c03d81330b9a174c2d3845b2206537c35692f280970234140809f152a01bc05b82dd158e30bc69f8cf1064634d41a68d3d07ee2c0c19e804b06390d360468281013e2a5403780b7158e30bc69f86cf07ee526458143478ace02f2191c08d0502027c54a806f016e2b1c61783231a7d0b7604f80b7011a34fc4908a9500de0a0414382dd095a4f04b38802d06e20a3469a815b0e862c0c13696e507ee34f4617840524c10b7604f80b7011a34fc54a806f05022b1c61782dd1a6a0c8e0ad836685bb1a7c15380bc813f02344908287001e051403d809f053e0a9e0468322853f0f1c305821927820dc4304842701c9027e0a2800f0c1601ec05b808d1a7e248454a806f050e33c42b383c7053e30bcb52903327c604cc68285cd0ba61cec22d84270a4e182404f80e504462b6a14fc0b7011a01ec69f8cf10ace0a041fb8fed16050236143808d05020a1c7f980b7053e2f6c526806f0d3a2f5c348815b17b22b04aa583f7172d0a7e1409357011a0a1a037c003050e2db47f98b1d00de02de00186a316da003c14386a30d1a0b0414f83c70d3234d449086a5017a0e849ac8cf10b1a28fc858887b056e02da14fc6a305020a7c0a2935717b90a7e1438b8917ba1a340078699050e2e2469a875f00f60b04a178b0326b216c4678429d85164f02140c28118e90a1e1438095053e0a1c4e482dd133e0254153829c85bb0a1c98e8094854b11ac05e429da6ae0512122c24505850a2e1fb89d316960b7c164406380c620c43844287850e178c1c142878bc601ec54a8c750416564c61783f7051634d4143800316da2a542f1807b0ebe02f40078b0300c65164682428b8bc60b72143c00316da178c03d8c75152a04dc1059593185e0d9c9908cf085031a4463786a30d3a31cc9b082a484fb1f3c0f0406f96622dac34e869116ce2da48558286801f01bc351800e80df31d4698800f0d3234d40378c2f06ce000ca7b8b6c80df000c5b68a95158e0a2a007c06f04fa003c69f8c2d18e62a4c10995930501003e14e800f068e31d2007c06f053a09f4602800f14c10a7614e875f0c210a76037827d053a2a540a2806f04fa0da414ec213053a0d8c1c1429d84260a74ac98c2e853b01ec2b882130cc61c6213ec06f18d6054c13e8d2b1a6234bc143954b053909f634e8d3080df09f41a6836504fa0d340378c6b26ae0a1a13ec27d00de0dcc1a64347850e0d1a1b9c00307160dcc598438b86e631cc971813713921a445c48c6f26c205121b9c21320a2102c03d8363050101be13e806f174a2f541b98bda869b09f469f834d18e90dcea4e83f715810d9e1fb8b02869b34c410983f70ee62c0a13eca9500de09f4143836684fb29349ab8a6080df0d340a2806f04fa2a54530837307ee28c45ff8c6315210dce1fe827d14c201bc1fb9295146109f6037834d071609f41fb8ad684fb01bc13e834d07160fdc57d427d869a01bc1c5827d07ee2c0c325837284fb084c0a283f716062bf43a8843907fa0f245ff917f15fe09f43a0851087170514001838b02d65274598438b871653dc1a3949d18c652a4695438b98ea5274698406f87ee2c046978d3f069a0b4c48d8a9300062dac6978c73028a12e4037869b1a650e0e35380bc869b1d7c1a682811a7d0d361a68d31054e0d9634e8d2a869b0d941a643738d3a2bf21b4c2a706cf1a7454743658ebe01ec2b8842107ee0d941098a951462412c19e86cb0e2d0d963af807b06c715c4310434d98ea0a9c1a3c69d18d90c8e2ed8d0485bb1a7c05e42dba6b2076a169c5df017901fe1d0807e8593191c016801d19d21ba41fd4285a782191c016801d0c160864372817105a6039210dc4c70179076e35280bc835b311462186cf1881063e0c786db0d9a35b20c9cd5d19f6357a0c7c9d51ac902f600181ad0436) (q (ReplayFast.packedGroup 6 0x2c4a061d50f0185036e0c98c410006264406d89ad2065036e06d8aad0426310400189910d3235dcb0b81bb19fd08ae556949d06d9036e06d81939aa6181400785ad155a181400793231881036e00a861d01b6310455685df017a08acafc800e813f2e4404f8b8e810f11f4043418f831e064a11ac5292491089e2da800e834b0dbc39e417785ae574a0bac60f01c903be927800e81971cc41e740b98672583a048d277249d005664280af0172081404880151a262a9c1138b4b02ed02e655380151a2604fc0d280b8802b0054048c22701de076a00ac0151ade02449ab8bee812305d400a80cb017235bc1138aa7161a05e450b83c706de02441248cf9014608d41fe841f08724e1452382051c6908d61e3943705821a9405e9197070d089e00a8d6f154e05d45868179142e02e46b59357252a2fbc1fe836f044d024600a8d6f154e032c0ba8b0d02f2285c05c837b126a024414e8d6b26ae4a545f783fd044f50dc0ebd361058105e6105813713ad05d61fb80b982f2005600a809500062df4553813702ea005404a800316fa2a9c09b8c850416069200ac0151a8a02e46b581cd8bbe076a05cc1d719f200546a2856b0172188200ac1d7154e089c00a800316fa344c0bbc8d10d4a218200ac00316fa3214302800f039a30e468985ab027e33e44988d6b25b22344971835f06ba11bc2308bef002a108454488150d963ff40bb8da307ee5344586422783ae089c5868605001e16b45538cf900062df46428935126208b46b583a117de0fec971813307b908b6b6d80a3067a4a54916877321a60c54119820f040e095474c85f0844f181400785ad154e0fdc9918c3883af089c49a800316fa321455381d71a2601040e6813f18720fdc586822d1ad64a5496c92e307fa0d5c2ed8bef068a444c97c80bc845b089c55381d7039a30e402089351491075e1138605001e16b40eb8c39154e1814991800e83af089c302860b148e24d49e08aa700062df464283f706ea0a2c5868d6b067a4a5414f83fd17de0fcc971843d057a075c17742279a8a293c10fc01705a50836a4993d4839b000c5be93e31a25032e6b78aa702f20734102820b142e0fdc58680cb1a26176c05e86a50d2635ac0c3cc630581032e1fb8b0d030e032c92d845b154e003467c8bb30c49032e0018b7d019624d41bf83570b6a4d44929814b25c62fbc7f782c107ee2c346318d6a839b02bc0bc8aa7019606960f0949307ee2c320c3c3d7154e24c46a280b9030e103c206800316fa1d0c2f686210ec2293c2a0843d24a65b6c07d8133018e361c9cf41879a8a414455341799ade30e45538003158e2df20bbd1cf1a2505d68198c3881df177c6a240cb954e04cc09f92531a2502be0018b7c80db17244414005815e2e240bb8175201e001406586a7017a1a8c15a81cd014a03bc0bc810300d903be2f18978819705dc10681cd000a1c3c077858f034a161c05e8b890d3a01b42f180050006032c01f406d82ee08d40ba874d00da061a077c69d0e1e2e240bb8175201e0014302800f00061824353869107920ad40e680ef017a029408181790bc600fc4ba8977292225aa106c0a5039b1a9c1444187830e073410682e5098a3d9a106c4c51f3107362658187839a061c17284bd1bc107366e782e51bbd05e611a8179039a373c1758d8c839b061c17584bd1b1d061e25e8dd082f3132c2628f6705d639c20bbc2b9201d001600281758562403a0aec4db13bd02966fd84e301790176249805d15a219d2002c005056a403a002c74d014a0c1c002806d8c0a182c1654005a01e0ae45c483c9000a1a9c05e8691232e37ec08682a900da39e406680cf05c61814007861d07ee5a9421588e50bc605940ba8177046903be80786a70d220ae405e859f232e37ea057d00f07920f4c00240a59712182430586050e9a000c54d80a50aba08b496a961b02060edc1c184b907ee1a8c2cf80af044e0574348900f01de0f240bc40ef89721a8c0018af501de059434e818706b60dfc17a8963072a2a1a0bbc1e9065d05d646d8db7072606d44aa40a5a26e1892002d00f0c0a1a7411e82b5056202f400281f7014a188c3048e07050632640ba87b50076124a0bac0a501eb000c1fd40a5800a403c11e80030d2254ac0fb8225021a0ac415c80bd17f61a8c34e80a507ee178c07780f5142a095c4bc40f5a01e08f400180ef0d3a032c12b94f31395032e10f8974814b0014807823d0d2254ac0fb8225021a0ac415c80bd17f6178c807823d017a000c34886a30d3a03bc1fb80a504ae05d2052c97512ee4d644b7408992ea087c4bc4005a01e08f400186912a560ae415482b1056a1d3434e845b0c0a189430a80890a5e163c2be860b1cf20edc18383fb02ee2bd40778187014a032c002953d286228ea052ce7915ea02f422d848d0b9a07cc39b873b00c6098c05280f4830f1b1436381710e6e173441641778006016c02981cd1c2503d607a80ee8113403c11e80030d3a1894348952b05721d3435183db0b3e040c0444175939653cc50a40cb92ea4c344bb4089aca205dc24980bd08b606340f98af51b62018e4af930d12c1014e134818d1c121892021c605001d005e35380030086497400b805314862cec5958b2504ba5652029c04324be04cc00b96852c4e497a026cb9106b63112021c0430006005c92f81330d3e) (ReplayFast.packedGroup 6 0x2caa08ed1531721036e31b8757034902c60b582d3002e22d2057c0b1058102b614a869304e102467f68a3480fb049cb60816a80e31a7c00a4059850e016472c82e51cbd016613c82e8809f000c521403580062e42011c2c10d324f9c910801480434814160401b946a084c56c400d8046008401a800d009e0164038801b03b501c63518699015d016600186a316a9006e001807f009e05ac0118021006a003400d80db0d46024a027c6990036008c0108035001a1a8c00a804f05b62bbca178bc6809f1a3435182c0806b1a8c34c868d0d4a02f41608015009e00d43b7807f00460084211842507fa006c9ac824329d21c8c84b835329f9013e011801b000601f201ec469017900d600780350dce1fcc39894890d8100d635186990036000c03f8047002a3c5c35280bd023a005412b85df160d008e011801b0d321d54346800307f610841b78a57006a0aa41e388ff077d00d634686a5006a1c6c05e85850556465c43d40358036000c53d8a888047006c00185e707f5006e3468071258202b43f9809102d24fc478280710dce4b040488169007a0ecc03880910bce02b400d8f23004605a4960803d00fe1fcc9f88adf017a562c62881030a9a42a413687210dce33a434c82e30e1e4bdca3d86bf2aa21cf4120839b006a0b649808ed11576378c188909a8037008c17d8071015a1fcc960809102d24fc401e807f04da1c84373801b0d824a1c39e839b074d006e0118071012205a4960803d00fe02b43f993f115be179c39b86bf2dc6006c0e2807f0d4652fa011c071012205a4960803d00fe02b43f993f115be17b405e958b18a2040c2a690a904da1c842f386e70d321a340019615060e47043f78737049a0a840ae804f00b2174473f8023297d016639b82b100b24164b01816d153d05a696086e7258a060417b85532381008e0118a59217a28f2011c493017a008c1e589ea80470b640118ed119ea2a92038c071015b1d54048407180e202461fb802080e301c434c83f70d46005411a860d015a3c5c126819902ea03343528169295a124cb289407038e02420b4c6a500e2000c34c83f70d46005411a860d015a3c5c126819902ea0734346827f0b6a0e140b48085060e040c12e427f80fe52fa0ccc34f0e3902b634c801507ee4e24056801925a64eecaf440adab1600f40ba8181019a02b43658a7913e501c634c86a3002a1a3416080710d3206643518015046a09fc38d86cb171a41d213fc1990d321a8c00a82351e2e09341a78326833301fc34c86a3002a08d478b824d0d1a0b04ac5930d08b6066438d872115be1dc438e858283331a340cc86a504bb465c05241998d4608d4346819909b2465a0cccf470d32005478b824d03b61a341608199060e1c8c15e86cb2a2508d6351804682eb1834ac58174839b18343078348823b177c0b5407d802a2234453942f1161008635180f5023a011c03f834f258a1a940e6825d00fa1ccc3988021046a172a12ec07f15bd073608e80470d4a02f434c80150d1a0b0403f83ef039a4d646794149a4b6003a098c46b03b504760a4825d0d320054144835b023a539c562411d84ba0a2434c801502921a34160863100fe1c3c0c9813115b22c1c3a4835b051620e485e96a9259209fc12d821707323fac371811d0fe10a260018149051109760a4800316562b3ca18825c8293076c34681490d32005416084b9000601fc14e82af002a1a3416080030c620d84ab6829f16c24c3497d845b0b4e172a14fc68d058218c48a180150d1a0b04104807f0b4e18c4ab6829f28e6004a14fc63111e651cc059429d8c622cac5cf9319261a20e4a518c28851b0d6c1ac8b9e85172b3c1ad8ac502620e5a144cb2516562ae495a8b3a850f3d4c72982e71ea909dea468ab884db2b34848407f80fe1814143826c80ff0a240028699002a09dc0018b5515de01fc96f8c2280ff001413b828915de000c5aa89090d320054143942f00fe2f1a144c605001e00142d882770b5a2a041fb932318450a1e14385b1000a1a6400a82870b7e068c1608629000609dc302800f16aa2f1c2d69102850f1b9c13b8605001e001434c8015000623a45aa88750b5a2f1c14386090fe6115c1f28dbe850f00143a993d305810a0634680bd26b20b0213bc0050d1a1a941608699002a07ae9ac80bc8117022c34980a5233251840f5426d8b62274a131cf010581097e5aa825715dd097634c8014848b004c05990511519090e12f843918b508f698b804681874a64023c0470006030a023cc91162608f46bb8aad008e00540ad8cac808f1a7c0238cff1626324411e8d7701d30cf4aa480bc808f2ab400180e9047a35dc5898c911322056c00a8047048508f65898003045626420ebc68d058103a600181d71626030e0618c91155a35e44c88ac701d1075e69080c3155a35e4001899128b2005434c868b03ae35da106c213041908ae34c81bba9ee0052074c3f71881030e0618c9081b711a407440c381b6030c21081bb0dda0b0434c801515121b2cb8181da8377030c06d842115121b2c6bb83f729322c4a061c00313222ab45fc80c3276e3482061cbf90186354c0dd83f701b506ee00189911626064c1158b1283270d64a73801481872fe406180150006264406d942f0325030e302800f0b5a2ab4001899101b6250434c8d77018633fc116819387ee))) (q (ReplayFast.packedGroup 6 0x16b4177843721a60af4119831504aa5b6ca3283a1035e081c1ba4367829200341b341078292003408383678c3a0e241d4837307d20d9c56c816915dd0d9e19e8c5b06ce1884829801503a2215a1f4c61d07d219ea1b9c149001a34041dc83731fcd0fa62b5833d18b50ea630e8149001a0f941d4856b07c219ea1d4c61d07ca0ea431081d320a50f960068c93271610f21d4c14907121c5c36583a915de0f86a4e8c5a8753148c27284ed008e48ec31080150a26006a1c4c00d00062e3c1d48b54820f000c0a48107157208b659d8b550b5a000c0068b8f067a309c15e85f11ffa13940239195128e0054160930d0a323fb2083c149001a041c5e38ac5175e2ff445685ad0459041e0018149001a041c6ab8cf318fe2c1c4928127252a0cf492b84090b5a04f409a8407087a093c0e88375841e097e74c85f6820f052400192e5012a0d6400681071212340457781bf18b6097c3b992e3002a081409992450c4a46c41bc4107820e4b9404a837502920d641a5800d06fe04cc1f285cd111a1ccc1c4837886eb041c001814906b200341ba83fd06fe07fc0a392951d5d041e001814906b2003436583e106fe07fc0a381071d5d0f8636583e102924b9404a860b06b200341bf813307ca22340b880cf06f10f9609985d308b650bc9858015072e49141a343e1829200346808aef18b6041ea6881070ee50e26211877086f3173430485b90c16003407288f707c10d9e0ac837329350d2e1bc8c2302922b3c001800d1886296c1b383890d3e0d2c869833d18150e261a3930b0a46116c01e84e509da0054023919508a655c491d4379829200340218c43159e054c52d949d18150d8e1098a5a82ab495c562414982aa0fdc611800d008e0de40a98c430ad60d8c023868b002a447c98b845b08da05246144379a23e010a1b1c395058109be00683628387447c17b407d800601f20dfc3c1286905561fb8c23001a310c605815502a605a452d415583860034611800316562314621820904de005431c93b303f2007c1a3815525c62e7c1d1826114b905560998137037e025422d82c30a420b3c0aa426f984609bc09985d308b60e2416e426f80062cac46292e3173e1d5430586450c2e0dfc06782c106ae4c34579845b0b0200f20e1cc2300062cac1378c290b560e940e1945b002909be006804306f20fdc1378c43184604840a94379802a0fdc021815306f20f9430b82c087cb0f8c2ec8c2887c7089c0874379802a0fdc1bc82c107c630a40018b2b044e2e7c986845b2a1e17421f1c0430bb2054a1bcc01507ee308c0218153001a310c37a87530c7e59e467484e506f230a4236882686f3000c113873d06f255442e643e1844618941ed850711010f7e8f2834518410f766e4829f1b8d05168128531028a166a1ead4c7001d0f46001815c879f000c5b043cd8482003a1e5c2410a610f261bd92e3293a3aba1e2d4a505810f0e2298014878333b409f8a80877f51e42e541f183e2598a1decc95067a2c621ddc00307550e5e680813306f625240ff801f0b9a174c2d387370b72089c22d8491284613b402382c7072e310a046cb151a02028c1bd894927560e0492b8d25026619dc5fe85cd0ba60f1c2dc85b708b64c14728808d04ca00521dcc3b9002a53dc58a43b9955e340458a80a3120a0ee415c869f110a166c6c9828b261504a60948d2487733404051869f110a166c73443b787ee0ed65578c931af62b1c62143b38ea60b021d8c0b1008616b405880432646290a1d6c01524621d921d5cb91164a0e6c82b43a9967605a452143a7946a515c57b415982420934a4d815928490dc65288be701560dc49ea43a594b604fc61441c3870209341fb8453038630a21d1c75520f504e65508a8102722aba0b8c6cb0dfe05c416088cb008d0e8663f87731aad0e7e5e28d7a813b0274007439b964a102c59d439980f6023212fcb5504be0df21cbc03305ae22dc363806b8aaa01aa1c8c187171d0e360018b3a87170f6c121438780062ae21c2c6cb0da6139401041998332076c0074383a476011a1bac0410ee10dce276804686e32b140518bc686db29444808b9e86d340cc9c28c4486cf2b3c0518c2286cb4b8c5284363a5c62ff21b0cb91027e2aca1a9cb8f068e2d521a6d2031a010d262e986252002599457a4339972204dc55942eb9cd23e8c1758f5c865f003c09695d4845f025473b822f2be10c9e113946a86470c8c290825e864702345aa831d95724c2c5214311aa624ffc2d142f7844e173217ac00305ce0ba601e864c85cf2d54a7b8aee85cb2d5434c807b00290b7698682c085b705740068b8f05b22d5452183f716562cec0b482cb02d50b66058815d07ee2cac52182cbabf2010a05ec4a101790abe25180bc855b12ec05e42a78ad202f2150c56301790a7e26080bc853b12fc05e429b898a02f2145c4cb01790a2622f80bc850f17a405e427f8ae202f213cc4bd017909c626680bc84db178c05e425d894e02f2124c5e50179090e2f6861a801f180400742418a06003a11ac509001d076e285800e8383070400741cd8c06003a0e4c607001d0716307800e833316ec00741818b7a003a01dc03b017901b60068958803f007c14d402b889601b200fc01f005505fe0bf8d1482eb0724124407f80fe0f320b6d5c90dd105a6109961682bb0fdc59d8b911c66) (q (ReplayFast.packedGroup 6 0x440c63f8baf00fe57ecad1409f808e027c9348c9480e301c4037409f8246052408e8159025a000c04f412d806a05340964159808e05640c086cf02e106069f18c4482e34b64393876082d30cfc107843c82b32acc52d821d029b10143b3411d82460474559821d22a50476001812307ee011c0a6801502b2027c08e4159a4d205560ad8b18829b052434f806e8293011c69481232f2605241fb80b329322bda0a4cc29000605060598a8d158e2d8207cc16f002903ae345869f05821b547f680f904fe0a8418f40a783d20e0417682f302820c5407580a708361fdc3c7414780060ec2098c241001e1cdc147412d80062caa093c24125ce4812091c123000600340988d2916c204b457b83f7024d04b60988003025904e60068b911656101434c83ac82631a940374123824604a66058003167602cc9f18a688247000c59d812307ee1a6456c936d0029048e0948123016504a6091812900062bdc096c22b16c104a6001800d07ee0b6c0918d29024f30a45638a8c82471a640988014820f0d8c0a94087859a0cca019c639276a0904083923b0d8e021c0198181025a070439e8a2900824fd2089d0bd074a0e02043c47d05fa021a083c199001e060401940f5ad82044a06cc0951dea177406c903318520fdc57b838104ae01c2077cf2307a90246aea800e80fb048c04880ef00fa041c88f80472bf218740068139002a29a404880f501de15ac001807d07ae041c310821720a606dc0dc8fe709d6139cafc886f06a242f405c804504a60c2a091c3890121041e083807d07ae089c09184e5001e07145cd4123820e024407780f5044e172c22d882681df0244169807d00062d54083869f0246116c1ad8a8106fe04ccafc80ee8247005403e809118b6048c5e3930d0582185c11e412391e62a02083c0910c3a041c0a6412188a6011a083c091020e17640594107812203d408381691519041e048810700fa18749f18466820f000c3b5809081eb024430e800d1d2a03d4001800d171e01f41ad832706fd03d6048861d000600345c7807d1a023f9cafc84ed008e08241dc40e788060f6412f4091812200346ab80430b5a01f49918aae8123039c048804700fa03d4083804309da17d40da8208820f316c0018b551212010c03e8a81206606d409b813307820254aca85cd06f22f1c39d83c7084d03d66798091008e003407a93172c66049401e40f5802a1a2c16086cd0d3e03d2073c091008e01f400180e7160e031c0c2801481cf011c02180e7223e2bba073c1070086011c03e82bf244e56241fe80e71fee1ad44838c5b09de100491687732c5a4e0a083c0031676010c0238b5509da01f41eb957d15721ad494a83fd01cf1b2c36683b30ee1031e0b59431160d0246063807d000605ac8198091064e5b02048c07d0006031c0b5835b0122039c16087470b5a499400a82c7041103d6442871281cf01f463f86f52cf25acc16882bd282e3fac14a8be6818f024406386170345031e048800305b60b04048804300fa0d6c10481ab002a15bc02140bb8d3e0d1a048c07d07ae03d203ec00d02920d2c05d80430122355c5838c7f067a01f4a4f81e48123069405d8043029200341c48091162a2abc1f28c93037a04a41dc81330386011a05ac75506de1084b4f842700d902461a580e7020e0b04b4f80b5008e024406340b581ce0d2c08382c12d3e052405d81a50712000c05a4107834a15ac0838395008d041e05d804302920e2400694970ffa1b2c08380150c720484b70923b049a09d427281db02e2099419e818107460552083d60707c60e9a073c0e7012a000c0a480bb0086041c0b58b07154231fc091856c820f039c2f0809481cf039c00181490176010c00683c7034a01f41c483b9016b02d41938caf028e0b140c940b586ca09dc1c092e302b202d203ec0bb0086000c093832700f9039e001834b0176010c02380e7044e041c0488327024d02460d28389012209bc09981c2812305240d280910036585a048c0bb071202445d7832725c502460d2856b0292527404841a58176010c0a4800d1a022bbc67983e1150105c66498a6918fe316ca4d8ad8820f00343aa836f08420f1c0d28a89068a45248bc96aa81cf02ec02180c7078e13d2063c003029202ec021807d071206fc0638371175d031e00183890292003497181ff028e3abc2b583c9012102ee00180c70176290a063c0c70176052451a8a81223e011c07382c12c0e0054534869f01d1039e37a8a69252a0ff4a6b40c78176003455740bb82920d2c00681072dd20d9c0738945162a34046498d570b5a02ec19d83370be606c40d9911f008e185c16085f109ce031a05dc34b020e108400680e7029216b458a8d0106de17cc05d8c2681cf0d2c08396e90842000c0a482070c162a240e98ab915b22bbc44485ad0be217cc7fe96db02e2139c0d8804701ce185c16086d5018f1d1c1c7875f018e1fec20d87db012a0c2432b825d0bad074e0e980030459074e1a5810708420dbc1278c5b20a606bc1f98773057a074c916424f8696041c2108755068a0dbc1c781490ebe028c1b988d920a63f9c88f81af036206cc275804707e6185c15e82c129c20bc412a8257049e0be400a87f90d3e241420a825d1cd90dce07482ef82b601c2103c3670696041c2108003029200346798c7f160e05ac49280a3067a) (ReplayFast.packedGroup 6 0x10f41c640f5861e03ec5d840f1a61650948698651253203ec31790b88083001c00480410029030e0038009002a017c86580419a062acc58c803500f6010201ac009163200d400a4041802a030c02091bf05810106b4784e5284500d612b8034800f001c02080f500bf017c8658009073d017e00490cb16310106012801701f2009400b805f055a14fc0038069002a002498b80470c9a18b40208ad916322c5451a840d081e03c2020c015261a0b04329800929ee01040018b9107362cec45180ac80bf03d402f40f984ba075a05ac00317222cec2028b2a80bf001c00a805f162a53dc08d405f802a009400b800700be0a240048069016a2b6458c8a35081a103c15780f1818e0e1a05ac009002a02d4a5294a70e2653dc16080470d9602b41dd40b580123fb464a405f802a4c5c023864d0ca601040048719077a1ca4389802109ca17c41204007800e02d4003800907ee009400b801501e2000c0ae80f50d52082448080f900be011a07cc2270c7e049c120873f065e1cf207ac68d004a005c12e82c081e3001c00483d100122acc64a80d9848e10e2003c009004a005c034800302ba001c06c8c9502ce2acc15780bd0d1a03be200840300120054063814281b3001c0048025000605742028a6920660316afc8326800f0024012801707ee000c0ae8069002a302c6228a5b081a097415780bd081e0b040628047018e310c35b968f2912001a063d4f504a6096c0b496db0615031600483f704ba0b046228015262e0ab434694a7188502d61fb800900ff432c6224009801a009403e801700121aa202fc22728dd002603f802500fa005c00a80b5001222ac062804700be086425680d92862223202fc003002a031c012821f00f9002600a80b5001201f40128017043212b402f804701b24facaf440d98c12182c3a986ff0c82039419694d680bf4c0c142400980fa0024b3c84e51fce0902004c07d001a009400b92cd002a000c16c80b500fe011c004862b049a03ac81980d90266193422d805f0ba205143588add0e6e1b2c8d040eb85a6054a06cc02505b240cc0998aaf2bf20bda05ac0b50049031603e8003028e2caa03fc02500fe02d604a807d0157005c136407f87ee005403f80250ea60464160407f804a01fc113873700fa02acae493c105ae522436340ab804a00540238211004a01fc03e801702a200ac22a84a480ff01f401280150b9a12b42e593510296116c11e802500fa005c006807f26061aa203fc377118501ce113969500e5001e003807e81530b4c6ab40a789ca008402340a19ffa011a04fc2d319e5024611380908117089ca82407f844e09040394071962a34040518aae809f116c16e404b8b6e172a024c22701dd008636586d30041010e101838a8083000ca944033858243dc83340258246009408d803305c6048c01293b120664082019c123004a349408d80710246009458a8aaf28b23492012c02500662b640278a69016601fc46894592756116c50480148067013c1bd80251d5e40cc8084025809e010401283f7022500960208033004a013c02193ab1565010e020804f004a01fc9d5838110de28d409d87731fc6176419e929503d20af4179840d0686012c050831f0ac25342020c033004a013c12680410086005412b8b1904d601ba021c07f009e0094019824d00820dec229845b26f203140b783608083082402783f700fe0094020813f25b24f8c9bc872d1846116ca2d83c28083013c012813f00fe4b649bc80410e5a116c2298015054a20ec2c383ca80830fdc1bd85d901e900ce019886f009e03640be807d0a2e1d7c0128041146a0cf494a877303d2010c12b80eb0029010e85e9257014d0106104803380fe01f428b804f01b200941bd813f11a240cc22d838125b20934024872d06ae0d7c1ae816908a600540ad82a508ca00cc1fb88c1118a0a3417c83c70f260dac21380a9197a4f541e5883b01e900ce567808b029d0096012803300860fdc57b8041086e3da4a4c4043804a013c5468d2907ee2bdc0ad80f88067009419e83f715ed0096027837b151a30a4819802501560ffc17f4025809e2a341bd8c29028234a404f833d15ee01fc130838f00fa40cc09e8135217a0d6c48b89110c2e0b043a380250b5a16bc021803300260054122843506263b5477d40258e5e4994012409fa92a0b2c009404f879e013c1c6800305b62ae403f809f17224d849ab82c1164a4a543b990d107fa082c59594770129027e03e8041028e2cac45a88a70bba01bc44b95a3012901fe04f800300fa02d45b08147165617742d4809500fe01bc2e388b508b6022a03fc09f00fe000c05a8a4316c20b6c2d48ab9000652743b9816b03a217cc02140b5808e02d431580150c62076205ac09f008e01fc08e8a8d016a004c1228213293a10f457b83351daa0fdc3598c2902260af41ec80f0816b0474546809f01b2010c2d6910317a202d49918c28816b02d404f411d8b52047409f9103195e04a452d834105821a4c0374129813e036405ac3c70169047604f80d90b8e116c08e903314b6119c045806e823b027c00185c708b601f42ec806f023a03d441d8042823b027c03f806f0bb2116c06c808b05de0fdc583408b80fa161c1fb808b25d901fe0018b3b14d202cc03f872b25b101fe09480031676036405980031676237c2d485d900de)))) (q (q (ReplayFast.packedGroup 6 0x194c392956b006900f6004800302ba016400c8015007a1a3416081eb1a062a045638c22807b00dc00c8009002a0094442809f007a07ac98b85210582011c2728072806f0024012807b00fe02d4043803700ef089c00d40378012016403f85ad006e006403b8209008e021c20281b51fea340a043c01900ee0054023862b00f60ba46114077804a01dc01b820900f601fc04680091cee0e3c1fe870f00b2001c1a7868d073a12d40458095078e021c10a408d80b200244a784051189021e1118221069e0b7c0728291010d022e171817d041600ec7a08f3705620aa415c8f2b1e5e03cc6e3403780f6002403f80b500ee005401b82570d1a02f203fc07b0006002403b808d011601fa046c05900320b9409c408b8012016486580d9156501ee001800907ee006403b870f00b2005403d8a43172222845aa82e515721d0c18e94230a7a0a9c8658761081e10341819317261a4ca203dc1bb07ee006403b801505022bba03bc07707ee000c00c8015004a017c58a8aef157228d403d8347007a04cc17a852705ee1ca40ea85f280bf006402c808d00bd01ee00c801515de00f49284077800601dc02c808b00f638cc078408b80b2006455c83531fda2e3a03dc019002a2b3c611803d26d901de004815d0012006402c8015004a0824b6d80771296340c6228d7b007a42f406c801b068e02e40b4825304b6100c1138e990a4101de02c8019002a2b1c6118c43007a4c5c1a380470e260e1429040598012022c00a80c715b1006602c80250032005c03b82d3160d01de00181bb0155016600483f700ee01ec02c8ab3080a296a02cc00907ee01ec03b80250032016400b80af2bf23112057c40501d501ee0128019002e3f9203bc00907ee016400c807b087201dc719810680b3000c012805907ee02ac1138019002e005416980ad804a541c58340ab803202c2048c2d302d50166004802500b2005c00c82d31ab5016600c8025002e03ac0128019002e432c2028fe4809f39dc1b6402380120fdc03d820901b201fa00cc00900320fdc012802307fa016400182f702ba04cc1b4402380320fdc01296dd002a000c0118227001e172c12080c48047002400c801502ba013ca7a824d0202008a03dca692bf2302a011c00900320fdc0ae8023076a1c6419a871d001200641fb802302ba0ed4012804f01220e2c9e0820100f5024600c82090012057401183f7004a005c00a87130d960b2402381ad0d9e4c5c3688901192a252c14480ee80f7009402786250b1e157400c82090012057401183f7002e02546588349026e1c4cafa90330d9606b411780ad0d5101661d782030485013e0128017095a462400c920b25fa008c00483f7009e0ebc216958123ba02fc9e082970d51013e00c802507f2482c97e800907ee5b740fb8023002e00ec10c93c1009e0b2437c855b048604c2027c0250032482c97e801700764f04016804f095a4624004802307ee011c354807b052e4e6402c407b83ee002400a80250d96156c83a824309ca024202cc009000e0a5c73b8fd31f4e1d947ea87111af5013e0128017095a462400c920b25fa0814004802307ee0cd40858f1515524f043548297273239dc3b2843b1929008e00c834f0b1a013c858821900323a24003839d219a039437782c10e8e008a027c019004a005c01d8b4a8033000c0128017000e12b406e804f0052026c00c80970192035406b8e8904f60d542578058809f009405593c1005a00742568017001203d45c8807b21961d0c8c480b50ec2013c365873702da0a5c05740f58376037601280ab157222349e0802d003a002458c80250e86223456c8a35095a001c9ab8ac5158e2b3c0278737044e432c829915307fa169c2eb81af0d962eec0b1816d1db60372027c025002a172c953804e81570254055802481e300d485e40bd817a0052062c45b0479030e1a38712817b498c160407b80120eaa020c35b004a03141bf4007800e1a9407c40078012001c1fb80c30006057410480bd188a310c9ab8743173e01043b193af0d9606b405682c0808300540b496db004a0ff4206840f00820a540788095026e0dfc1c0968d06ae096c5fb807b2d6d03c614a865d078e00043498239055e0b8205ec015001201a45638d7b0172036420180410d260abc05e80ee81870024045c3f7004a29a460595f9044e0f4400dd7090049001e00380150186006c045808d018f000ca7b8b3a811b000c00a808d29ee290a046c0150182025406380f104ae056c04640f1880a0ff41cd8b2b28ee0e42063c009002a35ec0aa8b908183082c3b98179171d022e004801b01860ff400a802515b200dc58c8b15146a1034207840b158a0dbc0b4800315725b6c0208295286e5adc0fd83812d1a096c5fb807ba1c63f9c17b404180d20b0425584a9018d006e0618007002a01040458ad9081a103c0018a3515de2b643878ab92db60e64129825b00f6030421e82050036083c5838bf702021482060caef00d2030429383230a86379a060c0690a7e0302045c0c3000e005401280f11502000c521825701160df49b68fe7223e0d7c1ae851d29f21ef424e40f181e2001c00a800305cd03c600a807b0e1e030c034801501e24c2c29f808f184e0af498b930d04c6011a078c0c3002a028c034930b284614fc22281dd03c207b408b80f104b2094412b82f901ea) (q (ReplayFast.packedGroup 6 0x3bbc0cb8f4280ff001c14d8def201e1a8c15b80ed1cd23e8c1598f5d05d60aac000830d04625b34876937100c212ac7e487030d5624dc19583311f1e3ed411b84090fc101f6003900f004201f47e1829b04f237bc7de9345025e0adc73486a305560accbd28fa300023d741498fc880fb008403e8abd1bdd01f6010807b851654ac7de406b800e1a8c001806b00e701bc009406b82d601cc0354077aa565902039c0070d22353c34e8d5904ba1d1c4968d47261a18a4b03845b0436198458485cb0ba60e5436585b7223633a46aa406b84da0b4c5074015802a00fc023826c802b001c34880071712001c00a806b0d3a2dfa035c015170e18a4003864d08b639ec2e54015800e1a8c00386910e8600540e5804700e62ce459b806b166901ce8a9800726ae01cc3698691263a2c82039c007263a2c8a038ced903ee090a00ac0070042011c3af807100e601dc005920b002901de00391970c4a42c455481f31db2041412180a505ee089c007869d28f501ce0038021008e3fcc35183d30d3a1d7439985cb08b601cc03b807b26c22d4a03dc34703d62dea03bcb51068e2e0a039c0210e8601cc03b944d166d01de98694a516f501ce59194a5164101c6023809080b31d74003401380b2004c02382d280b3001c02780590d4e001c002800316c62f4c4fb869d07a605fc3488d1d04ba50bc57c807103d633ba038c007000a0fdc51f842d0de501660038743009e1a7435186a70d2201645e78bcd179601ae12e805f8da6457a02cd3570165013e98e8006809b392c6c4829d1b2d01263508006808f1a9c00340418d3a001a01ec1f5086500ee01d8279051637d201dcdf305363f2a01bcde905360a2c7d9952b1f6100d650c8a15294e284a019c3df22b64792012c27904290086348800680330fdc1fc80190ba604cc00f4019800e001401d862507f207cc00c8b4b0036010c1fb845b25aa122c010802b06921a44011c007263a2b9c7248062804317341fc813307ee007e136812a8037089c00796971876172a00cc00707f200ec00580158012089c34e850480171a8c0034009800e0014312965b0715001e0018021004a001c004801b0c72005400c801f00160b0c1338ce9059e1b1c035823505ee21dc0e483071fb256b465186248017001c345800b0ebe001c34c800907ee32c416093110da600cc0118762806700940038009003207e400586d300420fdc0618c2280470024005875f02ba10140208a6880430094003800929b2006e004800b0ebe05741fb80070d32192c01280470036145c0e783b702661b3c1c08cbb20660dfc38a82331816296c3939261086a09f200dc0470012002c3af815d07ee009400d8c5b1816447c03b401b804a001c004801903f2002c3af83f70d32006c6218c23035a030a00dc00b0ebe001c34c84050d1600ca00cc00900160fdc457401580161d7c6e58003000e1a7c6ec80070d32002c00a802500360bdc011801880370054442800907ee001c012801b08fe446c010804919d21b2c38980a88043002c3af8c20803700940a8800702962274099800900161d7c0ae94490cb50056004800700420092005c0070012000c00a800b00f900560038009004a0fdc5598c4502ba00d404a93930036005201ac00902ba0fdc62283392065006e00380250036169c11393ed058e011a010d6df14ba5a5a00ac07d1a05002600180150042002462d4023a4d2454c0538fe68043001c34c801515b229a4649851700fa325459d88df000e009400f869f068e4c2c22d80210b7249a413281208043001c01285d102660e04126845324d2011a00ac007004a0054113802100461a6400f8a45006a00dc1a9803d068e2c545578071072e030456392e303be02546218bfd035e4d540bb83d4807b00840038699006a009400a8227148a00dc1a98aef1a02006c9ab8c23178e036c0c34037806a0084003869900fa009400a8227006e2d5400d935718462f1c06d8c1e806f013401a8021000e1a640128015044e00dc03880a3007a024a026c0070d3228d47f68aae807b006c9ab8acf158a036c1e24037804a005411392390a4d00d601080070d32009400a8227148a01f46818b1901d235ea011c0990139008600a8007004a089cb4b401980fa001c6bd80191a010056004807d0042001c01182c10e8e005401a8d7b1fce1d8427286cb247643f201ac2c100fa001c6318fed0176340a011c009004216b403e85f109ca008ca4c91531af6340cb4780a08047139403e80070d9648ec023911f0d0e0d32010c07d000e2bbc58c80198b5a1d0c3b085f11ffa1b2c2728382802b1a640034009804a072c003c03d000e00547f384e522a600d400c800915de447c02380210d4a2c52004c007006a1a9402f400780120f4400a8023009a0fdc01e8015000e0ff401b87430b5a454c7f3911f0bae1b2c272804702c61b0439c80ca809b016401e935700120fdc0278015806a00941138015021e049201ec0350d4a002455980150032340c4a58059004a35ec01e8b1907ee000c6228b91009a0dfc85e801b01b204f409a82530b4e089c200816901ce4fe201ec2e300bd00de02c80190012340c2028c22806b00dc0048c21006e00540128227006a0fdc00182d3015a05aa01ac003007a00941138015006a2caca838ace806b00f401282270b96116c02c80150c9a) (ReplayFast.packedGroup 6 0x26a441792d5010a0acc15b8307181a085200ac003002a01643999510805b002c0018bad16720164399806f2a2202ca00fc2a526190076023804f0aba000402080210016021c00e86252a560a7c1388ded056e00f41518214803b008410d829f232e3ee2000c07f009e000400e80470042021c9ff801f006e0c04a6980592a72007447a80470082016439a8ed9004e00b4043801d27fe038c020802100160fcc1fb8fe90062294a00fc047205a007a000c04d008e0114138821b004201dc00e853b01a2021c7dc8ded025e40b415b82ab02fa065c75a85cd1f4200046fe8eed022a03ec18693ff061207bc7d9404d808e0114138802100ee0074043838f27fe23d47768ded05565932022d20b005d00c617d806c803b011c005900d0042011c017804d0556000403382b3003a06740cb80810082021c10d829f00ba088402c84b50e663ee47768eb51eb617340138115008a08c401886fb09263bc421f85171f820be429e8813048613c202ec047053e008402682ab000200740ce819702fa002c043805d22de3894030805f1f1a3bb48ec8eb480c3008402384b480bb011c14f821b00420134155800105660adc00e819d032e0204082817d00821ea402e807722b212c47598fb11dd63d6421f807880bb017c18c805f1dda3f1475a8fa1072607bc2a08060809b086c138829f1bd645746f64031806212c4026401d8452482c8588021008e12d400e920b011a013470382990082089464c810b020a0aec02e80a4803b482c0108047096a01040058087000608a4703808d21622aa4121801d0216041417b8019053219a415d407f808e01ca036c7d11715018607d832480bf0a7c7d9404d8126013202ac05504e20a7c6fa40559bee0a6c7e9404d814a0ae4017821b053e3ee2016c1f10399007601c8003003a018417b401d80820072014cd89053e29ca00ec0390572007400fc5cd0e66016200ec05f0b92021c00e8029005a03440188039021245cc07e853500aa22f4067801f06ee0b5c026866d11d5007e09980390006021400f4061810a312a02fc0390b961ccc15c80588073002c02f806105ae0074014802d117a00e4018837701a2008406680cf11d601ec002873d23ca089a030c00b00da008406880cf0e0e01fc00e803900060184066802d009e02740ab824305ed00d6438803480db00e4001806101a203340279531013a001404f4039801600e2026c02d0052007445e82d70d8500e603680d100620084258804111ae0294081805f00060184066802d003a0fdc1f3804f02be01340bd96c315ea257c01c94f712a101b603682b1010e0282036c05f0042033c03680a18082017c018801d07ee033c01080a111ae0344258803b00060184066802d009e057c0bd96c315ea268c43882a50025028600e8029005a22f416b88ea80db01ec043806d05521402049c04111ad017e02780d1006200842588061003a010400580930142125c02f80a50012166a050c0cd00c20104049809d00060344b86809f9896479417b409d80d24f1a04bc07b00660bdc0b0801a8127235c0688031004212c40528103019a033c215803b00060184016801d038e057c0268411010e01a40b98af502ca25541ff895680d709c41ee406180c20014049822880c30434082803101a2025c25780a5003a008402084970006042c07f80cd005a00a4027809d14960184111824318960bda030c003020a0434020800b009e54c406691a92f4a029422d80ff045201a40d48059005e04cc39886c30a6a1394035827f0142018404f8036814321c4641409f88160054558820d162d01ae0358037031650ac6a88be5215631ea04ec0cd0042041408580d11fd208ec15d807d257a090c1134097821a041406880310082235c25780a4812b1c4c002802f00d209b41698a0a8113155c25b91670095001e0448006800b001400340939712001a048c19b000d023e1418006811b3c74003408ba386001a043d00f000d01fe825800680fb1d6c003407b8e9a001a034c3d3000d01865f9930d17d9017e11383bf05ed00f61698c7d18ee01ac5d38c790e8a017a017c0070d4e001c348803d005e01ec6f7402f800e00f480782ab00020acc7ae8061071e12d425980e127fe00bc0bd8e8e80c3001c01e8077201e1a8c030807d1f920c6c9b884b501c254ac7de869d056e01447d1806921da39a203ec5590e1501a604b807d010a0642030c0e3096901460c782a517c100f6003807d1f860a6c13c8def1f7a0adc7d1807f0d3a0aac159926d00023d747e3803d00a22e540458fb506620ca47e48f8f1b52197cb7f4051800e3f0c14d8def00fa1a7415582b31eba09e47de926d1f8e00f406f8445000208c401382b71f460e3c0288f4302f603dc0008eef1d1e079c19883211f910146000823100d2065c0ce8eef1d1e3adc08a8331008a0c147e487d700c100f6003829b1bde403c03e8051071e021c0cb803d1d1d021e0038051071e0a6c6f782b71f460004807807d1e86023407b854304620c3403487051f6a021c04780610e250146003829b1bde09e47de82b71f4600041868051201e01f45ca87d901163ed40488f430c4a03dc2ea8bb11dde078c0ca870508621d441b78c2105ee4672048c197011b1754777408b888a0c3404380f71e86065c0ce8eef00f23ada043d0770fb2150c5d8831703d2))) (q (q (ReplayFast.packedGroup 5 0x11c8cb803100460004052845b00350006000804f001a00144b280968037008c0238001001a009c00e804f000a01ec014802b12ca0584019801a8057011c000801d004e008c0148031002a465c001807b014a12340158e1327fa0f34000807b008e003400e8027004600a400180150062465c052848d2ce6189c0028229009e00cc06f808f0d960254035864d153100a6000804f001a001403d82f70ba61734019848d0e6e1cec06980df019a03844b28add0496023c3838fad059e5aba011c001009e01ec023800d002a39e40189197000a000c2cd802308b6047cb27849705ee015c01981f703fa2bd4014806280470004027800d000a01ec2e580a5044e09cc0194001809e011c00080150105005e0108077001e00ea000c0370002008c00b80492575008e01b802d000310b43118043000217343ca82f709b6116c01e8015004201040058349001214bc011400189b6000c21681332faa000460780150255010e216803d0ba6011c01dc001007500f6267804b012100de21680210112011c018805480030684000403185720002017c07d0001009e1588000801f016c0018027001e122c0008003033e01f40c640278002067c9fe400f8002008403e80270006172402d819f005e003c1208e12805f00040cf93bf000a01c2013c001000617240cf8504804b0ad4000401d8552000200ac0690003011c0278001002a010404380590e661cc439f801d26c2321c314864d08b60a942e580b2803b000400a801d005e0104010800b010e3234a9f8c89051e30ec2e5806f01650006043800100160094a98801d005e4ffc1888027210e5b3c02c8733008210b402180310b96080c010916f0e62303436183f71e0a005401b91a71fda2b6c01e825d146500de00e802f010e0094a9893ff0002002c18880590e66010421680430062172c010916f0e6230343618f05008200840058087006e00f67e280511f7100de13c85d51dd5009e0058087004a0074017831100b21ccc21680010086009a018cc3b004f0f9c0074025803a00bc00080211e0a00c40128037004e400401e4027803a00bc01b80211e0a0004018821500b21ccc01385cb0b9a060c2ea8ecc804f007401780211e0a000401880250082000c01e8027008a5bcc0d340458402022a01ecfb11f3e10d479f4037800220bc0188e790002007401780211e0a085414d85d51dca369a018c335003a1c6400ac015010e0074017802d80162e0200ac0210016000c02c8733002a2e0c5f9835927e6002c010801500de346200ac07300b21ccc00e802f00423c1401680010082002c2e585cd07b604cc00a8bed00ea215c12e8ac304da) (ReplayFast.packedGroup 4 0x5450280051431002602780151352282c002800914490036010800f0002003402380150082002c01f828716b202dc5af400f8002011c11f8015050e00fa006c001008e005401f800d02d600141438b62801b0004023861d002a17aa004d357139d001e0098001808e000c027800700020014004400181aa034c04d8099002a000421983f304d24eb2004c0070192000c00a82690035001e00083f700820054003804f00060b4c136818902d625cca178a04800f003c018802100ee0294006801d000a04cc00a804f00160104001801902ea00248ee8ed921be005c136803f000e215c4d140098b96089c2d3800b0012106429b400f801a00740028133001601040278003002a0004007862507b6167c1fb826d007e001c42b89a313964a5450a401d800a000c00a802f019e03340688243044e172c0078052801b00c417b85d30b9a003406680d1007249ec16a801d000a090a00ec5d300ae0054012800b0062166c1148110801b173439b85d308b6008403b801500160104001801b000a00645548e3b0aba1b840068e070a9e1b041368034801b000c00e85d308b6008403b8041006200541a4800c803b00540f9401b802a000c0f98015009e5844018822915ea174c22d802100ee010400083f71c7600360318d9705363622000c0410042)) (q (ReplayFast.packedGroup 2 0x14003828704925ab2006c04f002a003400380111422538c5f44011802a003400382a5002201944d2401180224d5c0044011802a001c1438a1e800300040084013800227ba007c0011799002e0008d1c801300040598007001a008400a804f139a538c5d540078016011c0038287049200249b0801f0082) (ReplayFast.packedGroup 1 0x4700060104010800d0002001c0058009009e4d5c0074001800e003400280150002004a006c00d002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42209 : (runProg 6 (evenMask 217) (s42209,get4 s42209 0) p42209).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  intro h28 h30 h43 h44 h46 h54 h58 h60 h61 h64 h78 h84 h94 h96 h107 h108 h111 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s42209 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u111 (R u71 Z749 71) 111),(R Z4881 u60 60),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1555,(R Z5509 u96 96),Z1555,Z1555⟩,⟨(R (R Z2346 u110 110) u125 125),Z6869,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4204 u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z935,(R (R Z5010 u60 60) u78 78),Z935,Z935⟩,⟨Z1749,(R Z5639 u96 96),Z1749,Z1749⟩,⟨Z2658,Z7047,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z363 71),(R Z4506 u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1114,Z5289,Z1114,Z1114⟩,⟨Z1903,(R Z5750 u60 60),Z1903,Z1903⟩,⟨Z2869,(R Z7297 u28 28),Z2869,Z2869⟩⟩,⟨⟨Z548,Z4785,Z548,Z548⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5408,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2061,Z6715,Z2061,Z2061⟩,⟨Z3328,Z7604,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3696,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z791,(R Z4899 u60 60),Z791,Z791⟩,⟨Z1592,Z5536,Z1592,Z1592⟩,⟨(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176),Z6902,(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176)⟩⟩,⟨⟨Z263,(R Z4305 u60 60),Z263,Z263⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5040 u60 60) u78 78),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u43 Z1767 43),Z5659,(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R u116 Z2709 116),Z7074,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4644 u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1161 71),Z5322,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z5784 u60 60),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u116 Z2923 116),Z7369,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z586,Z4806,Z586,Z586⟩,⟨Z1373,(R Z5431 u96 96),Z1373,Z1373⟩,⟨Z2080,Z6741,Z2080,Z2080⟩,⟨Z3386,(R Z7690 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3992,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z849 65),(R Z4949 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),(R Z5582 u60 60),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),Z6932,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4413 u60 60),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1041,Z5214,Z1041,Z1041⟩,⟨(R u44 Z1823 44),Z5686,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7173,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z460,(R Z4713 u60 60),Z460,Z460⟩,⟨(R Z1203 u20 20),Z5355,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1987 7),(R Z5837 u60 60),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3029 57),(R Z7446 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z638,(R Z4824 u60 60),Z638,Z638⟩,⟨(R u84 Z1422 84),Z5453,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2136,(R Z6783 u28 28),Z2136,Z2136⟩,⟨Z3449,(R Z7748 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4072 u78 78) u96 96),Z88,Z88⟩,⟨(R u84 Z891 84),(R (R Z4983 u78 78) u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1717,(R Z5612 u96 96),Z1717,Z1717⟩,⟨(R (R Z2634 u52 52) u179 179),(R Z6992 u28 28),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨(R u71 Z331 71),Z4469,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1075,Z5250,Z1075,Z1075⟩,⟨(R u116 Z1863 116),Z5704,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2850,Z7227,Z2850,Z2850⟩⟩,⟨⟨(R Z492 u78 78),(R Z4746 u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u57 Z1248 57),(R Z5380 u60 60),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2033,(R Z5855 u60 60),Z2033,Z2033⟩,⟨(R (R (R (R Z3232 u47 47) u61 61) u64 64) u191 191),Z7531,(R (R (R (R Z3232 u47 47) u61 61) u64 64) u191 191),(R (R (R (R Z3232 u47 47) u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4846,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5488,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u44 (R u43 Z2249 43) 44),Z6822,(R u44 (R u43 Z2249 43) 44),(R u44 (R u43 Z2249 43) 44)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3642,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z768,Z4885,Z768,Z768⟩,⟨Z1559,(R Z5516 u96 96),Z1559,Z1559⟩,⟨(R u111 Z2435 111),Z6887,(R u111 Z2435 111),(R u111 Z2435 111)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4245 u60 60),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z943,(R Z5017 u78 78),Z943,Z943⟩,⟨Z1753,(R Z5643 u96 96),Z1753,Z1753⟩,⟨(R u116 Z2694 116),Z7056,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4548 u60 60),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1129,Z5297,Z1129,Z1129⟩,⟨Z1911,Z5768,Z1911,Z1911⟩,⟨Z2875,Z7302,Z2875,Z2875⟩⟩,⟨⟨(R u44 Z555 44),Z4791,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u94 Z1326 94),Z5412,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2068,Z6720,Z2068,Z2068⟩,⟨Z3355,Z7617,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3824,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z807 u78 78) u96 96),(R Z4922 u78 78),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1598,(R Z5549 u60 60),Z1598,Z1598⟩,⟨(R u57 Z2509 57),(R Z6907 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z270,Z4311,Z270,Z270⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5046 u78 78),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u43 Z1779 43),Z5665,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R u116 Z2713 116),Z7084,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4667 u60 60),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1169 71),Z5333,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1951,(R Z5788 u60 60),Z1951,Z1951⟩,⟨(R u57 Z2945 57),Z7383,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z596 u108 108),Z4810,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1379,(R Z5437 u96 96),Z1379,Z1379⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6750,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3413,Z7704,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4011,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z856 65),(R Z4954 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1692 65),(R Z5588 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2556,Z6937,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z318 71),(R Z4422 u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1049,(R Z5222 u96 96),Z1049,Z1049⟩,⟨Z1831,Z5692,Z1831,Z1831⟩,⟨(R Z2771 u125 125),Z7183,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z469,(R Z4724 u60 60),Z469,Z469⟩,⟨Z1212,Z5359,Z1212,Z1212⟩,⟨(R u71 Z2007 71),Z5843,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3033 57),Z7461,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4830 u96 96),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u84 Z1429 84),Z5465,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2171,Z6788,Z2171,Z2171⟩,⟨Z3472,(R Z7762 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4091 u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z899,(R (R (R Z4989 u60 60) u78 78) u96 96),Z899,Z899⟩,⟨Z1724,(R Z5616 u96 96),Z1724,Z1724⟩,⟨(R u116 Z2640 116),(R Z6996 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4475,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1082,(R Z5256 u60 60),Z1082,Z1082⟩,⟨Z1874,Z5712,Z1874,Z1874⟩,⟨Z2854,(R Z7248 u28 28),Z2854,Z2854⟩⟩,⟨⟨Z514,Z4768,Z514,Z514⟩,⟨(R u121 Z1268 121),Z5392,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2043,Z5859,Z2043,Z2043⟩,⟨(R u111 Z3254 111),Z7547,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4857 u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u94 Z1478 94),Z5494,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u44 Z2257 44),(R Z6839 u28 28),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3663,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z773,Z4889,Z773,Z773⟩,⟨Z1566,Z5525,Z1566,Z1566⟩,⟨(R u111 (R Z2448 u107 107) 111),(R Z6891 u28 28),(R u111 (R Z2448 u107 107) 111),(R u111 (R Z2448 u107 107) 111)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4255,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z948 84),(R Z5031 u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1758,(R (R Z5648 u60 60) u96 96),Z1758,Z1758⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7061,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨Z386,(R Z4581 u60 60),Z386,Z386⟩,⟨(R u7 Z1139 7),(R Z5305 u60 60),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1921,Z5775,Z1921,Z1921⟩,⟨Z2888,Z7332,Z2888,Z2888⟩⟩,⟨⟨(R u44 Z564 44),Z4795,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1352,(R Z5417 u60 60),Z1352,Z1352⟩,⟨Z2072,Z6725,Z2072,Z2072⟩,⟨Z3373,(R Z7651 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),(R Z4929 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1603 u96 96),Z5566,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u57 Z2518 57),Z6919,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4364 u60 60),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5055 u78 78),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1814,Z5669,Z1814,Z1814⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7128 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z436,(R Z4685 u60 60),Z436,Z436⟩,⟨(R u71 Z1175 71),(R Z5344 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5821 u60 60),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u121 Z2955 121),Z7418,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z603,Z4814,Z603,Z603⟩,⟨Z1386,Z5444,Z1386,Z1386⟩,⟨(R u57 Z2100 57),Z6756,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3424,(R Z7733 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4038,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z871,(R (R Z4964 u60 60) u78 78),Z871,Z871⟩,⟨(R u65 Z1700 65),(R Z5595 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6949 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4440 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1058,Z5234,Z1058,Z1058⟩,⟨(R u116 Z1847 116),(R Z5696 u60 60),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2828,Z7194,Z2828,Z2828⟩⟩,⟨⟨Z481,(R Z4734 u78 78),Z481,Z481⟩,⟨Z1224,Z5368,Z1224,Z1224⟩,⟨(R u71 Z2016 71),Z5847,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3048 121),(R Z7491 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z653,(R (R Z4836 u60 60) u96 96),Z653,Z653⟩,⟨Z1436,(R Z5471 u60 60),Z1436,Z1436⟩,⟨(R (R Z2187 u110 110) u122 122),Z6799,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3495,Z7775,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4114 u60 60) u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z904 84),(R Z4994 u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1732,(R Z5628 u96 96),Z1732,Z1732⟩,⟨(R u116 Z2646 116),Z7009,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4488,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5270,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1893,(R Z5730 u60 60),Z1893,Z1893⟩,⟨Z2859,Z7258,Z2859,Z2859⟩⟩,⟨⟨Z531,Z4776,Z531,Z531⟩,⟨(R u121 Z1276 121),Z5397,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2047,(R Z5864 u60 60),Z2047,Z2047⟩,⟨(R (R Z3259 u125 125) u128 128),Z7581,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z733 71),Z4864,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1490,Z5498,Z1490,Z1490⟩,⟨(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),(R Z6847 u28 28),(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z779,Z4893,Z779,Z779⟩,⟨Z1578,Z5529,Z1578,Z1578⟩,⟨(R u111 (R Z2452 u107 107) 111),Z6895,(R u111 (R Z2452 u107 107) 111),(R u111 (R Z2452 u107 107) 111)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4272,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z969,(R Z5036 u78 78),Z969,Z969⟩,⟨Z1762,Z5655,Z1762,Z1762⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7070,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4623,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1146 7),(R Z5312 u60 60),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1925,Z5780,Z1925,Z1925⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z7354 u28 28),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z578,Z4799,Z578,Z578⟩,⟨(R (R Z1364 u28 28) u155 155),Z5424,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2076,Z6733,Z2076,Z2076⟩,⟨Z3380,Z7660,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3974 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z825 1),(R Z4945 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5575 u60 60),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2538 121),Z6924,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R Z298 u78 78),Z4383,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5206 u60 60),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1818,Z5682,Z1818,Z1818⟩,⟨Z2757,Z7144,Z2757,Z2757⟩⟩,⟨⟨Z453,(R Z4701 u60 60),Z453,Z453⟩,⟨Z1191,(R Z5349 u96 96),Z1191,Z1191⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5830 u60 60),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u121 Z2962 121),Z7438,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z618,Z4820,Z618,Z618⟩,⟨Z1390,Z5449,Z1390,Z1390⟩,⟨(R u121 Z2119 121),(R Z6769 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3443,(R Z7741 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4055 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z883,(R Z4974 u78 78),Z883,Z883⟩,⟨Z1706,(R Z5603 u96 96),Z1706,Z1706⟩,⟨(R u116 Z2602 116),Z6975,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4461 u60 60) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1070,(R (R Z5245 u60 60) u96 96),Z1070,Z1070⟩,⟨(R u116 Z1854 116),(R Z5700 u60 60),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2834,(R Z7205 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R Z488 u78 78),(R Z4739 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u57 Z1239 57),Z5376,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2022 71),Z5851,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3069 u107 107),(R Z7523 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z4842,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨Z1461,Z5483,Z1461,Z1461⟩,⟨(R u44 (R u43 Z2243 43) 44),Z6811,(R u44 (R u43 Z2243 43) 44),(R u44 (R u43 Z2243 43) 44)⟩,⟨Z3501,Z7797,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4191,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z910,(R Z4998 u78 78),Z910,Z910⟩,⟨Z1740,(R Z5633 u96 96),Z1740,Z1740⟩,⟨Z2652,Z7042,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z343 7),Z4494,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1105,Z5276,Z1105,Z1105⟩,⟨Z1898,(R Z5741 u60 60),Z1898,Z1898⟩,⟨Z2864,Z7278,Z2864,Z2864⟩⟩,⟨⟨(R Z544 u107 107),Z4781,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1282,Z5402,Z1282,Z1282⟩,⟨Z2055,(R Z5871 u60 60),Z2055,Z2055⟩,⟨Z3321,(R Z7591 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z742 71),Z4876,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5504 u60 60),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u111 Z2332 111),Z6855,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u111 (R u71 Z751 71) 111),Z4882,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1556,(R Z5511 u96 96),Z1556,Z1556⟩,⟨(R u111 Z2429 111),Z6884,(R u111 Z2429 111),(R u111 Z2429 111)⟩⟩,⟨⟨Z182,Z4208,Z182,Z182⟩,⟨(R Z938 u20 20),(R Z5014 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1750,(R Z5640 u96 96),Z1750,Z1750⟩,⟨Z2659,Z7048,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z364 71),(R Z4508 u60 60),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u94 Z1116 94),(R Z5290 u60 60),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z1905,(R Z5752 u60 60),Z1905,Z1905⟩,⟨Z2872,Z7298,Z2872,Z2872⟩⟩,⟨⟨(R u44 Z550 44),(R Z4786 u96 96),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u94 Z1315 94),Z5409,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2062,Z6716,Z2062,Z2062⟩,⟨Z3351,Z7605,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z802,(R Z4901 u60 60),Z802,Z802⟩,⟨Z1594,(R Z5540 u60 60),Z1594,Z1594⟩,⟨(R u111 Z2489 111),Z6903,(R u111 Z2489 111),(R u111 Z2489 111)⟩⟩,⟨⟨Z267,(R Z4306 u60 60),Z267,Z267⟩,⟨(R u84 Z1001 84),(R Z5042 u78 78),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u43 Z1770 43),Z5660,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7075,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u65 Z421 65),Z4647,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1163 71),Z5324,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z5785,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7370,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z593,Z4807,Z593,Z593⟩,⟨Z1375,(R Z5433 u96 96),Z1375,Z1375⟩,⟨Z2081,Z6742,Z2081,Z2081⟩,⟨Z3388,(R Z7692 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3996,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z851 65),(R (R Z4950 u60 60) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1666 1),(R Z5584 u60 60),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),Z6933,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4414 u60 60),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1044,Z5219,Z1044,Z1044⟩,⟨Z1825,Z5688,Z1825,Z1825⟩,⟨(R (R Z2767 u118 118) u125 125),Z7176,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z461,(R Z4716 u60 60),Z461,Z461⟩,⟨(R Z1205 u20 20),Z5356,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1990 7),Z5839,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 (R u43 Z3030 43) 57),(R Z7448 u28 28),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨Z641,Z4825,Z641,Z641⟩,⟨Z1423,Z5454,Z1423,Z1423⟩,⟨(R u44 Z2138 44),Z6784,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3469,(R Z7749 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4074 u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z892 84),(R (R Z4985 u78 78) u96 96),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1718,(R Z5613 u96 96),Z1718,Z1718⟩,⟨(R (R Z2635 u52 52) u179 179),(R Z6993 u28 28),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨(R u71 Z332 71),Z4471,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1076,Z5252,Z1076,Z1076⟩,⟨(R Z1866 u108 108),(R Z5705 u60 60),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2851,(R Z7228 u28 28),Z2851,Z2851⟩⟩,⟨⟨Z493,(R Z4747 u78 78),Z493,Z493⟩,⟨(R u57 Z1250 57),Z5381,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2036,Z5856,Z2036,Z2036⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z7532,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z705,(R Z4847 u60 60),Z705,Z705⟩,⟨(R u94 Z1474 94),Z5489,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R u44 (R u43 Z2251 43) 44),(R Z6829 u28 28),(R u44 (R u43 Z2251 43) 44),(R u44 (R u43 Z2251 43) 44)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3645,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z770,Z4886,Z770,Z770⟩,⟨Z1560,(R (R Z5519 u60 60) u96 96),Z1560,Z1560⟩,⟨(R u111 Z2437 111),Z6888,(R u111 Z2437 111),(R u111 Z2437 111)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4246 u60 60),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z944 84),(R Z5018 u78 78),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1755,(R (R Z5645 u60 60) u96 96),Z1755,Z1755⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7058 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z368 71),Z4559,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1132 7),Z5300,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1914,Z5769,Z1914,Z1914⟩,⟨Z2876,Z7313,Z2876,Z2876⟩⟩,⟨⟨Z557,Z4792,Z557,Z557⟩,⟨(R u94 Z1331 94),(R Z5413 u60 60),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2069,(R Z6721 u28 28),Z2069,Z2069⟩,⟨Z3357,Z7636,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3825,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z808 u78 78) u96 96),(R Z4923 u78 78),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R Z1600 u96 96),Z5550,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u57 Z2512 57),Z6910,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z286,Z4322,Z286,Z286⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5049 u60 60) u78 78),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u43 Z1782 43),Z5666,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨Z2719,(R Z7097 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u65 Z428 65),(R Z4668 u60 60),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1171 71),(R Z5338 u60 60),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1954,Z5817,Z1954,Z1954⟩,⟨(R u57 Z2946 57),Z7404,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z597 u108 108),(R Z4811 u60 60),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1381,(R Z5438 u96 96),Z1381,Z1381⟩,⟨(R u57 Z2089 57),Z6753,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3415,Z7705,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4022,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z859,(R Z4956 u78 78),Z859,Z859⟩,⟨(R u65 Z1694 65),(R Z5590 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,Z6938,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z319 71),(R Z4428 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1050,Z5223,Z1050,Z1050⟩,⟨(R u44 Z1833 44),Z5693,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2825,Z7191,Z2825,Z2825⟩⟩,⟨⟨Z470,(R Z4729 u60 60),Z470,Z470⟩,⟨(R u84 Z1215 84),Z5360,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u71 Z2010 71),Z5844,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z7463,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4832 u96 96),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1430,Z5467,Z1430,Z1430⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z6794,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3488,Z7769,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4099 u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z901 84),(R (R Z4990 u78 78) u96 96),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1726,(R Z5625 u96 96),Z1726,Z1726⟩,⟨(R u116 Z2642 116),Z7001,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4484,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1088,Z5257,Z1088,Z1088⟩,⟨Z1876,Z5713,Z1876,Z1876⟩,⟨Z2855,(R Z7249 u28 28),Z2855,Z2855⟩⟩,⟨⟨Z520,Z4769,Z520,Z520⟩,⟨(R u121 Z1270 121),Z5394,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2044,(R Z5860 u60 60),Z2044,Z2044⟩,⟨Z3255,Z7551,Z3255,Z3255⟩⟩,⟨⟨(R u7 Z716 7),Z4861,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u94 Z1481 94),Z5495,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u44 Z2260 44),(R Z6840 u28 28),(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3665,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z774,Z4890,Z774,Z774⟩,⟨Z1569,Z5526,Z1569,Z1569⟩,⟨(R u111 (R Z2449 u107 107) 111),Z6892,(R u111 (R Z2449 u107 107) 111),(R u111 (R Z2449 u107 107) 111)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4259,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z950 84),(R Z5033 u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1759,(R (R Z5650 u60 60) u96 96),Z1759,Z1759⟩,⟨(R u116 (R u84 Z2702 84) 116),Z7063,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨Z387,(R Z4582 u60 60),Z387,Z387⟩,⟨(R u7 Z1141 7),(R Z5308 u60 60),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1922,(R Z5777 u60 60),Z1922,Z1922⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z7336,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z573,Z4796,Z573,Z573⟩,⟨Z1358,Z5419,Z1358,Z1358⟩,⟨Z2073,Z6726,Z2073,Z2073⟩,⟨Z3375,Z7652,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3898 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z817 1),(R Z4932 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1604 u96 96),Z5567,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u57 Z2521 57),Z6920,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4371 u96 96),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5056 u60 60) u78 78),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z1815 u107 107),(R Z5670 u60 60),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7129 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z440,(R Z4686 u60 60),Z440,Z440⟩,⟨Z1177,(R Z5345 u96 96),Z1177,Z1177⟩,⟨(R Z1973 u118 118),Z5825,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2956 121),Z7423,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z606,Z4815,Z606,Z606⟩,⟨Z1387,Z5446,Z1387,Z1387⟩,⟨(R u57 Z2102 57),Z6757,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3427,(R Z7734 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4042 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z873,(R Z4965 u78 78),Z873,Z873⟩,⟨(R u65 Z1701 65),(R (R Z5596 u60 60) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z6952,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4447 u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1062,(R Z5235 u96 96),Z1062,Z1062⟩,⟨Z1848,Z5697,Z1848,Z1848⟩,⟨Z2830,Z7195,Z2830,Z2830⟩⟩,⟨⟨Z482,(R Z4735 u78 78),Z482,Z482⟩,⟨(R u84 Z1227 84),Z5370,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z5848 u60 60),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u121 Z3055 121),Z7505,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z654,(R Z4837 u96 96),Z654,Z654⟩,⟨(R u84 Z1440 84),Z5472,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z6801,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3496,Z7777,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4115 u60 60) u78 78),Z141,Z141⟩,⟨(R u84 Z905 84),(R Z4995 u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1734,(R Z5629 u96 96),Z1734,Z1734⟩,⟨(R u116 Z2647 116),Z7017,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4489,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5271,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1894,(R Z5736 u60 60),Z1894,Z1894⟩,⟨Z2860,Z7265,Z2860,Z2860⟩⟩,⟨⟨Z540,Z4777,Z540,Z540⟩,⟨(R u121 Z1277 121),Z5398,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2052,(R Z5866 u60 60),Z2052,Z2052⟩,⟨Z3317,(R Z7588 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z736 71),Z4865,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1499 u125 125),Z5500,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),Z6848,(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z780,Z4894,Z780,Z780⟩,⟨Z1579,(R Z5530 u60 60),Z1579,Z1579⟩,⟨(R u111 (R Z2453 u107 107) 111),Z6896,(R u111 (R Z2453 u107 107) 111),(R u111 (R Z2453 u107 107) 111)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4283,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z997 84),(R Z5037 u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1763,Z5656,Z1763,Z1763⟩,⟨(R u116 Z2706 116),Z7071,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u1 Z401 1),Z4637,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1148 7),Z5315,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1928,(R Z5781 u60 60),Z1928,Z1928⟩,⟨(R u116 Z2910 116),(R Z7355 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z580,(R Z4800 u96 96),Z580,Z580⟩,⟨Z1368,Z5425,Z1368,Z1368⟩,⟨Z2077,Z6737,Z2077,Z2077⟩,⟨Z3382,Z7672,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3976 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z843 65),(R Z4946 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5576,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2541 121),Z6925,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4391,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1017 84),Z5208,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1819,Z5683,Z1819,Z1819⟩,⟨Z2758,Z7145,Z2758,Z2758⟩⟩,⟨⟨Z456,(R Z4702 u60 60),Z456,Z456⟩,⟨Z1196,(R (R Z5350 u60 60) u96 96),Z1196,Z1196⟩,⟨Z1977,Z5831,Z1977,Z1977⟩,⟨(R u121 Z2963 121),Z7443,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z620,Z4821,Z620,Z620⟩,⟨Z1391,Z5450,Z1391,Z1391⟩,⟨(R u121 Z2126 121),Z6772,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3445,(R Z7742 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4059 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z884,(R (R Z4977 u60 60) u78 78),Z884,Z884⟩,⟨Z1712,(R (R Z5606 u60 60) u96 96),Z1712,Z1712⟩,⟨(R (R Z2611 u118 118) u122 122),Z6976,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4462 u60 60) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1072,(R Z5246 u96 96),Z1072,Z1072⟩,⟨(R u116 Z1856 116),Z5701,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2836,Z7208,Z2836,Z2836⟩⟩,⟨⟨(R Z489 u78 78),(R Z4741 u78 78),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u57 Z1242 57),Z5377,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z5852 u60 60),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u116 Z3106 116),(R Z7524 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4843,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5485,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u44 (R u43 Z2244 43) 44),Z6813,(R u44 (R u43 Z2244 43) 44),(R u44 (R u43 Z2244 43) 44)⟩,⟨Z3503,Z7798,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4194,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z915,(R Z4999 u78 78),Z915,Z915⟩,⟨Z1743,(R Z5634 u96 96),Z1743,Z1743⟩,⟨Z2655,(R Z7043 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z344 7),Z4498,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u94 Z1107 94),Z5285,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1899,Z5742,Z1899,Z1899⟩,⟨Z2865,Z7293,Z2865,Z2865⟩⟩,⟨⟨(R Z545 u107 107),(R Z4782 u60 60),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1288,Z5405,Z1288,Z1288⟩,⟨Z2057,(R Z5872 u60 60),Z2057,Z2057⟩,⟨Z3325,(R Z7592 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z745 71),Z4877,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R u94 (R Z1547 u78 78) 94) u96 96),Z5505,(R (R u94 (R Z1547 u78 78) 94) u96 96),(R (R u94 (R Z1547 u78 78) 94) u96 96)⟩,⟨(R u111 Z2334 111),Z6856,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3637,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z758,Z4883,Z758,Z758⟩,⟨Z1557,(R Z5513 u96 96),Z1557,Z1557⟩,⟨(R u111 Z2430 111),Z6885,(R u111 Z2430 111),(R u111 Z2430 111)⟩⟩,⟨⟨(R u84 Z184 84),Z4235,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z940 u20 20),(R Z5015 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1751,(R (R Z5641 u60 60) u96 96),Z1751,Z1751⟩,⟨Z2665,Z7054,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z365 71),Z4510,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u94 Z1119 94),Z5292,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1908,(R Z5766 u60 60),Z1908,Z1908⟩,⟨Z2873,Z7299,Z2873,Z2873⟩⟩,⟨⟨Z551,Z4787,Z551,Z551⟩,⟨(R u94 Z1319 94),(R Z5410 u60 60),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2064,Z6717,Z2064,Z2064⟩,⟨Z3352,Z7612,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3818,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z805 u78 78) u96 96),Z4902,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1595,Z5544,Z1595,Z1595⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z6905,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩⟩,⟨⟨Z268,(R Z4307 u60 60),Z268,Z268⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5044 u78 78),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1771,(R Z5661 u60 60),Z1771,Z1771⟩,⟨(R u116 (R u84 Z2711 84) 116),Z7077,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4665 u60 60),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1165 71),(R Z5325 u60 60),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z5786 u60 60),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2939 57),Z7377,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z594 u108 108),Z4808,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1377,(R Z5435 u96 96),Z1377,Z1377⟩,⟨Z2082,Z6743,Z2082,Z2082⟩,⟨Z3390,Z7697,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4002,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z853 65),(R Z4952 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1672 1),(R Z5586 u60 60),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2550 121),Z6934,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4416 u60 60),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1046,(R Z5220 u60 60),Z1046,Z1046⟩,⟨(R u44 Z1827 44),Z5689,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7179,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z462,(R Z4721 u60 60),Z462,Z462⟩,⟨(R Z1207 u20 20),Z5357,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1993 7),(R Z5841 u60 60),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3031 57),Z7453,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z644,(R Z4826 u96 96),Z644,Z644⟩,⟨Z1424,Z5458,Z1424,Z1424⟩,⟨(R u44 Z2151 44),Z6785,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3470,(R Z7753 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4076 u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z894 84),(R (R Z4986 u78 78) u96 96),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1720,(R Z5614 u96 96),Z1720,Z1720⟩,⟨(R (R Z2636 u52 52) u179 179),(R Z6994 u28 28),(R (R Z2636 u52 52) u179 179),(R (R Z2636 u52 52) u179 179)⟩⟩,⟨⟨(R u71 Z333 71),Z4472,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1077,Z5253,Z1077,Z1077⟩,⟨Z1871,Z5706,Z1871,Z1871⟩,⟨Z2852,(R Z7238 u28 28),Z2852,Z2852⟩⟩,⟨⟨Z499,(R Z4748 u78 78),Z499,Z499⟩,⟨(R u57 Z1251 57),Z5390,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2041,Z5857,Z2041,Z2041⟩,⟨(R (R (R (R Z3234 u47 47) u61 61) u64 64) u191 191),Z7538,(R (R (R (R Z3234 u47 47) u61 61) u64 64) u191 191),(R (R (R (R Z3234 u47 47) u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z707 7),Z4848,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u94 Z1475 94),Z5490,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u44 Z2253 44),Z6831,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3649,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z771,(R Z4887 u60 60),Z771,Z771⟩,⟨Z1562,Z5521,Z1562,Z1562⟩,⟨(R u111 Z2441 111),Z6889,(R u111 Z2441 111),(R u111 Z2441 111)⟩⟩,⟨⟨Z189,(R Z4248 u60 60),Z189,Z189⟩,⟨(R u84 Z945 84),(R (R Z5019 u60 60) u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1756,(R Z5646 u96 96),Z1756,Z1756⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7059,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 Z369 71),Z4561,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1135 7),(R Z5301 u60 60),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1919,Z5771,Z1919,Z1919⟩,⟨Z2877,(R Z7322 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u44 Z559 44),Z4793,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R Z1338 u122 122),Z5414,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2070,Z6723,Z2070,Z2070⟩,⟨Z3359,(R Z7645 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z809 u96 96),(R (R Z4924 u78 78) u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1601 u96 96),Z5563,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u57 Z2515 57),Z6912,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z289,(R Z4361 u60 60),Z289,Z289⟩,⟨(R u84 Z1008 84),(R (R Z5052 u60 60) u78 78),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1788,Z5667,Z1788,Z1788⟩,⟨Z2731,Z7107,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z430 65),Z4672,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1172 71),(R Z5340 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1957,Z5818,Z1957,Z1957⟩,⟨(R u57 Z2947 57),(R Z7413 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z598 u108 108),Z4812,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1384,(R Z5440 u96 96),Z1384,Z1384⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6754 u28 28),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3417,Z7712,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4028,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z864,(R Z4958 u78 78),Z864,Z864⟩,⟨(R u65 Z1695 65),(R Z5592 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z6939,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4431 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1053,Z5225,Z1053,Z1053⟩,⟨(R u44 Z1836 44),Z5694,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2826,(R Z7192 u28 28),Z2826,Z2826⟩⟩,⟨⟨Z476,(R Z4730 u60 60),Z476,Z476⟩,⟨(R u84 Z1220 84),(R Z5361 u60 60),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u111 (R u71 Z2012 71) 111),(R Z5845 u60 60),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u121 Z3045 121),Z7468,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4833 u96 96),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u84 Z1434 84),Z5468,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z6795,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3489,Z7770,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4111 u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z902 84),(R Z4991 u78 78),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1729,(R Z5626 u96 96),Z1729,Z1729⟩,⟨(R u116 Z2644 116),Z7002,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4486,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5262,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1879,(R Z5715 u60 60),Z1879,Z1879⟩,⟨Z2856,(R Z7250 u28 28),Z2856,Z2856⟩⟩,⟨⟨Z522,Z4772,Z522,Z522⟩,⟨(R u121 Z1271 121),(R Z5395 u60 60),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2045,Z5861,Z2045,Z2045⟩,⟨(R u111 Z3256 111),(R Z7568 u28 28),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u7 Z719 7),Z4862,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1484,Z5496,Z1484,Z1484⟩,⟨Z2295,(R Z6841 u28 28),Z2295,Z2295⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z777,Z4891,Z777,Z777⟩,⟨Z1576,Z5527,Z1576,Z1576⟩,⟨(R u111 (R Z2450 u107 107) 111),Z6893,(R u111 (R Z2450 u107 107) 111),(R u111 (R Z2450 u107 107) 111)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4263 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z952 84),(R (R Z5034 u60 60) u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1760,(R (R Z5652 u60 60) u96 96),Z1760,Z1760⟩,⟨(R u116 Z2703 116),Z7068,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4583 u60 60),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1143 7),(R Z5310 u60 60),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1923,Z5778,Z1923,Z1923⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z7346,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z574,(R Z4797 u60 60),Z574,Z574⟩,⟨Z1359,Z5421,Z1359,Z1359⟩,⟨Z2074,Z6731,Z2074,Z2074⟩,⟨Z3376,Z7655,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z35,Z3927,Z35,Z35⟩,⟨(R u1 Z819 1),(R (R Z4935 u60 60) u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1614,(R Z5570 u60 60),Z1614,Z1614⟩,⟨(R u57 Z2522 57),(R Z6922 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z296,(R Z4372 u96 96),Z296,Z296⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5196,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R Z1816 u107 107),Z5671,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7130 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z446,(R Z4688 u60 60),Z446,Z446⟩,⟨Z1182,(R Z5346 u96 96),Z1182,Z1182⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5826 u60 60),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z2957 121),Z7427,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z609,Z4816,Z609,Z609⟩,⟨Z1388,Z5447,Z1388,Z1388⟩,⟨(R u121 Z2115 121),Z6759,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3428,(R Z7736 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4044 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z881,(R (R Z4966 u78 78) u96 96),Z881,Z881⟩,⟨(R u65 Z1703 65),(R Z5597 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2589 116),(R Z6961 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4451 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1064,(R Z5237 u96 96),Z1064,Z1064⟩,⟨(R u116 Z1850 116),Z5698,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2832,Z7203,Z2832,Z2832⟩⟩,⟨⟨Z486,(R Z4736 u78 78),Z486,Z486⟩,⟨(R Z1232 u96 96),(R Z5371 u60 60),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u71 Z2019 71),Z5849,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3057 121),Z7515,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z657,Z4839,Z657,Z657⟩,⟨(R Z1443 u96 96),Z5481,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u44 (R u43 Z2198 43) 44),(R Z6808 u28 28),(R u44 (R u43 Z2198 43) 44),(R u44 (R u43 Z2198 43) 44)⟩,⟨Z3498,Z7781,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4116 u60 60) u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z906 84),(R Z4996 u78 78),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1735,(R (R Z5630 u60 60) u96 96),Z1735,Z1735⟩,⟨(R u116 Z2649 116),Z7037,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z341 7),Z4490,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1103,Z5272,Z1103,Z1103⟩,⟨Z1895,Z5738,Z1895,Z1895⟩,⟨Z2862,Z7267,Z2862,Z2862⟩⟩,⟨⟨(R Z541 u107 107),Z4778,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u121 Z1279 121),Z5400,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2053,(R Z5868 u60 60),Z2053,Z2053⟩,⟨Z3318,(R Z7589 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z739 71),(R Z4866 u60 60),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5501 u60 60),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),Z6849,(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3692,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z782,(R Z4896 u60 60),Z782,Z782⟩,⟨Z1590,Z5531,Z1590,Z1590⟩,⟨Z2454,Z6900,Z2454,Z2454⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4295,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z998 84),(R Z5038 u78 78),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1764,Z5657,Z1764,Z1764⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7072 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4642 u60 60),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1149 7),Z5319,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1931,Z5782,Z1931,Z1931⟩,⟨(R u116 Z2911 116),(R Z7357 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z583,Z4801,Z583,Z583⟩,⟨Z1370,Z5426,Z1370,Z1370⟩,⟨Z2078,(R Z6738 u28 28),Z2078,Z2078⟩,⟨Z3384,(R Z7688 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3983,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z845 65),(R Z4947 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5579 u60 60),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2542 121),Z6926,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4403,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1023,(R Z5209 u96 96),Z1023,Z1023⟩,⟨(R u44 Z1820 44),Z5684,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2761,Z7153,Z2761,Z2761⟩⟩,⟨⟨Z457,(R Z4703 u60 60),Z457,Z457⟩,⟨Z1197,Z5352,Z1197,Z1197⟩,⟨(R u7 Z1981 7),(R Z5833 u60 60),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7444 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z621,Z4822,Z621,Z621⟩,⟨Z1392,Z5451,Z1392,Z1392⟩,⟨(R u121 Z2128 121),Z6773,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3446,(R Z7743 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4067 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z885 u20 20),(R Z4978 u78 78),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1714,(R Z5610 u96 96),Z1714,Z1714⟩,⟨Z2613,(R Z6982 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4463 u60 60) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1073,Z5247,Z1073,Z1073⟩,⟨Z1857,Z5702,Z1857,Z1857⟩,⟨Z2848,(R Z7217 u28 28),Z2848,Z2848⟩⟩,⟨⟨Z490,(R Z4744 u78 78),Z490,Z490⟩,⟨(R u57 Z1244 57),Z5378,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2030,Z5853,Z2030,Z2030⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z7526 u28 28),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4844,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5486 u60 60),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u44 (R u43 Z2246 43) 44),Z6818,(R u44 (R u43 Z2246 43) 44),(R u44 (R u43 Z2246 43) 44)⟩,⟨Z3505,Z7802,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4195,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z917,(R (R Z5000 u60 60) u78 78),Z917,Z917⟩,⟨Z1744,(R Z5635 u96 96),Z1744,Z1744⟩,⟨Z2656,Z7045,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z361 71),Z4500,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1108,Z5286,Z1108,Z1108⟩,⟨Z1900,(R Z5745 u60 60),Z1900,Z1900⟩,⟨Z2866,Z7294,Z2866,Z2866⟩⟩,⟨⟨Z546,Z4783,Z546,Z546⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5406 u60 60),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2058,Z6713,Z2058,Z2058⟩,⟨Z3326,(R Z7596 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),Z4878,(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1553,(R Z5506 u60 60),Z1553,Z1553⟩,⟨(R u111 Z2336 111),Z6858,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3641,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z761,Z4884,Z761,Z761⟩,⟨Z1558,(R Z5515 u96 96),Z1558,Z1558⟩,⟨(R u111 Z2431 111),Z6886,(R u111 Z2431 111),(R u111 Z2431 111)⟩⟩,⟨⟨Z185,Z4243,Z185,Z185⟩,⟨(R Z942 u20 20),(R Z5016 u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1752,(R Z5642 u96 96),Z1752,Z1752⟩,⟨(R u116 Z2693 116),Z7055,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4545 u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1125 u118 118),(R Z5296 u60 60),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1909,Z5767,Z1909,Z1909⟩,⟨Z2874,Z7300,Z2874,Z2874⟩⟩,⟨⟨(R u44 Z553 44),Z4789,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u94 Z1320 94),Z5411,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2067,Z6719,Z2067,Z2067⟩,⟨Z3353,Z7613,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z806 u78 78),(R Z4903 u60 60),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1597,Z5545,Z1597,Z1597⟩,⟨Z2507,Z6906,Z2507,Z2507⟩⟩,⟨⟨Z269,(R Z4308 u60 60),Z269,Z269⟩,⟨(R u84 Z1004 84),(R (R Z5045 u60 60) u78 78),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u43 Z1773 43),Z5664,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z7083,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4666 u60 60),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1167 71),Z5328,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z5787,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2941 57),Z7378,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z595 u108 108),Z4809,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1378,(R Z5436 u96 96),Z1378,Z1378⟩,⟨Z2083,Z6749,Z2083,Z2083⟩,⟨Z3412,Z7698,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4010,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z854 65),(R (R Z4953 u78 78) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),(R Z5587 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2551 121),(R Z6936 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4419,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1047,Z5221,Z1047,Z1047⟩,⟨(R u44 Z1829 44),(R Z5691 u60 60),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7181,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z464,(R Z4722 u60 60),Z464,Z464⟩,⟨(R u84 Z1209 84),Z5358,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1996 7),Z5842,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 (R u43 Z3032 43) 57),Z7454,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4828 u96 96),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u84 Z1428 84),(R Z5462 u60 60),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6786,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3471,(R Z7754 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4083 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z897,(R (R Z4988 u78 78) u96 96),Z897,Z897⟩,⟨Z1723,(R (R Z5615 u60 60) u96 96),Z1723,Z1723⟩,⟨(R (R Z2637 u52 52) u179 179),(R Z6995 u28 28),(R (R Z2637 u52 52) u179 179),(R (R Z2637 u52 52) u179 179)⟩⟩,⟨⟨Z334,Z4473,Z334,Z334⟩,⟨Z1079,Z5255,Z1079,Z1079⟩,⟨Z1873,(R Z5707 u60 60),Z1873,Z1873⟩,⟨Z2853,Z7241,Z2853,Z2853⟩⟩,⟨⟨(R u43 Z503 43),(R (R Z4749 u60 60) u78 78),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R u121 Z1265 121),Z5391,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2042,(R Z5858 u60 60),Z2042,Z2042⟩,⟨(R (R (R (R Z3235 u47 47) u61 61) u64 64) u191 191),Z7539,(R (R (R (R Z3235 u47 47) u61 61) u64 64) u191 191),(R (R (R (R Z3235 u47 47) u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z710 7),Z4851,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u94 Z1476 94),(R Z5492 u60 60),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u44 Z2255 44),Z6832,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z772,Z4888,Z772,Z772⟩,⟨Z1563,Z5522,Z1563,Z1563⟩,⟨(R u111 Z2443 111),Z6890,(R u111 Z2443 111),(R u111 Z2443 111)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4251,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z947 84),(R Z5030 u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1757,(R Z5647 u96 96),Z1757,Z1757⟩,⟨(R u116 Z2700 116),Z7060,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 Z370 71),Z4563,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1137 7),Z5303,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1920,(R Z5772 u60 60),Z1920,Z1920⟩,⟨Z2878,Z7325,Z2878,Z2878⟩⟩,⟨⟨(R u44 Z561 44),Z4794,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1341,(R Z5415 u60 60),Z1341,Z1341⟩,⟨Z2071,Z6724,Z2071,Z2071⟩,⟨Z3372,(R Z7647 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z810 u78 78) u96 96),(R Z4925 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R Z1602 u96 96),(R Z5564 u60 60),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u57 Z2516 57),Z6918,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z292,(R Z4362 u60 60),Z292,Z292⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5054 u60 60) u78 78),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R Z1813 u107 107),Z5668,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2735,(R Z7118 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u65 Z431 65),Z4683,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1174 71),(R Z5342 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1963,Z5820,Z1963,Z1963⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7416,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z599,(R Z4813 u96 96),Z599,Z599⟩,⟨Z1385,(R (R Z5441 u60 60) u96 96),Z1385,Z1385⟩,⟨(R u57 (R u43 Z2097 43) 57),Z6755,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨Z3422,Z7713,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4030,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z869,(R Z4960 u78 78),Z869,Z869⟩,⟨(R u65 Z1698 65),(R Z5593 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z6941,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4439 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1056,(R Z5233 u60 60),Z1056,Z1056⟩,⟨Z1845,Z5695,Z1845,Z1845⟩,⟨Z2827,Z7193,Z2827,Z2827⟩⟩,⟨⟨Z480,(R Z4732 u60 60),Z480,Z480⟩,⟨(R u84 Z1221 84),Z5362,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u71 Z2013 71),Z5846,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3046 121),Z7469,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z651,(R Z4835 u96 96),Z651,Z651⟩,⟨(R u84 Z1435 84),Z5470,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6798,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3491,Z7771,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4113 u60 60) u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z903 84),(R Z4992 u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1730,(R Z5627 u96 96),Z1730,Z1730⟩,⟨(R u116 Z2645 116),Z7008,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4487,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5266 u60 60),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1885,Z5716,Z1885,Z1885⟩,⟨Z2858,(R Z7252 u28 28),Z2858,Z2858⟩⟩,⟨⟨Z525,Z4773,Z525,Z525⟩,⟨(R u121 Z1274 121),Z5396,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2046,(R Z5862 u60 60),Z2046,Z2046⟩,⟨(R u111 Z3257 111),(R Z7578 u28 28),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u7 Z722 7),Z4863,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1487,(R Z5497 u60 60),Z1487,Z1487⟩,⟨Z2313,(R Z6843 u28 28),Z2313,Z2313⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3689,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z778,(R Z4892 u60 60),Z778,Z778⟩,⟨Z1577,Z5528,Z1577,Z1577⟩,⟨(R u111 Z2451 111),Z6894,(R u111 Z2451 111),(R u111 Z2451 111)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4266,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z958,(R Z5035 u78 78),Z958,Z958⟩,⟨Z1761,Z5653,Z1761,Z1761⟩,⟨(R u116 Z2704 116),Z7069,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4584 u60 60),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1145 7),Z5311,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1924,Z5779,Z1924,Z1924⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7353 u28 28),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z577,Z4798,Z577,Z577⟩,⟨(R (R Z1363 u28 28) u155 155),Z5423,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2075,Z6732,Z2075,Z2075⟩,⟨Z3378,Z7659,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3931,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),(R Z4940 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5574,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2535 121),Z6923,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R Z297 u78 78),Z4376,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5201,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z1817 u107 107),Z5681,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7132 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z452,Z4699,Z452,Z452⟩,⟨Z1184,(R Z5347 u96 96),Z1184,Z1184⟩,⟨(R (R Z1975 u110 110) u118 118),Z5827,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u121 Z2961 121),Z7437,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z615,Z4818,Z615,Z615⟩,⟨Z1389,Z5448,Z1389,Z1389⟩,⟨(R u121 Z2117 121),Z6764,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3441,(R Z7740 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4046,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z882,(R Z4967 u78 78),Z882,Z882⟩,⟨(R u65 Z1704 65),(R Z5598 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2596,Z6964,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z326 71),(R Z4456 u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1067,(R Z5239 u96 96),Z1067,Z1067⟩,⟨Z1851,Z5699,Z1851,Z1851⟩,⟨Z2833,Z7204,Z2833,Z2833⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4738 u78 78) u96 96),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1235,Z5375,Z1235,Z1235⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z5850 u60 60),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u121 Z3059 121),(R Z7522 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z663,Z4841,Z663,Z663⟩,⟨Z1447,Z5482,Z1447,Z1447⟩,⟨(R (R (R u43 Z2215 43) u47 47) u171 171),Z6810,(R (R (R u43 Z2215 43) u47 47) u171 171),(R (R (R u43 Z2215 43) u47 47) u171 171)⟩,⟨Z3500,Z7790,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z163,Z4190,Z163,Z163⟩,⟨Z909,(R Z4997 u78 78),Z909,Z909⟩,⟨Z1739,(R Z5632 u96 96),Z1739,Z1739⟩,⟨Z2651,Z7038,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z342 7),Z4491,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u94 Z1104 94),(R Z5275 u60 60),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z1897,Z5739,Z1897,Z1897⟩,⟨Z2863,Z7273,Z2863,Z2863⟩⟩,⟨⟨(R Z543 u107 107),Z4779,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u121 Z1280 121),(R Z5401 u60 60),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2054,(R Z5869 u60 60),Z2054,Z2054⟩,⟨Z3319,(R Z7590 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),Z4867,(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5502,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6851,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3694,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z783,Z4897,Z783,Z783⟩,⟨Z1591,Z5532,Z1591,Z1591⟩,⟨(R u44 Z2472 44),Z6901,(R u44 Z2472 44),(R u44 Z2472 44)⟩⟩,⟨⟨Z247,Z4303,Z247,Z247⟩,⟨(R u84 Z999 84),(R Z5039 u78 78),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1765,Z5658,Z1765,Z1765⟩,⟨(R u116 (R u84 Z2708 84) 116),Z7073,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4643 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1158 71),Z5320,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1937,Z5783,Z1937,Z1937⟩,⟨Z2914,Z7362,Z2914,Z2914⟩⟩,⟨⟨Z584,Z4805,Z584,Z584⟩,⟨Z1372,(R Z5429 u60 60),Z1372,Z1372⟩,⟨Z2079,Z6740,Z2079,Z2079⟩,⟨Z3385,(R Z7689 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3984,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z847 65),(R Z4948 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1659,Z5580,Z1659,Z1659⟩,⟨(R u121 Z2544 121),Z6927,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4408,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1032,Z5210,Z1032,Z1032⟩,⟨Z1822,(R Z5685 u60 60),Z1822,Z1822⟩,⟨Z2764,Z7158,Z2764,Z2764⟩⟩,⟨⟨Z459,(R Z4704 u60 60),Z459,Z459⟩,⟨Z1202,Z5353,Z1202,Z1202⟩,⟨(R u7 Z1984 7),(R Z5835 u60 60),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3018,(R Z7445 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z625,Z4823,Z625,Z625⟩,⟨Z1393,(R Z5452 u60 60),Z1393,Z1393⟩,⟨(R Z2131 u107 107),Z6782,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3447,(R Z7747 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4071 u78 78) u96 96),Z87,Z87⟩,⟨(R Z887 u20 20),(R (R Z4979 u78 78) u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1715,(R Z5611 u96 96),Z1715,Z1715⟩,⟨Z2632,Z6985,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4464 u60 60) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1074,Z5248,Z1074,Z1074⟩,⟨(R u116 Z1860 116),(R Z5703 u60 60),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2849,Z7220,Z2849,Z2849⟩⟩,⟨⟨(R Z491 u78 78),(R Z4745 u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u57 Z1245 57),Z5379,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2032,Z5854,Z2032,Z2032⟩,⟨Z3211,(R Z7530 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4845,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5487,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u44 (R u43 Z2247 43) 44),Z6821,(R u44 (R u43 Z2247 43) 44),(R u44 (R u43 Z2247 43) 44)⟩,⟨Z3506,Z7818,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4203 u96 96),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z932,(R Z5001 u78 78),Z932,Z932⟩,⟨Z1746,(R (R Z5636 u60 60) u96 96),Z1746,Z1746⟩,⟨Z2657,Z7046,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z362 71),Z4502,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u94 Z1110 94),Z5287,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1902,(R Z5748 u60 60),Z1902,Z1902⟩,⟨Z2868,Z7295,Z2868,Z2868⟩⟩,⟨⟨Z547,Z4784,Z547,Z547⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5407,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2059,Z6714,Z2059,Z2059⟩,⟨Z3327,Z7597,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z748 71),Z4880,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1554,(R Z5508 u60 60),Z1554,Z1554⟩,⟨Z2339,Z6864,Z2339,Z2339⟩,Z3632⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42209 ok42209)
