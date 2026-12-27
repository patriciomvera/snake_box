import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s25593 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 837764092583575580) (lf 57349) (lf 57349)) (node (lf 35737416605713) (lf 139650862661696) (lf 35737416605713) (lf 35737416605713)) (node (lf 6107619411) (lf 8191048004439824875540) (lf 6107619411) (lf 6107619411)) (lf 3227907)) (node (node (lf 5435957257) (lf 15301640220) (lf 5435957257) (lf 5435957257)) (node (lf 135802505322663) (lf 8486529214475047567450) (lf 135802505322663) (lf 135802505322663)) (node (lf 12913153249393756520526) (lf 7010483408616565243930) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3391803)) (node (node (lf 1279038238836817932) (lf 12080185396) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356162593) (lf 891800691847462920) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805726957799) (lf 999913478834339920) (lf 135805726957799) (lf 135805726957799)) (lf 3342703)) (node (node (lf 12282290339) (lf 8486529194683838267446) (lf 12282290339) (lf 12282290339)) (node (lf 44535120453701) (lf 6125012663782550487052) (lf 44535120453701) (lf 44535120453701)) (lf 1108019663920054450) (lf 918834384642424843))) (node (node (node (lf 1597603) (lf 1116991671687872540) (lf 1597603) (lf 1597603)) (node (lf 12148170899) (lf 1144034160575987784) (lf 12148170899) (lf 12148170899)) (node (lf 14832804037) (lf 6494001592850987663380) (lf 14832804037) (lf 14832804037)) (lf 3211535)) (node (node (lf 7748434236364146507923) (lf 837764093523214380) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622837) (lf 1103463281961631756) (lf 16711622837) (lf 16711622837)) (node (lf 15101321425) (lf 909828290536620064) (lf 15101321425) (lf 15101321425)) (lf 3359043)) (node (node (lf 35736342732817) (lf 123157382692916) (lf 35736342732817) (lf 35736342732817)) (node (lf 9445602264933595545760) (lf 107764488110088) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9076870067985174806694) (lf 8560181070686570725444) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3416479)) (node (node (lf 1044936280432230564) (lf 8486367067296275890234) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 99739700883462732043010058) (lf 7010501415318493364236) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 17114800375) (lf 1116994970222805003))) (node (node (node (lf 882795696851353733) (lf 1116994970222805020) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 103915996995749) (lf 119860458373196) (lf 103915996995749) (lf 103915996995749)) (node (lf 2031840) (lf 8560172037099036901396) (lf 2031840) (lf 2031840)) (lf 3375389)) (node (node (lf 1237015) (lf 9150503889449974857772) (lf 1237015) (lf 1237015)) (node (lf 855787295844155546) (lf 747678904554258440) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1892579) (lf 828755801064947750) (lf 1892579) (lf 1892579)) (lf 3375445)) (node (node (lf 12013854883) (lf 102266795671606) (lf 12013854883) (lf 12013854883)) (node (lf 15235342531) (lf 909835981346619400) (lf 15235342531) (lf 15235342531)) (lf 15973761194) (lf 119852807454731)) (node (node (lf 26941055131685) (lf 1116994970223034426) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 855785093665898508) (lf 114912724082829) (lf 114912724082829)) (lf 16712016057) (lf 1117004865827602443))) (node (node (node (lf 81000833945388945089052676) (lf 981901273039798300) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11437512784544503578646) (lf 136353669906516) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999920078253801626) (lf 8560081966206000955414) (lf 999920078253801626) (lf 999920078253801626)) (lf 3195179)) (node (node (lf 10404368996933625331722) (lf 100067638165556) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 69823216705591) (lf 909809593067159560) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108474179749) (lf 999900284157935664) (lf 128108474179749) (lf 128108474179749)) (lf 3162463)) (node (node (lf 125905692565667) (lf 112162400469046) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182341) (lf 7010429357724455305228) (lf 125908377182341) (lf 125908377182341)) (lf 974931) (lf 1116987273641295883)) (node (node (lf 103915460010125) (lf 116561118134336) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989319) (lf 828744804740546580) (lf 6375989319) (lf 6375989319)) (lf 140203773386943) (lf 1117012562409111563)))) (node (node (node (node (lf 548869) (lf 954857684640038940) (lf 548869) (lf 548869)) (node (lf 1369129474381430800) (lf 1026932871938015304) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14698569923) (lf 828750302298767380) (lf 14698569923) (lf 14698569923)) (lf 3514795)) (node (node (lf 1204243) (lf 17046683676) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 139652607492186) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140202833862875) (lf 828753601236353050) (lf 140202833862875) (lf 140202833862875)) (lf 3211583)) (node (node (lf 1564833) (lf 9150539922645040398388) (lf 1564833) (lf 1564833)) (node (lf 175926222913568) (lf 792723697592205320) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407143526599) (lf 1071984267011932264) (lf 131407143526599) (lf 131407143526599)) (lf 3424627)) (node (node (lf 126456052375714) (lf 9150620988537844842550) (lf 126456052375714) (lf 126456052375714)) (node (lf 44535120453641) (lf 7231817308207136849932) (lf 44535120453641) (lf 44535120453641)) (lf 2007221) (lf 1008906378532012043))) (node (node (node (lf 2483101701) (lf 100060390408220) (lf 2483101701) (lf 2483101701)) (node (lf 12550824099) (lf 15301640264) (lf 12550824099) (lf 12550824099)) (node (lf 9003002017000365523092) (lf 7453250299084138692628) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326223)) (node (node (lf 1946329093) (lf 9371783753541599313964) (lf 1946329093) (lf 1946329093)) (node (lf 34638576050203) (lf 693631310173929480) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305041) (lf 1071957877122252832) (lf 15101305041) (lf 15101305041)) (lf 3227975)) (node (node (lf 10625756967207516209168) (lf 9371972909123995729972) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1597507) (lf 122058139484168) (lf 1597507) (lf 1597507)) (node (lf 66527500755017) (lf 8191291226307494019142) (lf 66527500755017) (lf 66527500755017)) (lf 3441023)) (node (node (lf 127555698294948) (lf 918836583665827898) (lf 127555698294948) (lf 127555698294948)) (node (lf 14698520779) (lf 8191093036038052151308) (lf 14698520779) (lf 14698520779)) (lf 17114783927) (lf 105558888153099))) (node (node (node (lf 581639) (lf 954868679756480540) (lf 581639) (lf 581639)) (node (lf 103916265447573) (lf 9371972922318135263308) (lf 103916265447573) (lf 103916265447573)) (node (lf 1558297154224275530) (lf 6051225692985136201750) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3522845)) (node (node (lf 12282159251) (lf 9150566939844758159404) (lf 12282159251) (lf 12282159251)) (node (lf 12685107381) (lf 855765297221763080) (lf 12685107381) (lf 12685107381)) (node (lf 1859747) (lf 909828290939273254) (lf 1859747) (lf 1859747)) (lf 3490133)) (node (node (lf 8338730055520019054755) (lf 864791189785149494) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 46734143692867) (lf 999910174259494920) (lf 46734143692867) (lf 46734143692867)) (lf 827469) (lf 136347495137291)) (node (node (lf 3288703013) (lf 9371954898024021098554) (lf 3288703013) (lf 3288703013)) (node (lf 990906280989769924) (lf 936849886958714892) (lf 990906280989769924) (lf 990906280989769924)) (lf 1810621) (lf 1117009263874179083))) (node (node (node (lf 13691363460) (lf 123151745466396) (lf 13691363460) (lf 13691363460)) (node (lf 101717107957927) (lf 1144034160575987798) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853197) (lf 936849887629803542) (lf 14832853197) (lf 14832853197)) (lf 3375413)) (node (node (lf 14698111123) (lf 7822257255745224917044) (lf 14698111123) (lf 14698111123)) (node (lf 106115691405495) (lf 720660604922314760) (lf 106115691405495) (lf 106115691405495)) (node (lf 1099005867796758692) (lf 936853188446388286) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3342687)) (node (node (lf 12148056197) (lf 9150539923744552026166) (lf 12148056197) (lf 12148056197)) (node (lf 1026937276495052932) (lf 7674512144379207122956) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 679987) (lf 98960878764043)) (node (node (lf 846771849111306380) (lf 1116998268757917760) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750395977) (lf 8191029990041315360788) (lf 53331750395977) (lf 53331750395977)) (lf 1153061708313116862) (lf 1117015860944044043)))) (node (node (node (node (lf 548875) (lf 11543085084) (lf 548875) (lf 548875)) (node (lf 3691421747) (lf 14227767368) (lf 3691421747) (lf 3691421747)) (node (lf 186922681647172) (lf 7674566191972782178324) (lf 186922681647172) (lf 186922681647172)) (lf 3211529)) (node (node (lf 10134659219) (lf 6863008545114027376684) (lf 10134659219) (lf 10134659219)) (node (lf 106115288719541) (lf 139653010145376) (lf 106115288719541) (lf 106115288719541)) (node (lf 139653010940122) (lf 1044936278955327514) (lf 139653010940122) (lf 139653010940122)) (lf 3326271)) (node (node (lf 1826971) (lf 1026919677798563892) (lf 1826971) (lf 1826971)) (node (lf 141300197744817) (lf 101166210138120) (lf 141300197744817) (lf 141300197744817)) (node (lf 135805726941351) (lf 8560172060188781084734) (lf 135805726941351) (lf 135805726941351)) (lf 3408249)) (node (node (lf 12416589991) (lf 9372062982216054931510) (lf 12416589991) (lf 12416589991)) (node (lf 57729259970569) (lf 8191048000041778364428) (lf 57729259970569) (lf 57729259970569)) (lf 8121147479) (lf 864793387331960843))) (node (node (node (lf 4630618117) (lf 12214255644) (lf 4630618117) (lf 4630618117)) (node (lf 29140480991253) (lf 16643981384) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104422856248672278) (lf 909828289731313684) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3490073)) (node (node (lf 46732801187861) (lf 8265006130714777223212) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414162721943142426) (lf 765688905285599240) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 17248821409) (lf 7674737335355692335136) (lf 17248821409) (lf 17248821409)) (lf 3424585)) (node (node (lf 2617548835) (lf 9372062981116543303732) (lf 2617548835) (lf 2617548835)) (node (lf 5033746499) (lf 891817184522125320) (lf 5033746499) (lf 5033746499)) (node (lf 16712016103) (lf 8781695123058330501190) (lf 16712016103) (lf 16712016103)) (lf 98959536390155)) (node (node (lf 10994466657705893576714) (lf 112162668904506) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535388921925) (lf 7305658327697637818380) (lf 44535388921925) (lf 44535388921925)) (lf 206716307161192) (lf 12885426183))) (node (node (node (lf 106507) (lf 1144019866924613660) (lf 106507) (lf 106507)) (node (lf 9002857885867424759956) (lf 981901273039814740) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12765570287405265141786) (lf 8560009908611962896406) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3178789)) (node (node (lf 2214780937) (lf 126455380754476) (lf 2214780937) (lf 2214780937)) (node (lf 12685058221) (lf 936830091722391560) (lf 12685058221) (lf 12685058221)) (node (lf 7047258181) (lf 1071957877524906022) (lf 7047258181) (lf 7047258181)) (lf 3424599)) (node (node (lf 55528894275589) (lf 8486367065097252634678) (lf 55528894275589) (lf 55528894275589)) (node (lf 55531042086981) (lf 1071984262045827080) (lf 55531042086981) (lf 55531042086981)) (lf 69826438291535) (lf 837764092583575563)) (node (node (lf 103915728511147) (lf 9371981919621785370682) (lf 103915728511147) (lf 103915728511147)) (node (lf 990906280989720716) (lf 8560181039900245147660) (lf 990906280989720716) (lf 990906280989720716)) (lf 1720444884563640414) (lf 125351037157387))) (node (node (node (lf 647215) (lf 139646433148956) (lf 647215) (lf 647215)) (node (lf 135802505339063) (lf 15301640278) (lf 135802505339063) (lf 135802505339063)) (node (lf 1826911) (lf 7674701301061115166742) (lf 1826911) (lf 1826911)) (lf 3506485)) (node (node (lf 18143888236565) (lf 9150422829054728552500) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200686117047) (lf 855768595756695560) (lf 140200686117047) (lf 140200686117047)) (node (lf 57731273252903) (lf 909834889216999492) (lf 57731273252903) (lf 57731273252903)) (lf 3514795)) (node (node (lf 125906229502117) (lf 12214517814) (lf 125906229502117) (lf 125906229502117)) (node (lf 98530627489893313900199942) (lf 5682272791614206427148) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2007251) (lf 981883680853491723)) (node (node (lf 4228259887) (lf 8412724209487914467392) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502292496) (lf 6272586620770541846548) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 17249067201) (lf 1144039658134208523)))) (node (node (node (node (lf 1335429) (lf 864790088797028380) (lf 1335429) (lf 1335429)) (node (lf 3959873587) (lf 136347495612488) (lf 3959873587) (lf 3959873587)) (node (lf 186922681532436) (lf 7010501419716539875348) (lf 186922681532436) (lf 186922681532436)) (lf 3195149)) (node (node (lf 10403111059) (lf 100067101294636) (lf 10403111059) (lf 10403111059)) (node (lf 136902151184567) (lf 136354877866086) (lf 136902151184567) (lf 136902151184567)) (node (lf 193520556818464) (lf 828759099197227040) (lf 193520556818464) (lf 193520556818464)) (lf 3440961)) (node (node (lf 999903581619568790) (lf 1144013269855027252) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 141300197695665) (lf 909820588183601160) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870068535266394278) (lf 8191291221909447508030) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506553)) (node (node (lf 15637815461) (lf 864793388808405050) (lf 15637815461) (lf 15637815461)) (node (lf 12101532530700077023240) (lf 7010483400919983849484) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 8523800631) (lf 102260353220619))) (node (node (node (lf 13221601413) (lf 918836583665713180) (lf 13221601413) (lf 13221601413)) (node (lf 169328347742228) (lf 9150539935839179931724) (lf 169328347742228) (lf 169328347742228)) (node (lf 16644833492) (lf 1071957876316946452) (lf 16644833492) (lf 16644833492)) (lf 3244315)) (node (node (lf 116558232961156) (lf 94563771940908) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015911276715) (lf 675621309442588680) (lf 105015911276715) (lf 105015911276715)) (node (lf 15504023779) (lf 7453250307880231714852) (lf 15504023779) (lf 15504023779)) (lf 3260747)) (node (node (lf 11476967587) (lf 8043618185729653817398) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 891820483057057800) (lf 14161584323) (lf 14161584323)) (node (lf 16040878251) (lf 8781695136252470034526) (lf 16040878251) (lf 16040878251)) (lf 4832067595)) (node (node (lf 12550774955) (lf 9150539925943575281722) (lf 12550774955) (lf 12550774955)) (node (lf 44535388872717) (lf 828755799320117260) (lf 44535388872717) (lf 44535388872717)) (lf 16712130793) (lf 1008918473160097803))) (node (node (node (lf 1155085) (lf 589852) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 119860995244116) (lf 1499191) (lf 1499191)) (node (lf 122610245001371) (lf 8560027923010472411158) (lf 122610245001371) (lf 122610245001371)) (lf 3211559)) (node (node (lf 153933775536136) (lf 7822239241346715402292) (lf 153933775536136) (lf 153933775536136)) (node (lf 35738356244527) (lf 792716001010696200) (lf 35738356244527) (lf 35738356244527)) (node (lf 13134550210374361710628) (lf 936849888971980842) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3391835)) (node (node (lf 11611185315) (lf 12214403126) (lf 11611185315) (lf 11611185315)) (node (lf 125908377182403) (lf 6051198665889813790732) (lf 125908377182403) (lf 125908377182403)) (lf 13503584176538181550126) (lf 981879282806915083)) (node (node (lf 103915460059277) (lf 12885491776) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449747535) (lf 5682272796012252938260) (lf 7449747535) (lf 7449747535)) (lf 141304358953183) (lf 1008926169741606923))) (node (node (node (lf 3288473613) (lf 1026943867054456860) (lf 3288473613) (lf 3288473613)) (node (lf 105015642841255) (lf 1144040757645852758) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825498701911) (lf 8781541974282720559126) (lf 69825498701911) (lf 69825498701911)) (lf 3424567)) (node (node (lf 10477894764999764770828) (lf 8412580087702768582708) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 17114325179) (lf 1044919782924828680) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563847118798918) (lf 936857586492899398) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457383)) (node (node (lf 56628540137507) (lf 8412697182392592056374) (lf 56628540137507) (lf 56628540137507)) (node (lf 15436669122) (lf 7305586270103599759372) (lf 15436669122) (lf 15436669122)) (lf 2023603) (lf 1116991671687872523)) (node (node (lf 4228243495) (lf 9371972915721065496640) (lf 4228243495) (lf 4228243495)) (node (lf 1835217) (lf 7231817312605183361044) (lf 1835217) (lf 1835217)) (lf 1157564758855778496) (lf 17046683659))))) (node (node (node (node (node (lf 90117) (lf 864785690750451740) (lf 90117) (lf 90117)) (node (lf 11215908654132681342992) (lf 9372062987713613070400) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698586323) (lf 8559982885914686996500) (lf 14698586323) (lf 14698586323)) (lf 3285391)) (node (node (lf 3288604689) (lf 1144039658134208540) (lf 3288604689) (lf 3288604689)) (node (lf 135801968320663) (lf 125358956118106) (lf 135801968320663) (lf 135801968320663)) (node (lf 12913288357932669026382) (lf 7231844337501482516506) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3440955)) (node (node (lf 1279039888305586188) (lf 112162266251316) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 175926223028272) (lf 936836688792256520) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407277777095) (lf 1044949475108126800) (lf 131407277777095) (lf 131407277777095)) (lf 3482023)) (node (node (lf 15503515811) (lf 125356540198966) (lf 15503515811) (lf 15503515811)) (node (lf 57729259987013) (lf 6272586616372495335436) (lf 57729259987013) (lf 57729259987013)) (lf 2040053) (lf 954863182198259723))) (node (node (node (lf 106663500726404) (lf 1144013269854748700) (lf 106663500726404) (lf 106663500726404)) (node (lf 12550856883) (lf 15033172040) (lf 12550856883) (lf 12550856883)) (node (lf 14832803989) (lf 828753600833699860) (lf 14832803989) (lf 14832803989)) (lf 3244303)) (node (node (lf 1220629) (lf 7527109346167288709164) (lf 1220629) (lf 1220629)) (node (lf 16711688377) (lf 134702523645972) (lf 16711688377) (lf 16711688377)) (node (lf 17248821471) (lf 936849888300892192) (lf 17248821471) (lf 17248821471)) (lf 3342661)) (node (node (lf 53330676293661) (lf 9371954894725486215220) (lf 53330676293661) (lf 53330676293661)) (node (lf 9445602264933595480224) (lf 108863999754248) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1908841) (lf 8191291225207982391364) (lf 1908841) (lf 1908841)) (lf 3359103)) (node (node (lf 127555161342116) (lf 105565599039546) (lf 127555161342116) (lf 127555161342116)) (node (lf 12175202411205714526218) (lf 7305649320498383061004) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 16712130791) (lf 1144016568389681163))) (node (node (node (lf 73735) (lf 1144016568389681180) (lf 73735) (lf 73735)) (node (lf 103915996995733) (lf 123158993305676) (lf 103915996995733) (lf 103915996995733)) (node (lf 16644833492) (lf 7674737328758622568468) (lf 16644833492) (lf 16644833492)) (lf 3391773)) (node (node (lf 5838659603) (lf 116559775957036) (lf 5838659603) (lf 5838659603)) (node (lf 846779546229620890) (lf 765693303332175880) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15504007363) (lf 855785095410728998) (lf 15504007363) (lf 15504007363)) (lf 3391829)) (node (node (lf 15235080355) (lf 9150422830154240180278) (lf 15235080355) (lf 15235080355)) (node (lf 14161633475) (lf 936857579513495560) (lf 14161633475) (lf 14161633475)) (lf 15973564586) (lf 123151744991243)) (node (node (lf 26941055131661) (lf 1144016568389910586) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 882806691430170636) (lf 112713566560397) (lf 112713566560397)) (lf 9445854497302812360888) (lf 1144026463994478603))) (node (node (node (lf 81000834017446539126980612) (lf 1026937269984591900) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11437512780695877238806) (lf 139652204838996) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 990912328639266970) (lf 855785094336987158) (lf 990912328639266970) (lf 990912328639266970)) (lf 3178801)) (node (node (lf 10404369013426366930954) (lf 9150404814656219037748) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 69823216705583) (lf 936831191234035720) (lf 69823216705583) (lf 69823216705583)) (node (lf 1099005867797004484) (lf 7305766433879904206896) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3211615)) (node (node (lf 12148121765) (lf 9150503894947532996662) (lf 12148121765) (lf 12148121765)) (node (lf 1026937276964839618) (lf 7231790286609372577804) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 974899) (lf 819754091852234763)) (node (node (lf 846773498580123812) (lf 9371900858127027437632) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7449731143) (lf 7010438369321756573716) (lf 7449731143) (lf 7449731143)) (lf 1153061708850118878) (lf 1144034160575987723)))) (node (node (node (node (lf 286727) (lf 94563771711516) (lf 286727) (lf 286727)) (node (lf 12953460909) (lf 13690830920) (lf 12953460909) (lf 12953460909)) (node (lf 14698569875) (lf 7010483405318030360596) (lf 14698569875) (lf 14698569875)) (lf 3547567)) (node (node (lf 1812111379) (lf 810742495758942252) (lf 1812111379) (lf 1812111379)) (node (lf 9076626847213796245654) (lf 125359358771296) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321435) (lf 891813891624452122) (lf 15101321435) (lf 15101321435)) (lf 3244351)) (node (node (lf 1826977) (lf 9371900851529957670964) (lf 1826977) (lf 1826977)) (node (lf 106115691421881) (lf 101166075904008) (lf 106115691421881) (lf 106115691421881)) (node (lf 131407143526567) (lf 7305793463174249873470) (lf 131407143526567) (lf 131407143526567)) (lf 3539315)) (node (node (lf 11879637157) (lf 9371981917422762115126) (lf 11879637157) (lf 11879637157)) (node (lf 57729259986953) (lf 7305604284502109274124) (lf 57729259986953) (lf 57729259986953)) (lf 2023543) (lf 1026920777309929483))) (node (node (node (lf 4630585349) (lf 954863182198259740) (lf 4630585349) (lf 4630585349)) (node (lf 12550824083) (lf 1117018059967332424) (lf 12550824083) (lf 12550824083)) (node (lf 52232641470487) (lf 855785094202769428) (lf 52232641470487) (lf 52232641470487)) (lf 3227927)) (node (node (lf 3557007381) (lf 7527136367765052981292) (lf 3557007381) (lf 3557007381)) (node (lf 1414164371814629418) (lf 720652908340805640) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101304993) (lf 8560145022098342395936) (lf 15101304993) (lf 15101304993)) (lf 3260743)) (node (node (lf 15101075617) (lf 126455917625396) (lf 15101075617) (lf 15101075617)) (node (lf 4765294659) (lf 127555697704968) (lf 4765294659) (lf 4765294659)) (node (lf 66527500738633) (lf 8560226107782356140102) (lf 66527500738633) (lf 66527500738633)) (lf 3506559)) (node (node (lf 1400875) (lf 1008908577555415098) (lf 1400875) (lf 1400875)) (node (lf 14698504387) (lf 8781388846397831544844) (lf 14698504387) (lf 14698504387)) (lf 16577781943) (lf 981890277923356683))) (node (node (node (lf 4899020805) (lf 105558888153116) (lf 4899020805) (lf 4899020805)) (node (lf 101716973625493) (lf 126457528238156) (lf 101716973625493) (lf 101716973625493)) (node (lf 1558297154224275482) (lf 6493974572352735019030) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3178785)) (node (node (lf 12215050386) (lf 123156845821996) (lf 12215050386) (lf 12215050386)) (node (lf 12685107373) (lf 882786895388639240) (lf 12685107373) (lf 12685107373)) (node (lf 1876069) (lf 936849888703545382) (lf 1876069) (lf 1876069)) (lf 3539285)) (node (node (lf 1351717) (lf 8043645207327418089526) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 999913472794427400) (lf 46734412161093) (lf 46734412161093)) (lf 827437) (lf 139646432673803)) (node (node (lf 3288702989) (lf 125356808634426) (lf 3288702989) (lf 3288702989)) (node (lf 936861435992506508) (lf 999900281742016524) (lf 936861435992506508) (lf 936861435992506508)) (lf 140753864720572) (lf 1144030862041055243))) (node (node (node (lf 13691617421) (lf 125351037157404) (lf 13691617421) (lf 13691617421)) (node (lf 101717107957911) (lf 15033172054) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305045) (lf 999900282413105174) (lf 15101305045) (lf 15101305045)) (lf 3391797)) (node (node (lf 14698373275) (lf 8043618184630142189620) (lf 14698373275) (lf 14698373275)) (node (lf 12953575611) (lf 738675003700232200) (lf 12953575611) (lf 12953575611)) (node (lf 1892455) (lf 999903583229689918) (lf 1892455) (lf 1892455)) (lf 3408225)) (node (node (lf 15369412773) (lf 9371900852629469298742) (lf 15369412773) (lf 15369412773)) (node (lf 1026937276964839556) (lf 8191020978444014092300) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1666396739890462770) (lf 918833285130780683)) (node (node (lf 846773498580074636) (lf 1144019866924793920) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 53331750363153) (lf 8559964871516177481748) (lf 53331750363153) (lf 53331750363153)) (lf 1148553160883421374) (lf 1144037459110920203)))) (node (node (node (node (lf 548899) (lf 1116987273641295900) (lf 548899) (lf 548899)) (node (lf 3959857203) (lf 119852807929928) (lf 3959857203) (lf 3959857203)) (node (lf 186922681647124) (lf 8560009907512451268628) (lf 186922681647124) (lf 186922681647124)) (lf 3227913)) (node (node (lf 10403094675) (lf 7084369473998944649260) (lf 10403094675) (lf 10403094675)) (node (lf 12416639157) (lf 126459138850916) (lf 12416639157) (lf 12416639157)) (node (lf 1843297) (lf 828752502127362080) (lf 1843297) (lf 1843297)) (lf 3350935)) (node (node (lf 1564823) (lf 1035926877187522612) (lf 1564823) (lf 1564823)) (node (lf 106115557171377) (lf 1044926379994693640) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143297191) (lf 7674737351848366751806) (lf 131407143297191) (lf 131407143297191)) (lf 3424633)) (node (node (lf 15637815463) (lf 864793387868880954) (lf 15637815463) (lf 15637815463)) (node (lf 57729796874249) (lf 8781343810401557757964) (lf 57729796874249) (lf 57729796874249)) (lf 8121147447) (lf 102259413696523))) (node (node (node (lf 2483200005) (lf 1116992771199516700) (lf 2483200005) (lf 2483200005)) (node (lf 169328347856932) (lf 17046683720) (lf 169328347856932) (lf 169328347856932)) (node (lf 12618104419007622332438) (lf 936849887495585812) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3522841)) (node (node (lf 117110136283283) (lf 105564659515436) (lf 117110136283283) (lf 117110136283283)) (node (lf 11584834533905444192282) (lf 792710503452475400) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9445746397716005126304) (lf 8560181050895361425440) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3457353)) (node (node (lf 2885984291) (lf 837769591081353270) (lf 2885984291) (lf 2885984291)) (node (lf 97322144410151951708749891) (lf 936853181466918920) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 16712016101) (lf 8560226109981379395658) (lf 16712016101) (lf 16712016101)) (lf 100059182235659)) (node (node (lf 10994520702001000833034) (lf 9150503897146556252218) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 5436448843) (lf 7453232280287582666764) (lf 5436448843) (lf 5436448843)) (lf 206716307161192) (lf 12885426187))) (node (node (node (lf 221195) (lf 112155286896668) (lf 221195) (lf 221195)) (node (lf 9002839869819446395028) (lf 1035944469373567060) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610379350219) (lf 6272631657866327261206) (lf 122610379350219) (lf 122610379350219)) (lf 3195173)) (node (node (lf 2214764553) (lf 136350985551916) (lf 2214764553) (lf 2214764553)) (node (lf 864795044787683500) (lf 999880487445102600) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 7047258149) (lf 828759099868315690) (lf 7047258149) (lf 7047258149)) (lf 3473751)) (node (node (lf 10773348923200854310916) (lf 105565330604086) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926090784102505085681668) (lf 5534689831825006821388) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 69826438291503) (lf 918828887084204043)) (node (node (lf 97318390292621) (lf 136351925076026) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 8781541968785162420236) (lf 5436465227) (lf 5436465227)) (lf 1720444884563640382) (lf 704523))) (node (node (node (lf 9961593105863934033926) (lf 1008926169741606940) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 101717107859607) (lf 1144039658134208598) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690034775) (lf 8560145016600784257046) (lf 53332690034775) (lf 53332690034775)) (lf 3522869)) (node (node (lf 18143888236557) (lf 864790089333997620) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114341567) (lf 891797393312530440) (lf 17114341567) (lf 17114341567)) (node (lf 61029808365607) (lf 936856486981271620) (lf 61029808365607) (lf 61029808365607)) (lf 3539297)) (node (node (lf 125905692565637) (lf 1116992771199778870) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217785703672605851654) (lf 6051207673089068548108) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2007219) (lf 1026919677798285323)) (node (node (lf 7449485359) (lf 123158187999296) (lf 7449485359) (lf 7449485359)) (node (lf 15034097868) (lf 6493947549655459119124) (lf 15034097868) (lf 15034097868)) (lf 17249018081) (lf 15435874311)))) (node (node (node (node (lf 1597573) (lf 918833285130780700) (lf 1597573) (lf 1597573)) (node (lf 12282405043) (lf 139646433149000) (lf 12282405043) (lf 12282405043)) (node (lf 14295916741) (lf 7305649324896429572116) (lf 14295916741) (lf 14295916741)) (lf 3244301)) (node (node (lf 12013723795) (lf 9150404810258172526636) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 139653412798566) (lf 16711622839) (lf 16711622839)) (node (lf 193520556703776) (lf 855785095008075808) (lf 193520556703776) (lf 193520556703776)) (lf 3506497)) (node (node (lf 1318945) (lf 8265123228703135580212) (lf 1318945) (lf 1318945)) (node (lf 141300197630113) (lf 999892582073188360) (lf 141300197630113) (lf 141300197630113)) (node (lf 8781695141208057757862) (lf 8560226103384309628990) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3539321)) (node (node (lf 15637880997) (lf 8043645209526441345082) (lf 15637880997) (lf 15637880997)) (node (lf 12101532530700077006856) (lf 7231844329804901122060) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 7986798679) (lf 981886979388424203))) (node (node (node (lf 11074183301) (lf 981886979388424220) (lf 11074183301) (lf 11074183301)) (node (lf 103916265447603) (lf 981896874993303628) (lf 103916265447603) (lf 103916265447603)) (node (lf 1835220) (lf 7305766418486741418004) (lf 1835220) (lf 1835220)) (lf 3277083)) (node (node (lf 116560313360530) (lf 11543314476) (lf 116560313360530) (lf 116560313360530)) (node (lf 105015911211163) (lf 693635708220506120) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876195) (lf 855785095276511268) (lf 1876195) (lf 1876195)) (lf 3457357)) (node (node (lf 12013838499) (lf 8264979114614571089974) (lf 12013838499) (lf 12013838499)) (node (lf 15235326147) (lf 936856480001851400) (lf 15235326147) (lf 15235326147)) (lf 16040681643) (lf 112155286536203)) (node (node (lf 12550758563) (lf 9371900854828492554298) (lf 12550758563) (lf 12550758563)) (node (lf 5436448781) (lf 7305676342096147333132) (lf 5436448781) (lf 5436448781)) (lf 16712130745) (lf 1026932871938015243))) (node (node (node (lf 42333143965709) (lf 136347495497756) (lf 42333143965709) (lf 42333143965709)) (node (lf 34638307581975) (lf 123159530176596) (lf 34638307581975) (lf 34638307581975)) (node (lf 120410684874907) (lf 828753600967917590) (lf 120410684874907) (lf 120410684874907)) (lf 3227943)) (node (node (lf 1269787) (lf 8043600170231632674868) (lf 1269787) (lf 1269787)) (node (lf 69823350956091) (lf 101165136265224) (lf 69823350956091) (lf 69823350956091)) (node (lf 128108474425541) (lf 999900283755282474) (lf 128108474425541) (lf 128108474425541)) (lf 3440987)) (node (node (lf 12148056227) (lf 1116992771199664182) (lf 12148056227) (lf 12148056227)) (node (lf 125908377247941) (lf 6124985642184786214924) (lf 125908377247941) (lf 125908377247941)) (lf 17114718439) (lf 1008900880973791243)) (node (node (lf 103915728511141) (lf 1116998268757803072) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302214727) (lf 5903633724897170210836) (lf 5302214727) (lf 5302214727)) (lf 141304358953151) (lf 1026940568519524363))) (node (node (node (lf 5435957261) (lf 15033171996) (lf 5435957261) (lf 5435957261)) (node (lf 105015642841239) (lf 16643981398) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909938767) (lf 8560226081394077073430) (lf 52232909938767) (lf 52232909938767)) (lf 3473719)) (node (node (lf 10477894764999764770828) (lf 105565196386356) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 17114325175) (lf 792721498568917000) (lf 17114325175) (lf 17114325175)) (node (lf 108203214782563847118798886) (lf 999907981276201030) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539303)) (node (node (lf 10846928735012479320070) (lf 119858981978166) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15436669122) (lf 7674521151578461880332) (lf 15436669122) (lf 15436669122)) (lf 1859795) (lf 1144013269854748683)) (node (node (lf 7449468967) (lf 126456722931776) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 7305604288900155785236) (lf 1728595) (lf 1728595)) (lf 3162371) (lf 1144050653250650123))))) (node (node (node (node (node (lf 155653) (lf 94562832187420) (lf 155653) (lf 155653)) (node (lf 1369121227842879504) (lf 112155958018120) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14295916739) (lf 6051252713483388846100) (lf 14295916739) (lf 14295916739)) (lf 3318163)) (node (node (lf 5436088337) (lf 15435874332) (lf 5436088337) (lf 5436088337)) (node (lf 7010591510958326464662) (lf 126458467762266) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12913288357932668993614) (lf 7305631313796454940698) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3506491)) (node (node (lf 1319067) (lf 8412670159695316156468) (lf 1319067) (lf 1319067)) (node (lf 175926223028256) (lf 1044923081459761160) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407277777063) (lf 1044957171689521246) (lf 131407277777063) (lf 131407277777063)) (lf 3359091)) (node (node (lf 15503646887) (lf 9371972910223507357750) (lf 15503646887) (lf 15503646887)) (node (lf 40136939708425) (lf 828747003226963980) (lf 40136939708425) (lf 40136939708425)) (lf 2007269) (lf 100061329932299))) (node (node (node (lf 1089541) (lf 837769590141796380) (lf 1089541) (lf 1089541)) (node (lf 12282388643) (lf 1144037459110920264) (lf 12282388643) (lf 12282388643)) (node (lf 14295802005) (lf 6494019607249497178132) (lf 14295802005) (lf 14295802005)) (lf 3260687)) (node (node (lf 3556941843) (lf 102266124582956) (lf 3556941843) (lf 3556941843)) (node (lf 1116998273120780468) (lf 1103509461987557396) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101321377) (lf 999900283084193824) (lf 15101321377) (lf 15101321377)) (lf 3162439)) (node (node (lf 4362346513) (lf 125356405981236) (lf 4362346513) (lf 4362346513)) (node (lf 9445602264933327044768) (lf 111063023042568) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 66527500755045) (lf 8560226106682844512324) (lf 66527500755045) (lf 66527500755045)) (lf 3383707)) (node (node (lf 127555698213028) (lf 9150449853951027707962) (lf 127555698213028) (lf 127555698213028)) (node (lf 12175256455500754599946) (lf 7453223273088327909388) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16712130743) (lf 918839882200645643))) (node (node (node (lf 188423) (lf 105557948629020) (lf 188423) (lf 188423)) (node (lf 99517816152213) (lf 125358016593996) (lf 99517816152213) (lf 99517816152213)) (node (lf 1794139) (lf 8560181044298291658772) (lf 1794139) (lf 1794139)) (lf 3440925)) (node (node (lf 5838921751) (lf 11543429164) (lf 5838921751) (lf 5838921751)) (node (lf 855786745484361882) (lf 792714901499052040) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15504007331) (lf 882806693175001126) (lf 15504007331) (lf 15504007331)) (lf 3424597)) (node (node (lf 12013887651) (lf 864791188845625398) (lf 12013887651) (lf 12013887651)) (node (lf 8338874188302428700867) (lf 999907975236206600) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15168258218) (lf 125351036682251)) (node (node (lf 24741897609229) (lf 119859250413626) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 891813890684928012) (lf 114912724033677) (lf 114912724033677)) (lf 2105565) (lf 981901273039798283))) (node (node (node (lf 112711552835717) (lf 14227767324) (lf 112711552835717) (lf 112711552835717)) (node (lf 11437512784544503480342) (lf 9372062998708729348180) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101305051) (lf 882806692101259286) (lf 15101305051) (lf 15101305051)) (lf 3211569)) (node (node (lf 10404369013426299748362) (lf 9371765743541136310324) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 11732417495893935570990) (lf 999881586956746760) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 1099005867797004452) (lf 882809992917844030) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3277151)) (node (node (lf 11611185285) (lf 8043735279319965663286) (lf 11611185285) (lf 11611185285)) (node (lf 954875284410613892) (lf 7305577262904345001996) (lf 954875284410613892) (lf 954875284410613892)) (lf 811091) (lf 837768490630152203)) (node (node (lf 792728653582860428) (lf 1026926274868330560) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449862223) (lf 7305586274501646270484) (lf 7449862223) (lf 7449862223)) (lf 1153061708850118846) (lf 1026943867054456843)))) (node (node (node (node (lf 548871) (lf 1008900880973791260) (lf 548871) (lf 548871)) (node (lf 12886352044) (lf 1117004865827602504) (lf 12886352044) (lf 12886352044)) (node (lf 981901281160872082) (lf 7231844334202947633172) (lf 981901281160872082) (lf 981901281160872082)) (lf 3383707)) (node (node (lf 5570207763) (lf 7822230229749414133804) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651826838) (lf 126458870415456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17114603743) (lf 936849887898239002) (lf 17114603743) (lf 17114603743)) (lf 3277119)) (node (node (lf 1269911) (lf 981883680853770292) (lf 1269911) (lf 1269911)) (node (lf 106115691421873) (lf 855774093314916360) (lf 106115691421873) (lf 106115691421873)) (node (lf 127008828350631) (lf 7674728344649111994430) (lf 127008828350631) (lf 127008828350631)) (lf 3252619)) (node (node (lf 12416508069) (lf 136351656640566) (lf 12416508069) (lf 12416508069)) (node (lf 57729796874309) (lf 7453178237092054122508) (lf 57729796874309) (lf 57729796874309)) (lf 8523817079) (lf 12214255627))) (node (node (node (lf 1409392645) (lf 981884780365135900) (lf 1409392645) (lf 1409392645)) (node (lf 6863008549520194945170) (lf 1144039658134208584) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232641372183) (lf 882806691967041556) (lf 52232641372183) (lf 52232641372183)) (lf 3277079)) (node (node (lf 5704491029) (lf 864785692227010604) (lf 5704491029) (lf 5704491029)) (node (lf 1414164371814629402) (lf 738667307118723080) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 17248821457) (lf 7305793446681575456800) (lf 17248821457) (lf 17248821457)) (lf 3293511)) (node (node (lf 15033958561) (lf 136351522422836) (lf 15033958561) (lf 15033958561)) (node (lf 5033730115) (lf 130854232637448) (lf 5033730115) (lf 5033730115)) (node (lf 136904835916005) (lf 8560289158177139441734) (lf 136904835916005) (lf 136904835916005)) (lf 3539327)) (node (node (lf 25841543503907) (lf 12482838586) (lf 25841543503907) (lf 25841543503907)) (node (lf 119860459299010) (lf 6272640659568023879692) (lf 119860459299010) (lf 119860459299010)) (lf 1144050661371723958) (lf 1008911876090232843))) (node (node (node (lf 4899086345) (lf 1026926274868150300) (lf 4899086345) (lf 4899086345)) (node (lf 103915996881045) (lf 136353133035596) (lf 103915996881045) (lf 103915996881045)) (node (lf 1558297154224209946) (lf 828750302432985110) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3211553)) (node (node (lf 2214780949) (lf 125355869110316) (lf 2214780949) (lf 2214780949)) (node (lf 12953559221) (lf 891794094777597960) (lf 12953559221) (lf 12953559221)) (node (lf 6778806341) (lf 999900283486847014) (lf 6778806341) (lf 6778806341)) (lf 3359063)) (node (node (lf 55528894275619) (lf 8265006136212335362102) (lf 55528894275619) (lf 55528894275619)) (node (lf 55530505183301) (lf 1044949469739221000) (lf 55530505183301) (lf 55530505183301)) (lf 630829) (lf 810742494416699403)) (node (node (lf 3020201997) (lf 9371972912422530613306) (lf 3020201997) (lf 3020201997)) (node (lf 990906280989769868) (lf 1044936278015803404) (lf 990906280989769868) (lf 990906280989769868)) (lf 2089087) (lf 119852807929867))) (node (node (node (lf 112161729912964) (lf 704540) (lf 112161729912964) (lf 112161729912964)) (node (lf 105015777091751) (lf 1144037459110920278) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305037) (lf 1044936278686892054) (lf 15101305037) (lf 15101305037)) (lf 3424565)) (node (node (lf 120409073868947) (lf 8412553066105004310580) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200686117051) (lf 765696601867108360) (lf 140200686117051) (lf 140200686117051)) (node (lf 61029942616135) (lf 1044939579503476798) (lf 61029942616135) (lf 61029942616135)) (lf 3440993)) (node (node (lf 15369281669) (lf 981884780365398070) (lf 15369281669) (lf 15369281669)) (node (lf 47833655337027) (lf 8559955859918876213260) (lf 47833655337027) (lf 47833655337027)) (lf 2023669) (lf 954862082686615563)) (node (node (lf 3288719403) (lf 8412697187890150195264) (lf 3288719403) (lf 3288719403)) (node (lf 101553310987325458780586000) (lf 6051225691885624573972) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 17249067257) (lf 15301640203)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819754091852234780) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3557187619) (lf 123151745466440) (lf 3557187619) (lf 3557187619)) (node (lf 1531270608053633044) (lf 6125057704176870785044) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3326217)) (node (node (lf 12013707411) (lf 7527091331768779194412) (lf 12013707411) (lf 12013707411)) (node (lf 136901614297269) (lf 136354743648356) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332689952801) (lf 8560027928508030550048) (lf 53332689952801) (lf 53332689952801)) (lf 3375425)) (node (node (lf 1826967) (lf 12080300084) (lf 1826967) (lf 1826967)) (node (lf 106115557171361) (lf 792726996127137800) (lf 106115557171361) (lf 106115557171361)) (node (lf 135805189808295) (lf 8191246185913173721150) (lf 135805189808295) (lf 135805189808295)) (lf 3449251)) (node (node (lf 15637880999) (lf 7527136375461634375738) (lf 15637880999) (lf 15637880999)) (node (lf 12101532530700077023300) (lf 6051252709085342334988) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 8523800679) (lf 918836583665713163))) (node (node (node (lf 10000375941) (lf 1144014369366392860) (lf 10000375941) (lf 10000375941)) (node (lf 169328347856916) (lf 1144050653250650184) (lf 169328347856916) (lf 169328347856916)) (node (lf 12618104422856248573974) (lf 999900282278887444) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3162395)) (node (node (lf 117110136283269) (lf 9150449846254446313516) (lf 117110136283269) (lf 117110136283269)) (node (lf 105016045559979) (lf 101164465094664) (lf 105016045559979) (lf 105016045559979)) (node (lf 1859683) (lf 8560226086891635212320) (lf 1859683) (lf 1859683)) (lf 3162443)) (node (node (lf 2886000675) (lf 7822257256844736544822) (lf 2886000675) (lf 2886000675)) (node (lf 13356277955) (lf 999903577189629960) (lf 13356277955) (lf 13356277955)) (node (lf 136355080093924) (lf 8560289163674697580624) (lf 136355080093924) (lf 136355080093924)) (lf 102258473926667)) (node (node (lf 10994520702000933650442) (lf 9371864826031473524794) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535388921869) (lf 8560036924712169029644) (lf 44535388921869) (lf 44535388921869)) (lf 25233924214) (lf 1144019866924613643))) (node (node (node (lf 352267) (lf 5771952156) (lf 352267) (lf 352267)) (node (lf 9002857884217955877012) (lf 14227783764) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610379350171) (lf 6493992586751244533782) (lf 122610379350171) (lf 122610379350171)) (lf 3227941)) (node (node (lf 153933775552532) (lf 139649520484396) (lf 153933775552532) (lf 153933775552532)) (node (lf 1564735) (lf 1044916484389896200) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 855785095679164458) (lf 57731139018789) (lf 57731139018789)) (lf 3490135)) (node (node (lf 10773348927598900822020) (lf 9150449851752004452406) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111747289283) (lf 5682263784414951669772) (lf 117111747289283) (lf 117111747289283)) (lf 1648386740299874350) (lf 954857684640038923)) (node (node (lf 103915460059301) (lf 139650460008506) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465223) (lf 8560199054298754662412) (lf 5436465223) (lf 5436465223)) (lf 1720444884563509310) (lf 136347495612427))) (node (node (node (lf 1140957193) (lf 1035947767908483100) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669479) (lf 15435874390) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825498701915) (lf 8560172038198548529174) (lf 69825498701915) (lf 69825498701915)) (lf 3359031)) (node (node (lf 15944730714125) (lf 7527136372163099492404) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325111) (lf 909811792090447880) (lf 12819325111) (lf 12819325111)) (node (lf 56631493189671) (lf 999906881764573252) (lf 56631493189671) (lf 56631493189671)) (lf 3391845)) (node (node (lf 8412526040113556504708) (lf 1144014369366655030) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768159698950) (lf 6272568601973985820684) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2023651) (lf 12080021511)) (node (node (lf 3154468903) (lf 9371954901322555981888) (lf 3154468903) (lf 3154468903)) (node (lf 1712332) (lf 828747003763834900) (lf 1712332) (lf 1712332)) (lf 17249018049) (lf 15435874315)))) (node (node (node (node (lf 1335443) (lf 1026919677798285340) (lf 1335443) (lf 1335443)) (node (lf 12550840499) (lf 1008926169741606984) (lf 12550840499) (lf 12550840499)) (node (lf 14295916693) (lf 7674584206371291693076) (lf 14295916693) (lf 14295916693)) (lf 3326221)) (node (node (lf 14161207443) (lf 9371765739143089799212) (lf 14161207443) (lf 14161207443)) (node (lf 12953526453) (lf 9372063008604333998182) (lf 12953526453) (lf 12953526453)) (node (lf 15101321437) (lf 882806692772347936) (lf 15101321437) (lf 15101321437)) (lf 3522881)) (node (node (lf 4362346525) (lf 119858847760436) (lf 4362346525) (lf 4362346525)) (node (lf 7121298999747529801888) (lf 1044931877552914440) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9076843046387410583718) (lf 8560289153779092930622) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3187075)) (node (node (lf 15637881009) (lf 8265006138411358617658) (lf 15637881009) (lf 15637881009)) (node (lf 1663051) (lf 7305631306099873546252) (lf 1663051) (lf 1663051)) (lf 7986798647) (lf 1026922976333217803))) (node (node (node (lf 13221666949) (lf 1026922976333217820) (lf 13221666949) (lf 13221666949)) (node (lf 101716973740197) (lf 13690912844) (lf 101716973740197) (lf 101716973740197)) (node (lf 16644833492) (lf 8560145015501272629268) (lf 16644833492) (lf 16644833492)) (lf 3293467)) (node (node (lf 954862087049461892) (lf 1116987273641525292) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 855787295844221098) (lf 720657306387382280) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15369789635) (lf 999900283352629284) (lf 15369789635) (lf 15369789635)) (lf 3178833)) (node (node (lf 15235063971) (lf 8412553067204515938358) (lf 15235063971) (lf 15235063971)) (node (lf 13624729795) (lf 999906875724562440) (lf 13624729795) (lf 13624729795)) (lf 15235375275) (lf 116553869918219)) (node (node (lf 102266125508770) (lf 1026922976333447226) (lf 102266125508770) (lf 102266125508770)) (node (lf 12248998395249496195084) (lf 8560054939110678544396) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 17249018089) (lf 13690830855))) (node (node (node (lf 42334217805837) (lf 13690830876) (lf 42334217805837) (lf 42334217805837)) (node (lf 11437260579116744491030) (lf 125358553464916) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 999920078253867210) (lf 7305658333195195957270) (lf 999920078253867210) (lf 999920078253867210)) (lf 3309863)) (node (node (lf 50031738724379) (lf 8412535051706494795828) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956087) (lf 855766396733407240) (lf 69823350956087) (lf 69823350956087)) (node (lf 128108474425509) (lf 1044936280029069354) (lf 128108474425509) (lf 128108474425509)) (lf 3490139)) (node (node (lf 15369281699) (lf 1144014369366540342) (lf 15369281699) (lf 15369281699)) (node (lf 117111747289221) (lf 6493920523659648335884) (lf 117111747289221) (lf 117111747289221)) (lf 17047609574) (lf 1026915279751708683)) (node (node (lf 97318390243469) (lf 1144019866924679232) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 6051207677487115059220) (lf 6375989323) (lf 6375989323)) (lf 140204310388959) (lf 14630469639))) (node (node (node (lf 2214731785) (lf 1144037459110920220) (lf 2214731785) (lf 2214731785)) (node (lf 100617327796375) (lf 17046683734) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825364451415) (lf 6051252716781923729434) (lf 69825364451415) (lf 69825364451415)) (lf 3522871)) (node (node (lf 1279039888305635348) (lf 9371810779537410097204) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1144019871287689398) (lf 101165807435784) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 108203214755541699262988326) (lf 1044943977549987910) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3285391)) (node (node (lf 10847144907794593103878) (lf 123157516910646) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1884359) (lf 5903651734897633214476) (lf 1884359) (lf 1884359)) (lf 1859763) (lf 837769590141796363)) (node (node (lf 7449600047) (lf 9371981922920320254016) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 7453178241490100633620) (lf 5839167571) (lf 5839167571)) (lf 3187075) (lf 810742494416699420))))) (node (node (node (node (node (lf 286725) (lf 918828887084204060) (lf 286725) (lf 286725)) (node (lf 11215908654132681342992) (lf 981896874993221704) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916691) (lf 6493974571253223391252) (lf 14295916691) (lf 14295916691)) (lf 3449251)) (node (node (lf 5436219409) (lf 16643981340) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925158) (lf 136354072559706) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12913288357382577635406) (lf 828752501724708890) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3522875)) (node (node (lf 1319063) (lf 116560312827956) (lf 1319063) (lf 1319063)) (node (lf 1441187619047604256) (lf 765702099425329160) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 135805324288199) (lf 1071978769453793374) (lf 135805324288199) (lf 135805324288199)) (lf 3391859)) (node (node (lf 127005875298467) (lf 126456051843126) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729796874311) (lf 7010456379322219577356) (lf 57729796874311) (lf 57729796874311)) (lf 2007253) (lf 981884780365135883))) (node (node (node (lf 872488965) (lf 864791188308672540) (lf 872488965) (lf 872488965)) (node (lf 12282388627) (lf 1035953265466703944) (lf 12282388627) (lf 12282388627)) (node (lf 121510330671253) (lf 828755799856988180) (lf 121510330671253) (lf 121510330671253)) (lf 3293455)) (node (node (lf 29139004465171) (lf 9150422824656682041388) (lf 29139004465171) (lf 29139004465171)) (node (lf 1531963) (lf 666609712007053320) (lf 1531963) (lf 1531963)) (node (lf 123710025113761) (lf 1044936279357980704) (lf 123710025113761) (lf 123710025113761)) (lf 3211591)) (node (node (lf 6510092321) (lf 9150611980239078457396) (lf 6510092321) (lf 6510092321)) (node (lf 9445602263833815416992) (lf 114361557975048) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 57731273498697) (lf 8560289157077627813956) (lf 57731273498697) (lf 57731273498697)) (lf 3408255)) (node (node (lf 127555698294950) (lf 9371810782835944980538) (lf 127555698294950) (lf 127555698294950)) (node (lf 13758980291) (lf 7674584201973245181964) (lf 13758980291) (lf 13758980291)) (lf 17114783975) (lf 954868679756480523))) (node (node (node (lf 319495) (lf 918839882200645660) (lf 319495) (lf 319495)) (node (lf 103916265447589) (lf 9150611993433217990732) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232909840411) (lf 8560226080294565445652) (lf 52232909840411) (lf 52232909840411)) (lf 3490077)) (node (node (lf 10256777044238822162438) (lf 119858310889516) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953559227) (lf 101165002031112) (lf 12953559227) (lf 12953559227)) (node (lf 1859779) (lf 891813892429758502) (lf 1859779) (lf 1859779)) (lf 3473749)) (node (node (lf 15235113123) (lf 7822284278442500816950) (lf 15235113123) (lf 15235113123)) (node (lf 1613893) (lf 1044943972181000200) (lf 1613893) (lf 1613893)) (lf 130857051963562) (lf 229387)) (node (node (lf 26941055082509) (lf 123157785346106) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 909828289194442764) (lf 121509793800333) (lf 121509793800333)) (lf 2105533) (lf 14227767307))) (node (node (node (lf 11543879812) (lf 1144030862041055260) (lf 11543879812) (lf 11543879812)) (node (lf 105015777091763) (lf 14630469718) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832853205) (lf 891813891356016662) (lf 14832853205) (lf 14832853205)) (lf 3244337)) (node (node (lf 12550627475) (lf 7084387492795500675124) (lf 12550627475) (lf 12550627475)) (node (lf 11732696719070832541742) (lf 1044917583901540360) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1099004218327990436) (lf 891817192172601406) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3318163)) (node (node (lf 15369347237) (lf 116560447045686) (lf 15369347237) (lf 15369347237)) (node (lf 1026932878448541828) (lf 7453151215494289850380) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 811059) (lf 864790088797028363)) (node (node (lf 846773498580123788) (lf 12885606464) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1712209) (lf 7674521155976508391444) (lf 1712209) (lf 1712209)) (lf 1153061708849987774) (lf 15033171979)))) (node (node (node (node (lf 286731) (lf 1026915279751708700) (lf 286731) (lf 286731)) (node (lf 1466419) (lf 1144026463994478664) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 7305631310497920057364) (lf 1744981) (lf 1744981)) (lf 3178761)) (node (node (lf 1812127763) (lf 98967589650476) (lf 1812127763) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 136354475212896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114587355) (lf 999900282681540634) (lf 17114587355) (lf 17114587355)) (lf 3309887)) (node (node (lf 1564827) (lf 1008905279020646452) (lf 1564827) (lf 1564827)) (node (lf 106115691323553) (lf 1044925280483049480) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805726941383) (lf 8191237178713918963774) (lf 135805726941383) (lf 135805726941383)) (lf 3375481)) (node (node (lf 15637733541) (lf 139650191573046) (lf 15637733541) (lf 15637733541)) (node (lf 44535120437257) (lf 7674539165976971395084) (lf 44535120437257) (lf 44535120437257)) (lf 8121147495) (lf 1116992771199516683))) (node (node (node (lf 2483134469) (lf 1026920777309929500) (lf 2483134469) (lf 2483134469)) (node (lf 1482805) (lf 15435874376) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672326) (lf 891813891221798932) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3408153)) (node (node (lf 5704687637) (lf 8043645201829859950636) (lf 5704687637) (lf 5704687637)) (node (lf 1414164371814563866) (lf 747674506507681800) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101206689) (lf 8560172043696106668064) (lf 15101206689) (lf 15101206689)) (lf 3342663)) (node (node (lf 1335331) (lf 139650057355316) (lf 1335331) (lf 1335331)) (node (lf 5570601027) (lf 882809985133166600) (lf 5570601027) (lf 5570601027)) (node (lf 15638257893) (lf 8781650087062056714310) (lf 15638257893) (lf 15638257893)) (lf 94560953008139)) (node (node (lf 32438747504683) (lf 1144016568389795898) (lf 32438747504683) (lf 32438747504683)) (node (lf 1679437) (lf 828753600296828940) (lf 1679437) (lf 1679437)) (lf 2039929) (lf 1026926274868150283))) (node (node (node (lf 9740205138888510980100) (lf 12885426204) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 9002857885867424759972) (lf 139651667968076) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1558295504352788506) (lf 7674566193072293806102) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244321)) (node (node (lf 1543675913) (lf 9150611975841031946284) (lf 1543675913) (lf 1543675913)) (node (lf 12953559213) (lf 909808493555515400) (lf 12953559213) (lf 12953559213)) (node (lf 6778806309) (lf 1044936279760633894) (lf 6778806309) (lf 6778806309)) (lf 3408215)) (node (node (lf 55528894341157) (lf 8412580088802280210486) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042054213) (lf 1044957166320730120) (lf 55531042054213) (lf 55531042054213)) (lf 1957999) (lf 819749693805658123)) (node (node (lf 97318390292645) (lf 126456320278586) (lf 97318390292645) (lf 97318390292645)) (node (lf 990904631520952460) (lf 7453376395475658784780) (lf 990904631520952460) (lf 990904631520952460)) (lf 69826438225983) (lf 123151745466379))) (node (node (node (lf 139271) (lf 136347495612444) (lf 139271) (lf 139271)) (node (lf 105015777091735) (lf 1035953265466703958) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832804045) (lf 1071957876451164182) (lf 14832804045) (lf 14832804045)) (lf 3473717)) (node (node (lf 119859250946194) (lf 102266661453876) (lf 119859250946194) (lf 119859250946194)) (node (lf 12953575607) (lf 101165404733448) (lf 12953575607) (lf 12953575607)) (node (lf 61029942616103) (lf 891820490707484740) (lf 61029942616103) (lf 61029942616103)) (lf 3490145)) (node (node (lf 99517413499013) (lf 1035927976699150390) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630687899719) (lf 8781316788803793485836) (lf 56630687899719) (lf 56630687899719)) (lf 2007267) (lf 98961818288139)) (node (node (lf 3288719399) (lf 119859653066816) (lf 3288719399) (lf 3288719399)) (node (lf 12396576851988690042896) (lf 6125012668180596998164) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 17249067233) (lf 1117018059967332363)))) (node (node (node (node (lf 1204357) (lf 837768490630152220) (lf 1204357) (lf 1204357)) (node (lf 3557187603) (lf 704584) (lf 3557187603) (lf 3557187603)) (node (lf 1531270608053633044) (lf 6493992585651732906004) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3178765)) (node (node (lf 14161191059) (lf 8043600165833586163756) (lf 14161191059) (lf 14161191059)) (node (lf 12953526455) (lf 139653278580836) (lf 12953526455) (lf 12953526455)) (node (lf 193520556818512) (lf 828753601639006240) (lf 193520556818512) (lf 193520556818512)) (lf 3408193)) (node (node (lf 1827007) (lf 1116991671688151092) (lf 1827007) (lf 1827007)) (node (lf 106115557105825) (lf 101166478606344) (lf 106115557105825) (lf 106115557105825)) (node (lf 9076870068535266394310) (lf 8560181067388035842110) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473785)) (node (node (lf 12416589989) (lf 7822284280641524072506) (lf 12416589989) (lf 12416589989)) (node (lf 12101532526851584983048) (lf 828750301761896460) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 8523800663) (lf 954865381221548043))) (node (node (node (lf 11074117765) (lf 864793387331960860) (lf 11074117765) (lf 11074117765)) (node (lf 1387137825643986964) (lf 116561923440716) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16711950549) (lf 1044936278552674324) (lf 16711950549) (lf 16711950549)) (lf 3195163)) (node (node (lf 98966046916740) (lf 9371810775139363586092) (lf 98966046916740) (lf 98966046916740)) (node (lf 103916399583387) (lf 855760899175186440) (lf 103916399583387) (lf 103916399583387)) (node (lf 6913040483) (lf 828755800930730020) (lf 6913040483) (lf 6913040483)) (lf 3195211)) (node (node (lf 11208532131) (lf 837769592020877366) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 1044939574134423560) (lf 13624713411) (lf 13624713411)) (node (lf 16040878283) (lf 8781695128555888640080) (lf 16040878283) (lf 16040878283)) (lf 105557411463179)) (node (node (lf 11611234467) (lf 116560715481146) (lf 11611234467) (lf 11611234467)) (node (lf 42336231399437) (lf 8781397853597086302220) (lf 42336231399437) (lf 42336231399437)) (lf 25233924200) (lf 981896874993221643))) (node (node (node (lf 614411) (lf 119852807815196) (lf 614411) (lf 614411)) (node (lf 9002857885867424645268) (lf 1117009263874195540) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610245066955) (lf 828752501456273430) (lf 122610245066955) (lf 122610245066955)) (lf 3162407)) (node (node (lf 153933775552520) (lf 7084369478396991160372) (lf 153933775552520) (lf 153933775552520)) (node (lf 35738356244535) (lf 693636807732150280) (lf 35738356244535) (lf 35738356244535)) (node (lf 6778560549) (lf 891813892698193962) (lf 6778560549) (lf 6778560549)) (lf 3359067)) (node (node (lf 10773348927599370608644) (lf 9371810780636921724982) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 125907840311491) (lf 5903624713299868942348) (lf 125907840311491) (lf 125907840311491)) (lf 13503584176538181550126) (lf 94563771711499)) (node (node (lf 95119232770189) (lf 9372062984415078187066) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 8781695091172493295628) (lf 6376005711) (lf 6376005711)) (lf 141304358953199) (lf 139646433148939))) (node (node (node (lf 2214731789) (lf 14630469660) (lf 2214731789) (lf 2214731789)) (node (lf 135802102669463) (lf 1117019159478976598) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332690001999) (lf 8560181045397803286550) (lf 53332690001999) (lf 53332690001999)) (lf 3408183)) (node (node (lf 18143888187405) (lf 8043645206227906461748) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200551866551) (lf 999883785980035080) (lf 140200551866551) (lf 140200551866551)) (node (lf 61029808136231) (lf 1044942878038360132) (lf 61029808136231) (lf 61029808136231)) (lf 3359079)) (node (node (lf 1368103) (lf 8265123229802647207990) (lf 1368103) (lf 1368103)) (node (lf 1630402) (lf 6493929530858903093260) (lf 1630402) (lf 1630402)) (lf 2023635) (lf 12080021515)) (node (node (lf 4228243499) (lf 125357211287616) (lf 4228243499) (lf 4228243499)) (node (lf 15034097868) (lf 7010456383720266088468) (lf 15034097868) (lf 15034097868)) (lf 17248821441) (lf 16643981323)))) (node (node (node (node (lf 1597587) (lf 12080021532) (lf 1597587) (lf 1597587)) (node (lf 12148170915) (lf 14630469704) (lf 12148170915) (lf 12148170915)) (node (lf 117112149942421) (lf 8191093040436098662420) (lf 117112149942421) (lf 117112149942421)) (lf 3162383)) (node (node (lf 12013756563) (lf 7084387488397454164012) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184565) (lf 139654620758136) (lf 136902151184565) (lf 136902151184565)) (node (lf 123710025212065) (lf 891813892027105312) (lf 123710025212065) (lf 123710025212065)) (lf 3547567)) (node (node (lf 6509830173) (lf 9371927873127721943092) (lf 6509830173) (lf 6509830173)) (node (lf 9445602264933595545776) (lf 104465953177608) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9076870068535266164902) (lf 7674737355146901635140) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3219847)) (node (node (lf 101166882275492) (lf 8412580091001303466042) (lf 101166882275492) (lf 101166882275492)) (node (lf 50033081294923) (lf 6272631652368769122316) (lf 50033081294923) (lf 50033081294923)) (lf 7986667575) (lf 12482723851))) (node (node (node (lf 13221798021) (lf 12482723868) (lf 13221798021) (lf 13221798021)) (node (lf 101716973740181) (lf 1144026463994560588) (lf 101716973740181) (lf 101716973740181)) (node (lf 2031828) (lf 7674728321559367811092) (lf 2031828) (lf 2031828)) (lf 3326235)) (node (node (lf 116560313360516) (lf 112161729380396) (lf 116560313360516) (lf 116560313360516)) (node (lf 855787295844221082) (lf 738671705165299720) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15369789603) (lf 1044936279626416164) (lf 15369789603) (lf 15369789603)) (lf 3244369)) (node (node (lf 11476983971) (lf 8486340043499488362550) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 1044942872669356040) (lf 14161600707) (lf 14161600707)) (lf 15973761226) (lf 5771591691)) (node (node (lf 1417261) (lf 12482953274) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 828759097855049740) (lf 114912724082885) (lf 114912724082885)) (lf 17249018041) (lf 13690830859))) (node (node (node (lf 80999653353768227677749252) (lf 1117004865827602460) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11437512784544503578662) (lf 126458065109076) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999920078253867162) (lf 6494019608349008805910) (lf 999920078253867162) (lf 999920078253867162)) (lf 3162411)) (node (node (lf 10404224881745549475850) (lf 8486322028001467220020) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 69823350956079) (lf 891795194289242120) (lf 69823350956079) (lf 69823350956079)) (node (lf 125909316706469) (lf 936849889374634032) (lf 125909316706469) (lf 125909316706469)) (lf 3539291)) (node (node (lf 99517413499043) (lf 8412634131997808754742) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907840311429) (lf 828743704692031500) (lf 125907840311429) (lf 125907840311429)) (lf 974947) (lf 11543085067)) (node (node (lf 103915728511117) (lf 112163071557696) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731147) (lf 6493929535256949604372) (lf 7449731147) (lf 7449731147)) (lf 140204310388927) (lf 14630469643))) (node (node (node (lf 3288473609) (lf 1035953265466703900) (lf 3288473609) (lf 3288473609)) (node (lf 105015642742935) (lf 123159932829786) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825364418639) (lf 828750302701420570) (lf 69825364418639) (lf 69825364418639)) (lf 3359035)) (node (node (lf 1279039888305635340) (lf 918833285130944564) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1581121) (lf 882793492458504200) (lf 1581121) (lf 1581121)) (node (lf 131407277777123) (lf 936859785516154954) (lf 131407277777123) (lf 131407277777123)) (lf 3309935)) (node (node (lf 10847144912193109417990) (lf 9371954895824997842998) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15436669122) (lf 6051225687487578062860) (lf 15436669122) (lf 15436669122)) (lf 1728691) (lf 100060390408203)) (node (node (lf 1450033) (lf 136352327729216) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 7674539170375017906196) (lf 6107603027) (lf 6107603027)) (lf 3219847) (lf 819749693805658140))))))
set_option maxRecDepth 524288 in
private def p25593 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa32380cdf906e5003602b800c840707b410146ff80a228ea37ec0471bd905fe023817e8013012400446f983e2195a047c1f9011d0dd61ee83748d7307d435c404f8086013a0bdc04702f5018e0288062836301540d840e180a60382072c05301c90dce024837280bf014402f43a380ae0e8a1b8c04906e1038e02980e2818f011406343a180ae0e82030c05100c106d602a81b4874b015c1d241b380aa06ca378c7150e111b4638a86d08d631c5435846798e2a19e2321c7210c85005638680148cab1c3432a46b58e3a37922fdc71d0bf51a7e38e86b48d3b1a7c34e46878d3e1a1a339c69f0ce5192634f86488c671a7c31946ef8de21bba36ec6f10db91b2637886c88c8f1bc432346f78e061be235dc7030d751ace38186b28c031c9430043338e4a0cca374c7250ded1a4e34987008dcf1a4c37446a38d261a8a372c6e70dfd1a8637e86e48ca71c7c329456b8e1615aa300c7050ad50cce3508332802b180400a45fb8bf600526f5c0471c4d361e2c18d869aef00ec6bb44e58b0a1392129c58904a509562c4825489d3161427444e78b0a139a214c587085109462c4825084af162412b424f8b12093a2e1c5830b8504f62c4813c9bd30cf41bb468f8bde172a101c2030361037e029808b01e2037a346c4c700451a2e04880ca88f711f423d868d05cd196e2f385750a8918d6257812c864b1b9c34742e583f2011c1728deb0cb61c34345431d864a171c18e42098e3a18d2039c20900e528ee0e380791bd105f6023817c8c4b18940394837885a28ea412c82505ba20da2ffc5ff0c1d188603986b70c4105fe0bf80729c4f07d46f546b78e3e1ada30fc04300e6187c38e860f009e001c6f6408f80a6023c12d8df29c4b1af41f74df19be201ca314c62900e5388e2e782e69c4301cc30f871d0c1e013a35fc6130d7d379630f8072841337941044ded9bda05f2346c68d00e51c1e39087070ad5387e25783f885cb0aa41724657860208220bfc65702fd1a3631286fd0d191abe34986ae8c0b18140394e1d8c4201ca70dc08901dd386670a83089c2f1004239844a9bef0b6c18146818e421a020eec1dd1bed385638986989bc70ffc6f146098c121b22709cd89093136ce2c685b29ae31c9c36cc7210db119fe6d9867e8e271c5438946278c4e01ca36ac6d50de21caa361c7210d85197e10982348407197c6b882029c230c0c6decdbd0cfd383e0c582869c1b373c1194e0b8b2e11e42ea4e09842608ca703c6730d3e1c6c6a64e058ce61a7c38d85b49c07086417082ac8e471c943918dd29bff084c6ff4e018e3a197a309c70d0c2537ce02280731be6031a6ffc23302860ab26fec7250cfd19966e785b28cc3198433282049bf7084c6e8cdd10b65186638f86189bcf379c1024df7806e019a35cc055008e04d46fb81b10cb2197638f86608caf1ae432d46058c3e1c7430b45fd80f2071c10240098cae19742fe86050c1e1ab400446238c4601ca004c009009d1aa638686a89bf3197437386ac9bef04d40be4375866210b41ba4df58c32199638f86648c571c343154df38c561ae63868622801300241b9463b8dfa18ea352cdf30cad18de38e86568c071c7c31b45ff8e3a1a92006c0e10c6e18ec2ff86030c421ae4039800d074137c66f886269be71c743074df182f637be302865c9bdb197403986050c4d37ae09a817a9bd3080c6f3c0731bcb198c38e861e9b4f00d40334d559aa616c233ec58d1aa9182e305867c8287369c33f41418282050c2c04de38826378636485b50c13182438c4ddf8c1a36da6eec58d1ba6183630687229bb7047c24c4dd9855a15a42254dd781ba03f26eac6c90426182433882349ba716342ea4d999b3219fa6e8c2351b9f1c44335c7210cd5371e2c48dc68c0f1c4c303869906051b36366860d8c1a1c3c2da4dcd83fe0c0a6e5c3fd082537262cd836f085d371e10d82509b8b028c11a4dc38ad208d26e0c58d0b6936fe09184989b7b183434a4dbb89320ff43768db98d8a104a6dbc5990ba936d609383049b67183434a83049b631a5433ac7250ce936be36187210dd536b609183049b571004225466d8cda0c1430386989b531c8c6d3c7250cd1369610882349b4711a42e54da1818a0982384c7090ad5367e32286c58e2a1b1236bc6d70e4a19026cec5a10bc918c630486309b371c9436b4d998e4a1c3a6cbc6070cf209826cac7250d99364e3228d918e2a19b26c7c59f018a10c26c6c46f06b60f226c5c46907520f226c4c7130e2a1bb2271c58509c5361e2f685c29b0b166416e825e9b070ff42084d81802e007c1b24d7f827207540de4d7d85da0afa6bdc5c50b9211b40968d7982120c7a6bbc245012a02da6bac33d075935ce5228a4d0a4a292a6b8c71d0cc535be16582c29adb17c4355c2cf0b9518b635586fd0c5904f6164821d049d04ee09d813d0b0135ae46982cb13a535a604b840c9acf11b41e646e18e3a1b826b2c0910171358e23683d09ac316842d385349abf0cdc6af4379866a0de26afc3bf075904fe09f81bc8deb1c8437a4d5d8ae2356e23685ca9ab3144c6a14d578b1a147429085230a9e35562d985d31aa71c3c6a8c7250e45353e2c885b49a9b164c2da4d4b880a101c0114d498b6a351e2b182329a8b086416b82aa9a8704fc0c44d4188e634fe20084489a7b0fa469dc36f0729) (q (ReplayFast.packedGroup 6 0x6747b34f71856a35fa7b7c5851e013db620685809ed715dc2bf828e9ed33da41c783911a553da668f83931a413d9e0cb84e48d9b1644366842e9ec312a47b04f65819a2b7a7b1c57b08513d8625685ca9e7b0e1c79e4be581a22f927afc1c700c53d7625c84e29eb703445ab4f5983362f7218cc3191c613d5e21085ca9eab1b2c33982389ea72b1c617838918653d46091849a957f066c0178abe9e9f04d437e4f4d83563512391c7231b653d2e0e38de69e93164c7a3c6651b493816702865e9e8b328c1c48c9e9e8712ec2734f418e2219ac6d24f3f8b6218043874f3d87062cea79dc4b909c9147e33582388a37147c2ba851a990b0e146794b9d9e76321407a8b9c9e7703dc0788b8a9e7318246c14f378ad2158c2174e41878e390279ac58d0ba13b7e1d4853e82fb04c40be4ae98cd608ca55ecedf0b6d2aae5558abd154e03cc55d4aab9e6a2aac07a8ae89e6b03dc0788aa89e6733bc5914e4b8cda197a003c013000e392a6c3c5a11b0d33be1c4838f19dd3cc62d282991ddd3cbe1c48387169d3cb61c48cfa9e570b541474adb819a2b6a5f0cf2b01a2034c5f04f2b9812033c6264f2995c603345684f278846172a69cc0d1194934be69c8d2d09de34ba69cc4f109ee34e2792c2dd1b6e0c0c791c69d0e593c86335823497cf03440698be69e3f12e428e41ef815e372a0bec1ef0df90026004817c9e3b36c41824f1b8af615fc0a44f1985960afa78bc1fb02f93c561e18f13866e0eb2788c08b01ea0382787c5a90bc9388e0fe8e229e1b01143134eab9cda16da51dc6c50d311786525858b8a9a23422b0c5ef0b1e16442c58a750ac2299c2448f0c8ac3163c2c88a750b2625c475582d505ee26fc78784710bc213042b1856114753c3e2f7858b1e1b156c2f14a3b9c9215041ce81ab14760aaa785cf0b0d093aae2c8858b0b1e29d4482c5ef0ab61792431c2c71d55207640e80ab015e218a40ec81d015a2412785c6dd08953c2622586d78dae03fa783c2c70b953c162d385e29e07163c2d84f018bee1aaa765c5610ac63b2a605c5a905e2302a77fc2a31ddd3bf66bf8e249df70ea41e74ef9844202cc12a4ef785ba0c1277ac03900d93bce5888cc5070a331a778c5a31ddf17d42e14eed82c6095a352c6a5009d3bae25285e69dd302b46e54ee7859a093a772c1c717711c7e2fa871e990f2e140e28c869dc730245fa80f316bd3b8625a85449dbf1c4476ec66b0cbd3b6e70282349db3084405582349c0f02ac70382349daf30140798b589dab0b8433e4b8796e22e0412d8b869da71c443358e089da30ffc2094ecf8b3e3682766c3ff015e3b2e2098ec7846a320633986ca981717c42f344ff89fe16022b2c56519012e662c98ecc8acb159460580f51731365e6cb872899033b1c64042619d960982766c2610b6a3b2e305871a9d1b16247464ec98de21ca2753c2cf1d4d3b1e5fb80f7170d159607880f316c1157e2af8565085d051e33581cd047105160a281470b0117ee02381310bf53b1602b83dd0d693b0e03c808315553b066af845f084212a42214ebf98660e3c61641cf839e3af609c81bc9d77007c7578d4b01713ae62958a2e9d6f14a42928a288e471c8c3874eb59a86068a63cc03f1c4d31767368d4c84cb31dc63c84ef18b9097612e856304c90e8622383a09d6700ec05e46bf8be6172a1f7c6bf07dd3ac601f80229d5f130c2d585809d5b364434c4eab85d2088c15e4ddf85c2377a754c4990dde1caa753c20b064d3a960b1824e9d4711ac2e540bf8b1a378a05dc0bf002e02ea750c3fd0202367c209436b867a0dfa1b1c36300360daa74fc57d09cd3a7623a84989d3711f42284e998d86104274bc40308513a5616d82ae9d2705c412a4e9188f21262747c21105ba0982746c2cd0b953a2e10d82529d130d6c2734e878d06364432f4e85837235ba741c47108bd3a0625d853e9cff11a41d4845c9cfb1bac24b4e7b88ea11326dcc05300ae1ab41ff8db90db539e60b182549ceb39d411a4e77897e12f40114e758ac616d2739c40308b939c62c285ca9cdf0b2c2e54e6d9c2a0c12735c7131a9939a605881009ccf05ac1274e659bfa1902731c1b90a81398625d84e49cbf06e415e4e5d84260ac272dc20b063d396602980511caf048c07f4e55815a104a6f7c7130b691ab61ff844e8c47011c35686a91bde188c007817c801b111c0064e538b920f22728c46908c5393e01c80689c9b0aa41734e4b86e617fc0274e49898214fa723c1c10e0937c6029804703f237c2722c4ab0e1138fe0658e3f06ed1a36264868c8a13142428785809c8713ac1be4e4183be172a71fc26b04ee38f61a0833f0b011a96352817c9c770cec1b2431b86360c5c2e54e3987fe112271bc05f0a9a018271ac5750b8538ce10d824e9c630c4c2e54e2f8976138a716c46f0b9538ae05c80bf012a093a714c55d09821512713c33b06d1389625d85449bf30cd41bb4ded8bc215726f2c21305552f3e5e784f117a928ee34286dd08911c960f085ca8e430cd41b2471f8b06172a38ec6b51c491c562a284bb099205d2386c13b02e91c2e309804e8e1312c42e546618c0219a21f8c6b50d7a0fc20f6c1ed0cc1080e01b81e100cd04ce02a81c10266080a382c1ed0266198633081b08e071a74182433b86760ce42c0428d8cea19a2142c2850af2) (ReplayFast.packedGroup 6 0x275c16b8990a19f0b6c1824f459e8a2bf2146d023051a3a3a130c58d04c2370285dc5ab218a16024d2d0bb134924ce16d8932a19b0a2c04e8580a19734b47978d34a1930e1c1c98b22a18f087c1108022a18b089411380228c1b163430649a5934a0b844aa50c387d2126a860cef904aa087c01150bf88e2174249bc2db05ba24da85ec2db055537c62d68580932f04c46f84947932e0b844a350bb85ba0b6c4a1499b933611f44cc50b98b4a42d285bc095012e16026ddc0af1b7542d611382868287382416d8142a167084c108893a94f3163c53c50b18b1a164453e50af8b1a164c4c750ad8a4a24aa855c527153110c62cb8430a15339f42d850a787fe0ff453350a58bee3a32851d097049d428616e8302a13f0a7c190509d9e46174a381c2dd0e063fca369c6f70da5412e200904a9e570e742274d5587fe100452b44c389863552218cd951aa2100423e84310baa0304795509b86aa10a284cc597018a3eac36ac6d5086131360628c4ca12f056c0b480228d3f1a7c30b504b8b3e412a83ed07d0cd1412e062904a86a30d441a78a0aa12b1004825d04b0895413611a904d0861424e10880af04693aa675485d49de30a8c778509188ea11e4533508f85460c82846c34f1eed3ab67568234a11719ac317504ba09610c2844c0210819421e2398498a10b38f41bf4ec7815e3b1a841c0af1f6d18860579036874718841d15081813a032a2f2c5a70bc941fe8258d40a0fb366c225507b85aa3eca6c7c40108e6363a80bc20f202d41e62998efea05302bc814507787ce11c424b5075815e3b42839c4710bcd1b1e09383088d771aec3634de18b2637847bb5071803200841b2506f86ae139a836d067057939f62c685930b1e262a48fc4bf02ba139a48cce1708e639f2486c90d123e11cc48c490d88f211d4486506b850a16b2834c2bf20cf08a41158022a027404c830506585da0c82831c5390b0141862f882ed0bcd417e0cc84e69b8b0fec2b48dc4a0bb11f479a4fdb89723f6a82dc3770a3937166e28428a0b314c42e14ef18a623bc282bc22305ee0afa82ac22305ee0af2829c697061141460e49022a09f11e46ed504d8cd61b3a825c6d10db5178e2f685e29b9f373c11c42c584fe0b127eec11f01f922be055811d1fb922b645888af1a8222b2824c3e9092d3f4e0918fd2a08f15f415e4fa5842202ac7d28100a08b00f41b35043897e0574272417d810605f2820c467080600fc01d8428a07f160c11185a50b01181e30385b2a07b088c162503b815e104a7cfc1851f3d40e60578fe6a06f3b1c20c50358b4a0a6414346e98dd21c3a330c4b70b3a1982819c2110b3a180246fc58f11bd373616a8dcca063408c0e48302a05f16ac145445b88b61602816c14f2017402c6a642379b221b147f08236a057016408150299d8e07ba813c29b0b85178e2d085e2a04b00dc0365023842208ca810c2c70e3d407e06d8e56a03b0b1c11182e9057d3e7e2d58f9ea03702c47f35019806e01a2781c5251e053f9e7658fe69fbb0b747ee43078c921a7409182cb1ade0af406d82d51cae0c1c02c81ff03cd405e0a58232a02b102c076845ea02715e46be501185ee16a42f34dc39b86105a6ddc4791b751c0e381872c9f473e8c2f3500f9ade403608782bca017084470650099cd2401e7328fa69d4302c47504fcb859e3f2a7ebcfd70b69373e6e785b6a00b14ac4805003818a2e62800c11f1099362624c8d890b613fde08e8ff69fff0a5c1424ffd859e1c7a7fdc093016d3fe616b8c5c9f6717b47d94ff785ba317273ec6d91cf93fd600f801b01791afe2c186be9c3338642da4ff38b320b742e94fed85ee3fb27f8c5ef1e093fbe2f885e29fdb16a42f54143828637926ccc2db1b6636646f24feb8cbe373c6d94661842219846d24fe9821a0a227f3c5b51fcb1c447f1c66b0d863eb27f0c56908253f7e70685b69fbb19b46d24fdb8a5e138a7aec52d1eb93f662e08afc9faf147c3884fd5810e1c727e9c3091c2a16ca6f1c0ad1bc53f466c485b69f9f39740a18e089f9b0b6c4df4fcb841607aa7bac0b102463dd46e54fc9818210c27e3c52f09c93d067a08d4c9f8b048c62e4fc386be3f060b984e69f7f30ac61c85cf18693ef66c88da49f771a046a24fb982ce13927dbcf5508313ed609180fc9f6716842f34fb1824627fa7d7c11b05aa0c8a7d6cdc3082523962c6859311c9377e2cc8dde9c9b07dc7264f8f87ce3e3a7afc02f1ebd3cf61c58f3c9df711a477d4eb98a4a3ae274dc4011d351be604186f886eb01241ba4ec380fe3b0a7d5c2dd1b6d35f61638d7c9f3317c47cc4f97843a3e5a6cec5ed1b393ea601b81748f3b1e747d3c05300aa39727d2cd9304693e8e2bc82bc8c1318246a74fa19b36113a7cdc5331f353e7e11182869f3b14c46c34f9b8546361a7ccc2f11e1d3e5e16482bc9f2b15f428e4009843a0b2415f4007800e00227c9c5ef0bcd2a762cd85910b2e2a727c8c5ab06f53e3e1c48f689d6f16ac25c8516944f28ac75b8a269f1b11947c5c40308bd355626280228ba316346aa85d09f13140c1bf4f87898e0e9c29f4f85826e06227c1c1b903c53e0601c80669eff149479f4f1789ee3c5a7bec44715c13dee30d865502a53de623784289eef0ffc2084f758d861bac24d4e9987fe3a62306c60d0ba13dce30385b69ecf))) (q (ReplayFast.packedGroup 6 0xc4c016820700a217dc17f846b0926161c57b8af315de2bd402483310252193c326864b0c323b1402f81bf014a005409781ad15da3c1c0de40a5821a022405280cb0226302c80e829115e2205c17188228627034c185c20708d60c2c18983750bee046c2598df9022a2f7a240cc47071231121bac46b00ee081c08d830b0bee0c4c2598df905fe124c5688acd070e2b5408a81290dfa0dd41d783b5159e122c78943758c9a186455f8060862717dc08d84b305fe2154189811515721bf4062829710510c4e03b8493004e0dd2185c077040e0c2c189802705fe124c1bac1290e16193a189c4a115a610dc20d8df910aa2b342168ab9021a2aec7c68ec11142215a185c3e700ee081c2fb82ff068e124c189810d086e128437f81290616193c3258ab915a61aa437083e1085a121443784810b1a11142da8d5f0e2e2b3c35983750a520e6a185c6ff0716009c024810d00ee014417f81290c9a192c30c805f037e03445f483e1021e1ad45f1830b17d51bfe0868df911fd0c4e6fc8077040e0bfc24981290c9a186418986ff15990c4e17f8077040e124c18981290c9a1adc44584a11f1a2b4c6af83e1159e0cc422383a491170bfc03b82070926222a450c447159d222e094864d0c321bfe0138e368617046c0f881f903ee1bfc0ce832318420c2c61246ff82360c740c98c22862737e403b8051023617dc17f849315762fec02180270716300c2508c0107c204a4326864b0c321ad402f81bf1706044c5fb88a103f207dc1908bef17e20c2e163813e840f0c4c212820701e603dc2c38bd906163d82300c1450379081e212820701ee03cc5ec420788d6161c18c85f70236222c2498601084a37e445c810d01ee0bfc19182cf058e1bfc50688ff00ee01440248ac915722b4c56283e103e21ad44d48663027e2b0c0e1820695930e2c560c0d117d528365648c3b071630f237fc10d1bf2109424981950dfe2b240688be28dff23fc56c86ff07c244a456946ff83e2012403b805113521bfc7ac49a98092189435080d115a62b04216825b090237cc2228e1a91ff2f9456648b981e603dc02c811b05fe300455d856517f60f84021838b180622840ce8bf30dfe066c5f648a183e206745f9488b89420c4a300c31301ee03cc2fb846b0b0e106c21b84a11e0e3c04746888b06b60efc22e8a31142e22ec4d689011452287c2c8865f0426053c20086691f9e18040d58ee0911703dc45c8a0d111626a470288fe911701744508e05111522e6502805d1171283645e805d14190c4e08d85f708d610942598df90b0e172c088831297bf2f9c1c48be4862703dc079807700b2014408d8bfb17fe2aec5fa8bdf07aa009c189830b17e615940f88e208c47005c3114bdf97f62ffc1c48aba855b08641564bd98dfa04345fa4ad997be2b645624b8397b2034455d46fd82362b6a351c05500a62e0a039c1f300e5188e00f83668c3b0efc1fa43738d461872009c4b90a5a1392008c62306e6004400986fca2b311e4425c127023e212a8abd15713ea047c4285157824e047443e449787ca0f6424b455987ca15628aac045008e098a8a9c4650912117a8a8c0af1e41453e6c98dd68c1318246c1514d89a6402a8a5c14b2015452601f81749c6b0a840b59149049e171c71a84e4a29315f42725147843a16028a2c2c904a9450e05684189d933b242ea4ee58b123b928a0c47f0c4944fe177831ca26f0b3489b513d84163e0a7e3c4bb1f8d44ee1d5845ca2730a446e35137852238ca89ac03f0d2141ee238907b06093ce679c8dc0a26741a404c8022851b16641464d978b32365c6db4e2180863882070c3db06620dc2045c08b01c144c61e0806b00d200dc7c14bdf81a603445ef512f89761502896d1250d2d3e2e2338f8aa0e70b548394e139c26353a702c5911c0944ae2608e62a25303445f44d398b2e365c705470198d634e4594413187c604c438051278b5e1102892c6812235448e2d7843ca2430ea47284e1781ba385a88fc0b11b4944761088edaa237084c156511987fa10ba88bc3851a4944560588418a227033c0668b04a223084c300510f88ce172a886c21905ae097a885c5870b02107412a4e5f8596397a884c1b91f2d441e7b184e6a1a7398c0dc9046a0cb17c48324f8385963e0a7afc0791ebd3c5e16490d29d77008475d470189ee1c0478b50538396051c82950f18bde11948784ec783de084c7635105807a360405c5103823a43ca880c0ab0cbd3a961688ea4a1ff02c432f50fd85a2172a1b2c03d06c943ee24684b2a1f3375c87bcd930cbd39b673685b2a1eb084c76dc0ab1db53a8e2f78ea2a1e70ffc05684131b3e375a878c4890965419616390649d5b3ab486750ef88ea36da876c541027e1482875c289031a0a3a874c2710b01439e1ad84e2a1cb16ac0c2905aa1c712f41ac84e295b3034c0668ad8a1c3064414750df8afa15d414450dd83020522288c5110b012a762d5851c940700f405e49d793ae280a53cca9d14f13b9610d8eae97c309dc2c04adb97c22bf456d8ac69bcb0d64202842899a707046f24cb799a63b9465b50db822e0afa448c2dd05b6224286cc57720b5435e6f4851aa1ab00fc27150d3843a0942348c337004515562aa86930d210d0e1a183ac826f10a42bb857f1a9604dc868c28b02260a1a336c66d04653a3e2cc8e8e93af) (q (ReplayFast.packedGroup 6 0x13dc5b7801116d2144c5a9810716ae02141ea810d16aa014c0018b5b008e044c5b081f90d6a1af408a8b6b092a2a9c1c483ed075e189435084eb0aba17342418445088e2d9c7108f1300562d8a289c99f00222da41ea800316b604140858109154e2d545b58b610102023e216808e80232a9c5f8851316a6041c5ab807d021a2d54029811516d6000c5ad81f900222db40238b5f0b82195c5b283e10d6a198c0ce86f916b9144e06885128023004403e85139c3e2d5a008c51300062d6c2ab8b6509e20e2c008855983f22fc22abc00316b6144c5508de916ce015c5f78b610aae2d4c1bb801f1c7e2d7a2abc1f904b6390c0bf45138aae2dac1f0851316c9155e08a810b17d5144e1ee88b68007155c5ab8105021604245538b5516d62d84001805316de2d7c0ca8191031a2db45ae8b5900fe07c42894557954e0344001807d16a62dbc5af8113021a04540ca818d03222d845aa8b6b16da2d645ae81f100a6144e01483df16ca0e2c1f08e2087bf144c1be41fb877e0fda001c3df00062db4021855716ae041c082810b02122d4c5aa8b6b16c22fec5af8b5b033a2fdc0fd455787be000c5b68b5f0aae06545ad455787be03445a9807d0086044c5b081fd021a2d5402986270dca04545b585cf0aae156232bcdf906ee110421f833f0c5311ac214455789d613dc1be8b6483f707f42e780530c52023c349842d0aae390c5b240038cae2d6c0fd84ef00062d4c0688b57020a04245aa8b6100a6096c0bf808117fd000e0fd810716ae01f460080028caf010c5fd8bf317de2d4c5b0810d020e2d545ab805300fa1ad45af86630cad0f7e1f183df116e2d92600c38b072227e45b24bff9c3e2da25fdcbfb0212267e4cf8b5697f72a9c5fd805316aa04147ad4bfb954e2d840fe80d116be2d5c0c88195031a042c5ae8b6d16b22dac03f802907ca173c7868e210dca0e2c1c8855716ca2d8c275837897ef01fc5ae46578322195c5ae4bf3954e07f45f8cb6117df04240898beb96ae2dde0688b5293f337e45b149d7810238824e8c2d11b8d267e0688aa6931707c435a498586763ac249fc081009d1a9602a8f4e800713bc0018bea801f37a45b240038006003c35248b79bd22d9a280ce87223513fe28084fe913f093c6e3803b01711ff63fe854b103904a60948ee29123224444f854b11510c4e18989d105ae262a454c98513f20b5c4e6489f8a96227644e894f05c2267a44ec2dd05b624f2449c31305ba0b6c49f48919122224c44f82e1116d2246448889d05ae22a24d2cf85035126764d289d691832534170899c83870b2c80741c1838607140e08b7683872dcc0e18c54911b1524460480985a6172a3fec88d101202bc3fe488d815602b44464beb83f6187a4f1c10f0141208e05780ad1045270e0a58f8292770b6c16e893a92670b7449949bb92d626ec16b89e292eb270c4ba82d713d52fa61c48381167d2f965a5838b1a512f8e0918dd697bf06140d34bd982d63f1a5cec3ff1ca90a9e1538faa97370e4c1c88c3e972b07140e18c168bff009c2ff830a9713326c0688c629707033c6154b4984263ab2584c52307163da2583ced717d92ace5ca8c7d01ea30120d6cb9d03592ab65838b09155a07045594b09838607145844b418af23e52592c42506d12c561678e5a960f2ac458381c7162920a62d384c110512c6e2608580963338a42a14af78042007c1164af588de0d6c7b18e8895e70b2c0e98af1821e0b0a576c02301da41a2574c01f037208ac7128d6f01da0eb2572c3611f812b8e0dc82cb15c301a40f44adf82ce3a2256ec2d102c6078a56bc2db213a433a053c217014e08d2569c5830b0e10fa567d0ad12492b2637a8ae90ace1362332c5930cca408a562c3c107e9218e0dc886295872a2c2a48a42957f0f147274abb8312067a55cc5931cd901ce0438072941b16ac14749fd898215024d4c10b020a404a4a8c2ed12a23eca4d0c2a31cb52546085906491ff13042ad85409173028c55e48a182260a2a445c5f1059e0bc472d48579ca22156088845c9053156c28b48178ab63e62385c55b0bc51bfe2d290268dfb044486d46e18b4e156c28c46d5842a08d2354c587221d193e2f181171b39193623a8f348c97165c36a85d488b70b8410c82aa873f116c1614145837204441604129873e04a40a24459852638ca1cfc0f702890dd62c48580862727f44d082e112a10c2e03a804e85c7351416b8e10854f3c8c77b420793ce3f3453e41af835e03d40788b9a835f2e2407b8c82835b2d9460780f317f505165cb80f1170904a607a8c7e81bf00bc0e38f7b1ebd01de2128076814b007405b408ba16e02da03bc30b040e0334189808b0942045417f849315c600b403b81290c9a180c30c8061075e0ed45708f13088a11647888ad68117106c1858077040e124c17f80cd062610dc08d80510bee11ac2c384b31bf202945728adf15b601241f081290c9a192c30186b501162b5c0878add03e238c456c408b95ca036c0458ec11ef902962fb811b08d612cc6fc841b061601dc103802d09260bfc189843700a2161c0868ec1014a04a4326864b0c06186404580df00c2017c0d681af00921ad40a28b25088e2ca20d7cb45088e2d020d6c39f16920f845a04145837e0a9c0d781451636111c58c4145837a00740a282770195029603b810d0616) (ReplayFast.packedGroup 6 0x354e6a68d531fe53e061ec8fd4972b2e540014d6fa18a43a25ddc10b0bcd291e02a805117750a4660582f1052235ba467c3cd1f020f22446c88d148e1534467488d8a96223286dc54b0a9222fa86cc14b1c1143360db84c921b942b62d484891f2542ae0db8148a13f059c7a1437386e60c125f1c0ab17c52b7e25d8ade99033204768509d823e43ca7afc0dd0cfd23de47b881901ba239a5f1d0f717c519fe16b867f204d37560578dd49beb0e7471245fd820607c47af8df50bf93c861848e190d2e158c79049af926626ba84dc5e70dde422e2388dbea0fb0e740d58e24a0d31bac34b81271b6a41cc24c41f5a25a0c120d8c1f5026a06c2831c3ad1c4938561828e151b65208e41188670156242a824c9b10a92272a81ac54913bd31be06e80b118dd404e06e907d0cbd3c2e06e83ff1e160ab2412c827104921460ac81650045209e809885105c2209a474c0ab015a23a24dac9cd0a9226d273ac65f023a453a389c3050d2e1a6433587131ce937566ea8ed091af239c70188d682430f940f981211bcd31960558b4898af31b462b84d518c9409e16b82aca00b4014496501385b60b5c41a500f9826444c6284b49823a2d22637d0f718dd3f4625d8fcd8a663ee27e4c9b7107e02c44774fbd9f7a19120fcc1f903ee33027e0d0f5108d3ec65478fb1110d377607890ce915323ec49782db1bb9227644e88a89d07036c7414f9985b6446a42ac85508c53e56200847d085d3e3623c90489f0b0b846db417b83f205ea5f4c38717d10516165814493430b3c4d04a1d8af62872316c2d10c593df6237909a9ce70a5c44546e189821b82185c0270615284e2d78a129c6b119c73946a380a21a8a53cc5331c6904de23581369443089c8664a1d88124362509c58d14f10cfe19a833f085126965098a2108f22872141c9a5034d09f600f80cb04fa0a0c71e4f7b80720cdc1e183669e9701e47a54311861a0c442e54f339e6633e27b4cfd11bb53d8e8678e151b813d6e16b8f0c9eb30b547674b67818a2d9a6d8c5f11b613d3e0628f149e6b168c79d818d1e3d27e61fd8fc913f13c8e65a85c119453c5617082191a710a9e09182a69e23061c0a44f0d84323b3a771c59705b637dc79185d49dc311b43474ed78b52415c11182f71fd13b160c28ffe9d8311b47374eb985ae0ab40788c5c9d6304746a78e15219d31be05880fc97132e2458f4b2d995231bc0688b2c9d5b156c7244e9f8b520bec14348578752215c20580b9007a00d477d4c5f8aba14fa629c42518bd2c9601e8b248383314c0e08b749d270a4c05d4e6d95ee38f2732c0c504c5396e08f8e55818a2fca721c1bb029138fe01e84251b0202f271bc1151f6538ce2998f309c63325c62d80d11621386e06e811d05ae375c73282ac9c2304b456d431f85e20c7a6d8cd6f0bcd0dce6d8825e86a70864383403180620d4c1b980609c1f195c702c57b224137ce022804301ad37667698dc0987f1cb42ea4351871a30fa1a6c35114220d3451b4849815602bc424456b896e166c2b54dc78976195c7a18efb006e075c0334da98bea0b3484f4d6f8be2042c1904c838e4e1a0436c8dd890ab21540774c5f807a3fd41b44c5380b2070462981c718bd31f671e837698ab006400e80b8987f0ee426a8a08987700f47134c258a621bfa610c0391c4d30162fb8f06935726ac093899293bb0b5c17089dc87430f741d04c03859630060dc900e97ff0a847524bfb9cee05c42734bf7806a01a25f9c0ab01aa422c6d24bf182e2109e2e484271d3e09524a4c93712912fbe2a28f1503d1142e2858bef0a5614a45494befa1562a525f5c02103792f860dc82cb03d12dde16b811d15712dbe20290e496db408c6d48ff296d70b44863825496d30d747bc4b5f823a3aaa534cb5f14d12d9e2db80d50c621c625b2cced19ba0aa46484a698b1a16445344b6385a23a4a5b0c2d102c6116218fc2cd043644dc1488e0f063d2d7e2b08a7e96bb007c00d80b696b72d6c05680af103d2d6e43280ab120d2d6644380ab12592d5e6348c33019e2c9a5aaca410a922a0a5a9c47514d52a9e2398a7c954329fc8488a88944f0b1c19049f98aee15fc144499f821a11042d28288927f0c7c2fb8440916f130425d8534906f17d4798903503260c7a352c1f50d491be60588dd50831109e1ac8361084e4302372c4690d7b162487e46b78a9e44ba130c2e10432031413046af83721512349cefb06aa198e01184c90376195e1d485448c5b05bc05a82548c3f171430ac067079d15662be8575050d155e0b38fc68a2702ec56d4511888e20da286c2cd2271142e5138eb91461038610e9144810300ac1c7893e800b10b404080e1000a1abc30a83ed871224fa12dc36b0a7d05ee12d817a87a7143428a8580874b1adc1d24081818e18b407040118a161442007c5df20c5001e113809d17c1000e553800300222da40038b65071e27e2001c01116d2000c1e98b67000e003a001caa70a262d5c001805316aa04345bb400380062d6c2ac801116d202041f680030c3e2d6a289c01116d202041f6800316b604140848aa716aa2d8402981f90c3d02060408aa687db2a9c275800716ca144c1bf836b066a2d9c5b1805707d9144e001855916b50fb60158e20800f000c5ad851316a6044c5b081f900222da40838b57010a2a9c1c483d5000e)))) (q (q (ReplayFast.packedGroup 6 0x411e10882332007052c89e4ff793b226bc4ac8ff710b1320e17090ef08ea03746414fbb81fa01dc080435387fe0d4a50ac9a508ea11f450a4db79e3a28c2156c2e11aa237f41568db69a73031469c42ad88e23eec1564fdf818a11f46cb4fbb81b63e2a7bac46b1e013c764ac89ad02de28cc1308a169bbf0b8410c858d1aa635347fc87110e1e1c6c6ef86810cea1a741f2845b04be37dc04186a493bb11b435e49af82de28ca4aec5b31b66164c4ae494586c60da419b8d66926724cc4a2893313ba264a499c9af05ae24cc4ae45218a423922004c10d00113b7608e8bf28daf044460542918dae113a0b7ca2902de3754167816f0be20a4486e9178973b07fc7c1416f93b20a440b78a29173a17b46ea8e4b059643725ceca2902de2e740968a31221e3754165912b0372142c29a9055194e25647ba82a4973b28a40b782910b0e17bc2358e6f1ba905be4ec829102de28a421b85a10bda21644d68a231baa392c86e82d1173a2402626c11d18992e7683480ab1db905be220885913b205bc7ef816f0b5228c45af82d5173905be4ec89ad12b2086416b816e99e3156c6784e7981422da4011416f9462400c50b415f85a210a48b28407080a05bc0af80229cab0fd42594cf19f0e0ddc4144bc782123e4a5e1c437025917ae2d3855b0bd50ed61688e78876339545e383b507622f0a5e3ccf107722f1a72acbc919fe0edc6794c55821e2e762468f9296df167c8264a2f85ae049c78e8f0c92a314d40d244178af62dba148c291082e10fc15189508dcb315412a466185da002414e810520c918ce08e8e54882f28444ec843f0bda160c14884171452216448080b11baa392c1658da3037244ac50f9055145e0ffc3308958882f105c21f829114522164511821d0bda392c6ea86e50372287c18386cb1739105e21f85ed0b060a4451488590c662404058841708da39bc45d8a17029e3dfe7aa81ee882f0a4421f863314520d8c1a68a1710b2240405885ed07fa105c36586731b4a256480880bb023a1294606463390b2285c056811d0592372c36586330c9203f406d80d520ae03144ac4f7598ba0b548848dd49cc71a347314defa10e37bc3764e4b8a92282a6f7c5911bdd14866f4852085230a445084a09823a02ac7254291852245e42348a091eea3ff474c4f75a2f228242f682911efe28a4511910f1baa276442c84690dca24040588a171b963dd436583e70c92040c1d4805907993dfe1488c6f22f128265188291091e3dfc8bc8a09052211a42a588bb1ada15c473f4f7f935a0a447bf84710912285c2c88fbb12b23f7c511910f1b113f7e29191810a153dfe14889ad22f23dfc21c4fbb93b20b5c8878c5c9eff27647bf89590b520bec7c94f7f9a9a1c443408e0fa04e351406d81ab1c1d28261488a091e1710e4637c48908d20ea473f84610aee28ae0878f929413411c50448bd9456152c45e44d1898243b2148ca1118de0a448bc8a29143e26b46ea8583059e13426d8c1ab0a8131be508829122f226b450f8db113b2240442c811d18dd36c66d88e99945237562a588ba9b63287c2c182d109a33b8442c909d14450a4650884d11d32142c4d68a29143e0a448028dd5143d0a462d385f1059a0a4414e89591b620b5442c8f0b08e245b274cca3109a228a44d68e99143e37544804e99935a0b3450f829112b2164c6f0c3ff0b621c44361835386a613347bb431f8b520c7a268ca11143e28a44d68a3113b23a64291850b09a21b840c28de112b13a66518854b11760ffc7bf895916c2240410985b71fbe1c4426b8e989eff3dfc2c98a2f0b66156c4fe871103563eea8c0c1850dc13dfe2c784b704323dfa8bfc3ad0a7d422600e9088a2fb20a46ba8eaca2f713042ad8546a2f3282c823c54914513bee0dc90470d5d1a4e349835d1df545de0368ef5006e3d0a8bacded057644826f6c3a90cae150c2608deca2e711a41d4810f08c144ee204913b0045198e1b3912101da198a8b8c68d0b0145be0b58e60a257156c89546b783561ada8b6c55b1e0945ae0dc86af22d315f40e14131865604c28b3c17103d5429623690a49d1b17dc2358e8ca2cb457c12a4f859aa23e128b1c5871d454136062821120993a5e2338e96a2c311141d6471d9bce153438e515f8afe10a288bc211205117962f785e49f1f16247b04d8b8afe094266fc3e71b152fa676f857b1cfd2c1e2018e7e948b06ec16148cd919a1534522455f8da2157a559c55d0a81243e4878b4d222e34aa48dc6010a89243e7c78be9168d243608a81131f6521f66538c6d01a22caa078c0f1160d03de439886908fa21f2078cab301ee03c45bf43d9921a243c48d407387b201ca5dfccdf1792021c5df4cdf80f201ec66f515d979a03dc653515b80a2015c5c644578b02115c1a14e4d85960af2630cd4b0851314617089a28d133144639830118c1180e72682a90d12180c071440b8b02102620584090045453e4c689ff05ae274a5edc11d17b50c3e187820ca28b14cc37f5139878e393a896cb5913a627fc4968b49153d44a61b781aca21f276442c8123144543f63478440a1ef13240db8540a1e712841f94b8397062c7a776c2cb0372079a491c2d11dd9209e20580a0904b20944138842921f248c23e890ea1d311d42398a1aa0ef362c83b8e7e9da73b4c2d850dd8b0e38b27eac2c70579) (q (ReplayFast.packedGroup 6 0x6c05c4a259c56095a143c21b0b560bbc1434a158a0e31f24d2ca15134a43a45124b098312069a487cb09121d43261258429067e15dc2bd837b031a416a69bc3891a6d3cce8ea8f3307260e345904f3396560e3c67b4cef94f62a1c23e8a9e954f43245534c859e6633bc6428b26a3b30d6c1f94aa79656340c1c48cfc94d72a9c535471f88461c7a6d4cda902163eca8ebc57d06894246706825095430fa45264a6b94d62a4423e8aa0954f42445538aa099df33bc1c08b209e5b3cb46804d65849e094401d8d64964b00f4592801f017147566818b27072233ca8e1d1c304ad41662d182a120b13f667ec8b048dd31ba42d950bb910203745414eaf9d5e130c85d4ddd9f32377432f510781ba0b9a837d06f220d0d4e3618352a1831194347506f82e631820b8c17104aa43042be906ea18305c412a8b6b0afa3f0a7dac10f0bd13a0e6f2916506c243025f8cdbf1d063ed25b1c401206527c65f8817113e22d8c6f28361218d474e0b084e69163047c45851d18fce39643a351cf823a2fea8e6c359218d472e0658adaa39315dc7c951c7870a2caa815c11d205512f674484bd15e92d9e0518b66a00321ac4268f5b10792fee427812710f527c61688ef917f6139c2be862c90f321e408e900113e146ce2bf91b29f2b165c7ca4a2b8af228aa77dc2cb1df50c7e2f8831e934317d44d04a2d82de28b26e0c5ef1b81456e029915a9efb10147be51c5884602ea41bc299106d00161c4800490af11a442b489f8436227a7c0c1f31f013cd62968f34a23b164c88e498b8106262a8c8c52f232121e6426812710f1470e01e8e2aa3833d841e84d279a4e34b41c28b4e9a23345c59b83851a2146de2bf823f236d28ae2bf8a2b22a546162d39184883f160419d841f06c946fe2bf8407080a425c1294f4b80a23d2a8dec2db16bd46162619184a37705a401e8256a37315fc8dbcf7d236546d6706909704ad46ce10f8e0d16d2431a5e3c489178e43c2851c29d059a15fc2038405214546c610581a8a35f273c29289caa35b21946e5886ca35727dc29289faa353044c08383208e3b164c38e502b8b6a386438881ff0c8640ac0f551a784320ac2546ca8b0a4a2a328d2c8850a4a22028d1c09d130614944c351a1a342259a853d0a70821468680d88309e1b16442c98970993708444a04c2b85fa04b408c49a7822a044c2f349818b26163c4c04893963e326c0698c2a8627224c18948df8b26237a4b7c58f12dd23de47b88d692af255c4f58f0d134d1b9610f86e49f2f0bac7cb496f8b22164c4b74f1b9e36078a4aec5af12b928ae2448a2aa33f158485751978b0e11ac60251918972439a79ec359043e3832584cb091e7a2ce41c68b42a1934324593838b19f146062c685d29f733ddc48e4e5188ca2152529c40901d23942524c4650d79178684b80e08a330d2c524409d8a4614642c285e10b52027425d8e2f21c60d8486285812086352a26fcc6108d61102113c58509be40e204ec5e10b5214642c28523097646047308e2f1f72410c0a5816b2322089c2c0809d21d60bdc5299196a32312ec2c29190a33b04348755197a32e3f5c2da87110cd6382405789b6a33716bc21f49138b22163c4894a538b22163c5295199a16e02e28cbc9010a5224aa53ac5231c5d178628c852309763ee47178a7506b61784294918d9176153450545e18a32148c25d8fb91c5e29d48719043231a0d6c2f04f398a9a240a53ad19714ea297c2948a1094eb29d42948a330a32148c71783471e72285a53ad1970a32148c717834715363ce453a51978a32148c71785ab030a46566fc8f1ea32705ac22c5191a31e44d44c283390446246a8c7c16d02ba008a25ec4bd097e38328c6c4b906c24012861c38b070e2b42429c12321852016402854d10a540e620d85809e3740640f34dd988f236fa529ca532072244a6e0c5a905f612342f34cd39b821c6c34e87110d020b6c6ec8cd31bed376e78d8c608e3b16d438d869d0e321bbc0938ddb0936386418283d7010e07c438e518b88ca172a8c4c40308ce21540498462a30b352c2c051098b0e100c2c050058b0e352c85d40f7815603da75dc01b1d75383605a918898d304442314c2198d203445934a1d879230841e649af807e068a333c21302963832102c667040914662d785190a5626bc42c858d143a40145b08dd4a1a7024c07750b18ac242c27cfc54b11a1287605584d31fad24162a58810902f152c46a4519a21e14644828817152d241628c8a710b5616444408523030a0a5c88489cb21ea249410d90d3230a2874541451994e216ac440851913ee353c08e871b0d3a0c1416a890513ee220408e8a711a9e1c6c34e830505aa1c6431885ab152e3ac44e58223030a3e7c14782930182249405580d4a31302cc0114ee585d2289a50eca1d1dc9461e49490f51399461623e8401050e0a2c16a80c10c95449606d9124a3070434147513d898242ea887c5af0a15442617482971f3d434e10d850d21a61836048828a8a3316bc291850b151616ac26081850a32153c8c08a9714e211e430650d3a12e44da83bc34720ed413616590d292bb36dc7fb82c712ba142c8bc8e9904164132823c0930171187e1d3861e92bb3a644ac816f12ba1c443358ff71b6e43b48238900a1db06e410e81c2a09b06e47c184c10a8a05941d382eb20d9) (ReplayFast.packedGroup 6 0x266250cccef0a56260c6a989f6942b2f941c98f2f1689281659b8d1b0712345a4edcb351a2a0e2468c45058a0a06a24ddc5491499251e44e899d126a14ac1a784190d921c6485785b0926b26ec4a382db05ba24d24adc1bd0a891bf677391b48a2b119480a43b1950629746f18880817f152c46188c7017e2352128c98d018a29ea05cc251043a0a0478b813d02d230ac28a84370172024c15f81091d4a369c37e82c30be64164874837b02d6477c75d8589041a0a0c2dc90b70a7a3d848c58d630e020ec46428a0490b73a9446645158a2a10fa2a3c20d0a8d145650a810904a2087475d813d02d60a0428a8ff713b6286442d8c4d12b52856128821d1d7604f40b58281057e04145c485151fee276c4ad82dd146914561288c2b1e2e10942c48da91e2e04f40ad8e0d043a3a9414085891c7a16b428a8507041a069a2a3c535050509461288c2b0b12151c722892302c638ac00d91c3050230ac2c4843f0be64164345837b1b522852733c89d1b1715244b08a4f05c226c26adc46d0d7d151e2c48c2b0a8e17cc6ad854718eb29e44664a1585fa3a322a3c251087d0f4e2a4896084a30944615846b07a612c435e43d392461a2c752821f1c1a08842bf846b05020bf42c48ee701de172c251811884af3cf47334251985611ac2c483d304ae09446c5815b02d215fc2bc857d04421a4448d43d3884a02d405983d302d639dc27343d3816631d484b8245185610dc6db8425083a02d42c4868d0b0216b46d48581067a143c1e98a150a8e073c0d34c7598ea093a6d4cf61190931d605a8c75119934de1c28c9e985710ec69b8ea5044208742bf821f124602d46d48ee701de0a040658491185534de69b843a9d1b24cc5c44c75843a431c5f58c749d07339c1c38ce88c3f0d5430f90dc9a6f3a0c0ad81691b52131c6a582810b1234dc10e8581041a11042d185b9050534de0b582811a6e3a32773c01f08ce0eac42a4d37803e032c0968c7b1a6d3aee0868113057d3a367be88cc9d073a0c21d4abb841a2aea741c24f04ae04f410f8e0d18f60a04096868b1a6f124453587009a6306240d24d0d80ba03745b84c7b875646225c1cb831022229446188cb213a231a63ac57d218e318e1d3854487bf13041ef4c0f94ba3b445414c0d949a152454a43cb8796233686d88cc97f3234c2a58a949707152c4408a8b1396297484e8a8296a325745184b099706318a573cd311a6e2d42560c90f141f10948824985996a0e24659493fa01e034c5604287927e0a1c1c2838f1a2524fe6868b2f0712342a372c37f121d0a7e14f8ae6835f06b45558385035e000c37280f317f11c7e7898c5e8dcb30341c28c0e8cc30f241b5890e8a1b007c1b44345884e3a0a14eccaf167e034463a4281853a0a0218fd11315cd0b3606281c084c3272c54b898304c229c214fcc7b071e31d2143cb3107022cca140c6e5059a0a0438f829f059a1b94140815b068a0a1c0d391bb1dde16248518da9098e0c7c58483df043a004472443df9d7a151218fc4c70b12143410d831f1d76317a1a2d1bb066e36a2143c18b02b60b3414091bb1d1a0a7c3728589050e36a400f8335068a0f7c10e86610b5a26121efc16b1d1a1b9414f8281050e0b340ad91bb1b520cd41aa8db707ea2a9a1a2c2cd16821094128428783160b3414091bb050e1b92140c29f1dde3a3437282cd1c5e0a0489b8ee7027a095c0d2857f043e36dc05a8da903120d146f483a707ea243a140ce8d053e1b94166858902d2056c7cb81a707be2c24286821b01661a348518581050224fa1efc29f1f2e069c0ad81691c5e3bbc37282cd214636a41a28de9074e0fd45074345898216241a283d30a2a0f7c10e86010a8d3e5e0ad8169053e38bc74686e5059a16240c591dd1bd2428c6d484c7074e0fd4487816f1f2e451c8ee82cd0dca056c0b48da9053e38bc6f483a707ea243c0b78e8d03163e5c00f91b09f2f47b486b8db70a763e5a8eec15b02d20a7c77786e5059a428c6d484c7068a0df426383450b1239242a291dd043a06f2143c50d063e0a1c05991b1a122073c1935091a03a0ba408682849ddf058c8d84e8d853e1b9416685890bea3bbc2e545058a0a067a6bcc4ff1c911c7e2128256853f0a7c3728e8d08810a7e37282cd053e1c7c12b429f859a17d40cc8d79053d3bbe16690911ddd479e8f38b10a3db061414351479b6e16b48a351e99bd2243a848c579084609426d4d0c72121362e6c58428940f11bc1e746e59b520a7416691f1140e44dc37291c3035247b47a18534940f0a740b5816902b6058c8f48a071d3147a61b48337003e131c8f48544940f47c4503837d053a32128f4c1bd01723c5a6d4c29d059a082c8f491370dca470c773813d1e8615f40de91f10312069429a91f31b522aca4ebc9d71c4201d45e451f385e647ba8f8cef1087d47a621f8ef102d20b3414e81991dde15e412880b9003e0dec0b5843b214a0d8c1058a07141f243c74c4a07859a16248f44a05941e281c23e8a04a3df06f455951ed9de22aea8f5cf430d2238925e5c8bb134a2f2c65e81c519b547a67b0843aa3cf331c1c48ccaa3bb47741be51e59bd2140c740400982260022193c55d0d1a150214fc2cd053e17d419351e3807a46628f0c5df0b59477e01e8368a3bb0ddc2878e3ca3b701d403e8b96a3ab0df41a250e9803e))) (q (q (ReplayFast.packedGroup 6 0x16241cd83cb0592342a1e5c53505fa0df42a384a9095e0f7c41284291d2e06bc20380ee873714d4487836b0795092e00882490542060c597824b0322350c1cd803515ba019a1cdc5350b122d44143893f06fa0fd4560424b802208fc12582a10306142c29a828103460e6c6d381d303862acc6db84c709923834592837f128d0e6e00882a1030614d412581a3049208fc5978281041a0a1c5f08db70a6a16247b0890f0b5a4212143c4251649098616881ea83072cbc2c4818307360b447b04183830613045978d1108d60984143801105420a041cd816305a21af48768ef905fa36dc4ce842504aa106c25185791bf2145c28e89db032233bc56e853b1ca10ed60e080cf1559060e5978d1108d60a1c00882a10b120ed46db8183047e092426143b5965e162416490ed1ec234441308287165e004415088bd0022087416484c108d6243c8648de92216143c29f439b80220a841308bf88587058c5fc42618502004459784ff1a2242bc7fb82c304c216cc38b86b3050e11ac0c183b507ce0d1c17e84ad095e0e6c59886bd11210f060698caa876b11ac0088589076a088411d80cb0e120c7a1dac41b05020bf41e08a05076a22421e0c5890a09060e26082a11d2e10a42bb840520b6060c0c6916505a204fc26f83770a8238a4020890f07820d0a161cb2f09fe34441408ff7050e1624164821d01c2056c0b48d4b0a0a3d8400880e1031a146c2a7846b02c6002410e82c905020a842c482c3057a14ec2e584b1094638d418f852b142a286454b42c388d6043c161853b119e2332130c52b04c113fe688842509fd14166f485091c9113fe008823f050234441248ff7050e2cbc2c484c39ec213042c4890f083a37a4284853e850f00440cd84c305420a1c5978d1108d613fc6068f7d06ba2dac5fc44ff946a4592143cb2f09863444140801103360384143889d09fe362c0708f7d06ba2dac44844ff81c211ac8b282d111210a1e00882810542148c2db870f0cea1c443408d110336130c0708db7032a2cbc2c48287083614147be835d09fe431c1df8d788a0b27a400885230b6e1c4434084c1033603840ca819d04aa083c2bc85051aae233456e81ab055626d2282c4c10a06148227fc4c101c2148c27585891efa0d745b591b90b0213fc2838e490a823b7c1e181ab037a007407789570a0920be800882e92af0bf42b2811b02163aac4ed895713360abc22d80dd12950a1e260846b01c20bf474b84290aee101420380cb01de14847c482870bc312842f04d1180220a8421f4a3585a22fe22f0c4af0231130e008819b165e0a04150823f049210fc261841d0b12130427f910b0a0e36dc26085e105fa10942c48f611cce0a1a2f0c2fd084a16247c385411ec238340db8891050d130e00882a1033a066c0ca843f083a02cc05a823f0b1213fc2618011016608fc7c18e43146a1782685c8cd127f11b48e0431f927e0c7c56a4b35966e2cc665580d31879178670685e0965f004415084408a8f151c688487fa08634c2311c86b06de21fa2a3c547165e0e2c685454787220e0c5984327951602e62a588ca802302e419380110c46151c7228a7905a20b242c484371aa6094c0b48d368a8f188c05c82c90a8e36dc0b58da88c4702e42a382d10c4629e474c462381720b242a389991b6d151e14080b905920bf474182d100220df42c4816b02d209042a38d37064e0934448828700ce2cd41be810d0c46313269bce271a6e0d8a2a3c32701723a0c008828105a205ac21b85469d1b1a446b34e4594f20b4416484371c8a0d8a741c011050202e416482d10aba3a0c2648aba9d07150409f8bea9cef0d848e64da99b5210fa722c97f23bd36a60088da91bbf10941294da98172354e16882c90afa087c8f7494785fa028c4a38d1098eb043408a8f8a9857457c1294be5a37e10a259ac4af1711188e25781ae8a0b24144278883107a377c417401197b200441938b35087d0f7e4128935015a251a008c32701720a0459a82c905fa0b442e485891b6e00448df84290a0a056c120889107be44d46f48623077e3af474184c10a8213fc5024505817200448df828105921304168858904a615e448d8de909a2083428240118172093405a858905920b44121801103060a045f540118982352c0088933837a1502008c01109fe0692193c93301720c9c120816902d60b4416482810b122f946158c751c4e34de1b4857512e931d674c889106fa0bf41fc8286989b24144404c2b81720b24168832702b624cc0b4816b049a0a047be9097112230ac24882fd14d633aa615c3a914a52f960ad82c905a2171c82c84c112b60ea421c84911bd20a04164816b1b6e17240b4815b049a0bf41688c61077e224453589da926702e4193816b13d10c9e1938253043e15f405c82d1059247bc05c8933064e094c8dc85c720b2110a193c43b17ca02e414082d1016a02cc1938beb841a067a193cd43064d2f9605c85c720b21102499c0b905a231d45f24313904a24cc49b912906252f965f28253043e15f405c82c905a22334730852f23dd2f9605c82430b122f94730852f09763d0c2d6841e97cb02e44f4c2d11199255657e8d3719390b364aa88b5059a27a259ac5f320b128d67c388cc939315fc8eb499982d63d0a4bfc4c712eb2fac6314949939227d416b897e926f25d44a482e1126e) (ReplayFast.packedGroup 6 0x33c0e68b7a81af2abc06b817b156d073606783ed16f100162d78441000a016e08d8e54800b16bc220805b16fa12bc002405b805e2fb462480cf15d500be0e6802f0a2a016c4034005970e2e3c5c68b7117222aa40028b8a9017100c22088550912454c29d8fb482af025c140816b0b5e26647308525033a45dc21f83591cee0d1c004801d02ae06f483141578a46007463a882701b60fd463a85b70e1e19d438b86b30e22190c2d7844121e2046c0de8157100314543ffc54d10b9145640185151001055e07e80ff076a1ffc403402f805e055a403c89511462ddc4554157839a055c32a861b00c61ffe1dd88d1118a34ec45d433b86763db23f9c57f0af2246c19b8a2b0759149604b816b1332149473b8dde8f6317748bf471d837a47aa292c281012e05ac4cc90711575116674584590b9204f42018ee71c1a06041038c750509141e34689750045081e087811708bd02e62a58806812f02e410d8507012e02fe2d58708812f025c28380bf1e2e04f40ad8524817f0a0405f80b9013a0f7c2a382070e3a2a5a103c905102e2d7c75882068e3b272c8de88808c2b08340d445099d1625d4706818112a10dd60938508817f02e410d850706ea0b2405f813c86eb02e42d48507012e027410d85af119a151c23787b10c2a094c5f2814b068e14d42db871108361bd41ba84b509b242ec648810d0e39185604b80b90436141c2c480b5016618523d8cc6f08811c7617d82888e0716442c78a6e8c2b16a40b4c68d0b0243440c08d4a817f16a482b82f72339025e38180b9013a141c46685b70e221b0c0b482c91e2e227c05180970126448405f41698e0602e404e85b70e221b0c46685070a8e13445c1846d0c2a05a474580a3017f02fc60744d18436162442b83a904a6056c4ad857b0aea448473f810d09a2437a384c18521a11c0e28380b90e061c246e08b828e1323342d78f0a8e070b2476b46b7896e13ea30ac8cd0d861b6435b8a5d150642ec30a46b78db21b0c2a586911186231c30ac6ad1eee0e741a386148d2324142a580dd118d13463008dec8173134405c88cc8413082407244d18502134230fc55b091a3fc22a3c9cb0a962292287c8790a1e0f7a283c8cd0526141c05cc0090b5e16241648ee10171141e140829309a30024268896f0a0e0f7c2da870f0cea20bc4e5811d1ff2260a268c5a70ab639246f484d08a2b1ffc7ad880a8a0f0f7c482854b023a22947fc8898857b12242328515227502e605c8507027a05a410e82c905aa0afc78b82bd0376411c292c8cd0a0b0b2405a861f1c1902e610e82c90a0e0b5415f810d050204b400485050a8e02e4070819b09860c7c292852b2346469454687f50fe61c7205cc21d05920b5415f80db0146241405c854b1fba226473586448a8f087416482bf021a0a0409680db001221e44c18a8b1102353438887190c861bbc07e8499014611c407085eb0336142c18f4519823a03f228bc5d71f0d143e48281230171141e14085070a09142608e880c8a0f141c2a58899120a3f1405c450790f231744c1450585020f7a261c19b031a1b821efc3df116512061ff8f3e880b11c471a43cb929224ec460439589022b52092c519145901ce346910880130024140801105422f642618073153227fc4c68a9f13a61654092811d110d052625d814923d504968678ad70d2e153c3408f4d225d01ce14084c305fa00240b58e610a462f6473e85b30e221c6c340869d00e62754500898f05ae2ae46a28219060604945cc8e4701a22c32039c281002200245ec8e7d02d6398429185b30e221a0426182fd13320de40ce834700e60f2c33e854f225e06ac1e58e15080a35145af883080e716cc38786750e2e1acc4ec89fb12a6268c3d887b31daa0b8410c825f09ee0e540398ce289bf1adc33e44c3801226640b5828100220a84164821d01c2092c26189ff131a2a7c26f888689ff153452644df807a028c1a3811d1dee1c0c34b854f0d863a0434880b308322982261c00902d6038414082c9043a092c730852313322f6473e85b30e221b0c26184ff007a222426f8b5e89ff0044004899902d60b2410e824b05422f64070803d043a0b24730852309fe038401e84bb0b12153c74086910b5a42da261c03d0986028c1a380b30832278227fc67d09bf0b5415f80930987008c1ac90e8880b047441f43df8a9627da1e5c2db05ba25021e0c4710a9e2fa2125c1bb04950e6e08e881284b70eb42a2424b95e20af2123c935126e18244ce423d8a96230a0c1c1090965002614080110542060c1258b510a1614d4597858904b600240b182d101c2095417e8379047a3d84502423d87be22748dc8d8a80130a0400882a10306092c5a8825b165e0e6c0b4800900222cbc1238f8e80130de41cd8b510a1614d411e8067001108f617e88911409002629a850b0b122514123823d0b5a0cec1b38e2d0962002418f439b96a2142c29a80e105fa224459b8c3d06f2281425783c084b7092c00882a1030614d4597828104b6058c16880e104aa0bf42be815f07be151c1b58c5e82bf11ac0af425b84b6092c00882a1030614d45978281073601ac0338ac5003605a462f837f01c215ec17e8f7907be151a1cdc535119a11b4330425b80220a845a8824b00220a840c18535165e0a042c4839b02c60b4412a857d1ec2157412d890e8737)) (q (ReplayFast.packedGroup 6 0x3c410f806d124606f444681d320c503c60368ea501e223340b58999220a094a078c0f100da3a9400282e304b602cc05a80730b422232171c06d02d6377c4cc40f181e2096c874806d1d4a08fc466426184c22202078c25b016a02cc2c480f10b420b3620e917081e300140368ea5111a096c0368ea501460a040028a7900b603c2130c9cb14ba440c541425b80da094c128c16b10b5058e5f38f2880db09440b1806d054200147308c0c84af12941274255835a0e2c555425185420014446806d22dd093e08485e682e317242e38115020e3952036c00500da067456e81b702e200bc1508c0c849315d42eb853e84770014606417185420014606806d054227c421f402f805e2662036c23b00da283c4cc406d833601b412a8579054205c429a423f86ca266211dc005054222320e9c3591331060e4e989ff131a29ec5178a8e82e301b42c48999097605c411f841e82e3066c1508345087d03c627f88b5114e226c4098e1b119101b603682c90542006407881bd225e14d2078c17100da005c14982c90012162400282a10336172412480f1003208ec0de81830af6100c2a2806b008218745e3843c8307160429b885482e301b40cd82c9003215d4140800505260a84004819d0b9203c4499806b02e103c60c18097803600640de825a80db03c411d82a100da025c45b9108812f08ec15080970a6907362a08543098e0eb2036c2930012171c07889a700d9060e25d888c82bf04542f340978b1238ec4cc406d852600242e382c901e20704036819d03360a84002828103060b340af80968383043c08885e683070a84002888d059206f400e85890c020084206841b133105ee2e485c71f6a117a0b8c5770bba117c22e80db021a05c2078c06d052600242bb8249059217242e3819d03360a8400282811ac2266421f8de5088203c48a9848908ba31d406d8fb502e314ec166817102bf057c1cd417182be229c33f889a82bf09440e040f18aea1ec483180f11d0217a46af818281e3177c0de801d019603bc04b811b110e453c2b24097812e22d4453889b10263d7c4644097949a221c54382511a1a274a002c589000a2d840b182d10012025c2ad80f1049e057c7708f872366448a0afc00505a2058c078824f0afe2d8400480970ab605c40af917c82e300145b08009012e13042d3855b02e2064c2904171800a058c1408b61012e3f1c0048ff705a203c412789231d5a07ac5628f7b006a431c19e8c8481e300145b08009012e156c87b84c10b4e0b440b1858902e23e1c07886e1032207ac0328b6b216e008a078c00516c20024078809682e300145b08009012e058c07886e122fa05c40c8826082e3156c87b84c10b4e16240b8823f006a102a0b8c55b05a209542bf815f891e17ac782810f0b8a117a078c4c10b4e156c0ca8520812f00141688163012e093c10f8b6101e1025e2c4800516c2002416880971dc216bc21e800516c20024168809702c63be48db862d0d1a05c40c890ab02bd05c6002809716c246dc316800902c62b740db815f85a2437477c91b70d1a008c28b910a812f00145b0816305a2025c127821f01e305c46984097800a058c078809701af2b8c01a8be0812f025c0bd9122812f00145b0896f0b120a0416880090bde462c0bd80f10146025c0b181d301ae07fc5fb81e90356057c0e641d38502025c0bd800516c225bc2c482d1001217bc8c580f10146058c29181cd8b6e1c443618c0f235a40ac81a417b8502162400282d116c20024751812d01e2058c05a8ae1036e383463d90d31df21a3411f8d4b0b021a2c0bd84230d7905ee2ec85db023105c62d780970a6904be2d7853481e304bc002816305a20954110809716c200242d7817101ae10f42be8a2b01e22b842a2801b075903c60e980f082e304bc2d7843d050200145b082d102c6025c2918255025e083c0708009145625bc2db87110e1e1b0c33a817107622d542668549090228da0b8d0a714aa27844b38f5b136d057e8d791ab05c6468a078c0cb12de15e42f78a2b18aa055c18f91a501e2134c1d8415782122eea0aacad9180e2bec0678c4a825f0014097815f224d04be00285af16c20b440048589084243f206bc00516c2058c75a8adc812f00145b0800905a2058c2c489991cc212ec04b8171097a0d5c1af90c71d4a06748b383c70786035c8cc4097800a26641688163012e04bc01e8257144904be00281631cc226640ce8add036e00ba06bce810bae39c204bc00513e2466a002c09717b20012047c3f51909001604b816b000a16bc02d8079897a10fa02dc589043605ac1498e8b133212ec20f85a9220a116438f4005812e05ac00284bd2335001604b816b097639844cc8005043a04f407081951c8600be88283591c19003e5158442800b025c4cc8a0f012e26642d7843f083616bc004809702d614944cc84bb1cc2065421f8427068a171c0ab83611cee0524405835922fe0a0404b816b133216bc25d83791cc2148c292819d032a45dc21f83611cee055c0a48009084e0d142e3880b0b6e1c64318870f0cea1c5c35983590b1216043d880ef004604bc0658347099608bc007853b0b5e1104002805b07ea200401780d701ea306c60b8c1f182a2f7460e8c1907aa01e404740d7974a2ea45d38b7317460ecc288402f805e000c01981550ca2194c31b861101ae) (ReplayFast.packedGroup 6 0x27e4b785b10e2219ac129854d10ba06b45258a3d06de282a007c2cb03722fba004c0091e860d6c8cd40099e86002407485af000a027c8388d81045a003c17e83470976087c2c28fc706f216b42db8581048e1c441fd86c3082202d41308ce6813f05ec7a184bb001216bc002800f01d20bf410f85851f8e0de42d685b722121c441078681051642dc04f8f8b08e2042c7278ab3062606ac15587230aca210a15ec48b1f150a2e074822d0aba43da124cce719d20e2458f417b801e05267a184bb1f8e1c7a074cae300722f82007d19b0012003c893840309762b947308f430b0a4304515848922a638d40bd853b1c9e07940c980e90291003e730852f001e449a05ac0050491003e0048f4306b2418c0028d430b0a16bc75182a503a2067a004ce610a5e00147a183470976087c05a8009001e0a8415e400f8012087c85487110d8600147a18347016a0a4a004c0b5001215e42bf80051e860d1c25d821f0b0a003c1ab835f20ce246c1d485b70e221a0436182c305162782161c4191eee3f2443b86f912390a2e4b3890710ca26dc75c8f40801f02d47a18009068e087c2d785b70e221b0c007816a82e305c445f416b82d63ddc14540b580123d0c25d821f1d120d641b09067016a1c7c2db81698e1e05a409e82ad04af293c2a688d4816b1614004857f09763d0c1b0835920ce3a2410f80b50586119c2db87110e32190c34086ef02d204f412b8a4310ba277c75c8bf0858716142bf857909760eb448d42bda1521c4436182bd1eee21dc88a891c857b42a4388866b1cfa298c4618967120e278416e90230392181a150c3a918bd0a4e0b58b5b08310a2e520854d118d098652f8a5506de2842004c009233509262d782a4812f3d0c25d90711b02025c38e400989763d0c004824884b7442438f4241873a0902004c009224d095e2a681719022232c4598853117500262c28ea3097600242d78e611e863a2477a836106b2001410f841b084a0a940b885b70e2219ac1289063057a390c0c98253196e0ed45ca4253911e204476c889884a306ec15b80a10045002625d8f43001209262d78585083637c2004c21f000a3d0c25d8e890b0a0b4c25d8359068e106c21085810b9609242eb85d9073a44bc0d5858505a63a8c4b785b10e2e1acc38886d90d02094483181ab001109467c580db0486092e72e82b104322382121c9b1138e26fc4e78d3d135900260b48009027a15346a288ac8483153c740423d8bee462a10fc5231cc10876232845e82d305a44524141a11205020c1c4c10a4105ae51b854d118505a62a689b082b7271c7b4883e827b22642a6896080b7016c6b640e181c225cc2cd898881c316742cf8a76817f11ac6f240b58afa1fcc7a140b3992a31640688b0e80b7114c7f7401189fe234a004ca431482350451e40058022016c10e8005052602fa002c011001200141508f9c800b0014876805a800b04f40028011001202cc260855b1dbe2232059c0e1002200242d3805b043a162405990e91ad22c6a059c5890022016c164821d0012038405a80b304964612070c05b01c2002478b84c30021016e008805b054241642d185ed0012086c384405b8882056c00885ab0436016c384415b8022187c004413d97b2004202dc281000a0a4c0c1800500b605ac161405b800a04f414980090bde277402d8bf8827b001402d8c0c80f3169c260916d08ae3ab202dcfc70023004402d816900f20a8409e82c9043d004602d82a100f204f40ad821d17fe3c5c282801082d3016c03c80090bda0b240088589048501e603c823d087501e602d80790b4a086c1508589048202cc05a8168847b004403c8b610502016c1508a79086e13441288e9904a60f7c051823d069e106436586490a8e2414348851884a709841ef425180f22d8402d82a1002217cc2d285c312fe086c745818f212e0324145424180b601e400882a104362d844bf85a51d1646fc120909680f3004402d80090bda01e416890dd13ba10ea03cc05b001217b4008858900f2090e7708e2d087501e6008897f00b60a840048251048646e421d85ed0b4201e2128c05b001216842c482510876094c05980b50599094e02d82a100120a04096806c84a3172402d80090b42004453c8589086e31bc1288c3b1ad2369c2c083cf0a6e193a128c00900b617b42d082a100f3095c036c90d15b5016e02d82c900f2464c5b0806c80f300242c4801100b60b24770844080b7016c03c843f002200241498b61016602d4346850702b612f4284407980b600241498e8b16c201e2120c0c913c643aa110c36f18cd016e02d858905a20044770828116c2088211fccfd238e33da11dc35f09cd0886002818280f305ac036405b800a016c0b58bf880b7016c036c00517f1016e03c8010805f243c0b7401180220874036825102790046036802f00222d84466806d005e016c008421f8b4a086c6b2828b031e170c2f9843a82bf06048f740f18af6131c1b38428811f16a40af8288805f03c4036821f005e43a411f85890afa15e48f1837f011e05ba10fc02f01e2087c515843a843f01b449180f1043e06f4466899903a7418c19b8e24805f03c4110821f0afe01b401786fd08ce0b441208243185639dc466402f81e2162401785ed03a6090c79341d380da00bc53c8923119900be078821f03a600bc11d41d3800a))))) (q (q (q (ReplayFast.packedGroup 6 0x260a18ac7110e3619ac340869d1bb90b3603c81f3110101e600282cd00f207cc18a40b98b52156c0c2818280f3152405c842710ba152402d81f313be01e48248ac317c62d5203cc0790a920b3404e81f320922b0c3de8a3d024616446a78e131fa61c447698eab08e211dc32182d91f163d2c80f40b981720b342a481f3062a07cc03c885d083e027420685b30e2219ac19e440d8ac2293a19ed101209102e616681f301720c5606b88cc8173152416680b900f202746d9871b0d3a1c44340866b00b60cf447a899501563faa05cc54b00f2027402d831501ae02e2166c00500f202740f982cd083d102e72f8dcd1f050fee058823909ae370a18acdb30e361a74388866b108e20e440d8df7219e366470480830e090c4e2228d7480f301e4002805b0a9210f452189df12c2240c42e8123203628dc10890db09a6035c33682d713610b2633b866b09a6408a03cc0050a9201e4221890280f31524164800507a6164c2d987110e3619ac340869d00f2187c18a407983e601e446642c983e616bc2a48d73000a25bc2d987110cd61034121407980b60f4c4ef90a1173a0cf202dc1f30626102c18983fb0b4e10e42f8800503e6107c46682c91d5a082c7c1855b0b0e016c1d68af700f1102e73988cc87f70c4c2058e7307f5102e0f98439130200142da87110cd6102a21cc43906260fec73981498a9205241e9443d887216dc388866b0a921032189c43d062607cc54b431387f6082c21e800503e6107c7c18312888745344b0443d862a163421e81f30a92233442e820b1f0643d4824443d800a090a21cc005084f07cc20fc2431249104608a8ec4881b258476c885c84a719ac2a58252881722044928ed913050fee0f988cc878f02bc7bf43bb8bde43ea1dac4c91c850ece00b8a5283d713140f543b1898e318a1cdcf7d1cf10d96002870c86bf1b5c80e4357a2ea45ca1a2c4290082376a0a2c1b9028a3e8a18bc55b0bc90c562a48a4e8627163482490f51101035e0dc8ae301d2035c00d8e9722d20c361d686ae859b152442e8247146d0b26440901b14b90b0e2c38f748527271423a815a84af0b542a7904c8487152448141f39f8e00220b8c2d503fe3dca04bc22323060afa004c009012e16a414985851e8612ec1b08359218a40e204bc2571e86284c10f80970b661c6437787170d660d1c0b882c9149e28cc54d8d3d152105c612b8f431426087c04b85b30e361a7438c86ef0e2e1acc38886810c860d1c0028171037e0b34121830d23a20b0c7b182db1bee084c33e808303e624843ba84971bcd0c364f389f313b23e344ef4171942616cc38c86ef061a05c42a68a4313be376442e425794260014189888904ae0b3449790f513a9095e12b83139e86284c10f80970b661c6c34e87110d0219ac1a3800506260b3418a8317120226b46ee8858862f23cc4c990f510890c562d9871b0d3a1c44340866b062a0c5c19ec9b11206377442e4317932a3f0447d4315862a16cc38d869d0e2e1acc38886810cd6190c19e8317139e24ac6ee8884862f34ec1a2831704260b0a18bc317107d0d164778eb1103d0cf647d884f21ea268a18ac9bf10da43d448a43139e86284c10f80970b661c5c35987110c860d1c002830d231a0d141898315120622fc66989b08627025c002821f0626096c19e858a868b087c002809705263d0c00484bb06b20d848628a13231a0c3423582e3004616cc3878d950e2e1acc3888643062a0d144818a4b06de3e5442e8a411db640542388f36868b096c2c58347067b34ec2a68811062f047405583bb02050c564ef83138a9a22ca186ca3d0a9a2312171c1811c850b2651f8a6d13d6286c429887085270b240028293059a29542c88865120e43d44db42c98526001410f8f43059a0d1c2db87110cd61b0c6c182c8859b03a47a142c9922a26fc87f886c858742f416d84de857b10048884293800a3d0c1a3821f0b6e1c44361829284c3041c14241eb844a3c420d6c1150509025e2d78441012e07ac7e38f4308d612ec0d6871e83d7002414b8fc71e86025c1b08359218a16142358c050bee172c7ba84bb221216a40af826103d60c347ff810d057907ae0048297227d025e7a1809704160b3c72781ea812f12ec7a180091f8e0a5c16182c905e242b404b42c9a0e247ba161c5f702563b92155c00504b50a2e7dc890684b73ce4447424781623b2c7f285b082d7230c88f881082d337447a382131281027e6d282351fc2259a004c009013e3f2c7278f428293447442e409f9e86398429785af013e16b40b48149087212ec2c2835906c2100c0b5823d8c022aca0a4c09f029105ae833825a82d30024730852f013e3d0c25d858502d241c40b5823d058e47ba0b5cf43068e05a4730852f12de087c2d887110d8605aa0b4ce610a5e25bc0048f43013e091c2c2846b180a087c0b485b0848f12ec38f409f813e16bc2208009025605ee1fa90f0813f002404f809713520bb416385f1097641947b38322813f3d0c2c280090be2027c7ab40ef81ba247204fc009058e3d0c730852f03a6350c4b7834722ee001410f85b10e2e1acc04f8247037a0074077826102f61094094417b900a21ec0bd83e910b9098618b819e848f17240d6c5f102560fd487d409f8a5e0b1c1b081d306f245dc18a81bd003a02dc077809e82f721b44428d3b10b1) (q (ReplayFast.packedGroup 6 0x4ae095852c8a5f0de4799452d847a1102099cc33185a0e04617407f99c201fc099423d85de115c14b89a11de216942c1852d087a156411e452d9de20a5c7988193063a157422b89a1027e150408390de8267338466d81331979149629685c2897f12fc8e9452188d23ff228bce9d1b5e3b4228ac85103c914462f991448a1317dc8a280110a0b0d6c48f91971b8212ec8f744ff89762aca273c4690752215226fc3471c5d134650a90ca899b16ac2978185232a38ba19ac5a50a5a3d7479d84b90b06061478f8a21066a463a262c11d10d1130e2bd8c75040e437a15fc2231fd20afa24bc5ab21a1123e6c98102867f2d7419f448b81ba446a240cab302be3af40cf445b96ba0dea22cca210045115e11182e9058e20da221cb5d1ef90ed611283b4887b169421cc57f21a10d4e2018352884f16942988c250b8a061426090d10afe2a746fc8005087643945ae8428881b088c72f440b9bd237e41e74405951e2a8451843c184460bdc72f43b582b243321abc067140d0d4e73f811122410cf60c2902e862b00ec0ba42ed8b561304129895a85c7088c17142eb80ca3182166c3f907a10a86095913e85270d541d391d484af352c2c3802322e20d541d3837d1391094e112818121a107b6629823e83c705d409c871482e3014c7c0414d874e008a0a4c5350cc101fe043807f164d04867c385410376008a01cc005007103be5da84f717a100e601c814901de04840a6914b0559053609080ef205a44744084121807205242a5809f111d03be01c81490a96226404fc2cb03720ab460083b104ad00e601c852b09963c7201cc1490072027c090866502960ab42c982530b6500e609080390526027a01cc09f0242164c01c85b30a961994388814d0d02164c427883f1a8a0b5c55c8607010607b204fc1210b2600e42d9871b013e0524077881f02e2152c47d888f03720ab41d881e312420c1c12bc22b10a1078e2a5888f059624748b18de3120d05c62a5815b111d03be01c81210292207c2c985b30e221a0447d88ef1c1e03bc813412191c2027c09080390a9620c44a988992256261c78187110e3619ac34e81e28243027c4708831128200e44a98149024225ec0b8919f17c625f20b8c83102e202ac6e84121906231bc1d4897d1e1a406c0918967080a362204fc0390292027c12b82a1024219940a582ad102d048601c809f04ae0a842c980390b661c3c33a821122aa152c38d869d1aa20524332814b055a2414459875f02410ab616581b91f062f841d8806520ce2bcc83642a1903e24bc2c985b30e361a743878d5102d606fc47d87770eea04867d590a11fe6048477b4257931e00e404f88e11062254c6d987110e3619ac34e842703c702ac11a8239041e052c205409f813e078c12b82938b2616cc388866b1db1095e01c85930b661c6c34e87110d021994412884f060a0c0c041883f1c8e35120f1c09f03c620c44a0898f062a36ca0f1c03912a5027e01c814911ca16cc388868111c2027c0f188ef204e03bc40f409f91fa239c46b809f076a036c70241e39c1e23ba0b4cbe10816019483341459fe60f047d5409f91ee23f201cc0390a56132c4ae4039800a027c2c381e3029211bc6b68039125e0514150898e828b00e40f1809f0b0e05242378d6d125e222485781711db5027e0f1809f059e095c2f8814502d2164c8d0416996b605a212bc2930072095c150d0030cc90a4e01c8a63215e2224058816884af20d4123896a813f078c16782570be2027c0a2c2ed0289027e12b85f1013e0b3c0a4890711c2248447785930b661c4438c86c306a61bbc48e8da3122a15c483b8d8284af00e4497409f829211b47808573013e052401c892f18de241c470919f11de378448e41e383c605ac01c88170a9605242f8858708de3c1c48281711c0e2262125c5f7058e11b42e5856d0ae635f4088906083c705ac2a588c3048e20420b5c54b111d056e1d486af1df615ec1ab409f85d6397a01cc005013e00e419e8db30e1e35443888681059a0b3c0ad86650296082c7c181e30356116c14989c682b7207c48e892119061934877825711dd027e01c833d12f620c44be84751ed100e619e81491b661c3c6a887110d0216341d48039013e100c71a912108e2036c2ea85d105aa153c82685430356092c0ad409f807205ac0a483a91b661c44361866b054215ec35783b511de3f2404f42a19b661c3c6a887110d0216348908e7f01b611c470185d50ba20b542a7904d107e23bc80d89b682d720c4470824712cd00e60a4803909821034201816a807305246d9870f1aa216342e682a10af612d426384c9224239fc23885d505aa05ac2138db30e1e0ab423487110cd6132c2a58f9f0a8e223c81982c701da2bb434980391b8905ae2138db30e2219ac2a5816b111d109e2a58898867b052419e846d1e0215bc2fb82cf1aba103416190a51b661c44361858d0996082c05d8b5b15462a940cd8f8312ba05a448e908d120d103676f8e7f0a9e42fa1dacdb30e221a0476a845b0a9e36c219ec149214a0b366d9825384a61c420a4c4cb000a052420f41718426326a03cc2290769016e00282cd00f2016c0f9833d13ee088c04e81f3119a3e0c0b88e5e867b07cc03c82cd013a109c440833d0b2216cc388866b2202272a19ec07903e629c2166c00503e601e4166841f223a) (ReplayFast.packedGroup 6 0x287c33886470dde100c23388591ffa2fc44ec42eb942e0bac21b8a1085d700147638900859b001448042c58d8619ac1fd42b78156047c87c42a18bda4512144cc7d0a3909fe4c28b0484fb15d42be90e121bd095e5fd811f239e27ca07bc0f707060e445804139827200140ba421d9d0a15f435741ed9d7a38920e7c4bb03723f0c0dac3b120ce070a0b8ce6d06ed04ee281837c826f422409d4135894a041410e41318ab6060a07bccad07162bfa064c5f313b9023e00b850c81131a2418080d1163901fe6088b03019e313a03bc33f06f501ae5778c8d0712322a027cbc5156a0e245e44025985e2b1c1c28c2c801b009400684410bda3092006c02502de003403b85a900d60df401e804e80ef00940068441001204b474f8adb04f638da035cb5d016e431430640258882109c004800d088210f41be85a5087601ac0128c5316ba01dc03f88511aee183203fc43b0846124422081a5033e16f403f83f3190a26942ae813080ff43740ef82cc80ef1694129831517d501ae63a8467040e0a12012c009001a110421e837d0b4a094c21d807f08862da401190c5114242e2006c18500121104035800d02de0df409b8185001a10ec1be816f08860094143804f87f23212012c4410876361c0c78181009e17b42d281c10049013e2378076804b0d7420d8023218a0324050400d830a00940068441087616941f980090b06013c5ae82871e66022463a808f02e22142047c12d10fa2fdc047887918ae034458584d5164102260968491039e269443c8d0519ea1c0426a809110a232f2027c12d01ee0fcc044852f00fd0096004800d031e064c2918185088216942c1812d026a02ec5ae837b208a013c5fb81e502e23e0c05b802517ee2d7482280bb08ce31d420183f3190a04b442a82070a762e2459681fd036a455c4d582db13b106d664f8afd172e3c8c1ea805113ad05c623384c3216d013e1f98c850922269406b8b29194a33d46808cfb0e023384869804300fa00ac02783d504fe323c3078ceb00a6262a09ac43b025a11042c1813506f609f456d4135825a01fc07bcc7515b501fe09683f3092203dc0b8400d830a003421d8009026a0a1c1fc844306f604b422085a50b8617142c18aa707a200d405b8091216e01fc86f4135830a003421d844306f600241a98135011304b42488170801b0fe40048185001a0a1c5ae837b017611bc09684410b4a0f446428035016e4314048828900ff0d4c08b89a50e01003621d818f030211bc006807785d607b2006c1850326063c221837b08de002409683af088216942c1818106ba352c01190c5011216042de835321ba01dc24880a104fe01fc55f83bf03ca04a4449853917f6003203fc491025a06d40ec889301ee26946708ca5060201fa07bc491025a3d147a9915704ae0f648ac80f684af3cb459441b5879a14f40f2408f99262e5c64e8351194501ae047806b1199023e2208d87011e10ea035c06b0369073e5358ca4836b06d421d406b80d610ea0dac00908de060430a8fa922920b320b8c9a5165230d40698ca4811f0614004853500d605bc1be808f026f0fcc6428c531c2209fc71b408f88de17b42c381370afe023c17b8808826f17b486e82d305ee40fc6ce90df0a7206d2035c06b119a06046a581850a6a064c09b835d075e100c24885870b4a15fc842857b0b7a2acc86e82b707f2157464289a5165233846808d07191e010c0b84137830a15ec0c9848080d701ac09b88cc836b088c08682c4826f161c0c285350b4a088c842903f031e06040048353026e06d429e8287140e00d41ab41b59b4e0a1c2488bcb025a143c4aa41378a6a16941a98491025a2da409b8256801b326464f8c7f194a32846548ec303e20f8c006413785ea0324073811880d701ac4664077821e267a035c1850a6a002416985bd21b900260148e33087e0a5c0e282ed013a00a484881b508d63dbc26680090542333c0b68259034e2cac0e78cdd1bd618dc30782ef00d62f341858077026e116c11f407788d6161403b831b194d0bbe2c282ef21cd0026235800885430a5c0cc82a08013161414b819f00123a24177c3110ab106d60da802885db00a40da8e3305da10fa0d6c2f1035a302a176c46b1ede133428441c5805238cc21f8297005238cc0c281c508820bb4177818b05410bbe004835b09d10bb67198185088211ac7b7818f0a0a002211ecaf5001107b60208c60838b00a40c281b508d63dbc28441b59c661102098cccd197a341c67d813119e905fe2bb84388257016c6064029852e00a46e082f1181605bc0d6841106fa04ac0c9813587f22a9a095c29700520bc4605810b063900a6177802880e32b4c2e540298a5a17dc14b8b15047a0bfc21f846b02563b9418e802909d616ac0c284111d8a094c85a8559096604340de83f50886141c176837721ca00941ae8ac503321a8c0f691db02fe01c4172813519b60f8466b413584b237ac09a86b90cb219740da8c8705522f040e28cba85cb331c1f08ccc83db09645888b1f15de0b9458b417f84b207b40bf86a503f233520f6cef31622330c0fc8e2080530a5c18e85f706423b9458a85350a16329c0f6829719da0bfc12c8029050a0694667810d1afe32441728cdc83db0df42ae8cfd07c63422014c13f19ba07dc02a8b2b031632fc014807d1c420df406981ed186d))) (q (q (ReplayFast.packedGroup 6 0x378a079c5f10072249447d85ef12420d6c40f8dc7024624746f7891481c7048c75585b705aa426c38c40bd806a3fea059c58f0dd213ea010c021003605d2050cacf1259004e2d18f5d0026149479a803f0e4102062c7825c80fb0444050802280f731a42484031802e08ac7428066805709147594027804e325c0158e1f199500ae0158cc7004e325c0838c5b0216333421683e723ce285a015c02b07ce009c64b8df90062308c6f4803517ee394c1e484231af6077471540319622009c0188c9680bf0e4c0a2402b8056331403d8c5b1622033c611842500bd01ee0138107192d00f604880888063033c0838c5a80570f345d78b11077201ec0138c9700560fbc040402b87ae042c66640279622046c0698e3118460244013802b0196125c1be402b82360edc66680d3184638c4048807d198e00f4644805f081e10947c58cc51de600ac1958005016e2d7401a8baf01e602cc0188cc9075e0eb202fc005017500f608d810d1c61009e08d83b7199a034c6118e31012201f41548baf004e02f412c827b0446089410d8089198a0ca41b88cc705ca00f40868c88807b009c666807d01e602cc66480db1986009c6668043007a017c66081f901c5017e02881bd0a7606fc668805f03fa18121b8c10d191203cc0598de919910ca604880891de62d741bb40bd8236034c611868b1c6100f66448ccd07aa331401e8425017a431c194833706e23324353844707490f5619585ff06e10aa608d80d3184638c4345803501220f52071c2a900a611ec154805301c6180c31d914087ab086c05b43cd871e2c421dbc1151c610e860b381f286d3168c21f435382ce398425d81671d1214cc21f434da1fe19a46cd8dfd0d5a41f472e432d88de3182190c40309cd0c2e08f851685e302ac76c811f091d0bbe0d58df5089d0bae1df83f3086e0d8a174c99d053b00e444e425d8b3a16544c8407587ae0f746994061804e01d403040b3865a0edc030c3a10d3e0182050c57b0afa0282044c425140501760448005125a0014174892500ba149c49540a588360da2044c18d000a0974052800502ee06540c680890b5e0a941368e6105d602cc2f78f0f1226153c2d987170dee1adc49540b3814a00140ca818d0b5e0a941398e6105d60bbc09680b3063e109426b829c85df029400281950b5e0a94139812d1d260c7a175c005124902260028089125d0ba60c681951cc102260c68089000a097610f8ace811300140528191031a065412e826d04e623ec002858d0b661c6c34e8089219e0ba44778005081a05aa174ce611249022608d80890d12034459b425d9cc200e449240a5831a065414b82e90072398412e401980320292174c2a3000a24b212ec2971a860a8c0bb8005124e237446f82e90b661c3c33a825d018a2442174c005159d0976131825d041e086416a8fd511d90b3604e803884ff09fc166838b070e2c0a166ccb107262c02162c98d0072260a15fc44509210a9e29a850b186d0a560028008838b00141748295038a3ffa14ac10d2039091e0fe83e51c46173c2aa414590b20b3402e8a31028a016c50585490a9a28a40b388ba828b017451881451422091c02e8a31028a027414a8958828b0514514835b14ea0174518814514520d6c7a1814b0156373a14aca11016201747a08a30828b017451884cb007205bc04e8a331b661c3c6a8814514460a548c08dd30a9e11c45f48a1f08fa285a14ac05d099605bc5188039146602746d98711058a28442a588bb05aa0b0c20682f0828b0174265816f146200e4519809d1b661c3c6a8854b117616340a282d5081a43d44d6414580ba28c48c08dd30a9e11c423a8be9143d01761758a23028a276402e82ef064228ca0a2c30b028a11bc7fe82bf1d31051618582ef14660bac51182bf1422216408f80ad0a2e287c0a285211d31051642c8a1105d6288c02e82bf145227640a289011b6a0b1434b414593b20bac5118859023e28441778a33015a145c50f830b057e05144ac8e99052a215c4e8414585d6288c09182bf14520bbc51982a71dee11d434a8549143e35440a28a0a85d70d344ec828112020bac4ac8211086e28448148a16869b21642f9805d057e160c1a68e991cde1af44d68a0912010d3615f8a2908da392a185c2bf22f10bae17584571359017615f8e9905de28cc02e895905ba0c2a02ec2d500ba26b415f8a29081a375202ec2bf14520bbc51982db13b20a04480821300ba28440578ecd0a9640dc50f88bb0a420d32178c9d905b626b2074c5a30a49003e25d81b91e86003c32b80e8857f0b341778a3306a626b41e68a2305e2115c4ec82bf05aa0c866da86951aa2382c50b42bf86a626b417883210b4a45142e382be85e30f3451182f112b10f361a989ad0be610dc5088321142e0bbc51983cd228a25621e6c0af042203148a8862f0cee03547678e8f02360b5451389d886a70bac02e843a86a3049c6dd43218536285c1778a3312b2001448080c50a660a8c4ec828d062b052c730430b85aa26844ec42ef859a0c2c50882ef12b208442d085ed212602bc3348675142e3b3c1fe907316dd0c2e1778959086e288c178ca171cb62162176c0af1fc641a202ec2eb14460bb445d8859023e02ac87c865f143e19c420186471fba040c06d805d2242282a177c2a102dd0bb61758a2310b2047c05590f90cbe) (ReplayFast.packedGroup 6 0x4ae02785c7059e04b40bd85c90d7a06fc08d805b110e24b45438d6b16b243e2027c2cf005a2c640968481009e07540ec8d6700b62a642ab812d1ace04aa027c02d059e13ac2ae854303b204b402784af1acd013e01684eb0aba150c0ea8c5f097604aa016c5c7059e04b416585c90d7a00b484f83d506a63c4c0bd83f2805b00b4167812d0596013c1528db7095e2a9a027c1b7026a0684027802d030609240d841838212041c13e818283630b3c2e3813503ee172435e84430b0e06a40d182690b0214f40f28f7b036109262e381f70b921af4221810902ca431408390ea8407273415e892883ef15d42d681830406075455941358b8e0b3c09685c90d7a04d40fb4203835209d40d141a1809e00b4167812d092606fc10185a90366350c15281d503a206820fbcf13075a2d7431441b38b9a15d42d48541020e0a948f085dd0a1633f46768cdd1a0a31b40fb83e1085a1214371865d036604145b24203859e04b408485c71dd506de02785c70aee100c1a181570af60b3c0968ab3036e07646a5835d095e358a0d8c3a30289060e0e88ab2809f00b4167812d0596130441481090306076c0278a9d054a06920c1c02d10520b3c1658109098204b40278a9d054a069a027c185054a06c46db402d859e04b4027802d0596060c0ca8535030a36dc30f810903630ba4257824883070b3c29d81d1033e0a9429a806b8b56060a027c481005a0b2c02781e51ef6041c084806b032a32140b78db721be0614559406b859e013c0f285c70212041c2e4812d0d7a067c1528f6b0c522d7401a847a809f0b3c09682cb03be041c084819d0326041429a8285062e36dc642806b053a0922016c2cf025a0b2c0df820303b607540cd84af031e2efc0168db702120982016cc85009e00fc212833706ce3d4c1d7802d00c6186c30b86131c02063c01381b119ae2c5c1f68cd8890f243c0ce8c8489030b3c31a447b850a4314506829b0a6911d6293814480d710dc212806b110d116e16590570222404222cc00507f5112632f89c6887b001449044398bde1234127c24f07750dd61ba88b1100507860f08da6854b001415244278ac6105604e85b288230a6c19cc00500190b4e25d90e681ef03dc169430b99023692171c0ad0615029619c80a484831324171409581360902015c095005503864b780e0876700741d943fb815224b2128d06704a10fce896888681e312ec07843ef897e41ba1f1c39d1f4219a219ac0ab1fb907f669c8569213107b61118c0282bf14cc821829b0b4a161425d8fd11cc238bc0fe833502be07b419b845887b712ec13d43d9813a16da1ebc14b01463f1c11e43d582ce0d4c0f943cd813a36ca0ccceed03322f821dcc29911150ede1078580875703cc007426f863e09bc59a429f853e033c1d2cc47071e31021d1c12d095e1b921d0c5c118650dc62e08ada85eb2214293888081df03bc5eb417b85ea05ea1a6cf5508290cae23286be8653212440c42f58912041408491c922a50b96294814482f731bc0bd42d3996632bc1c28b048553414c081428ba0fe363a10ec0db043909ee74481f284d70ebc02d425d8806117c74b90411ff5091614a80388487168421f424184d6032a112cf65160107f686a84e481eb07f4169406b809e01ac07a8f52843703741a641fd85ea40f20fcc68b21023de20e5c00511c107161c68aca830f02b405588d882eb059c00740f389761abc0b0817315d20eac01140a9922a021c4838d4f0e221b0c5ad8dca810f021c12d80a9124a021c1d040a98486021e0548443010d02a60ba892101e6249401c90b1122a02a448e809d06ba16c438886d9030e01940b54187940e0e7469f8dc108fa24ba043c0f3124a00e4054891d02ea248448a8401216202740c3892b096e24041b785b10e221c3c3838d951e6e3e54238892f1816021c47d418781e6249401c90c502ea248485880a9123a130480281870b56245404e81310b6224bc218870e82eb03cc49280390152247404e85b70e221c6436c86ef122a207c8438e17024623bc0e288fa81e70d6c53a80f3124216dc48a87190dde0d6c6e3891d103e047c84340f386b6371c48e8f4314ea207c237858701e6245485885f71e0e10042d985cb11de1c4477e80dd0db23caa079c8fb010e24bc858891506b616cc3878d510e221b646e3891d08fa100482e8241089102a6201881f08de161c0b5803902b639fc47784710152122478088a8815302747b48920810f207c08e8087122a15dc2ba85a911c200e4492835b21ce3de42918b66810f02a449089150ac2207c04383af0eea1ddc2da8e190e221c6c36c869d060a0b540f885e708e2122448e84011a7e112c36683db0662037486e88ef0596223c10083a28153207c09189151bde384c48e8471160d021e1d787750eee17342f785f1124223ec0ba80f304b202742db87110e321c6c32186ef0d3a207c0918dbf1d56126c184847103e20f5c04386270c4a387419286a10c320b9c0548473160e2472054c123090e375c06e80a91cae072c03141758bde241c2f888fb124217142e6881f02ea24546a786090e320d1c3778cdf1ea105d647d881f02461dd43bb891d02ea096404e85b71d561c4438c871b0c861b0c377869d05163d446df8309068e0f9c1eb808703e20f443138059064a441c07f4175923a207c48388e10b26)) (q (ReplayFast.packedGroup 6 0xb2c0dc854f1ab607320eac1870e82076436e81d483b3014c02b8e9b0e7d075634281ed050906ce0c380fb00a6015c0d987370e961d0473d82690dbe1ccc34e8687050a088c72f82d51b6906ce07d818700a6015c02881b30fc61ed4091829108021f5a0d9c00500a6015c0d98e590c82366c73d81870fbd06ce0c380fb00a6015c3b387ab1cf61b7c3248334830f09f40c382b3030e1fdc07d800502f61cc43b381b31241061e0c387f701f6014c02881d9053207542f682af0f220b2c35487a71cd202c47de42af83b20abc3fb81d50367396409186490c8e1bcc34d830505aa06ca157c1d5053207640298051055e19c432382b702010abe15b8da483ab0a640ec827d03aa0abc3f5429984fa0a643fc42af830e09f43d182cb06561fda14cc1870fee160c0bd85ed055e271c3c482cb053239ba157c7f70bda16840ec81870b0603ec15784671cde1e4472c864320d10abe3fb85ed0b42061c07d82af0f220bb43cb42af8fee17b42c182cb1cde0a643c641d9830e09f43fb874b0e6a17b416586a903b10a6682b84552021076607d873704fa1d2c0bd87430fee17b42d082ed0e79061e13e818703b21d2c00287311f4e1a040bd87430fee17b42d0906883b309f43fb8299055e076421b87ea83b300140bd892103b20ade0bd800501562482157c29900a60144157800502f624848048a5a855f09f402980510f960abc34286471cd20aca157c27d1f4e0aca14cc27d030e1fdc02980551cb219046fe8fa7055e0b5414c82b3800a1dea14cce590c921bcc0d9d08b1f65061e22280fb00a6061c39b800503661d9a13ec0fb04fa1eca145c5490f5d09f613e805300aa0a2c72c86411bfa3a5414c87bf0a921e7c1d587ec853b15243c5429980a6015413e828b1cb219046fe8e9502b61e7a145c29902b60eac145429984fa1cd414286810d2e0b6c6da427d8fee160c07d805300a209f439b87ad0be6119473786bd0f221d9c7d386850c8e39a421b87a684fb1fdc13e82cb02b60eac19587b90a921f9213ec7f700a6014413e8735138e17cc23286bd0f321d9408e80ab01f219143628ee9086e1e5a13ec05300aa3a5434286470fee09f414c877714921f9a14cc7f700a601443a387e71cd210dc3e3428b8e8a152439d428581f6014c02a87351d2a1cda064c7f701f61e443d287ad1f4e03243b3427d8be61f9a07fc11d01fd09a616e805300ae39ec6b890ee84c31d3c2a68780849313dc5c542378fe215243e141f78a921eda0f2c5490f7d04fe813876281f703ec09f87f6836f014c028872f1d421d5a09fc281086e014c028813f0eda1cf405581d90f2e115c7d28782827f0a0409f8731050204fc05781d9036e1b2c33990930e6a115c39941b7815e372c39f413f827e19146c886c5036e02c47d641b79dd21dba09fc05300a202b408040fb827e03ec0db81e5023e1d220f2c005027e03ec0db87e10ef201440f287fb0e920bc415b878f06be1e820f2c05300ae39ec36c86eb1d3906de00281b70eee015c02981f7089a11c46a08e7b00a21f5c60581e50e7d07de02986db0dbe1b443248687066a3e9c77887f50e7e015c2008473051637243bf84570f2506de0db87cc83b33a1c7d341b78ee2014c0db879b1f4e1a1432383350e8106de3b884570f0e396c3a0413f81f61fa43ec87cf0802014c02b8005089e248436f86871f4e271c22b813f0f1216848308471209504fe3f584570f1204fc3e741b1815e36e209fc05308fa412a07dc13f0fee06c4002845700a601440db902108d207640fb811f015a03ec3228d910d8a450c2098569046a1da41a5876a83ef015c02887310e721cec05783e90696106435d83bc83cb0bc43c241d980a6014449087891f4a1d0a0dbc1b1058e17d40db86a914b506de0d8800508ae0b1c2fa86a900a21db43c182f10e7906c63fc87e70f3e06c414a878c8363014c02a821905c20acc343872d1c161f4a0d0c7f500a201540d081b1175a2ec429d84ed176d06863fa81a100a201545de853b01dd06c602884ef09e22f4c29d8a468343015c0288bcf176504fe0298051000a068409f877903621e847d386850c8e1d2473481010f92028c74b81b70b0e119c6b68760836f152c3f7854d06b61f020d8c5f1000a0b1c3ea87490ef2014c02886a91d421f2209fc005027e1dda0d6c0050eed04fe2d0800500a6015c0d881bf036e07640f281f7017604fc22b9061204204d422a845317f904fe00280550efa23a414c81ad027e309a0fbc5830be200142338f0700121df20f2c1b1036e014c0d941d9836e075602882f0836f16842a590790e8906c63a380530362119c7fe90210ea206ce80383348363014c02881b3020206c432241b381621f1a0d8c6c51b22369411a856908261e0c1dc87548343001402980510fd224843a181a10eb60ee47d287888343001449087430b4206840d8805300a2296c0588e69046e19120d8c0051242014c02a846720423f3c4e341a1829e41e43f241878f561ed40bd87ac83071124490407f82c601fa0b7c549130504d60c3882b015e2052095ca73137a0b6c4f2402d859e171c09685c90d7a013c21b802c809f0cfc1bb402d82560d4c095802d009e3ab4167812d092606fc2e485350902359c0ec81b3087104ae016804f1d5a0b2c1fa812b03aa3bf42a2816f0a6a131c487816506cd) (ReplayFast.packedGroup 6 0x4860778681024207542a4876b1f4e1e52090c0b502ce02ca07dc4bb099602d420780b301f605840c340ef82b602ca073c05700a61b64356840f006a19ac05880bd0fc6408c1e68786816b103c0598173055a056c0d840b38366001405a80b30ebe1ddc0a787ec816702d4059854b0fd902d601a866b016212ec13d814b000a35243bb40b3806a19ac058874d204608cc213874e813302648138fa703ed02663b290230ef90156340866b00a601542b182b104661d9203cc0b100e700e40ec4035806a06b2033c35b1e8500d601a86811f4e1e7a01ac1b30db219ac029805700e600d40338099029608e411980a30ad23a5c03c854d089e1eda03cc05300ae01e204cc03502e5019e01a8073016206cc04c81f300ce152c2a4875281330d1c335814b0466408c107809900ce098481280b1013a138402b8051039a2f545e68de91d6e068413a8226813302c433582330ace408c37a854b09b202743a740678eba15343dd403580e602c411781b30cd6014402a80350296408c033835d06b6078c09c80b51ef602745de819b1771019e0d9866b006a052c11c80a31efa08cc2b4846f00e610a474b8407231e026201ac1b308de01cc335806706ba3d0c6e280350752026636c805300ae026201ac46f0cd60d746e286d900a6015c50380351d2e0266142854b00f3113c3ac4067836601cc03383a706aa0d5a033c1b3016211bc03986811f4e1b6437a805300ae014404c85670ad2084403c81bb1a9602cc57a8c61016a0d1c04e866300ce000c11884d9174a2dfc3ed853b057611445d58247174102ce03c80670376008c0498587036e0bfc05885af00a601448ad8b850a7614f41528b93200a42dc3fa827506d609245c040798422159c05880b300ce1a8c049868d004609ec03c80b581ce02c2059c2110ace11bc0588af5016602d41e18c6100f2039e01c878a816b015c02a8cb9046230a2059c05100aa2e7c118800280f302c404e801d00f213240f5812102ee1fd42a780b2813306cc335823501462bd404c8d4b048202c401c87ec813306cc335823501462bd403981e500ce06ec011805300a202640738b84813306ec011866b036e02c411a80a302d2161c17f85af01320e6c8ad853d000e0a9204cc1bb004619ac05881690b0e015c02882bb013202d404e80ef0b020a3c29e819517a902d60db82ff016a02c2077c0b1013a16a42d58f9104ea1fd405885af00a2157429a80ee83cb01cc033805500a21a8c0868b750cd608d40678ab082d315fc107823501463df45b4906680e706dc38d869d0cd606e403983b104d205a2039c66b036602c413e82cb0e1e35440f286a900b6052c8208233041e3a1472f80ed05aa01cc73185d70a9e460411b41e5816207940a5805a83cb19ac13e86d9046615a40f2828580a6015c22787da84fb003c134c14b0466083c601423d8ed639a439d415b82b6001407d80a9016106ce3e3800500a6190c02881b30eed05ce02d80b082c31b6434081b700a601543b980bd0b0a12ec0b9816103da10243b28e950ef60ac42d483b683ef00143b141b7816207dc3c68593036e16d20fbc0b1036e0f620e6c05700a201545ea853b177906de3d981b7039903ee340864300a601447d380fa83b31e2c811877283ab1e743b941b18db21a040298057017a07547d381b083ab1b6434087971f4e02f20e6c0b1048a1fb20dbc0050e2219ac32182950162014c02887770f1a3694051902302963f1c11e87c7036739a43a341b18d5a1e6a05ec05300ae02f20c3c68100a601540c38763234e1d920c3c6811f4e19ac32180b100a601443be8735204639a40a5827b0f2d03fe0dc84fe81f739a439a40bd8eda1ab43b840b181f61ecc05880ff017a00143a640bd81fe1d1c05887f701f6014411781870eb6048c09680ab05e21d3c14d805300a22e5c63f80bd1811061e07f80b10fee10dc0db875481ff00143bb8747023a03fc0298051015603e432286471b221a6c11c87e703921b1a07fc1ad0e8e1fdc0298051023a02ac2a580f90c8a364476c878d0a221fb2064cdbd1bed02c63fb8057030e032400285ed01fe02c40d887410e861cc439f8d410db61b7c6c886871f4e1cd4165845b21ba1ccc811814b01ad06c60c387df01f603fc029805103621eb43d484730802047c78441b1819203fc3fb805300ae01440d881b30f9d06c602980571cb2048c32086471b361a6c83d844c81ff1fdc21b80b180a6015c07f86450c8236446cd8dfd03aa1fdc0648005030e1d043b887c51f4e02c43cd8da505961e1c14d8ed681ff00140c3805300a206c407f87410ee239a43e241b181f6014c02887370ece39a43d340ff80a6014407f80050e6206c439e40c981921d2c07d87b5030e1f8c029805700a21f5c0d9c40103b103260d9818700a6015c06487d9039a19046cd8e9b0f9d07360d980c9039a03ec3d6805300a203fa064c7f71fa207340c380fb01921eac3ed81f705a20b2c3b88c650f3507de0c387f71ab607da064c1cd0366032413485490fa109a607d828b00a6015c200805103b3047414840c98fee03ec029805703b21e946ad82cb01921ea434286dd1d350766029805103b21b7c32480fe83b3014c02b8e9b0fa5075635687c6839b076436e81d5039907660c381d90e81073639981b30e8603ec39b81870fee1a1439582851fe6)))) (q (q (ReplayFast.packedGroup 6 0x25944168ec703de40a476583fd0d821b2c2b382150c92146407286390c7e18ec00a86e706da0d24199911907ba120c07982df060902a603c8005007610dc05d8131011601cc2e085f301b218bc37f8099811619ac6d286c303de2592039cc090c6a2b1c75f8df91ea500ee03c8005007629fc4f7891d10ee1f744e2812301322a1c80d8a590152052c02d816f00e62a0c0df803907b21c6438d8a670dde1a740a28e13093636b4184847707d604fa0b7c21f11722bd2054c2131c1219b433982d70e360f644bd4099800a24744e2807913de21dc6328098807729fc002891d0152026401d8877015201e40b7853313de084409182dd062a19b20b7c03b10ee01e40b788af13d905be071803b042221dc09182dd0cda152c5aa814b055a231a071c07913dd00ee01d897a8153001443b803b12f62a1c88e80a8807700ec463807913de29fc43b812301c62a1c0b78a8914d6299c2cb84991d521bb42a582d50da22a0c25d903f053627e201dc0e3150e088c14d803b067a0434742403b82de2a24542859500f227bc53f8877044629ac01d416f81c6173404c8a8681c705bc1e0816f028a16a48cd83d90e321bbc03c809d13de29fc43b80730246214c24c849b01c6290423883e70b8e3fb46c6853b20a905be544807910ee29fc1ec87190dde27bc0918e9114cd05a65698ec0828f01948024079852a01e2045c0ab015e218203cc08b00f22a1c01c8a8280f3022c543813112f621dc03c914b043d01e60e680788263001448e408b800a2474533808b222e25ea045c08b086e2962045ca6702622a244868a89011616840a3907912f1051e544808b0b4205140628ef1054641e4540837d044104c62e684910bea00140b484790262236c0628f15028e23aa098c16908f2173424885f5026202ac4168f4f018a20ec0a3c2c7054646a4635413188f2165c0a28147105a03146d286691b2a10d41b78130828f11e42cb811f1cb6413c75486eb05aa190c3358fdd020608d432f80db028e083c49c8f19112d05a62fa8005124221cc4bb82111db203143348bf30cea046c0ec8ecf138e0b54163908e82633bc443a40a1800a09640508039109a447447c40e7837608a480681b08143039c2d784eb0a6a096407382e5000a028401c891109d616bc0a2837d0261028612c803914e2028407382e523363d240518f7d09d609642d7814506f604c61b782a519f9028602d814b000a039c0508665083d02860a584eb0b5e0282073c2590072039c54b81310a46443c7568de9105104c612c803902fa2a4c12c86650296016c7a480a30b2600e42d987110d0219ac0f9919b11fe06ac6a2816f15a623fc2d384c102d206ec2c08d4b08363ab40a28de919e204c40ca8193008244c464241f384b200e454b80e7800a096401c85af110222bc1fd40838106039a0f5c3890289028680580a083cf0e2c0a241e5872205120f1c3850289078629d81e683b3165c1708da083ab04747748a3b1ded073633283d71e9106de0c285ab09820a220d9c27b2335056e1ca90c302b504660b68118836308a4522405182960014028825a835b0ad418b41a1833609ba0c3cd950cea08445b180c504c613d4219417d800a02a20a0c141031102c6058890e82ef417c7174173807216bc05482c5223a22020b7c93d1db220f20b0c16f12bd04c62d3813082b7310c56683931889053e04491ca827f0b64073400d853610dc0064139842236945b7866908e219d47ac8f92824301fc18f827f07260e1c7b28acc823308ec0f94035806a05f207dc03507e103d601a85fa81e700d431240ef806a1ad200ac0350029039e01a8de6817b37f46cd80dd05de397205acc51140102ce08781111f6502c62e08c84813302c404c897b000a247421b8a67222e296204cc0b112f62a24002891d0bda168453f809913de41a43358ed910ed026604c8a831f362a22058ca8901320a8454140999512022e002891d028a022c52c834f0132420c310814f0426231c1e089c48133001448e897b042205140458a59069e1882045c4cb086e1044533897b086e001448e8a7f1cb621da03cd01b14b101ce463854b1505015e26f83151f6d01560578fe28053001401440538ad2192a028d00b027900ee72f81b905aa0c1c61f400988da1284256843700a612bc2c28f6106b60784503835305a6063c26e91910076161404580b70126024402a853b00a2002407a40558a823dc42f4906a80a7161425e824d0b9501468f08118806b02c401a871107b21e3401a87111a9a02c201ac00500a2052c059803501620ab402d40358d0206dc0298055006a04fc3b2403580aa00d434080b11f4e35343be4055806a1a0405884150b221dbc7d3879880a300d4058805500ae02cc335807900a21d8c3c0827d05390146335805100f201cc02b80b3006a02c42c990230b66148c01c877309760eac871830c80e71db4811878280af015c03c80b30cd602c40e7807280f302cc01a866b01620f041e684151a8e1dea02bc0350162015602a86810cd606dc029809880a302cc028815b00f10146028805700a61b64356840f016619ac0d880bd0782408c3c34079816a03ec05a80350cd602c403c805580aa105205ac051016a02cc33583c101e601e2028c0b50166190c029805101ce03bc09080f3027215243b98e690e8904e602980510479) (q (ReplayFast.packedGroup 6 0x1c440be814b15920d3c1a3851f014619ac70480b1065a26da058c03903da02ca012c0b3055a0092020c0230d1a352c0b78292804b09140128041016200541d483b2816300e41ec87110cd605f432f8e090e1e02ac26780c310d901060be822f0162110c01c80b3076a0f64388866b004601941ae80fd0cbe028c02040fd848a00960be803907b21c6c34e87110c8602741d789a3107e02ac08e8b5f004a147a058c17d045e2d6c0be803907b21c4428f866b0cbe0ebc05980fd10ca26dc058886313c103f67f3817c8167091405940d588ba0052064cf8b0029030e2c882bc81670014265803907b21c44335854902d624141ef80ab047202c61ec871b0d3a1c44321809d16be0474012c025061101b61a581448097047405582a8807f03247cc402f828a2a9c0718440804b0c042fe402188da0352009c1450096004c058801306ee0d0401f84e3004a00bc1be8377000a17cc6f48021041245ea017c01300960514058837d005e361c0c886e0805f14cc01f85c10026012c0a28437004a001405d87fd0265004e21b80131bf2012c1b180b30289004e21b804b004a00bc00985c1007e001405d81450ffa3d4a009c005086e012c009849d028a01b48f483c880db02ec6fc806c805f012c0a28437005e37e4059c533000a02ec036402f809605147ae837d0161004e01785330026012c0a28437000a02c41bb8ff516b60712009c02f0a6624340258145086e00142f980b308da12ac0098e3f06fa0482059c5a1009617cc127406d96b6056a017c0b300da16847c9804b086e00940bd85f3005e0d8c23684b3061e030c3858140818726bc0d180a502b900be07e80b3009600ba059c5e30096051421b80050be6170409d80b3096611b41b1820e816705ec2e084370b4201b429881410bc604ec7c9804b028a0094002830f0162067c09b914880db178c059857d0b423e4c036804b028a10dc2f9914501620d8c236853702e502ce2d08f930be6012c21b802502f60014059829b228a094c1b1808f229211b40ca84b304f20c3c0cf40b3809605142d08f930bc602c4036c5a102760ddc6c382670185012e21b8005017600942d084a11f2602cc257843702f600142f9806d0226055c0aa8b5b035e1bfc77f804b036629544b3863310c906ce00a83ff20760c2c10a86cb12e2047432483c7038e040a025c9e712a6012c4f041af8dfe3bfc47088fb122a207c0628bda82af0014012806d086e17cc37f88c3118a223c88b889880db12bc2e0806c81670bcc106403f8a620df2012c0b302ce00fc25080b3086e12bc25485f3018216840bd813702ae03f401241578952001404781b301ca370411640258382009207ec70b06f900fe2f9803f06fa44ac0fb403f816610dc0a285f3007e03040eb846d01fa0d8c05840fd828a05ec0e980b0807f02cc0bd85a1086e04dc0a280fd01620d8c01f808f1d1903f60b380b383e602cc24e843708da12a42d08f930bc600142e481450b420bec17c817101fa07a429c8fcd06c6121a07ec145227202c2059c0b303be03f2059c5a10be6055c1dd80b307ea102c1a98005086e02ec4868217028a06bc0f8825511fe087a0d7c005086e02ec1b84025800a10dc05d890d028a06bc385821f03e217040ec8024843f0bd40a2421783a203f210ac81f10da445c418420f81762d6c09942098b420df40fb81310a62309415c81a31ab236720e2c209173607145684209874a2b520fbc5a1000a0df4612817083e710dc0bd85a103e61704298819f1b8205020f9c43702f616842f981a30dfe05042ad864e83e3001421b80bb063d076621b8b5a839b05ec00a414195a605020dbcad3036d06fe56986aa83772b4c720413795a604da0b8cad302e106ce5698c7883632b4c89e419595a60cea0b9cad3143905be5698eae800f2b4c003415d95a60d920a8cad31dc104fe5698d6e82732b4c188413195a631f2091cad3180903f6569868e81f32b4c1cf40f395a642da072cad31cdd038e5698f6081b32b4c18c40d595a63c02063cad31e0d030e5698e3c81832b4c39240bf95a60c6a054cad30b01029e2cf8e648143061c3344079873a281a031c009233501465ae80be801301e403181670012014403c4099828a013c11f400980f2001403185af088611bc1ad81451c5e066c0b6815d232231841bf8c850012110204bc0091909022e8f2837c80f3018c25d81b280e711a400a40638072018c050898280c70a040b94057815e015a02acc850289012e05783fd0271010e0c285ab012d00ee1a78144802b051400a8043150d005643b81310156015401d849314d2018c039811d1fae1c4c70c85b5223a43d476d814b03e21c443878719042a085c13586431b2a18c46f980d901aa037c025804d01f2039431c863d0c7618ac00a832501e6031c1b682e708fe3cda039c03b092629a403c89ed1fae052c1ed40638076124c5348877026202ac03c80390a560f646fd87110e32190c335854b0a3e18c4053814b02a209ac031811d13dd018e06c804d020603f403182090c2d015621f80438086038c08e8876808704c401d84370116001405d807900e617040218a5100aa18bc06a80d901820a6c4b68211206e0d1c1c88c130c6a0a7a021c079000a00ec21b80bb0262022c03984930152010c025804d0536026431786970d9e035406280c31296) (ReplayFast.packedGroup 6 0xfd41e28129017106060f58d0282ff10fc2f9843f06d2170a0bec0fd01a905161cb814482f70e640a24177870205120b9c387028905be1c78144809b01340a2416d871a05120b5c383028905961b78144802b117c00a415d88c200520adc463002905661d4801481d703ac00a40ed81da00520abc467002902762328014812f12ec0bb4019803a00648e5408586b6247c0a2816d0336025c6304067810a0274170806681ef170464f40e781ee051206bc213042201aa049d01901ad00c616580e700ca0f0c011832d012600c20aac5490013002454a414980122a620a3c00908090046004801082830024606413f80122fe209dc009137504de00483f2826700247d8412f80122d62095c0091aa904860048a56823b002453d411980122702088c009122d040e00489fe81f3002451c40df8012258a061c00914990306004885e8173002444340b7801223c2058c00911c502960048908813b00244b440998012234a048c009151d021e0048a9e810b0024532407d801226ca03ac00913a501ae004894280cf00244dc4063801224c202dc0091319010e004884080830024410402d801221ba012c0091065005e5308009a3360014012806307b21c44335800906b6247c00b814b02da0cb40518239010d005e8cd800900ce0092004c0090a9a21740168017055500b602d814b00c60f64388866b015608e2004d19b0012449c0a283d90e2219ac00b8005005a016c12d814b047200be0558810805b00948cd835b123e46441be84bb1e860b4c08c819b012e0cb2012c0170186466c012802d075e00241ec87110c8619ac0be83df005e203c055811d04721b5408180df1e4100be00b919b0012030c1ef817d07b21c44321802500962202016c8cd002f00b48cd800907b21c44335801700b6059c00280b1083d00b68cd81ed0011005e8cd8005028a005c0ac81650886449c017819b008200b42e384b100d6010c48784250242044c8994043a336005c237804100120274893802d00d612c42e3802f06fa37a402183c905aa10940d0406ba336002400b8165000a110c0ac8d4b00d606c41be406ba336002400b8167224e00b425884a30bde171c0b28005088611bc02081591a9600bc0cd8197028a243c268842500d601f422e80150362009404e80c30e0601d40d0847d025501f67bd81e080d7066c0c68025013a146c573870300ea173c0d0402da336002400b8165000a110c2378041218a05646a5912721ba03041e88425005a12cc8cd8111022a0e6a020c01702ce00bc0cd919b0012449c002844302ca056423784ad01ca010420b81b08083466c004809d224e12840618635000a110c1bb8025033605140a583d90e2219ac23787031a9643146e080750082318412e8d270146005411c847d122101060cd818d233600241ec870f013a11bc0618025084a0efc0d0831f08ba04ac13b8431002900be8cd8009013a005c0b3912708de030c00285af005e010431a80e3194e076c04c8b2b17be109406982a6808300bc0a2804106fa2a9a020d19b0012005c0b28005088605646a581b0805f466c00b81650012059c0c7817f000a110c2d781b10a69005e8cd846f005e03940998009018600942d7806b0e060df4020835d00ca11041e88dc10c6a128403a85af233614d41ae8017001202740a280c3004a03dc6938321002a11f4435811d13cd01068cd800908de00bc00285af0886110404280410122029486e81d103be0d1405b802d09660ed42a0811500f902de1df8542814b16bc099806b0a6a02140d140918b5e01ac8cd8009088237042ae4075804a001403a40418b5e01ac0998535233602140d28005016e024c048841d02660a1c0048443218a16bc220806b08de00bc072809d028a030c01281a30cc207fc6e085e1040e0b54138813f002a3dcc25a804113c902168cd80090b5e1104002844308de01ac1be8133013a05140c08023014a02141438091012608fc13685e102910296099812e810b02148cd8009005e02740d490dd04e600b418f4085a3360024035837d005e04cc04e8145018600942d7819303222a9c67e823f037618d4311842522ba0a9a035d19b00120014035808508864312042d19b001201ac2bf813308de00bc072809d16d2028c07c406ba336002423781850b56021400b801b06ba019486883cf00d606dc29d819d0a2902168cd8009000a110c04283b5004502168cd8009000a110c20381b080eb461c441402f805e466c05c835506ba002409980a5036101061ec870f000a00942c88431040500be8cd800906fa02e41ae8355218a171c09981450b5e109429a8441096200bc07184a300ea3dec0f483b5008214f4003812080eb13440ad827f013a096403a826f0242034c0868273169a2c3c5898af9010a265a05cc1330b8e466c05c846f028a16bc89380e3029102e68cd8009076a171c06185af017213042fc919b001211bc00280e307a2110c0a3413395be466a07ec403002903e6012919b000a272c55e80868187466c14a80088163016c86c80b0816711b409140b1804a272a01cc0a90d5e0d0c16586af037203e2012c549004900a674b8014804b02c401284cb13be00a401c40b1816205f4012803900b6199c1ec40b1816200944d840b1859a00940598039081a0b545af885c804b0094059816500720ed40a2809d07b2))) (q (q (ReplayFast.packedGroup 6 0x17c67c40118a620022007c9c7124221a46328a6c8013001401b80090b9a004400d813680130024008808706a6003a008c0110882002421f82d301160d6c7a1846f0109002601b8009027e006c0028136805b165c2ea847108fa0322010cee3007e11c423e80db0191002601c81490042002400283fb007214d4285837d00b200b401b8133025a32ca016c0b9000a00b202cc0370205002600480748073187c2204009801e002447f8441035a0542004c005001e10fc2378009029214d42858077096e047401b81650b3633f422082a50bde073417b8f0f202210042a7847109f21b4c217403780321102010c1650239005e07e80c2801f003c0e68440801f003c33886c90042005c002907507f5003e0108017048600440a0800507f602e4007821b00e900860a08011000a0fec010803700ea037405c403789761abc165827d073a458c3348d9b01a9008608e8401028212ec008800507f6008435783e304f9008603a811d0802050400283fb0172008400283fb00ea084c08e8011028208d405180390122051c48c402b8056079c0b98b26805706045954027832230b200dc01b03720b2c0138f831e3600dc0da40278036009c0ee82ad0281006e00d803103722f8477681090386044c0cb802b15b5006e0dc82cb209a3934160805903723934114822b1df60b2c16080eb003601940a6401b80d2006c8b0403183720b2c601857d0a8a016c1608031037215f42a0805997c23bb40c5855d013e15f40dc854500b203aa02dc1b9180615f42a08545021e045c2ae80c900622f84776818b013e01660cc8313168100c604983a70061009e22c822f03da021c1fd82cb0372073c07f89fd004e040c2a7814b16da016a028c2110b320dca021cce503c6339a020ccf3164e078c67c403988d601441f783610072419c601403988d63dbc08183fb017201d409b802d839a04bc73a400f897600e480b800e804f3d0c72781e8804b03b467f4015a102005200cc005029e0fec012829508da17dc03882c70032053c013818500d6035c334867500b601040168149023a40a47678067232204fa016c11d010219d406b90291d9e019c016815902f901060a78027052a009402d818508da17dc03882c700d619a40e6916d0292038408e802d8802061a012c0190049008605e8668803300640a780b8803300140a783fb003206142fb8041005a197c6d2802102d2218c06f4021804201f2016c00507f60b3c0c285f70cd219c46fe8647037e008404e8141005a05d403e4041852a053c00283fb030a01043348da500b501060a78019000a0fec0c285f70086010404e81be808708e44e1806a808337f416786710c8e00b403a817502a900b62458faf1bad009e0a7800507f6053c020802d00860a5c23881850bee016c01380c11b4a19a46cd82c3037e03e404e83ff1c72404c225839d043a01f2013c14f00320104021829700b6084416781850bee0b0c0df849f06460b546d286690ce219d43648ecf004e0482020c14f002200b60a78043052e016c036814f08e20014031802d008204442cf80c5212a037412580b6805b11b42fb80c7030a00b402c8079023100b6016807988022dba02cc1851b4a19c432386691b36404c06e812b1f4a11347dd805900f1018e002814f00860a5c23881850166018a036c043052e07342388005029e0614059805b00c701b403180b702220864170816080db016c0358669010e3e1403a40438032053c2fb804308da045c58a831d0236129c05988cf08b205640c280b921f201d2035c0d70469010e0a780110bee3a9c24f81be8033053c10580190021009e03684188033053c00c820b027e464421f40198032082c012c14f002100660a78019039a052400281850166009c020802d008637042cd84010cbe02840124027829e047400c846d027203640598005029e07340a481850bee009c05b8dc101ba02c4062821900d6190436081011b9601640528fbb081605940fc8c6680d702dc2008d9b1bfa36ac22782b108e20e740d5865a804f073420081490b3602cc0c280271b8201ac0508da4804f07342008149030a197c10986690ce615ac05e80088033064c1058005004e11ac14a84ff01b202fc09180190379009e0c9814f029200140c282950976025c27f80bb1ece350c0138379185e13dc2ae8c388327053c105813e829f10dc77882a3000a06140a78533017606360c68c36829f10dc77882a3000a061405d814f185a0df40c8cc2f03c62b1a0a7c437000a02ec15181851de2063461b8379185e053c1d0818f83d62b1a0a7c437011e0a8c00284af052a053a0c6c18d185a0de461781e7158d06360b5837d185d061600280f181e22d6a0b0c0c51b2d014e0298d968287050c6588cb503ce2c0a0a1c14303d605cc58241439602017c659413b80be05cc11240f1886e001409740ed9a02111c6464007800e038e21b83f8800f038c1ad80070aae0042071c0090882001c269813b027e0efc26085451d5a45ac01081ab010e01d422c8143020503560488d410239030e0ab80d4813311e416e81fc800f001c1fc402387a60582003c43708d6148c285836106b20d6c0028099083610942508185054a410c0718023000e073406480ed026d001e8b080f11c4a398400382511afd02661ad80c30586153404c4185886e12bc2128adb021a) (ReplayFast.packedGroup 6 0x42a8855305ba010c74780410d2e1a6433586b12046369426b80cf028900560058001042215442a980331b0a0b2400a4033800211d400584b7042216542e6854f0142059427e86fb0c16097c017c2d5010e413405a400b8a9600060008097005e00042a7800b0cd219d47408211014213ac2a78ecf018a029c1b585cf09de13dc63b81151a5d002e811814b005e3982000c001005e002c10886691b2219d40228d8480170c548114001800208442ca803309e6002c74780450de20124792842b115e21aa024c001006601146c89050808b154c2a88001008e002c74784f709de0b741088699060a0c0c100854d039208cc33786b301a236d407d817a80170b74005403385ba08446c2800b8cee19e43358699206100060008097018e021a000c2110aa6165416e8033008a0004005806f22aa0a3433c81530d321954102830280670b7410885510aa616540218d8509e605e427784f700821a5c34c866b0e0e1ac411a9023011a00cc0a9865101de03d4026832f0289010e33c869900830c140418302802b12dc10882dd0b2a014412f867b0cf21bdc34c84fd060601240414003802a000a01fc095000500f602e8002807702dc00140398112000a018c079000500ae015817300be2b32015cad503d63112013c17303ce2d2a012c92101ba37fc4e3402380ca000a006c0030a96132c002806511322384011800d12fa022c2e6883101562d244a0803100c60b8c4b3401f804600344be808b0b9a20c40558b49128200c4072896705c601ca006c08b017205a44a08c65106100260018089007e00e2001c003017a00bc001801b00120014006401b802610ea001c02b003e002400d80b901aa01d400280bb1046000c1b18c2d00760492001c009003601d40158005104602ec00f80b901aa03041d7837d004e30bc6168ac700d600942508e1f157e038c61a8adb000630c40868331025201845fa402b80360014078801b01720024060837d00ea001405d806b004a128470f8adb022615747df4027800a002403a80bb0172035401d881d0321007e00d80750081007605080bf0989006e00d843b001200bc05880e91cc238bc111822680370ce4004c03d01ae006c01e8005001201d434581130196007c0478377004e02b40214009807a041c06583f9003e00941bb802b01a6002200dc01b02ce03e200dc03d003602e4065801d012601540708189005e069a02ac03d0036032c00f83770d1601d4002808f0ffa009a00dc03d003602cc84080cb020e007c04d83f906ee009402a80a909b6002406f8127064d006e00d843b21c60fe41bb802a8037037c19388cd024e00f421d810703f22bf41fc8df9003500f6079802f007a03dc25c84e301fe476421d40ff81e600bc07b84b909c637e4079802f005503de07980ff02ce00bc07b40ff81e603e60178fc710fd03de049828281e700f403b800501e62b6c62980f706fa015207bc03d07f103ce008803d01e60fe401240f380ee034c653805f15f900f601e80f3000a01d405d851302122c22079c37d000a004c03a80ad017601ac01284af15b502b6411813505ba03dc056809e807b01d401e404380862c7a031c15922d5002629180f303d6002202dc47308fa2a4201cc03900c6016a01ccb3b1a4a079c68f4019803200e201bc019006d03de00c8328801303dc00440f39fb20022009c013001103b60fb8008801b003400440b5803202d2074c15f0011038e175800881c303a400440df80320f7a06ec0190795036600c887881af243400440d5a28a0022069c01904ad031e7e880088187006441240c1984a002205fc019109502f66c38008817317cc00440b78b760022059c5b9001102c62d28008814b168c00440a18032279a04fc01913c1026600c82fc812f00644fb409380320832048c019129d022e00c8952811317040044087803222ca042c0191299020600c89f280fb00644fa40798b7e0022033cb5314f901060338864802b002414d810d022a005201ec0090a6205fa012c005164e01e45ab80251bd201040448c53003600242dc84db01e50096002803d194601e45ab91c500fa1294082802502b901f600c803d025a328a03cc03d020e328a01ec005164e034c6108c33007a015408a8de9021a00940648ff506ed01de00c812c80eb10dc004406d801200645e14069803223ea033c43b00d22954033800900260014485896b003218cc4f04067800a01a400c89e100ce241a034c00900322784002843b0be61444034890716b629742a58b490a92230c4db8169146d01a6004843b0026298a033c8af12cd019614d8008805f14cc0044019805e006421d402f80120a8c004806508423ff400480e30502019c036802f111d019e004828100d238cc0368067189901b600480651de20de42128c3300d7063c617406980123bc40328425050201a4299835b031a096c05587fe80d3002414080651de20de421b806900d6207c0e5892b122a047c0b280c5193e041c633406b8a96260c4408e5b14e101a62a58a8a80cf02ac2a5892480cb00241518ef1086e0df41fc805480c707940b58b42807f00fc02f816d02e62ce201fc03f167e05dc5a3405b9a56078c5a6405980b2017c0b68b3c80b32d2c0f28d22807f05bc0f58d20805700ac591801b8056006c67e403985960dd201bc91511f624bc04c88e08037)) (q (ReplayFast.packedGroup 5 0xd4401189708017000401189668013001c0018023131d001e0008007013e084481480a0800f0004001800714aa00046d286690cea03147478edd10cd001e6d286710d9207bc0018a7d115e21b2001c01b0003000c0048de91d5a00440008003001237e47bc8039014a01d41fb8131007e00a4002804f00da0afc0038014801300e4009807500da003a003c15700ea016c03340018072000c0028423009e10940038fdb000201d403680e701b2152c00c40078062108c038400380ea0df4003806d00720fe40a18003057e002c02d801c800700ec01889a700720fe4004842500da000a003c3f9000e005c1b580c900da00e40048425021a000a003c157002200840ad811502b2001a010c0eb0001001e1be806d007243cc0038008802301d403b8010802701d41fc4011802215dc2bf8130802300e403a841b01a6039a003c4250006001c18f40018002004c0088829000200c40764013800200e41be801307f201dc007c0d30285002e00580271a52017c5a2400b9a6a2d3c0f58d2c8003008c0058001092601da005c00b0002124c1fc400b8076002c0008493057e003c08a80390012109407e8157085237e4001401580b20c7a005c039000200540058143023e030a001c003005601fa005c039000202640058142802b00ec007c00502e1002e00584951a3a009c68a400b9a26346c0f38b328007050c0b1813b063d0006000807501b9000603a8001014200140074001800201d44e38099000a2a4449080390076000c00580a300520afc02d8d0f1a3a05ac0b88d148017140432f80db0cd2354401640038842106c6fc80071a2e002c68e805b085a000c639400b83f601ea000c0750016001408580011241002e03a843d00ea002c000d0b3138e026401c8a910b2e005401080010b2e100402d8ec91a3a34642ea81730abe1ca2000ca91045e00e44e380c901b600940fa911b0d061a1c33c872d0ba617541f28001006a44344be4015810a3f7c76780c9224a19da005c4712166002c03e81610109002e15f80fd02ae11c411780991522165c2ea87270e5a19ac34e8183060a028c0668429007204546fc8c73027631c2000c00b0002008c0e5854f018e3a047308e2f02960d1c09e835b02b2259c1ff80af0699002e0008023001a260a000c00500160004034400b800200142e682dd04b213ac2a78037122a2484062816500a611f404e803900060df463b803d04c9000600a800b0b9a153c01780150002084433b80408003005400080430c161cb4019809f00ea02847058080806708442ca84b700661c1a021c0150422010676780a080670ff40504015802a13dc27780470016) (ReplayFast.packedGroup 2 0xe4002800116b600040038003000a24bc483891500d2008c47081d5103d001e000800b013e00240038023001a015c048400b800e003c005802312f9002e05c800b0012001c01189710022031c00f4011913220c47748d9f0095002e003800a801f001c0058009000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25593 : (runProg 6 (evenMask 217) (s25593,get4 s25593 0) p25593).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h56 h64 h68 h76 h78 h79 h84 h100 h107 h108 h117 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s25593 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4923 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1196,(R (R Z5651 u56 56) u120 120),Z1196,Z1196⟩,⟨(R u57 Z2095 57),Z7065,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3321⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5044 u56 56) u78 78) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1385,Z5823,Z1385,Z1385⟩,⟨(R Z2423 u15 15),Z7298,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3591⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5360 u56 56) u100 100) u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1614,(R Z6786 u68 68),Z1614,Z1614⟩,⟨Z2644,(R Z7760 u28 28),Z2644,Z2644⟩,Z3825⟩,⟨⟨(R u84 Z945 84),Z5494,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1819,Z6919,Z1819,Z1819⟩,(R (R u121 Z2964 121) u125 125),Z4327⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4950 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1271 121),(R Z5686 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2173 108),Z7096,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3384⟩,⟨⟨Z436,(R Z5223 u100 100),Z436,Z436⟩,⟨(R u84 Z1435 84),Z6030,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 Z2485 108),(R Z7447 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3621⟩,⟨⟨Z772,(R (R Z5400 u56 56) u120 120),Z772,Z772⟩,⟨Z1655,(R (R Z6840 u28 28) u68 68),Z1655,Z1655⟩,⟨Z2665,Z7801,Z2665,Z2665⟩,Z3875⟩,⟨⟨(R u84 Z1018 84),Z5516,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1893,Z6950,Z1893,Z1893⟩,(R u121 Z3045 121),Z4415⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4977 u78 78),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1319,(R (R Z5729 u56 56) u120 120),Z1319,Z1319⟩,⟨(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),Z7150,(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108)⟩,Z3451⟩,⟨⟨Z493,Z5266,Z493,Z493⟩,⟨(R Z1497 u125 125),(R Z6735 u68 68),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7568 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3707⟩,⟨⟨(R u65 Z851 65),(R (R Z5428 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1701 65),(R Z6863 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z4091 u78 78)⟩,⟨⟨Z1077,(R Z5557 u107 107),Z1077,Z1077⟩,⟨Z1954,(R Z6992 u28 28),Z1954,Z1954⟩,(R u108 Z3117 108),Z4547⟩⟩,⟨⟨⟨Z269,(R Z5013 u78 78),Z269,Z269⟩,⟨(R Z1364 u28 28),(R (R Z5786 u56 56) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2345 u125 125),Z7246,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3519⟩,⟨⟨(R Z621 u15 15),(R (R Z5324 u56 56) u120 120),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1566,(R Z6758 u68 68),Z1566,Z1566⟩,⟨Z2602,(R Z7694 u28 28),Z2602,Z2602⟩,Z3750⟩,⟨⟨Z897,(R (R Z5461 u56 56) u120 120),Z897,Z897⟩,⟨Z1758,Z6892,Z1758,Z1758⟩,(R u57 Z2940 57),Z4247⟩,⟨⟨Z1119,(R (R Z5614 u56 56) u120 120),Z1119,Z1119⟩,⟨(R u7 Z1995 7),(R Z7043 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3257,Z4643⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4927 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5657 u100 100),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u121 Z2126 121),(R Z7072 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3337⟩,⟨⟨Z387,(R (R (R Z5055 u56 56) u78 78) u120 120),Z387,Z387⟩,⟨Z1390,(R (R Z5836 u56 56) u120 120),Z1390,Z1390⟩,⟨Z2430,(R Z7322 u28 28),Z2430,Z2430⟩,Z3608⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5380,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6795 u68 68),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2651,(R Z7768 u28 28),Z2651,Z2651⟩,Z3837⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5501,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1825,Z6924,Z1825,Z1825⟩,(R u126 (R u121 Z2998 121) 126),Z4343⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4954 u78 78) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1279 121),(R (R (R Z5695 u56 56) u100 100) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2187,Z7112,Z2187,Z2187⟩,Z3390⟩,⟨⟨(R u12 Z451 12),Z5234,(R u12 Z451 12),(R u12 Z451 12)⟩,⟨Z1461,(R Z6715 u68 68),Z1461,Z1461⟩,⟨(R u108 Z2491 108),(R Z7452 u28 28),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3645⟩,⟨⟨(R Z782 u15 15),Z5407,(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1659,(R (R Z6845 u28 28) u68 68),Z1659,Z1659⟩,⟨Z2674,Z7824,Z2674,Z2674⟩,Z3883⟩,⟨⟨(R u84 (R Z1022 u68 68) 84),(R Z5521 u100 100),(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,⟨(R u117 Z1905 117),Z6956,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z3057 121),(R Z4435 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4981 u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1326,Z5742,Z1326,Z1326⟩,⟨(R (R Z2316 u46 46) u61 61),Z7174,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3458⟩,⟨⟨(R u79 Z531 79),Z5290,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u126 Z1533 126),(R Z6739 u68 68),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7591 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3713⟩,⟨⟨Z859,(R Z5434 u107 107),Z859,Z859⟩,⟨Z1714,(R Z6871 u68 68),Z1714,Z1714⟩,(R u62 (R u54 Z2789 54) 62),(R Z4115 u78 78)⟩,⟨⟨(R u54 Z1089 54),Z5571,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R Z1971 u118 118),(R Z6996 u28 28),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u126 Z3209 126),Z4583⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),(R (R Z5022 u78 78) u107 107),(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨Z1369,(R Z5795 u107 107),Z1369,Z1369⟩,⟨(R u126 Z2382 126),(R Z7252 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3563⟩,⟨⟨(R u79 Z638 79),Z5330,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1580,(R Z6764 u68 68),Z1580,Z1580⟩,⟨(R Z2612 u118 118),(R Z7736 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3757⟩,⟨⟨(R u84 Z904 84),Z5471,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1762 u100 100),Z6896,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u57 Z2947 57),(R Z4267 u100 100)⟩,⟨⟨(R Z1127 u118 118),(R Z5623 u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2041,Z7050,Z2041,Z2041⟩,(R Z3261 u125 125),Z4667⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4934 u56 56) u78 78) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u57 Z1239 57),(R (R (R Z5669 u56 56) u100 100) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7077,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3352⟩,⟨⟨(R u65 Z415 65),Z5208,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1421,(R (R Z5851 u56 56) u120 120),Z1421,Z1421⟩,⟨(R (R Z2448 u103 103) u107 107),(R Z7360 u28 28),(R (R Z2448 u103 103) u107 107),(R (R Z2448 u103 103) u107 107)⟩,Z3612⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5384 u107 107),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1641,(R (R Z6808 u28 28) u68 68),Z1641,Z1641⟩,⟨Z2657,Z7774,Z2657,Z2657⟩,Z3859⟩,⟨⟨(R u84 Z1001 84),Z5508,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1834,Z6929,Z1834,Z1834⟩,(R u57 Z3021 57),Z4371⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4963 u56 56) u78 78) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1296,(R (R (R Z5705 u56 56) u100 100) u120 120),Z1296,Z1296⟩,⟨(R Z2212 u44 44),(R Z7131 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3437⟩,⟨⟨Z459,Z5240,Z459,Z459⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6719 u68 68),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 Z2499 108),Z7469,(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3654⟩,⟨⟨(R u1 Z814 1),Z5417,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1672 1),(R Z6849 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u84 Z2701 84),Z7832,(R u84 Z2701 84),(R u84 Z2701 84)⟩,(R Z4059 u78 78)⟩,⟨⟨(R Z1046 u53 53),(R (R Z5539 u56 56) u120 120),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1925,Z6964,Z1925,Z1925⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z4457 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4990 u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1337,(R Z5753 u107 107),Z1337,Z1337⟩,⟨(R Z2321 u61 61),Z7200,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3488⟩,⟨⟨(R u12 Z551 12),(R (R Z5304 u56 56) u120 120),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u126 Z1544 126),(R Z6743 u68 68),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u54 Z2572 54),(R Z7596 u28 28),(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3719⟩,⟨⟨Z884,Z5438,Z884,Z884⟩,⟨Z1729,(R Z6883 u68 68),Z1729,Z1729⟩,Z2842,Z4199⟩,⟨⟨Z1104,Z5580,Z1104,Z1104⟩,⟨(R Z1976 u118 118),Z7020,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R (R Z3232 u61 61) u64 64),(R Z4599 u107 107)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5028 u78 78) u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1374,(R (R (R Z5804 u56 56) u107 107) u120 120),Z1374,Z1374⟩,⟨Z2401,Z7260,Z2401,Z2401⟩,Z3569⟩,⟨⟨Z653,Z5338,Z653,Z653⟩,⟨Z1586,(R Z6770 u68 68),Z1586,Z1586⟩,⟨Z2623,(R Z7742 u28 28),Z2623,Z2623⟩,Z3763⟩,⟨⟨Z908,(R (R (R Z5478 u56 56) u107 107) u120 120),Z908,Z908⟩,⟨Z1787,Z6901,Z1787,Z1787⟩,(R u121 Z2952 121),Z4283⟩,⟨⟨(R u7 Z1137 7),Z5632,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2054 u56 56),Z7056,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u126 Z3294 126),Z4691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4939 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 Z1248 57),(R (R Z5678 u100 100) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7086,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3373⟩,⟨⟨(R u65 Z424 65),(R (R Z5219 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1427,(R (R Z5866 u56 56) u120 120),Z1427,Z1427⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7434 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3616⟩,⟨⟨(R u79 Z754 79),(R Z5389 u107 107),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1650,(R Z6823 u68 68),Z1650,Z1650⟩,⟨Z2661,Z7788,Z2661,Z2661⟩,Z3863⟩,⟨⟨(R u84 Z1009 84),(R Z5512 u107 107),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1843 u44 44),Z6937,(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R u57 Z3031 57),(R Z4387 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4968 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5715,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),(R Z7136 u28 28),(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,Z3445⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R Z5249 u100 100) u107 107),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1484,(R Z6731 u68 68),Z1484,Z1484⟩,⟨(R u121 Z2535 121),Z7506,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3666⟩,⟨⟨(R u65 Z843 65),Z5423,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),(R Z6856 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2758 117),Z7852,(R u117 Z2758 117),(R u117 Z2758 117)⟩,(R (R Z4075 u78 78) u100 100)⟩,⟨⟨(R u117 Z1058 117),Z5549,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1937,(R Z6972 u28 28),Z1937,Z1937⟩,(R u108 Z3105 108),Z4527⟩⟩,⟨⟨⟨Z247,(R (R (R (R Z4999 u56 56) u78 78) u100 100) u120 120),Z247,Z247⟩,⟨Z1341,(R (R Z5765 u56 56) u120 120),Z1341,Z1341⟩,⟨Z2336,Z7213,Z2336,Z2336⟩,Z3500⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),Z5317,(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨Z1555,(R Z6753 u68 68),Z1555,Z1555⟩,⟨(R Z2584 u58 58),(R Z7647 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3735⟩,⟨⟨(R u84 Z891 84),(R (R (R Z5451 u56 56) u100 100) u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1746,Z6887,Z1746,Z1746⟩,(R Z2851 u53 53),Z4223⟩,⟨⟨Z1110,(R (R (R Z5595 u56 56) u100 100) u120 120),Z1110,Z1110⟩,⟨(R u7 Z1987 7),Z7037,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3243,Z4623⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z5036 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1378,(R Z5810 u107 107),Z1378,Z1378⟩,⟨Z2407,Z7277,Z2407,Z2407⟩,Z3575⟩,⟨⟨(R Z673 u30 30),Z5346,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u79 Z1595 79),(R Z6777 u68 68),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2634,(R Z7749 u28 28),Z2634,Z2634⟩,Z3789⟩,⟨⟨Z932,Z5482,Z932,Z932⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z6910,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,(R u121 Z2957 121),Z4307⟩,⟨⟨(R u7 Z1146 7),Z5642,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R (R Z2081 u72 72) u100 100) u103 103) u120 120),Z7060,(R (R (R (R Z2081 u72 72) u100 100) u103 103) u120 120),(R (R (R (R Z2081 u72 72) u100 100) u103 103) u120 120)⟩,(R Z3315 u120 120),(R (R Z4727 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4924 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1203 u20 20),Z5652,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2115 121),Z7066,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3324⟩,⟨⟨(R u7 Z342 7),(R Z5046 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1387,(R (R Z5825 u56 56) u120 120),Z1387,Z1387⟩,⟨(R Z2425 u15 15),Z7299,(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3593⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5370 u56 56) u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6788 u68 68),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2645,(R Z7761 u28 28),Z2645,Z2645⟩,Z3830⟩,⟨⟨(R u84 Z947 84),(R (R Z5496 u56 56) u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1821,Z6920,Z1821,Z1821⟩,(R u126 (R u121 Z2992 121) 126),Z4331⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4951 u78 78),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u121 Z1274 121),(R (R (R Z5690 u56 56) u100 100) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2175 108),(R Z7097 u28 28),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3385⟩,⟨⟨Z440,Z5224,Z440,Z440⟩,⟨(R u84 Z1438 84),(R Z6130 u28 28),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u108 Z2486 108),(R Z7448 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3641⟩,⟨⟨Z774,Z5402,Z774,Z774⟩,⟨Z1656,(R (R Z6841 u28 28) u68 68),Z1656,Z1656⟩,⟨Z2666,Z7809,Z2666,Z2666⟩,Z3880⟩,⟨⟨(R u84 (R Z1019 u68 68) 84),(R (R Z5518 u56 56) u120 120),(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨(R Z1894 u53 53),Z6952,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u121 Z3046 121),Z4419⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4978 u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1320,(R (R Z5735 u56 56) u120 120),Z1320,Z1320⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z7153,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,Z3452⟩,⟨⟨(R u12 Z497 12),(R (R Z5274 u56 56) u120 120),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R Z1498 u125 125),(R Z6736 u68 68),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 Z2547 121),(R Z7588 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3708⟩,⟨⟨(R u65 Z853 65),Z5429,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1703 65),(R Z6864 u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z4095 u78 78)⟩,⟨⟨Z1079,(R Z5558 u107 107),Z1079,Z1079⟩,⟨Z1957,(R Z6993 u28 28),Z1957,Z1957⟩,Z3119,Z4551⟩⟩,⟨⟨⟨Z270,(R Z5015 u78 78),Z270,Z270⟩,⟨(R Z1365 u28 28),(R (R Z5787 u56 56) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2346 u125 125),(R Z7248 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3545⟩,⟨⟨(R Z623 u15 15),Z5325,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1568,(R Z6759 u68 68),Z1568,Z1568⟩,⟨(R Z2607 u118 118),Z7698,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3752⟩,⟨⟨(R u84 Z901 84),Z5462,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1759 u100 100),Z6893,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u57 Z2941 57),Z4255⟩,⟨⟨(R Z1124 u118 118),Z5616,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1996 7),Z7044,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z3258 u125 125),Z4647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4928 u78 78) u107 107),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z1219 84),(R (R (R Z5660 u56 56) u100 100) u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2128 121),Z7073,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3339⟩,⟨⟨(R u1 Z392 1),(R Z5196 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1391,(R (R Z5840 u56 56) u120 120),Z1391,Z1391⟩,⟨(R u79 Z2431 79),(R Z7355 u28 28),(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3609⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5381,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1633,(R (R Z6796 u28 28) u68 68),Z1633,Z1633⟩,⟨Z2652,Z7769,Z2652,Z2652⟩,Z3841⟩,⟨⟨(R u84 Z997 84),Z5502,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1828,Z6925,Z1828,Z1828⟩,Z3018,Z4347⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4956 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1280 121),(R Z5696 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2202,(R Z7128 u28 28),Z2202,Z2202⟩,Z3425⟩,⟨⟨(R u12 Z452 12),Z5236,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6716 u68 68),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 Z2493 108),Z7459,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3647⟩,⟨⟨(R u79 Z794 79),(R (R Z5409 u56 56) u120 120),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u1 Z1663 1),(R (R Z6846 u28 28) u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2680,Z7825,Z2680,Z2680⟩,Z3885⟩,⟨⟨Z1023,(R Z5525 u100 100),Z1023,Z1023⟩,⟨(R u117 Z1914 117),Z6958,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z3059 121),Z4439⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z4982 u78 78) u107 107),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1328,(R (R Z5744 u56 56) u120 120),Z1328,Z1328⟩,⟨(R (R Z2318 u46 46) u61 61),Z7191,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3469⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R (R Z5295 u56 56) u120 120),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R u126 Z1535 126),(R Z6740 u68 68),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2560,(R Z7592 u28 28),Z2560,Z2560⟩,Z3715⟩,⟨⟨Z864,Z5435,Z864,Z864⟩,⟨Z1723,(R Z6875 u68 68),Z1723,Z1723⟩,(R u62 (R u54 Z2790 54) 62),(R Z4119 u78 78)⟩,⟨⟨(R u54 Z1092 54),(R (R Z5574 u56 56) u120 120),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R Z1973 u118 118),(R Z6998 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126),Z4587⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),(R (R Z5023 u78 78) u107 107),(R (R (R Z297 u69 69) u72 72) u78 78),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,⟨Z1370,(R (R (R Z5799 u56 56) u107 107) u120 120),Z1370,Z1370⟩,⟨(R u126 Z2386 126),(R Z7254 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3564⟩,⟨⟨(R u79 Z641 79),Z5332,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u79 Z1582 79),(R Z6765 u68 68),(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨Z2613,(R Z7738 u28 28),Z2613,Z2613⟩,Z3759⟩,⟨⟨(R u84 Z905 84),Z5472,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1764 u100 100),Z6898,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4271⟩,⟨⟨(R Z1128 u118 118),(R Z5624 u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2048,Z7051,Z2048,Z2048⟩,(R Z3263 u125 125),Z4671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4935 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u57 Z1242 57),(R (R Z5672 u100 100) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7080,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3353⟩,⟨⟨(R u65 Z418 65),Z5209,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1422 84),(R (R Z5854 u56 56) u120 120),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2454,(R Z7401 u28 28),Z2454,Z2454⟩,Z3613⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5385 u107 107),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1643,(R Z6816 u68 68),Z1643,Z1643⟩,⟨Z2658,Z7777,Z2658,Z2658⟩,Z3860⟩,⟨⟨(R u84 Z1003 84),(R Z5509 u100 100),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1837,Z6931,Z1837,Z1837⟩,(R u57 Z3022 57),(R Z4375 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4964 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5706 u56 56) u100 100) u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2213 u44 44),(R Z7132 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3439⟩,⟨⟨Z476,(R (R Z5244 u56 56) u120 120),Z476,Z476⟩,⟨(R Z1473 u61 61),(R Z6720 u68 68),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2504,Z7472,Z2504,Z2504⟩,Z3656⟩,⟨⟨(R u1 Z817 1),(R Z5419 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1680,(R Z6851 u68 68),Z1680,Z1680⟩,⟨(R u84 Z2707 84),Z7835,(R u84 Z2707 84),(R u84 Z2707 84)⟩,(R Z4063 u78 78)⟩,⟨⟨(R Z1047 u53 53),Z5540,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u54 Z1927 54),Z6965,(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z4459 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4991 u78 78) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1338,(R Z5756 u107 107),Z1338,Z1338⟩,⟨Z2323,Z7203,Z2323,Z2323⟩,Z3489⟩,⟨⟨(R u12 Z557 12),(R (R Z5310 u56 56) u120 120),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1547 u78 78),(R Z6745 u68 68),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u54 Z2573 54),(R Z7633 u28 28),(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3721⟩,⟨⟨(R Z887 u20 20),(R (R Z5440 u56 56) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1734,Z6884,Z1734,Z1734⟩,Z2843,Z4211⟩,⟨⟨Z1105,(R (R Z5584 u56 56) u120 120),Z1105,Z1105⟩,⟨(R u7 Z1981 7),Z7021,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z3233 u61 61) u64 64),(R (R (R Z4611 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),(R Z5029 u78 78),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1375,(R Z5806 u107 107),Z1375,Z1375⟩,⟨Z2402,Z7263,Z2402,Z2402⟩,Z3570⟩,⟨⟨Z654,(R Z5340 u100 100),Z654,Z654⟩,⟨(R u79 Z1589 79),(R Z6772 u68 68),(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨Z2626,(R Z7743 u28 28),Z2626,Z2626⟩,Z3764⟩,⟨⟨Z909,(R Z5479 u107 107),Z909,Z909⟩,⟨Z1788,Z6903,Z1788,Z1788⟩,(R u121 Z2953 121),Z4291⟩,⟨⟨(R u7 Z1139 7),(R (R Z5635 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),Z7057,(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,(R u126 Z3302 126),(R (R Z4697 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4941 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1265 121),(R (R Z5679 u100 100) u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2164 108),Z7088,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3375⟩,⟨⟨(R u65 Z427 65),Z5220,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1429 84),(R (R Z5867 u56 56) u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7444 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3618⟩,⟨⟨Z758,Z5390,Z758,Z758⟩,⟨Z1652,(R Z6826 u68 68),Z1652,Z1652⟩,⟨Z2662,Z7789,Z2662,Z2662⟩,Z3864⟩,⟨⟨(R u84 Z1011 84),Z5513,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z1844 u44 44),Z6938,(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u57 Z3032 57),Z4391⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4971 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1315,(R Z5717 u107 107),Z1315,Z1315⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),Z7138,(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108)⟩,Z3446⟩,⟨⟨(R (R Z489 u76 76) u78 78),(R (R (R Z5255 u56 56) u100 100) u120 120),(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨Z1487,(R Z6732 u68 68),Z1487,Z1487⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7522 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3675⟩,⟨⟨(R u65 Z845 65),Z5424,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1695 65),(R Z6858 u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u117 Z2761 117),(R Z4079 u78 78)⟩,⟨⟨(R u117 Z1067 117),Z5550,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u54 Z1940 54),Z6975,(R u54 Z1940 54),(R u54 Z1940 54)⟩,(R u108 Z3107 108),Z4531⟩⟩,⟨⟨⟨Z262,(R (R Z5000 u78 78) u100 100),Z262,Z262⟩,⟨Z1358,(R (R Z5771 u56 56) u120 120),Z1358,Z1358⟩,⟨Z2339,(R Z7217 u28 28),Z2339,Z2339⟩,Z3501⟩,⟨⟨Z599,Z5319,Z599,Z599⟩,⟨Z1557,(R (R Z6754 u28 28) u68 68),Z1557,Z1557⟩,⟨Z2589,(R Z7649 u28 28),Z2589,Z2589⟩,Z3737⟩,⟨⟨(R u84 Z892 84),(R Z5452 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1755,Z6888,Z1755,Z1755⟩,(R u117 Z2862 117),Z4227⟩,⟨⟨Z1113,(R Z5596 u100 100),Z1113,Z1113⟩,⟨(R u7 Z1990 7),Z7038,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3244,Z4627⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R (R Z5039 u56 56) u78 78) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1379,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1379,Z1379⟩,⟨Z2412,Z7285,Z2412,Z2412⟩,Z3577⟩,⟨⟨(R Z674 u46 46),(R (R Z5349 u56 56) u120 120),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u79 Z1598 79),(R Z6782 u68 68),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2635,(R Z7751 u28 28),Z2635,Z2635⟩,Z3792⟩,⟨⟨(R Z938 u20 20),(R (R Z5485 u56 56) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),Z6912,(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩,(R u121 Z2961 121),Z4311⟩,⟨⟨(R u7 Z1148 7),(R (R Z5644 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,Z7061,Z2083,Z2083⟩,Z3317,Z4731⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4925 u78 78) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5654 u100 100) u107 107),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2117 121),Z7068,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3326⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5048 u56 56) u78 78) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1388,(R (R Z5829 u56 56) u120 120),Z1388,Z1388⟩,⟨(R Z2426 u15 15),Z7300,(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3595⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5376,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6791 u68 68),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2646,(R Z7766 u28 28),Z2646,Z2646⟩,Z3833⟩,⟨⟨(R u84 Z952 84),Z5498,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1822,(R Z6922 u28 28),Z1822,Z1822⟩,(R u126 (R u121 Z2996 121) 126),(R Z4335 u107 107)⟩⟩,⟨⟨⟨Z35,(R Z4952 u78 78),Z35,Z35⟩,⟨(R u121 Z1276 121),(R Z5692 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2177 108),Z7107,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3386⟩,⟨⟨(R u12 Z443 12),(R (R Z5232 u56 56) u120 120),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R Z1443 u76 76),Z6162,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u108 Z2487 108),(R Z7450 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3642⟩,⟨⟨(R u12 Z775 12),(R (R Z5405 u56 56) u120 120),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1657,(R (R Z6842 u28 28) u68 68),Z1657,Z1657⟩,⟨Z2668,Z7810,Z2668,Z2668⟩,Z3881⟩,⟨⟨(R u84 (R Z1020 u68 68) 84),Z5519,(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨(R Z1897 u53 53),Z6953,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u121 Z3048 121),Z4427⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4979 u78 78) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1322,(R (R Z5740 u56 56) u120 120),Z1322,Z1322⟩,⟨Z2295,Z7156,Z2295,Z2295⟩,Z3454⟩,⟨⟨(R u12 Z503 12),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1499 u125 125),(R Z6737 u68 68),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2548 121),(R Z7589 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3710⟩,⟨⟨(R u65 Z854 65),(R Z5431 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1706,(R Z6866 u68 68),Z1706,Z1706⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z4099 u78 78)⟩,⟨⟨Z1082,(R (R Z5563 u56 56) u120 120),Z1082,Z1082⟩,⟨Z1963,(R Z6994 u28 28),Z1963,Z1963⟩,(R u126 Z3202 126),Z4559⟩⟩,⟨⟨⟨Z292,(R (R (R Z5018 u56 56) u78 78) u120 120),Z292,Z292⟩,⟨(R Z1366 u28 28),Z5788,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u126 Z2377 126),(R Z7249 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3546⟩,⟨⟨(R Z625 u15 15),Z5326,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R Z1574 u15 15),(R Z6761 u68 68),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R Z2608 u118 118),(R Z7733 u28 28),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3754⟩,⟨⟨(R u84 Z902 84),Z5465,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1760 u100 100),Z6894,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u57 Z2945 57),Z4259⟩,⟨⟨(R Z1125 u118 118),(R Z5619 u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1997 7),Z7046,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z3259 u125 125),Z4651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4930 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u120 120),(R Z5661 u100 100),(R (R (R Z1232 u72 72) u87 87) u120 120),(R (R (R Z1232 u72 72) u87 87) u120 120)⟩,⟨(R Z2131 u107 107),Z7074,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3341⟩,⟨⟨(R u1 Z396 1),Z5198,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1392,(R (R Z5844 u56 56) u120 120),Z1392,Z1392⟩,⟨(R u79 Z2437 79),(R Z7357 u28 28),(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3610⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5382 u107 107),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1634,(R Z6797 u68 68),Z1634,Z1634⟩,⟨Z2655,Z7771,Z2655,Z2655⟩,Z3854⟩,⟨⟨(R u84 Z998 84),(R (R Z5506 u56 56) u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1830,Z6926,Z1830,Z1830⟩,(R u57 Z3019 57),(R (R Z4359 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4958 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1282,(R Z5697 u100 100),Z1282,Z1282⟩,⟨Z2207,(R Z7129 u28 28),Z2207,Z2207⟩,Z3427⟩,⟨⟨(R u12 Z453 12),(R Z5238 u107 107),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6717 u68 68),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 Z2497 108),Z7461,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3649⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u78 78),(R (R Z5415 u56 56) u120 120),(R (R (R Z810 u72 72) u76 76) u78 78),(R (R (R Z810 u72 72) u76 76) u78 78)⟩,⟨(R u1 Z1666 1),(R (R Z6847 u28 28) u68 68),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2694,Z7830,Z2694,Z2694⟩,Z3886⟩,⟨⟨Z1024,(R (R (R Z5529 u56 56) u100 100) u120 120),Z1024,Z1024⟩,⟨(R (R Z1919 u69 69) u103 103),Z6959,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R Z3069 u107 107),Z4443⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4985 u78 78),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1331,(R (R Z5750 u56 56) u120 120),Z1331,Z1331⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7192 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3470⟩,⟨⟨(R u12 Z547 12),(R (R Z5300 u56 56) u120 120),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u126 Z1539 126),(R Z6741 u68 68),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u54 Z2566 54),(R Z7594 u28 28),(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3716⟩,⟨⟨Z873,Z5436,Z873,Z873⟩,⟨Z1724,(R Z6876 u68 68),Z1724,Z1724⟩,(R u62 (R u54 Z2792 54) 62),Z4191⟩,⟨⟨(R u54 Z1095 54),Z5576,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R Z1974 u118 118),(R Z6999 u28 28),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3211,(R Z4591 u107 107)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),(R (R (R (R Z5026 u56 56) u78 78) u107 107) u120 120),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨Z1372,(R Z5801 u107 107),Z1372,Z1372⟩,⟨(R u126 Z2388 126),(R Z7255 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3566⟩,⟨⟨Z644,Z5334,Z644,Z644⟩,⟨Z1583,(R Z6767 u68 68),Z1583,Z1583⟩,⟨Z2619,(R Z7739 u28 28),Z2619,Z2619⟩,Z3760⟩,⟨⟨(R u84 Z906 84),(R Z5473 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1767,Z6899,Z1767,Z1767⟩,(R u121 Z2949 121),Z4275⟩,⟨⟨(R u7 Z1132 7),Z5626,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2052,Z7054,Z2052,Z2052⟩,(R u126 Z3291 126),(R (R Z4683 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4937 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u57 Z1244 57),(R (R Z5673 u100 100) u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2160 u44 44) u58 58),Z7082,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3359⟩,⟨⟨(R u65 Z421 65),Z5211,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1424,(R (R Z5860 u56 56) u120 120),Z1424,Z1424⟩,⟨Z2463,Z7409,Z2463,Z2463⟩,Z3614⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R (R Z5387 u56 56) u107 107) u120 120),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1644,(R Z6818 u68 68),Z1644,Z1644⟩,⟨Z2659,Z7779,Z2659,Z2659⟩,Z3861⟩,⟨⟨(R u84 Z1005 84),Z5510,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z1839 u44 44),Z6932,(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u57 Z3029 57),Z4379⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4965 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5707 u100 100),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2214 u44 44),(R Z7134 u28 28),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3441⟩,⟨⟨Z486,Z5245,Z486,Z486⟩,⟨Z1475,(R (R Z6721 u28 28) u68 68),Z1475,Z1475⟩,⟨Z2507,Z7481,Z2507,Z2507⟩,Z3661⟩,⟨⟨(R u1 Z823 1),Z5421,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),(R Z6853 u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2713 u100 100) u120 120),Z7846,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,(R Z4067 u78 78)⟩,⟨⟨(R Z1049 u53 53),Z5541,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1928,Z6969,Z1928,Z1928⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4467⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4993 u78 78) u100 100) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1339,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1339,Z1339⟩,⟨Z2325,Z7204,Z2325,Z2325⟩,Z3491⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R (R Z5311 u56 56) u120 120),(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨Z1553,(R Z6746 u68 68),Z1553,Z1553⟩,⟨Z2576,(R Z7643 u28 28),Z2576,Z2576⟩,Z3722⟩,⟨⟨(R Z888 u20 20),Z5441,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1743,Z6885,Z1743,Z1743⟩,(R (R Z2849 u53 53) u56 56),Z4215⟩,⟨⟨Z1107,(R (R Z5585 u56 56) u120 120),Z1107,Z1107⟩,⟨(R u7 Z1984 7),Z7025,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z3234 u61 61) u64 64),(R Z4615 u107 107)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5031 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1376,(R (R (R Z5808 u56 56) u107 107) u120 120),Z1376,Z1376⟩,⟨Z2404,Z7270,Z2404,Z2404⟩,Z3572⟩,⟨⟨Z657,Z5341,Z657,Z657⟩,⟨(R u79 Z1591 79),(R Z6773 u68 68),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2629,(R Z7745 u28 28),Z2629,Z2629⟩,Z3776⟩,⟨⟨Z915,(R Z5480 u107 107),Z915,Z915⟩,⟨Z1791,Z6905,Z1791,Z1791⟩,(R u121 Z2955 121),(R (R Z4301 u56 56) u120 120)⟩,⟨⟨(R u7 Z1141 7),Z5637,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R (R Z2079 u72 72) u100 100) u103 103) u120 120),(R Z7058 u28 28),(R (R (R (R Z2079 u72 72) u100 100) u103 103) u120 120),(R (R (R (R Z2079 u72 72) u100 100) u103 103) u120 120)⟩,(R u126 Z3303 126),(R (R Z4699 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4946 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1268 121),(R Z5680 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u108 Z2166 108),Z7090,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3380⟩,⟨⟨(R u65 Z428 65),Z5221,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1431 84),Z5868,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 Z2481 108),(R Z7445 u28 28),(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3619⟩,⟨⟨(R u12 Z770 12),(R (R Z5394 u56 56) u120 120),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1653,(R Z6837 u68 68),Z1653,Z1653⟩,⟨Z2663,Z7794,Z2663,Z2663⟩,Z3866⟩,⟨⟨(R u84 Z1014 84),Z5514,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1871,Z6939,Z1871,Z1871⟩,(R u57 Z3033 57),Z4399⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4973 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1316,(R (R (R Z5722 u56 56) u107 107) u120 120),Z1316,Z1316⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),Z7143,(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,Z3447⟩,⟨⟨(R Z490 u76 76),(R Z5256 u100 100),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1495 u125 125),(R Z6733 u68 68),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u121 Z2541 121),(R Z7528 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3689⟩,⟨⟨(R u65 Z847 65),Z5425,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1698 65),(R Z6860 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2764 117),(R Z4083 u78 78)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z5553 u107 107),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R Z1946 u46 46),Z6980,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u108 Z3114 108),(R (R Z4541 u56 56) u120 120)⟩⟩,⟨⟨⟨Z267,(R (R (R Z5009 u56 56) u78 78) u120 120),Z267,Z267⟩,⟨(R Z1362 u28 28),(R (R Z5776 u56 56) u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2342 u125 125),Z7220,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3505⟩,⟨⟨Z609,Z5321,Z609,Z609⟩,⟨Z1560,(R Z6755 u68 68),Z1560,Z1560⟩,⟨Z2590,(R Z7650 u28 28),Z2590,Z2590⟩,Z3739⟩,⟨⟨(R u84 Z894 84),(R Z5453 u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1756,Z6890,Z1756,Z1756⟩,(R (R (R Z2876 u87 87) u103 103) u120 120),Z4231⟩,⟨⟨Z1114,(R Z5597 u100 100),Z1114,Z1114⟩,⟨(R u7 Z1992 7),Z7039,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3254,(R (R Z4637 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z5041 u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1381,(R (R (R Z5815 u56 56) u107 107) u120 120),Z1381,Z1381⟩,⟨Z2413,Z7293,Z2413,Z2413⟩,Z3579⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5351,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1601 u87 87),(R (R Z6783 u28 28) u68 68),(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨Z2637,(R Z7752 u28 28),Z2637,Z2637⟩,Z3823⟩,⟨⟨(R Z940 u20 20),(R (R Z5491 u56 56) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107),Z6917,(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107),(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107)⟩,(R u121 Z2962 121),Z4315⟩,⟨⟨(R u7 Z1149 7),Z5646,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),Z7062,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3318,(R Z4921 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4926 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1206 u56 56),(R Z5655 u100 100),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2119 121),Z7071,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3333⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5054 u56 56) u78 78) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1389,(R (R Z5835 u56 56) u120 120),Z1389,Z1389⟩,⟨(R Z2427 u15 15),(R Z7310 u28 28),(R Z2427 u15 15),(R Z2427 u15 15)⟩,Z3596⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z5379 u56 56) u120 120),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6794 u68 68),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2647,(R Z7767 u28 28),Z2647,Z2647⟩,Z3835⟩,⟨⟨Z958,(R (R Z5500 u56 56) u120 120),Z958,Z958⟩,⟨Z1824,Z6923,Z1824,Z1824⟩,(R u126 (R u121 Z2997 121) 126),Z4339⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4953 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1277 121),(R Z5693 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2180,(R Z7108 u28 28),Z2180,Z2180⟩,Z3388⟩,⟨⟨Z446,Z5233,Z446,Z446⟩,⟨Z1447,(R Z6713 u68 68),Z1447,Z1447⟩,⟨Z2489,(R Z7451 u28 28),Z2489,Z2489⟩,Z3644⟩,⟨⟨(R u12 Z777 12),Z5406,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1658,(R (R Z6843 u28 28) u68 68),Z1658,Z1658⟩,⟨Z2669,Z7815,Z2669,Z2669⟩,Z3882⟩,⟨⟨(R u84 (R Z1021 u68 68) 84),Z5520,(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,⟨(R u117 Z1903 117),Z6954,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z3055 121),Z4431⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4980 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1325,Z5741,Z1325,Z1325⟩,⟨Z2310,Z7165,Z2310,Z2310⟩,Z3456⟩,⟨⟨(R Z519 u15 15),(R (R Z5289 u56 56) u120 120),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u126 Z1530 126),(R (R Z6738 u28 28) u68 68),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7590 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3712⟩,⟨⟨(R u65 Z856 65),Z5433,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1712,(R Z6867 u68 68),Z1712,Z1712⟩,(R (R u117 Z2771 117) u125 125),(R (R (R Z4111 u56 56) u78 78) u120 120)⟩,⟨⟨Z1088,(R (R Z5569 u56 56) u120 120),Z1088,Z1088⟩,⟨Z1968,(R Z6995 u28 28),Z1968,Z1968⟩,(R u126 Z3203 126),(R (R Z4579 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),(R Z5020 u78 78),(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨Z1368,(R (R (R Z5793 u56 56) u107 107) u120 120),Z1368,Z1368⟩,⟨(R u126 Z2380 126),(R Z7250 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3547⟩,⟨⟨(R u79 Z637 79),Z5327,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R Z1579 u15 15),(R Z6762 u68 68),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R Z2611 u118 118),(R Z7734 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3756⟩,⟨⟨(R u84 Z903 84),(R (R Z5470 u56 56) u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1761 u100 100),Z6895,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u57 Z2946 57),Z4263⟩,⟨⟨(R Z1126 u118 118),(R (R (R Z5622 u56 56) u107 107) u120 120),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2030,Z7048,Z2030,Z2030⟩,(R Z3260 u125 125),(R (R Z4663 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4931 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1235,(R Z5662 u100 100),Z1235,Z1235⟩,⟨Z2136,Z7075,Z2136,Z2136⟩,Z3351⟩,⟨⟨(R u1 Z398 1),(R (R Z5205 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1393,(R (R Z5850 u56 56) u120 120),Z1393,Z1393⟩,⟨(R u79 Z2443 79),(R Z7359 u28 28),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3611⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5383 u107 107),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1640,(R Z6804 u68 68),Z1640,Z1640⟩,⟨Z2656,Z7773,Z2656,Z2656⟩,Z3858⟩,⟨⟨(R u84 Z1000 84),(R (R Z5507 u56 56) u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1831,Z6927,Z1831,Z1831⟩,(R u57 Z3020 57),Z4363⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4960 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1288,(R (R (R Z5699 u56 56) u100 100) u120 120),Z1288,Z1288⟩,⟨(R Z2210 u44 44),(R Z7130 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3433⟩,⟨⟨(R u12 Z456 12),Z5239,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6718 u68 68),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u108 Z2498 108),Z7466,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3651⟩,⟨⟨Z811,(R (R Z5416 u56 56) u120 120),Z811,Z811⟩,⟨(R u1 Z1668 1),(R Z6848 u68 68),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u84 Z2696 84),Z7831,(R u84 Z2696 84),(R u84 Z2696 84)⟩,(R Z4055 u78 78)⟩,⟨⟨Z1025,(R Z5531 u100 100),Z1025,Z1025⟩,⟨Z1924,(R Z6961 u28 28),Z1924,Z1924⟩,Z3071,Z4447⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4988 u56 56) u78 78) u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1336,(R (R Z5751 u56 56) u120 120),Z1336,Z1336⟩,⟨(R (R Z2320 u46 46) u61 61),Z7197,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3471⟩,⟨⟨(R u12 Z548 12),Z5301,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u126 Z1541 126),(R Z6742 u68 68),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u54 Z2567 54),(R Z7595 u28 28),(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3718⟩,⟨⟨Z882,Z5437,Z882,Z882⟩,⟨Z1726,(R Z6881 u68 68),Z1726,Z1726⟩,Z2825,Z4195⟩,⟨⟨Z1103,(R (R Z5578 u56 56) u120 120),Z1103,Z1103⟩,⟨(R Z1975 u118 118),Z7016,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3231,(R Z4595 u107 107)⟩⟩,⟨⟨⟨(R u7 Z303 7),(R (R Z5027 u78 78) u107 107),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1373,(R Z5802 u107 107),Z1373,Z1373⟩,⟨(R u126 Z2391 126),(R Z7256 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3568⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R (R Z5337 u56 56) u120 120),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨(R u79 Z1585 79),(R (R Z6769 u28 28) u68 68),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2620,(R Z7741 u28 28),Z2620,Z2620⟩,Z3762⟩,⟨⟨Z907,(R Z5476 u107 107),Z907,Z907⟩,⟨Z1773,Z6900,Z1773,Z1773⟩,(R u121 Z2951 121),(R Z4279 u107 107)⟩,⟨⟨(R u7 Z1135 7),(R (R Z5629 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2053 u56 56),Z7055,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u126 Z3293 126),Z4687⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4938 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 Z1245 57),(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7084,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3372⟩,⟨⟨(R u65 Z422 65),Z5214,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1425 84),(R (R Z5861 u56 56) u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7413 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3615⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5388 u107 107),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1646,(R (R Z6819 u28 28) u68 68),Z1646,Z1646⟩,⟨Z2660,Z7780,Z2660,Z2660⟩,Z3862⟩,⟨⟨(R u84 Z1007 84),Z5511,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1842 u44 44),(R Z6936 u28 28),(R Z1842 u44 44),(R Z1842 u44 44)⟩,(R u57 Z3030 57),Z4383⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4966 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5714 u56 56) u120 120),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2280 108),(R Z7135 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3443⟩,⟨⟨(R (R Z487 u76 76) u78 78),Z5246,(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨Z1481,(R Z6722 u68 68),Z1481,Z1481⟩,⟨(R u57 Z2509 57),(R Z7502 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3663⟩,⟨⟨(R u65 Z840 65),(R Z5422 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),(R Z6854 u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2757 117),Z7848,(R u117 Z2757 117),(R u117 Z2757 117)⟩,(R Z4071 u78 78)⟩,⟨⟨(R u117 Z1056 117),(R (R Z5548 u56 56) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1931,Z6970,Z1931,Z1931⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z4523⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4994 u78 78) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1340,(R Z5759 u107 107),Z1340,Z1340⟩,⟨Z2332,(R Z7205 u28 28),Z2332,Z2332⟩,Z3498⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),Z5314,(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨Z1554,(R Z6748 u68 68),Z1554,Z1554⟩,⟨(R u54 Z2579 54),(R Z7645 u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3733⟩,⟨⟨(R Z890 u20 20),Z5442,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1744,Z6886,Z1744,Z1744⟩,(R Z2850 u56 56),(R Z4219 u107 107)⟩,⟨⟨Z1108,Z5586,Z1108,Z1108⟩,⟨(R u7 Z1986 7),Z7036,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3242,(R Z4619 u107 107)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R (R Z5033 u56 56) u78 78) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1377,(R Z5809 u107 107),Z1377,Z1377⟩,⟨Z2406,Z7276,Z2406,Z2406⟩,Z3574⟩,⟨⟨Z663,Z5344,Z663,Z663⟩,⟨Z1592,(R Z6776 u68 68),Z1592,Z1592⟩,⟨Z2632,(R Z7746 u28 28),Z2632,Z2632⟩,Z3784⟩,⟨⟨Z917,Z5481,Z917,Z917⟩,⟨(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),Z6906,(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107)⟩,(R u121 Z2956 121),(R (R Z4303 u56 56) u120 120)⟩,⟨⟨(R u7 Z1143 7),(R (R Z5640 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z7059,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R u126 Z3306 126),(R (R Z4723 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4949 u56 56) u78 78) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1270 121),(R (R (R Z5684 u56 56) u100 100) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2171,Z7092,Z2171,Z2171⟩,Z3382⟩,⟨⟨(R u65 Z430 65),Z5222,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1433,(R (R Z5872 u56 56) u120 120),Z1433,Z1433⟩,⟨Z2484,(R Z7446 u28 28),Z2484,Z2484⟩,Z3620⟩,⟨⟨(R u12 Z771 12),Z5396,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1654,(R (R Z6839 u28 28) u68 68),Z1654,Z1654⟩,⟨Z2664,Z7798,Z2664,Z2664⟩,Z3868⟩,⟨⟨(R u84 (R Z1017 u68 68) 84),Z5515,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1873,Z6947,Z1873,Z1873⟩,(R u57 Z3034 57),(R (R Z4411 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4976 u56 56) u78 78) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1317,(R Z5724 u107 107),Z1317,Z1317⟩,⟨(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),Z7147,(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108)⟩,Z3449⟩,⟨⟨(R (R Z492 u76 76) u78 78),(R (R Z5265 u56 56) u120 120),(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨(R Z1496 u125 125),(R Z6734 u68 68),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u121 Z2542 121),(R Z7529 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3691⟩,⟨⟨(R u65 Z849 65),Z5426,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),(R Z6861 u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z4087 u78 78) u107 107)⟩,⟨⟨Z1076,(R (R (R Z5556 u56 56) u107 107) u120 120),Z1076,Z1076⟩,⟨Z1951,(R Z6982 u28 28),Z1951,Z1951⟩,(R u108 Z3116 108),(R (R Z4543 u56 56) u120 120)⟩⟩,⟨⟨⟨Z268,(R Z5010 u78 78),Z268,Z268⟩,⟨(R Z1363 u28 28),(R (R Z5780 u56 56) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2344 u125 125),Z7227,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3517⟩,⟨⟨(R Z620 u15 15),Z5322,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1562,(R Z6757 u68 68),Z1562,Z1562⟩,⟨Z2596,(R Z7692 u28 28),Z2596,Z2596⟩,Z3741⟩,⟨⟨Z895,Z5458,Z895,Z895⟩,⟨Z1757,(R Z6891 u28 28),Z1757,Z1757⟩,(R u57 Z2939 57),(R (R Z4243 u56 56) u120 120)⟩,⟨⟨Z1116,(R (R Z5605 u56 56) u120 120),Z1116,Z1116⟩,⟨(R u7 Z1993 7),Z7042,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3255,(R (R Z4639 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z5042 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1384,(R (R Z5820 u56 56) u120 120),Z1384,Z1384⟩,⟨Z2418,(R Z7297 u28 28),Z2418,Z2418⟩,Z3589⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5352 u100 100),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1606,(R Z6785 u68 68),Z1606,Z1606⟩,⟨Z2640,(R Z7754 u28 28),Z2640,Z2640⟩,Z3824⟩,⟨⟨(R Z942 u20 20),Z5493,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z6918,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,(R u121 Z2963 121),(R Z4323 u100 100)⟩,⟨⟨Z1182,(R (R Z5650 u56 56) u120 120),Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z7063,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3320,(R Z4922 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25593 ok25593)
