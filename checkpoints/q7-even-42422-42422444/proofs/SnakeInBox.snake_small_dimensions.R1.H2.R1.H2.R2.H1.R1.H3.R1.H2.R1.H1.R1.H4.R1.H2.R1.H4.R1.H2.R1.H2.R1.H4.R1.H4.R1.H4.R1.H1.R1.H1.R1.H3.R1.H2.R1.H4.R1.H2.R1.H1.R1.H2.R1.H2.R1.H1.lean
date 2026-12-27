import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s30520 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 810733704162213916) (lf 57349) (lf 57349)) (node (lf 53328528777233) (lf 963864886713696300) (lf 53328528777233) (lf 53328528777233)) (node (lf 117111747289221) (lf 8486529211176512684116) (lf 117111747289221) (lf 117111747289221)) (node (lf 2040041) (lf 882806691161735176) (lf 2040041) (lf 2040041))) (node (node (lf 13490069641) (lf 12886040640) (lf 13490069641) (lf 13490069641)) (node (lf 11879637157) (lf 1026919679543509044) (lf 11879637157) (lf 11879637157)) (node (lf 120960038027404) (lf 1130491476795719692) (lf 120960038027404) (lf 120960038027404)) (node (lf 8523800679) (lf 999880487445512212) (lf 8523800679) (lf 8523800679))) (node (node (lf 1204243) (lf 1117015861950873696) (lf 1204243) (lf 1204243)) (node (lf 385063) (lf 136352327729216) (lf 385063) (lf 385063)) (node (lf 14967038103) (lf 134702523777060) (lf 14967038103) (lf 14967038103)) (node (lf 3260687) (lf 1044946176573243466) (lf 3260687) (lf 3260687))) (node (node (lf 1319049) (lf 981870489130188828) (lf 1319049) (lf 1319049)) (node (lf 12953526455) (lf 8412670166292385923136) (lf 12953526455) (lf 12953526455)) (node (lf 15101321437) (lf 828739306377019400) (lf 15101321437) (lf 15101321437)) (lf 3178833))) (node (node (node (lf 1597573) (lf 819749699509993516) (lf 1597573) (lf 1597573)) (node (lf 8265006124671624773776) (lf 7896026217641687826484) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98531217785703672605851654) (lf 8412724223781565628506) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438324303) (lf 8560289124092278980616) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 81000834017453136398098442) (lf 868363) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12416589961) (lf 7822284278442500816950) (lf 12416589961) (lf 12416589961)) (node (lf 16040845519) (lf 134702523645972) (lf 16040845519) (lf 16040845519)) (node (lf 25233924200) (lf 1044917583901933590) (lf 25233924200) (lf 25233924200))) (node (node (lf 46731190509573) (lf 94568469331996) (lf 46731190509573) (lf 46731190509573)) (node (lf 11879702701) (lf 126457528238156) (lf 11879702701) (lf 11879702701)) (node (lf 1794139) (lf 1130525563401519142) (lf 1794139) (lf 1794139)) (lf 3391773)) (node (node (lf 981871590655615114) (lf 7084369473998944649260) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12684992669) (lf 8412634141893413404744) (lf 12684992669) (lf 12684992669)) (node (lf 7047258181) (lf 6051207670890045292552) (lf 7047258181) (lf 7047258181)) (lf 3440987))) (node (node (node (lf 1409392645) (lf 94566456066059) (lf 1409392645) (lf 1409392645)) (node (lf 55528894341157) (lf 12080627764) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638012101) (lf 126452293779558) (lf 15638012101) (lf 15638012101)) (node (lf 17181819056) (lf 828747003226963980) (lf 17181819056) (lf 17181819056))) (node (node (lf 1187975) (lf 1035933476472012864) (lf 1187975) (lf 1187975)) (node (lf 95669055742090) (lf 8043735279319965663286) (lf 95669055742090) (lf 95669055742090)) (node (lf 14430150867) (lf 137998776188950) (lf 14430150867) (lf 14430150867)) (node (lf 2105593) (lf 747685503771656224) (lf 2105593) (lf 2105593))) (node (node (lf 117108525670533) (lf 8486322014807327686684) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282405043) (lf 123159932829786) (lf 12282405043) (lf 12282405043)) (node (lf 14832853205) (lf 1130525564072607792) (lf 14832853205) (lf 14832853205)) (lf 3178801)) (node (node (lf 121506572230805) (lf 11543593004) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115557105825) (lf 1035937872572366920) (lf 106115557105825) (lf 106115557105825)) (node (lf 61029808136231) (lf 8559982879317617229832) (lf 61029808136231) (lf 61029808136231)) (lf 3285391))) (node (node (node (lf 73735) (lf 12214255627) (lf 73735) (lf 73735)) (node (lf 125905692565637) (lf 900818889976905780) (lf 125905692565637) (lf 125905692565637)) (node (lf 8043708269824413548682) (lf 1130500272620437512) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056419) (lf 693635711173345300) (lf 2056419) (lf 2056419))) (node (node (lf 2214731789) (lf 112159515033676) (lf 2214731789) (lf 2214731789)) (node (lf 97318390243469) (lf 1026920777712959542) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916693) (lf 1130534358689366042) (lf 14295916693) (lf 14295916693)) (node (lf 3383707) (lf 101166210400294) (lf 3383707) (lf 3383707))) (node (node (lf 118209782145171) (lf 8486367050803601473564) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002857885867424645268) (lf 136354877866086) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 105784551419033653416149022) (lf 138002265882694) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3178821)) (node (node (lf 6375612447) (lf 900814490588217388) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 9150593979034708475980) (lf 14161633475) (lf 14161633475)) (node (lf 66527500755017) (lf 828753600028393480) (lf 66527500755017) (lf 66527500755017)) (lf 3219847)))) (node (node (node (node (lf 548869) (lf 918820094950866972) (lf 548869) (lf 548869)) (node (lf 10625756950164884652048) (lf 1008900881645305900) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 7822338331541218279556) (lf 1035944470984310868) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7181262891) (lf 1044936277747367944) (lf 7181262891) (lf 7181262891))) (node (node (lf 221195) (lf 14228185172) (lf 221195) (lf 221195)) (node (lf 12416589991) (lf 109963377180726) (lf 12416589991) (lf 12416589991)) (node (lf 647243) (lf 1130500272888872972) (lf 647243) (lf 647243)) (node (lf 7986667575) (lf 720658408449245206) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 125353386131556) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 119860189937736) (lf 11879702695) (lf 11879702695)) (node (lf 15101255881) (lf 137999715713060) (lf 15101255881) (lf 15101255881)) (node (lf 3227925) (lf 999906875724578884) (lf 3227925) (lf 3227925))) (node (node (lf 1269787) (lf 1026906485403975708) (lf 1269787) (lf 1269787)) (node (lf 12953526453) (lf 8412697187890150195264) (lf 12953526453) (lf 12953526453)) (node (lf 1153045214564941984) (lf 5534689829625983565832) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3293521))) (node (node (node (lf 1204363) (lf 11543863340) (lf 1204363) (lf 1204363)) (node (lf 2886000675) (lf 8486322028001467220020) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 1035947769519194202) (lf 1646665) (lf 1646665)) (node (lf 13503584176538449985582) (lf 5903624713299868942348) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 95118293049477) (lf 1106046) (lf 95118293049477) (lf 95118293049477)) (node (lf 828759099600830600) (lf 8486367065097252634678) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6510157841) (lf 1130514567077117972) (lf 6510157841) (lf 6510157841)) (node (lf 2105595) (lf 7453205266386399789082) (lf 2105595) (lf 2105595))) (node (node (lf 10537312403) (lf 8412490002516081475612) (lf 10537312403) (lf 10537312403)) (node (lf 11879686289) (lf 123159530176596) (lf 11879686289) (lf 11879686289)) (node (lf 1558297154224209946) (lf 138001058709546) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3277089)) (node (node (lf 18143888236565) (lf 8264961094718503436332) (lf 18143888236565) (lf 18143888236565)) (node (lf 8523358263) (lf 8412670170690432434248) (lf 8523358263) (lf 8523358263)) (node (lf 128108474425541) (lf 7231799291609604079624) (lf 128108474425541) (lf 128108474425541)) (lf 3408225))) (node (node (node (lf 4630683653) (lf 12080734260) (lf 4630683653) (lf 4630683653)) (node (lf 12148056227) (lf 7896071253637961613364) (lf 12148056227) (lf 12148056227)) (node (lf 1663051) (lf 1130484879457419272) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 828750301761896460) (lf 974899) (lf 974899))) (node (node (lf 1302667) (lf 954873081225707592) (lf 1302667) (lf 1302667)) (node (lf 26941055131685) (lf 954863185017077814) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698602707) (lf 1130534358420930582) (lf 14698602707) (lf 14698602707)) (node (lf 17248821441) (lf 101165807747104) (lf 17248821441) (lf 17248821441))) (node (node (lf 1237015) (lf 116558702215196) (lf 1237015) (lf 1237015)) (node (lf 12282388627) (lf 136354072559706) (lf 12282388627) (lf 12282388627)) (node (lf 15101305037) (lf 16443179078) (lf 15101305037) (lf 15101305037)) (lf 3326257)) (node (node (lf 103914386137229) (lf 7527136367765052981292) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620096901296) (lf 8412670172889455689804) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 131407277777063) (lf 6493974564656153624584) (lf 131407277777063) (lf 131407277777063)) (lf 3391859))) (node (node (node (lf 1122439) (lf 900819990092513334) (lf 1122439) (lf 1122439)) (node (lf 30239724199971) (lf 9150503893848021368884) (lf 30239724199971) (lf 30239724199971)) (node (lf 981897982089117834) (lf 134699301781512) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859763) (lf 720657308937617428) (lf 1859763) (lf 1859763))) (node (node (lf 3288473609) (lf 1035944471588290644) (lf 3288473609) (lf 3288473609)) (node (lf 792728653582860428) (lf 1035927978309894198) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002017000365523092) (lf 1130500274231050272) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260681) (lf 1071957877524906022) (lf 3260681) (lf 3260681))) (node (node (lf 12416376981) (lf 900805694495195164) (lf 12416376981) (lf 12416376981)) (node (lf 11437512780695877238806) (lf 16644030584) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123710025195679) (lf 138004682096710) (lf 123710025195679) (lf 123710025195679)) (lf 3211591)) (node (node (lf 253975) (lf 7896125292435443646508) (lf 253975) (lf 253975)) (node (lf 55531042054213) (lf 1026932873683042380) (lf 55531042054213) (lf 55531042054213)) (node (lf 1621361843598295112) (lf 8191102041038283653128) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 3408255)))) (node (node (node (node (lf 286739) (lf 85770967531548) (lf 286739) (lf 286739)) (node (lf 106113677910173) (lf 1026915281496997932) (lf 106113677910173) (lf 106113677910173)) (node (lf 8412670172896167501956) (lf 9150566962934502342742) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 876621) (lf 8191237149027105013768) (lf 876621) (lf 876621))) (node (node (lf 1269899) (lf 14630469643) (lf 1269899) (lf 1269899)) (node (lf 15637880999) (lf 119858981978166) (lf 15637880999) (lf 15637880999)) (node (lf 5302214727) (lf 1130525561656688652) (lf 5302214727) (lf 5302214727)) (node (lf 16577781975) (lf 8191102048734865047574) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013756563) (lf 126452897759334) (lf 12013756563) (lf 12013756563)) (node (lf 16040452263) (lf 13422641224) (lf 16040452263) (lf 16040452263)) (node (lf 15101239497) (lf 1130496976098770982) (lf 15101239497) (lf 15101239497)) (lf 3227927)) (node (node (lf 10404368998033204142090) (lf 98967589650476) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1581241) (lf 1008911876761583680) (lf 1581241) (lf 1581241)) (node (lf 6913024035) (lf 6493920521460625080328) (lf 6913024035) (lf 6913024035)) (lf 3424597))) (node (node (node (lf 1597587) (lf 954857688331354156) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 116560312827956) (lf 11476967587) (lf 11476967587)) (node (lf 7047028807) (lf 8486529217773582450784) (lf 7047028807) (lf 7047028807)) (node (lf 131407076245678) (lf 6493920523659648335884) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 6346382602072256233604) (lf 900825483422728203) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1044936280432230536) (lf 900819988146356278) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1513262256589733904) (lf 1130493676490096662) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 2105565) (lf 101165405093914) (lf 2105565) (lf 2105565))) (node (node (lf 117108525670547) (lf 810733703289798684) (lf 117108525670547) (lf 117108525670547)) (node (lf 1581233) (lf 136353669906516) (lf 1581233) (lf 1581233)) (node (lf 122610245001371) (lf 1130525563669954602) (lf 122610245001371) (lf 122610245001371)) (lf 3162407)) (node (node (lf 1279039888305635348) (lf 819749698637578284) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1432179869500162078) (lf 954873080621727816) (lf 1432179869500162078) (lf 1432179869500162078)) (node (lf 1099005867797004452) (lf 8559964864919107715080) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3391845))) (node (node (node (lf 10000375941) (lf 963869285364187188) (lf 10000375941) (lf 10000375941)) (node (lf 12148121765) (lf 8486367063997741006900) (lf 12148121765) (lf 12148121765)) (node (lf 58829979607107) (lf 1130491476527284232) (lf 58829979607107) (lf 58829979607107)) (node (lf 1666396739890462770) (lf 828753600296828940) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433735) (lf 109958276907015) (lf 1433735) (lf 1433735)) (node (lf 3020251173) (lf 963870382929657910) (lf 3020251173) (lf 3020251173)) (node (lf 1744981) (lf 1130496975293464602) (lf 1744981) (lf 1744981)) (node (lf 3227907) (lf 1044923081460072480) (lf 3227907) (lf 3227907))) (node (node (lf 10256777031044682629126) (lf 126454307012636) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 169328347856916) (lf 15033253984) (lf 169328347856916) (lf 169328347856916)) (node (lf 14832738461) (lf 134705745166440) (lf 14832738461) (lf 14832738461)) (lf 3359031)) (node (node (lf 8117414157133615939732) (lf 8486367059599694495788) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9445602263833815416992) (lf 8412679180088710447180) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9076870068535266394278) (lf 7453205256490795139080) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375481))) (node (node (node (lf 1188959098322862084) (lf 1008906381149601846) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10847144912193109417990) (lf 8265105214304626065460) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 630853) (lf 1130525561388253192) (lf 630853) (lf 630853)) (node (lf 2007269) (lf 747678906701889556) (lf 2007269) (lf 2007269))) (node (node (lf 401425) (lf 1008923973335646294) (lf 401425) (lf 401425)) (node (lf 1433647) (lf 112163071557696) (lf 1433647) (lf 1433647)) (node (lf 65426780905495) (lf 137999447277600) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195149) (lf 1044936280431722544) (lf 3195149) (lf 3195149))) (node (node (lf 1319063) (lf 918820093004709916) (lf 1319063) (lf 1319063)) (node (lf 828762948696850582) (lf 900825485704495168) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 8265145767599913156766) (lf 1130531064717836382) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3342663)) (node (node (lf 10805829783) (lf 918828889097732140) (lf 10805829783) (lf 10805829783)) (node (lf 125907571876035) (lf 112158642618444) (lf 125907571876035) (lf 125907571876035)) (node (lf 15638257893) (lf 828755799051681800) (lf 15638257893) (lf 15638257893)) (lf 105562176487435)))) (node (node (node (node (lf 1106053) (lf 85770967695388) (lf 1106053) (lf 1106053)) (node (lf 12953329821) (lf 100067638165556) (lf 12953329821) (lf 12953329821)) (node (lf 56630687899719) (lf 1026938369899003990) (lf 56630687899719) (lf 56630687899719)) (node (lf 630829) (lf 1044909887320539144) (lf 630829) (lf 630829))) (node (node (lf 42334217805837) (lf 15301959780) (lf 42334217805837) (lf 42334217805837)) (node (lf 15637815461) (lf 12214681654) (lf 15637815461) (lf 15637815461)) (node (lf 7449731143) (lf 1130493676355878932) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 1044936278686892054) (lf 2039929) (lf 2039929))) (node (node (lf 29139004465171) (lf 126452293746699) (lf 29139004465171) (lf 29139004465171)) (node (lf 1369121227842879504) (lf 117661435084876) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1843401) (lf 1130511269750145062) (lf 1843401) (lf 1843401)) (lf 3162395)) (node (node (lf 120407060603027) (lf 8412526040109193527340) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559213) (lf 1035933474525855808) (lf 12953559213) (lf 12953559213)) (node (lf 15504007363) (lf 7453151213295266594824) (lf 15504007363) (lf 15504007363)) (lf 3408215))) (node (node (node (lf 872488965) (lf 1035922481355735084) (lf 872488965) (lf 872488965)) (node (lf 15235080355) (lf 125356405981236) (lf 15235080355) (lf 15235080355)) (node (lf 4899512329) (lf 1035953265735155812) (lf 4899512329) (lf 4899512329)) (node (lf 17248886961) (lf 8191020978444014092300) (lf 17248886961) (lf 17248886961))) (node (node (lf 7527046286980775231620) (lf 954868683179196480) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 10994736874783114616842) (lf 8412634131997808754742) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 6107603027) (lf 134702523662358) (lf 6107603027) (lf 6107603027)) (node (lf 1810621) (lf 999883785980395546) (lf 1810621) (lf 1810621))) (node (node (lf 14295474325) (lf 7822239228152575868956) (lf 14295474325) (lf 14295474325)) (node (lf 3691421747) (lf 125358687682646) (lf 3691421747) (lf 3691421747)) (node (lf 9224371956933029609626) (lf 138001058758704) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3309863)) (node (node (lf 88521223397525) (lf 116559775957036) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581121) (lf 1008916274808094792) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 7231817306008113594376) (lf 1892455) (lf 1892455)) (lf 3309929))) (node (node (node (lf 13221666949) (lf 1035926879402246196) (lf 13221666949) (lf 13221666949)) (node (lf 15369412773) (lf 8412616116499787612212) (lf 15369412773) (lf 15369412773)) (node (lf 99740291233317385788735498) (lf 1130494775062216712) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056439) (lf 999876089399001100) (lf 2056439) (lf 2056439))) (node (node (lf 1695919) (lf 1117002668079775816) (lf 1695919) (lf 1695919)) (node (lf 97318390292645) (lf 8486484158687564480566) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531270608053633044) (lf 137999044624410) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3318163) (lf 999889283538534436) (lf 3318163) (lf 3318163))) (node (node (lf 12282159251) (lf 7527136358968959959068) (lf 12282159251) (lf 12282159251)) (node (lf 9002857885867424759972) (lf 15301689444) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825498701911) (lf 138001863196740) (lf 69825498701911) (lf 69825498701911)) (lf 3408193)) (node (node (lf 1302559) (lf 7822320301741961707564) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 981896876067078220) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365720846502) (lf 6272631650169745866760) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3473785))) (node (node (node (lf 1188989885118226438) (lf 1116992772206690358) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 15503646887) (lf 981883683269722164) (lf 15503646887) (lf 15503646887)) (node (lf 121509793849485) (lf 1103463281961631756) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523817079) (lf 999900282278887444) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805715081) (lf 1008926172627337306) (lf 10805715081) (lf 10805715081)) (node (lf 7449485359) (lf 123158187999296) (lf 7449485359) (lf 7449485359)) (node (lf 12618104422856248573974) (lf 1130534359092019232) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3326221) (lf 111063023042630) (lf 3326221) (lf 3326221))) (node (node (lf 1319061) (lf 963856089278496796) (lf 1319061) (lf 1319061)) (node (lf 1107986675685179542) (lf 8486421113790339317824) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1004422578034032798) (lf 5682227753418909384712) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3195211)) (node (node (lf 14966579351) (lf 8412670155297269645356) (lf 14966579351) (lf 14966579351)) (node (lf 125907840344261) (lf 963886876946251860) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241481) (lf 7231916385199915925512) (lf 15638241481) (lf 15638241481)) (lf 123154362793995))))) (node (node (node (node (node (lf 90117) (lf 10469212171) (lf 90117) (lf 90117)) (node (lf 53330676293661) (lf 981879283881033772) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840311429) (lf 1026937270387376212) (lf 125907840311429) (lf 125907840311429)) (node (lf 1908937) (lf 101164197134344) (lf 1908937) (lf 1908937))) (node (node (lf 1646729) (lf 13422878792) (lf 1646729) (lf 1646729)) (node (lf 12416508069) (lf 1035926878798266420) (lf 12416508069) (lf 12416508069)) (node (lf 990904631520952460) (lf 1130493675819008012) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523800663) (lf 1044916484390305812) (lf 8523800663) (lf 8523800663))) (node (node (lf 1543675923) (lf 123153758814219) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 12885934144) (lf 7449468967) (lf 7449468967)) (node (lf 1108007568553951382) (lf 138001058660388) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293455) (lf 1044957171689521246) (lf 3293455) (lf 3293455))) (node (node (lf 1515681) (lf 8486529180390187106332) (lf 1515681) (lf 1515681)) (node (lf 1515703) (lf 8486457142587358347328) (lf 1515703) (lf 1515703)) (node (lf 17248821471) (lf 630578719320277000) (lf 17248821471) (lf 17248821471)) (lf 3211601))) (node (node (node (lf 1204359) (lf 11543085063) (lf 1204359) (lf 1204359)) (node (lf 1335331) (lf 8043600170231632674868) (lf 1335331) (lf 1335331)) (node (lf 98531217821732469624815622) (lf 1008926171754922074) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 69826438291535) (lf 8781650052977196253192) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 95118293082253) (lf 1138794) (lf 95118293082253) (lf 95118293082253)) (node (lf 15637881009) (lf 7896071254737473241142) (lf 15637881009) (lf 15637881009)) (node (lf 130856783569098) (lf 138001058529300) (lf 130856783569098) (lf 130856783569098)) (node (lf 16712016057) (lf 828750302701420570) (lf 16712016057) (lf 16712016057))) (node (node (lf 46732801187861) (lf 7084324429206577840156) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450159) (lf 13691076684) (lf 1450159) (lf 1450159)) (node (lf 52232909840411) (lf 1130531060959739942) (lf 52232909840411) (lf 52232909840411)) (lf 3178785)) (node (node (lf 981870491076804746) (lf 7379517379178834346028) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 864795044384964764) (lf 918844282260521032) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 57731139018789) (lf 6124994647185017716744) (lf 57731139018789) (lf 57731139018789)) (lf 3162463))) (node (node (node (lf 2483134469) (lf 819754091852234759) (lf 2483134469) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 7379562419573154644020) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13490495625) (lf 1117019159881777254) (lf 13490495625) (lf 13490495625)) (node (lf 17181769904) (lf 7231817308207136849932) (lf 17181769904) (lf 17181769904))) (node (node (lf 1302673) (lf 1116998269764829248) (lf 1302673) (lf 1302673)) (node (lf 94569476931722) (lf 8265096208204882935862) (lf 94569476931722) (lf 94569476931722)) (node (lf 14698586323) (lf 1130514567211335702) (lf 14698586323) (lf 14698586323)) (node (lf 17249018049) (lf 8191102054232423186464) (lf 17249018049) (lf 17249018049))) (node (node (lf 117110136348821) (lf 9150404801462079504412) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148170915) (lf 125358956118106) (lf 12148170915) (lf 12148170915)) (node (lf 14832853197) (lf 1130534360165761072) (lf 14832853197) (lf 14832853197)) (lf 3211569)) (node (node (lf 103914386186381) (lf 136350985551916) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115288670369) (lf 1035937873914544200) (lf 106115288670369) (lf 106115288670369)) (node (lf 108203214782563847118798918) (lf 6051252706886319079432) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309935))) (node (node (node (lf 188423) (lf 12214951990) (lf 188423) (lf 188423)) (node (lf 125906229436549) (lf 7822338320538517733428) (lf 125906229436549) (lf 125906229436549)) (node (lf 927853687049044106) (lf 134702523547656) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056403) (lf 7453178241490100633620) (lf 2056403) (lf 2056403))) (node (node (lf 3288473613) (lf 112158642372619) (lf 3288473613) (lf 3288473613)) (node (lf 103915728511117) (lf 1026920779055136822) (lf 103915728511117) (lf 103915728511117)) (node (lf 14832804037) (lf 1130493677161185312) (lf 14832804037) (lf 14832804037)) (node (lf 3178761) (lf 909828290939273254) (lf 3178761) (lf 3178761))) (node (node (lf 7896026205551422750854) (lf 7527172387765978988572) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1499191) (lf 15436071014) (lf 1499191) (lf 1499191)) (node (lf 105785658228184424664121374) (lf 138003608223814) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3195205)) (node (node (lf 2080595991) (lf 9150485875051465343020) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 8486529206778466173004) (lf 15235375299) (lf 15235375299)) (node (lf 66527500738633) (lf 7231871349203642138632) (lf 66527500738633) (lf 66527500738633)) (lf 3416479)))) (node (node (node (node (lf 155659) (lf 1026906486007955484) (lf 155659) (lf 155659)) (node (lf 87046201075363972919820304) (lf 8486529189186280128556) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8412634141899923931268) (lf 1117009263874359380) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61030076604459) (lf 1071957875511640072) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 352267) (lf 14227767307) (lf 352267) (lf 352267)) (node (lf 11879637129) (lf 112162400469046) (lf 11879637129) (lf 11879637129)) (node (lf 647239) (lf 134699570216972) (lf 647239) (lf 647239)) (node (lf 16712130791) (lf 738672806958759958) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 125352782102535) (lf 12013707411) (lf 12013707411)) (node (lf 16040468655) (lf 123158724870216) (lf 16040468655) (lf 16040468655)) (node (lf 1843415) (lf 1130514568150859812) (lf 1843415) (lf 1843415)) (node (lf 3277077) (lf 1044942872669372484) (lf 3277077) (lf 3277077))) (node (node (lf 50029725442067) (lf 1035913684658733084) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953526453) (lf 981890280339488832) (lf 12953526453) (lf 12953526453)) (node (lf 1859683) (lf 5682263782215928414216) (lf 1859683) (lf 1859683)) (lf 3342673))) (node (node (node (lf 1335435) (lf 900814492534374444) (lf 1335435) (lf 1335435)) (node (lf 3422871587) (lf 105565196386356) (lf 3422871587) (lf 3422871587)) (node (lf 4899528773) (lf 1117012562409242714) (lf 4899528773) (lf 4899528773)) (node (lf 13503584176538181550126) (lf 6051198665889813790732) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 112710479093893) (lf 1032203) (lf 112710479093893) (lf 112710479093893)) (node (lf 1044936280432230564) (lf 864791191127326774) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1513262256589733960) (lf 1130534358286712852) (lf 1513262256589733960) (lf 1513262256589733960)) (node (lf 2056413) (lf 828753601236353050) (lf 2056413) (lf 2056413))) (node (node (lf 12147925139) (lf 774704904928591900) (lf 12147925139) (lf 12147925139)) (node (lf 1450157) (lf 125358553464916) (lf 1450157) (lf 1450157)) (node (lf 1558295504352788506) (lf 1130511270018580522) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3326241)) (node (node (lf 18143888236557) (lf 8412535047308448284716) (lf 18143888236557) (lf 18143888236557)) (node (lf 8523358255) (lf 8486457146985404858440) (lf 8523358255) (lf 8523358255)) (node (lf 125909316706469) (lf 675614715594063880) (lf 125909316706469) (lf 125909316706469)) (lf 3440993))) (node (node (node (lf 4630814725) (lf 900818890580885556) (lf 4630814725) (lf 4630814725)) (node (lf 15369281699) (lf 8043645206227906461748) (lf 15369281699) (lf 15369281699)) (node (lf 50032947060803) (lf 1103464381204840456) (lf 50032947060803) (lf 50032947060803)) (node (lf 811091) (lf 7231844329804901122060) (lf 811091) (lf 811091))) (node (node (lf 1433739) (lf 963880280480464968) (lf 1433739) (lf 1433739)) (node (lf 26941055131661) (lf 8043744286519220420662) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134419) (lf 1130491477735243802) (lf 14430134419) (lf 14430134419)) (node (lf 3162371) (lf 1044936279357980704) (lf 3162371) (lf 3162371))) (node (node (lf 47832446984211) (lf 119857237147676) (lf 47832446984211) (lf 47832446984211)) (node (lf 819754100241744018) (lf 14630764634) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 15101304989) (lf 16845832262) (lf 15101304989) (lf 15101304989)) (lf 3375413)) (node (node (lf 121506572181645) (lf 7822284272944942678060) (lf 121506572181645) (lf 121506572181645)) (node (lf 1153027620096901280) (lf 954875278302806092) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 131407143526567) (lf 828750301493461000) (lf 131407143526567) (lf 131407143526567)) (lf 3473779))) (node (node (node (lf 1237127) (lf 954863182198259719) (lf 1237127) (lf 1237127)) (node (lf 10846928735012479320070) (lf 8412670159695316156468) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1679437) (lf 137997836664840) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 7453205263087864905748) (lf 1728691) (lf 1728691))) (node (node (lf 139273) (lf 116557561544788) (lf 139273) (lf 139273)) (node (lf 846773498580123788) (lf 100064014712886) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1761367) (lf 134702523744288) (lf 1761367) (lf 1761367)) (node (lf 3293449) (lf 999890383050162214) (lf 3293449) (lf 3293449))) (node (node (lf 1237141) (lf 9150485866255372320796) (lf 1237141) (lf 1237141)) (node (lf 101717107859607) (lf 7527172407557188288576) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245099727) (lf 1130525565817438282) (lf 122610245099727) (lf 122610245099727)) (lf 3227975)) (node (node (lf 6375596055) (lf 8043699245025388494892) (lf 6375596055) (lf 6375596055)) (node (lf 97926090784102505085681668) (lf 1035940071595622476) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257893) (lf 8560036922513145774088) (lf 15638257893) (lf 15638257893)) (lf 3506559)))) (node (node (node (node (lf 548883) (lf 85771235967004) (lf 548883) (lf 548883)) (node (lf 15100813471) (lf 1035922479409578028) (lf 15100813471) (lf 15100813471)) (node (lf 47833655337027) (lf 981902374967394390) (lf 47833655337027) (lf 47833655337027)) (node (lf 876589) (lf 8560172030501967134728) (lf 876589) (lf 876589))) (node (node (lf 1400971) (lf 14630871130) (lf 1400971) (lf 1400971)) (node (lf 15637733513) (lf 123157516910646) (lf 15637733513) (lf 15637733513)) (node (lf 6375989323) (lf 1130534357749841932) (lf 6375989323) (lf 6375989323)) (node (lf 16577781943) (lf 792716002487304214) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 126453166194790) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 136352864600136) (lf 1450033) (lf 1450033)) (node (lf 1843413) (lf 1130500274633703462) (lf 1843413) (lf 1843413)) (lf 3277079)) (node (node (lf 10404368998033136959498) (lf 7084360466799689891884) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 16711688377) (lf 8486529200181396406336) (lf 16711688377) (lf 16711688377)) (node (lf 15504023779) (lf 828743704423596040) (lf 15504023779) (lf 15504023779)) (lf 3490133))) (node (node (node (lf 1597603) (lf 1026915279751708679) (lf 1597603) (lf 1597603)) (node (lf 12013838499) (lf 117659824472116) (lf 12013838499) (lf 12013838499)) (node (lf 4899528713) (lf 1026943867457142880) (lf 4899528713) (lf 4899528713)) (node (lf 17248936169) (lf 828743704692031500) (lf 17248936169) (lf 17248936169))) (node (node (lf 7526974222789667537028) (lf 918839882200645639) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1044936280432214152) (lf 9150485880549023481910) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1513262256589701136) (lf 1130494776001740822) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 2105533) (lf 1071957876719599642) (lf 2105533) (lf 2105533))) (node (node (lf 117110136283283) (lf 100066027552796) (lf 117110136283283) (lf 117110136283283)) (node (lf 1450129) (lf 14228111444) (lf 1450129) (lf 1450129)) (node (lf 120410684874907) (lf 1130531061228175402) (lf 120410684874907) (lf 120410684874907)) (lf 3211559)) (node (node (lf 1279039888305635340) (lf 105564659515436) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1432213955031711774) (lf 8486466154184659615816) (lf 1432213955031711774) (lf 1432213955031711774)) (node (lf 9003056068993060733092) (lf 8781325793804024987656) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3359079))) (node (node (node (lf 11074117765) (lf 981883680853491723) (lf 11074117765) (lf 11074117765)) (node (lf 11611185285) (lf 864790091615698996) (lf 11611185285) (lf 11611185285)) (node (lf 99739700883462732043010058) (lf 1103472077786349576) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023669) (lf 7453250294686092181516) (lf 2023669) (lf 2023669))) (node (node (lf 1695879) (lf 109960223342664) (lf 1695879) (lf 1695879)) (node (lf 26941055082509) (lf 9150548930943806783542) (lf 26941055082509) (lf 26941055082509)) (node (lf 46734814781461) (lf 1130500273828397082) (lf 46734814781461) (lf 46734814781461)) (node (lf 3252619) (lf 828753601907441700) (lf 3252619) (lf 3252619))) (node (node (lf 10256777044239291965446) (lf 10469851164) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1387137825643986964) (lf 136354475212896) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1826911) (lf 138004280049768) (lf 1826911) (lf 1826911)) (lf 3244351)) (node (node (lf 8117414157133615939724) (lf 864785693569187884) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1597507) (lf 963882477557563468) (lf 1597507) (lf 1597507)) (node (lf 1071984270166999206) (lf 8191075019440519381000) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3408249))) (node (node (node (lf 9740205138888510980100) (lf 1026920777309929479) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 88859811120685952352403462) (lf 8412679166894570913844) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5167947789) (lf 1103509461182251016) (lf 5167947789) (lf 5167947789)) (node (lf 2007253) (lf 8191102047635353419796) (lf 2007253) (lf 2007253))) (node (node (lf 9731940489) (lf 1008923970718318603) (lf 9731940489) (lf 9731940489)) (node (lf 3288719403) (lf 116561118134336) (lf 3288719403) (lf 3288719403)) (node (lf 12618104422856248672326) (lf 1130514567882424352) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3244301) (lf 999895880608301104) (lf 3244301) (lf 3244301))) (node (node (lf 1237129) (lf 9150503880653881835548) (lf 1237129) (lf 1237129)) (node (lf 1107986675685277862) (lf 7822338327135587500096) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1008928926708973726) (lf 1130534363252768862) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3457353)) (node (node (lf 14966595743) (lf 9150503889449974857772) (lf 14966595743) (lf 14966595743)) (node (lf 117111747289283) (lf 8043744303011894837332) (lf 117111747289283) (lf 117111747289283)) (node (lf 1908967) (lf 765686708141637640) (lf 1908967) (lf 1908967)) (lf 109960223064075)))) (node (node (node (node (lf 1138821) (lf 85770362912779) (lf 1138821) (lf 1138821)) (node (lf 15100813469) (lf 7084369478396991160372) (lf 15100813469) (lf 15100813469)) (node (lf 56630687883331) (lf 1026938371241181270) (lf 56630687883331) (lf 56630687883331)) (node (lf 1957999) (lf 8191264170624869285896) (lf 1957999) (lf 1957999))) (node (node (lf 80999653353768227677749252) (lf 15435874315) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416491657) (lf 136351656640566) (lf 12416491657) (lf 12416491657)) (node (lf 7449862223) (lf 1130494775867523092) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161192) (lf 1071957876451164182) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 46731190509587) (lf 8456585227) (lf 46731190509587) (lf 46731190509587)) (node (lf 11215908654132681342992) (lf 119860458373196) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 2040033) (lf 134701315047462) (lf 2040033) (lf 2040033)) (lf 3195163)) (node (node (lf 120407194820755) (lf 8486313016404165951532) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953559197) (lf 1116998268758081600) (lf 12953559197) (lf 12953559197)) (node (lf 15504007331) (lf 8191020976244990836744) (lf 15504007331) (lf 15504007331)) (lf 3490135))) (node (node (node (lf 1409359877) (lf 1035922481624170540) (lf 1409359877) (lf 1409359877)) (node (lf 12013887651) (lf 126455917625396) (lf 12013887651) (lf 12013887651)) (node (lf 57729259970569) (lf 1035953267077333092) (lf 57729259970569) (lf 57729259970569)) (node (lf 17181819112) (lf 8559955859918876213260) (lf 17181819112) (lf 17181819112))) (node (node (lf 385035) (lf 954868679756480523) (lf 385035) (lf 385035)) (node (lf 10994736874783047434250) (lf 918834386655871030) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6107619411) (lf 138001058545686) (lf 6107619411) (lf 6107619411)) (node (lf 1153058959936684220) (lf 1044919782925189146) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 12147925125) (lf 7896026204447548293148) (lf 12147925125) (lf 12147925125)) (node (lf 3557187619) (lf 126458199326806) (lf 3557187619) (lf 3557187619)) (node (lf 9224362949183415074970) (lf 134701986136112) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3162411)) (node (node (lf 88521223397517) (lf 119858310889516) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362477601) (lf 1026930673317609544) (lf 4362477601) (lf 4362477601)) (node (lf 61029942616135) (lf 693629114103578632) (lf 61029942616135) (lf 61029942616135)) (lf 3441003))) (node (node (node (lf 13221798021) (lf 98965375500340) (lf 13221798021) (lf 13221798021)) (node (lf 15369281669) (lf 8486403092794760036404) (lf 15369281669) (lf 15369281669)) (node (lf 113813212455107) (lf 1103475376321282056) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023651) (lf 675621312663830548) (lf 2023651) (lf 2023651))) (node (node (lf 7600842271574581133446) (lf 109960223506504) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318390292621) (lf 981884782781349942) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531270608053633044) (lf 1130514567479771162) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326211) (lf 828755801064947750) (lf 3326211) (lf 3326211))) (node (node (lf 14429642899) (lf 7822284264148849655836) (lf 14429642899) (lf 14429642899)) (node (lf 9002857885867424759956) (lf 136354743648356) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332690001951) (lf 1130525565414785092) (lf 53332690001951) (lf 53332690001951)) (lf 3440961)) (node (node (lf 2214846491) (lf 8265042159511796252716) (lf 2214846491) (lf 2214846491)) (node (lf 13624713411) (lf 981896877409255500) (lf 13624713411) (lf 13624713411)) (node (lf 1908841) (lf 6493992579054663139336) (lf 1908841) (lf 1908841)) (lf 3506553))) (node (node (node (lf 1122437) (lf 100064618856502) (lf 1122437) (lf 1122437)) (node (lf 127005875298467) (lf 1008905281033994292) (lf 127005875298467) (lf 127005875298467)) (node (lf 121509793800333) (lf 1130484879725854732) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121147495) (lf 1044936278552674324) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456905) (lf 119856096591962) (lf 11879456905) (lf 11879456905)) (node (lf 3154468903) (lf 125357211287616) (lf 3154468903) (lf 3154468903)) (node (lf 14967038163) (lf 1130494776941264932) (lf 14967038163) (lf 14967038163)) (node (lf 3162383) (lf 122058139484230) (lf 3162383) (lf 3162383))) (node (node (lf 1220745) (lf 9150548916650155622428) (lf 1220745) (lf 1220745)) (node (lf 1107986125593821334) (lf 918839884214009920) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1843297) (lf 5903588682303826657288) (lf 1843297) (lf 1843297)) (lf 3244363)) (node (node (lf 999887088878043286) (lf 954857686116761644) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 125908377215173) (lf 8265123246295321624660) (lf 125908377215173) (lf 125908377215173)) (node (lf 1908965) (lf 792708305905909768) (lf 1908965) (lf 1908965)) (lf 126452897726475))))) (node (node (node (node (node (lf 155653) (lf 10470121500) (lf 155653) (lf 155653)) (node (lf 53330676293649) (lf 981879285223211052) (lf 53330676293649) (lf 53330676293649)) (node (lf 125908377182341) (lf 1026937271729553492) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449960523) (lf 909828288926007304) (lf 7449960523) (lf 7449960523))) (node (node (lf 1138699) (lf 13690830855) (lf 1138699) (lf 1138699)) (node (lf 11208532105) (lf 1116991672091082804) (lf 11208532105) (lf 11208532105)) (node (lf 120960037978252) (lf 1130494775330652172) (lf 120960037978252) (lf 120960037978252)) (node (lf 7986798679) (lf 828747003898052630) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812111379) (lf 123154631475296) (lf 1812111379) (lf 1812111379)) (node (lf 909359) (lf 112163608428616) (lf 909359) (lf 909359)) (node (lf 14430150857) (lf 1130511269615927332) (lf 14430150857) (lf 14430150857)) (node (lf 3326223) (lf 1071984267011932264) (lf 3326223) (lf 3326223))) (node (node (lf 1515657) (lf 1026906484061798428) (lf 1515657) (lf 1515657)) (node (lf 16711622839) (lf 8412679173491640680512) (lf 16711622839) (lf 16711622839)) (node (lf 15101321377) (lf 8190984947447971807240) (lf 15101321377) (lf 15101321377)) (lf 3244369))) (node (node (node (lf 1335431) (lf 11543830572) (lf 1335431) (lf 1335431)) (node (lf 2617548835) (lf 8264961099116549947444) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 9150612001129799385178) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69826438291503) (lf 5534689831825006821388) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 112710479126669) (lf 16643981323) (lf 112710479126669) (lf 112710479126669)) (node (lf 15637815433) (lf 8265006136212335362102) (lf 15637815433) (lf 15637815433)) (node (lf 6510207049) (lf 134700107087892) (lf 6510207049) (lf 6510207049)) (node (lf 9445854497302812360888) (lf 7231844337501482516506) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10182836931262867980292) (lf 7379472334386467536924) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953460911) (lf 136353133035596) (lf 12953460911) (lf 12953460911)) (node (lf 1558297154224275530) (lf 1130534359494672422) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3211553)) (node (node (lf 981871590588432522) (lf 7822239236948668891180) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4362526767) (lf 9150503904843137646664) (lf 4362526767) (lf 4362526767)) (node (lf 6778560549) (lf 6493929528659879837704) (lf 6778560549) (lf 6778560549)) (lf 3277151))) (node (node (node (lf 4630618117) (lf 819754091852234763) (lf 4630618117) (lf 4630618117)) (node (lf 10773348927598900822020) (lf 7527136372163099492404) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15638012041) (lf 1103458883646619656) (lf 15638012041) (lf 15638012041)) (node (lf 974947) (lf 693631313126834188) (lf 974947) (lf 974947))) (node (node (lf 1433745) (lf 105562176995392) (lf 1433745) (lf 1433745)) (node (lf 95668988559498) (lf 8412670160794827784246) (lf 95668988559498) (lf 95668988559498)) (node (lf 14295916739) (lf 1130525562327777302) (lf 14295916739) (lf 14295916739)) (node (lf 2105569) (lf 765699902281170976) (lf 2105569) (lf 2105569))) (node (node (lf 117110136283269) (lf 105563585773596) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170899) (lf 126458467762266) (lf 12148170899) (lf 12148170899)) (node (lf 14832853149) (lf 134703329247300) (lf 14832853149) (lf 14832853149)) (lf 3244337)) (node (node (lf 88521223348365) (lf 11543756844) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197630113) (lf 1117002666804592712) (lf 141300197630113) (lf 141300197630113)) (node (lf 108203214782563847118798886) (lf 6125039683181291503624) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3482023))) (node (node (node (lf 319495) (lf 864791193073483830) (lf 319495) (lf 319495)) (node (lf 8412526040113556504708) (lf 8412634130898297126964) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 981897982156300426) (lf 138001058430984) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056371) (lf 828750302298767380) (lf 2056371) (lf 2056371))) (node (node (lf 139277) (lf 963886877550231636) (lf 139277) (lf 139277)) (node (lf 103915460010125) (lf 1035927976967716918) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295802005) (lf 1130494776672829472) (lf 14295802005) (lf 14295802005)) (node (lf 3211529) (lf 999900283486847014) (lf 3211529) (lf 3211529))) (node (node (lf 10805764245) (lf 8412616103305648078876) (lf 10805764245) (lf 10805764245)) (node (lf 30239992635415) (lf 16643981418) (lf 30239992635415) (lf 30239992635415)) (node (lf 123710025195735) (lf 134705744511046) (lf 123710025195735) (lf 123710025195735)) (lf 3227973)) (node (node (lf 253979) (lf 900814491930394668) (lf 253979) (lf 253979)) (node (lf 1613893) (lf 1026932872340865100) (lf 1613893) (lf 1613893)) (node (lf 1621353597059760200) (lf 747672309632122888) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3359103)))) (node (node (node (node (lf 286731) (lf 1026906486276390940) (lf 286731) (lf 286731)) (node (lf 10625756967207516225552) (lf 1026915280154820652) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8412670170696942895236) (lf 1117009264277127252) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13355938164155175485482) (lf 882780298453483528) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 614411) (lf 14228217940) (lf 614411) (lf 614411)) (node (lf 15637815463) (lf 116560447045686) (lf 15637815463) (lf 15637815463)) (node (lf 778319) (lf 137998105100300) (lf 778319) (lf 778319)) (node (lf 16712130775) (lf 828753600967917590) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403111059) (lf 125352782102539) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 125357748158536) (lf 11745452199) (lf 11745452199)) (node (lf 1761481) (lf 1130525563267301412) (lf 1761481) (lf 1761481)) (node (lf 3162391) (lf 1044957166320730182) (lf 3162391) (lf 3162391))) (node (node (lf 10404098780955983101962) (lf 1116978477548781596) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1515701) (lf 8412724209487914467392) (lf 1515701) (lf 1515701)) (node (lf 6913040483) (lf 5903624711100845686792) (lf 6913040483) (lf 6913040483)) (lf 3375445))) (node (node (node (lf 1597579) (lf 900814492802809900) (lf 1597579) (lf 1597579)) (node (lf 6644097059) (lf 109963242962996) (lf 6644097059) (lf 6644097059)) (node (lf 57729259987013) (lf 119855224012890) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911055) (lf 6124985642184786214924) (lf 16040911055) (lf 16040911055))) (node (node (lf 112711552835717) (lf 1138814) (lf 112711552835717) (lf 112711552835717)) (node (lf 1044931881714614408) (lf 7822320307239519846454) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12396644405983100600336) (lf 1130488178931875862) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 2056381) (lf 747682205236772890) (lf 2056381) (lf 2056381))) (node (node (lf 14295408787) (lf 6715425576528734748700) (lf 14295408787) (lf 14295408787)) (node (lf 12953460909) (lf 126458065109076) (lf 12953460909) (lf 12953460909)) (node (lf 122610379350171) (lf 138000118366250) (lf 122610379350171) (lf 122610379350171)) (lf 3178789)) (node (node (lf 15944730714125) (lf 8486322023603420708908) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523358239) (lf 954873079279550536) (lf 8523358239) (lf 8523358239)) (node (lf 128108474179749) (lf 7453160220494521352200) (lf 128108474179749) (lf 128108474179749)) (lf 3490145))) (node (node (node (lf 9463472261) (lf 918833289358835764) (lf 9463472261) (lf 9463472261)) (node (lf 125905692565667) (lf 8265006135112823734324) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979623499) (lf 1130485978969063432) (lf 58829979623499) (lf 58829979623499)) (node (lf 811059) (lf 720652910891106316) (lf 811059) (lf 811059))) (node (node (lf 1695883) (lf 1026930675263766600) (lf 1695883) (lf 1695883)) (node (lf 3288703019) (lf 8265105215404137693238) (lf 3288703019) (lf 3288703019)) (node (lf 14698569923) (lf 1130493676758532122) (lf 14698569923) (lf 14698569923)) (node (lf 3187075) (lf 882793492593016864) (lf 3187075) (lf 3187075))) (node (node (lf 47832447049751) (lf 123155772080156) (lf 47832447049751) (lf 47832447049751)) (node (lf 1482805) (lf 125359358771296) (lf 1482805) (lf 1482805)) (node (lf 14832804045) (lf 138002266783818) (lf 14832804045) (lf 14832804045)) (lf 3391797)) (node (node (lf 6936696433977169445004) (lf 7896071249239915102252) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1153027620096835744) (lf 9150539935839179931724) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 135805726941351) (lf 7231844327605877866504) (lf 135805726941351) (lf 135805726941351)) (lf 3506547))) (node (node (node (lf 1368199) (lf 954863182198259723) (lf 1368199) (lf 1368199)) (node (lf 10847144907794593103878) (lf 954862085505450036) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5167996997) (lf 1103492968507588616) (lf 5167996997) (lf 5167996997)) (node (lf 9224480056518695862450) (lf 738671707447132180) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288604689) (lf 1117009264881107028) (lf 3288604689) (lf 3288604689)) (node (lf 846771849111306380) (lf 1116992771602710582) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 47834326425623) (lf 138001058627616) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326217) (lf 1071957877793341482) (lf 3326217) (lf 3326217))) (node (node (lf 10805764233) (lf 900805695837372444) (lf 10805764233) (lf 10805764233)) (node (lf 100617327796375) (lf 7822320312737077985344) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245099679) (lf 1130531063375659082) (lf 122610245099679) (lf 122610245099679)) (lf 3260743)) (node (node (lf 778271) (lf 8265060173910305767468) (lf 778271) (lf 778271)) (node (lf 97926681079912863791333380) (lf 1035940072937799756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835916005) (lf 8781397851398063046664) (lf 136904835916005) (lf 136904835916005)) (lf 98965106622475)))) (node (node (node (node (lf 548899) (lf 1116978478555529244) (lf 548899) (lf 548899)) (node (lf 123708011454623) (lf 1116987273641803820) (lf 123708011454623) (lf 123708011454623)) (node (lf 56629748359235) (lf 8412724221582542372950) (lf 56629748359235) (lf 56629748359235)) (node (lf 827469) (lf 909801896486158344) (lf 827469) (lf 827469))) (node (node (lf 1663115) (lf 15033491552) (lf 1663115) (lf 1663115)) (node (lf 12416589989) (lf 125356540198966) (lf 12416589989) (lf 12416589989)) (node (lf 7449731147) (lf 1130485979774369812) (lf 7449731147) (lf 7449731147)) (node (lf 16577650871) (lf 101165136658454) (lf 16577650871) (lf 16577650871))) (node (node (lf 7748434236364146507923) (lf 1117019160485757030) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416622125) (lf 13422805064) (lf 35737416622125) (lf 35737416622125)) (node (lf 1745097) (lf 134702523793446) (lf 1745097) (lf 1745097)) (lf 3293463)) (node (node (lf 87421711769747) (lf 7379508371979579588652) (lf 87421711769747) (lf 87421711769747)) (node (lf 2039993) (lf 1026926275271098432) (lf 2039993) (lf 2039993)) (node (lf 15369789635) (lf 7231790284410349322248) (lf 15369789635) (lf 15369789635)) (lf 3539285))) (node (node (node (lf 7158066364012550996100) (lf 1026915282100977708) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235063971) (lf 119858847760436) (lf 15235063971) (lf 15235063971)) (node (lf 57729259986953) (lf 1026943868799320160) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927409) (lf 666609715362562060) (lf 16040927409) (lf 16040927409))) (node (node (lf 7527046280383705464964) (lf 918839882200645643) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1400875) (lf 900819989488533558) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 1130496975025029142) (lf 1728595) (lf 1728595)) (node (lf 2007261) (lf 882790194058133530) (lf 2007261) (lf 2007261))) (node (node (lf 10537312389) (lf 7084369465202851627036) (lf 10537312389) (lf 10537312389)) (node (lf 12953460881) (lf 119861129461846) (lf 12953460881) (lf 12953460881)) (node (lf 9224371956933029675210) (lf 1130534359763107882) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3227943)) (node (node (lf 1279038238836817932) (lf 109962706092076) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11732696719620319854622) (lf 9150566955237920948296) (lf 11732696719620319854622) (lf 11732696719620319854622)) (node (lf 1099004218327990436) (lf 5903651732698609958920) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3457383))) (node (node (node (lf 13221601413) (lf 981883684142137396) (lf 13221601413) (lf 13221601413)) (node (lf 15369347237) (lf 864790092957876276) (lf 15369347237) (lf 15369347237)) (node (lf 99740291179273090748661770) (lf 1130493675550572552) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056437) (lf 828759097855049740) (lf 2056437) (lf 2056437))) (node (node (lf 1433759) (lf 109960491778120) (lf 1433759) (lf 1433759)) (node (lf 3288703013) (lf 963870384271835190) (lf 3288703013) (lf 3288703013)) (node (lf 186922681647172) (lf 138001058578458) (lf 186922681647172) (lf 186922681647172)) (node (lf 3260675) (lf 101166076182564) (lf 3260675) (lf 3260675))) (node (node (lf 84023517546408279781031942) (lf 10470015004) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 169328347742228) (lf 15033417824) (lf 169328347742228) (lf 169328347742228)) (node (lf 53332690034775) (lf 138004682702958) (lf 53332690034775) (lf 53332690034775)) (lf 3277119)) (node (node (lf 8117414155484147122316) (lf 864785694911365164) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4765294659) (lf 963882478899740748) (lf 4765294659) (lf 4765294659)) (node (lf 1108013067185963174) (lf 8560009900915381501960) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3424633))) (node (node (node (lf 9740205138888510980100) (lf 1026920777309929483) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282290339) (lf 963869284760207412) (lf 12282290339) (lf 12282290339)) (node (lf 630797) (lf 1130531058946473992) (lf 630797) (lf 630797)) (node (lf 2007221) (lf 792714902975676436) (lf 2007221) (lf 2007221))) (node (node (lf 10805715085) (lf 1035945571099918422) (lf 10805715085) (lf 10805715085)) (node (lf 3288719399) (lf 117660629778496) (lf 3288719399) (lf 3288719399)) (node (lf 12618104422856248672278) (lf 1130525562998865952) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260685) (lf 107764488126532) (lf 3260685) (lf 3260685))) (node (node (lf 1515671) (lf 9150539909450900865052) (lf 1515671) (lf 1515671)) (node (lf 1107986675685277846) (lf 7896125303430559924288) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1008928926708908190) (lf 1130534363923857512) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3490121)) (node (node (lf 10671579287) (lf 918828890439909420) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311491) (lf 8265105231896812109908) (lf 125907840311491) (lf 125907840311491)) (node (lf 15638257865) (lf 8191120055436793167880) (lf 15638257865) (lf 15638257865)) (lf 112159246352395)))) (node (node (node (node (lf 1204357) (lf 810742500255236140) (lf 1204357) (lf 1204357)) (node (lf 123708011454621) (lf 7379517383576880857140) (lf 123708011454621) (lf 123708011454621)) (node (lf 56630687948871) (lf 9150621006130030886998) (lf 56630687948871) (lf 56630687948871)) (node (lf 69826438324327) (lf 8560199052099731406856) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 81000833945388945089052676) (lf 15436177510) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15637880997) (lf 12214845494) (lf 15637880997) (lf 15637880997)) (node (lf 14966972619) (lf 1130496974890811412) (lf 14966972619) (lf 14966972619)) (node (lf 206716307161192) (lf 882787995034877974) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 46732801122323) (lf 136348502573176) (lf 46732801122323) (lf 46732801122323)) (node (lf 1369129474381430800) (lf 123158993305676) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 2040009) (lf 137999849930790) (lf 2040009) (lf 2040009)) (lf 3244315)) (node (node (lf 711654513434574986) (lf 810742498040643628) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12685058221) (lf 105561572851776) (lf 12685058221) (lf 12685058221)) (node (lf 1035953273856082082) (lf 8559955857719852957704) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3359067))) (node (node (node (lf 2483101701) (lf 94567060553772) (lf 2483101701) (lf 2483101701)) (node (lf 15235113123) (lf 12080463924) (lf 15235113123) (lf 15235113123)) (node (lf 7047028745) (lf 1117018059967381604) (lf 7047028745) (lf 7047028745)) (node (lf 140753462165680) (lf 8781316788803793485836) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 81605370723245044590002182) (lf 1008911876090232843) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 783720904639398026) (lf 918834387998048310) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5839151171) (lf 1130511268676403222) (lf 5839151171) (lf 5839151171)) (node (lf 8523735135) (lf 738678304516898848) (lf 8523735135) (lf 8523735135))) (node (node (lf 14295408773) (lf 8264961085922410414108) (lf 14295408773) (lf 14295408773)) (node (lf 3557187603) (lf 14362165334) (lf 3557187603) (lf 3557187603)) (node (lf 9224371956382669815962) (lf 138000521019440) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3195179)) (node (node (lf 86322065875085) (lf 123156845821996) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926222913568) (lf 9150611991234194735176) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029942616103) (lf 7453178234893030866952) (lf 61029942616103) (lf 61029942616103)) (lf 3162479))) (node (node (node (lf 7231862348606289805445) (lf 1116991672695062580) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 99517413499013) (lf 900818888634728500) (lf 99517413499013) (lf 99517413499013)) (node (lf 120410416455883) (lf 1130496974085505032) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023635) (lf 828747003763834900) (lf 2023635) (lf 2023635))) (node (node (lf 1187857) (lf 981896878281670732) (lf 1187857) (lf 1187857)) (node (lf 95119232770189) (lf 8412724203990356328502) (lf 95119232770189) (lf 95119232770189)) (node (lf 186922681532436) (lf 1130525562596212762) (lf 186922681532436) (lf 186922681532436)) (node (lf 3350935) (lf 828759099599880230) (lf 3350935) (lf 3350935))) (node (node (lf 12282224791) (lf 7896071240443822080028) (lf 12282224791) (lf 12282224791)) (node (lf 9002839869819446395028) (lf 15301853284) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825498701855) (lf 1130534361507938372) (lf 69825498701855) (lf 69825498701855)) (lf 3522881)) (node (node (lf 2214846487) (lf 8412616112101741101100) (lf 2214846487) (lf 2214846487)) (node (lf 14161584323) (lf 8412724216084984234060) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755045) (lf 828752500516749320) (lf 66527500755045) (lf 66527500755045)) (lf 3539321))) (node (node (node (lf 1187977) (lf 12886007872) (lf 1187977) (lf 1187977)) (node (lf 127005875364007) (lf 8486529193584326639668) (lf 127005875364007) (lf 127005875364007)) (node (lf 120960038027460) (lf 1130485979237498892) (lf 120960038027460) (lf 120960038027460)) (node (lf 8121147479) (lf 882786895523250196) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879587985) (lf 1026943869403299936) (lf 11879587985) (lf 11879587985)) (node (lf 385067) (lf 126456722931776) (lf 385067) (lf 385067)) (node (lf 14430134423) (lf 1130496975964553252) (lf 14430134423) (lf 14430134423)) (node (lf 3211535) (lf 127555697705030) (lf 3211535) (lf 3211535))) (node (node (lf 1515669) (lf 963856090620674076) (lf 1515669) (lf 1515669)) (node (lf 12416639157) (lf 9150503900445091135552) (lf 12416639157) (lf 12416639157)) (node (lf 6510338081) (lf 6124949611188743929864) (lf 6510338081) (lf 6510338081)) (lf 3293515)) (node (node (lf 1318945) (lf 8412679162496524402732) (lf 1318945) (lf 1318945)) (node (lf 125907571875973) (lf 9150566961834990714964) (lf 125907571875973) (lf 125907571875973)) (node (lf 16712016101) (lf 8191147077034557440008) (lf 16712016101) (lf 16712016101)) (lf 774704906874748956))))) (node (node (node (node (node (lf 286725) (lf 900805696441352220) (lf 286725) (lf 286725)) (node (lf 10625612834976808796176) (lf 8412724198492798189612) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8412670172896167502018) (lf 9150621005030519259220) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449960491) (lf 999900281473581064) (lf 7449960491) (lf 7449960491))) (node (node (lf 106507) (lf 13690830859) (lf 106507) (lf 106507)) (node (lf 15637733541) (lf 105565330604086) (lf 15637733541) (lf 15637733541)) (node (lf 1695823) (lf 1130496974353940492) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 693636810684973078) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812127763) (lf 1035953265466703879) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 117661166649416) (lf 11879702699) (lf 11879702699)) (node (lf 1761493) (lf 134701180829732) (lf 1761493) (lf 1761493)) (node (lf 3195157) (lf 909834881834991684) (lf 3195157) (lf 3195157))) (node (node (lf 828750302433935496) (lf 9150611967044938924060) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 16711622839) (lf 8265123235300205346880) (lf 16711622839) (lf 16711622839)) (node (lf 15101304993) (lf 8559919828922833928200) (lf 15101304993) (lf 15101304993)) (lf 3260753))) (node (node (node (lf 1597575) (lf 11543085067) (lf 1597575) (lf 1597575)) (node (lf 2885984291) (lf 8412535051706494795828) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 1026940570264436826) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13503516619794991923246) (lf 5682263784414951669772) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 112711552868493) (lf 16644137080) (lf 112711552868493) (lf 112711552868493)) (node (lf 15637880969) (lf 8412580088802280210486) (lf 15637880969) (lf 15637880969)) (node (lf 6510190665) (lf 137998641971220) (lf 6510190665) (lf 6510190665)) (node (lf 2056411) (lf 720660607472500762) (lf 2056411) (lf 2056411))) (node (node (lf 10182981046450943836164) (lf 7895981168451274506268) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953460909) (lf 13691240524) (lf 12953460909) (lf 12953460909)) (node (lf 1558297154224275482) (lf 1130500274902138922) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3244321)) (node (node (lf 1286173) (lf 7896026213243641315372) (lf 1286173) (lf 1286173)) (node (lf 4362526751) (lf 918844283602698312) (lf 4362526751) (lf 4362526751)) (node (lf 13134550210374361710628) (lf 828744803935240200) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3318163))) (node (node (node (lf 2483200005) (lf 12080021515) (lf 2483200005) (lf 2483200005)) (node (lf 11611185315) (lf 7822284277342989189172) (lf 11611185315) (lf 11611185315)) (node (lf 127556839309448) (lf 1130480481410842632) (lf 127556839309448) (lf 127556839309448)) (node (lf 974931) (lf 7453178237092054122508) (lf 974931) (lf 974931))) (node (node (lf 1695889) (lf 105561572507659) (lf 1695889) (lf 1695889)) (node (lf 1417261) (lf 8486457137089800208438) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 1130531059885998102) (lf 14295916691) (lf 14295916691)) (node (lf 2105537) (lf 792721500045443104) (lf 2105537) (lf 2105537))) (node (node (lf 7822230220957683957892) (lf 112160655638556) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282388643) (lf 14630600794) (lf 12282388643) (lf 12282388643)) (node (lf 15101305045) (lf 138001864130628) (lf 15101305045) (lf 15101305045)) (lf 3309873)) (node (node (lf 103914654638221) (lf 7379562415175108132908) (lf 103914654638221) (lf 103914654638221)) (node (lf 869298094524989600) (lf 109959619362888) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 108203214755541699262988326) (lf 6272613635771236352008) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3359091))) (node (node (node (lf 581639) (lf 864791188308672523) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 918833287144243252) (lf 1368103) (lf 1368103)) (node (lf 981896882577490058) (lf 1103489669972656136) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1859795) (lf 7231844334202947633172) (lf 1859795) (lf 1859795))) (node (node (lf 2214731785) (lf 1008922873824018516) (lf 2214731785) (lf 2214731785)) (node (lf 846773498580123812) (lf 9150620988537844842550) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 121510330671253) (lf 1130496975696117792) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227913) (lf 1044936279760633894) (lf 3227913) (lf 3227913))) (node (node (lf 10134659209) (lf 8486403079600620503068) (lf 10134659209) (lf 10134659209)) (node (lf 3691307031) (lf 1032298) (lf 3691307031) (lf 3691307031)) (node (lf 123710025195727) (lf 138004279394374) (lf 123710025195727) (lf 123710025195727)) (lf 3162439)) (node (node (lf 6375596059) (lf 7822338316140471222316) (lf 6375596059) (lf 6375596059)) (node (lf 46734412161093) (lf 9150611993433217990732) (lf 46734412161093) (lf 46734412161093)) (node (lf 1621361843598311496) (lf 7453232278088559411208) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3383707)))) (node (node (node (node (lf 548875) (lf 1035913685262712860) (lf 548875) (lf 548875)) (node (lf 10805829789) (lf 9150611975841031946284) (lf 10805829789) (lf 10805829789)) (node (lf 8412670172895966150788) (lf 8412697199984778100822) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 876645) (lf 7453367386077380771848) (lf 876645) (lf 876645))) (node (node (lf 1155211) (lf 14362402902) (lf 1155211) (lf 1155211)) (node (lf 12416508041) (lf 117659958689846) (lf 12416508041) (lf 12416508041)) (node (lf 909391) (lf 1130514566540247052) (lf 909391) (lf 909391)) (node (lf 16712130743) (lf 747680006213517334) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013723795) (lf 125353654730852) (lf 12013723795) (lf 12013723795)) (node (lf 16040452267) (lf 126457259802696) (lf 16040452267) (lf 16040452267)) (node (lf 2040023) (lf 1130534359360454692) (lf 2040023) (lf 2040023)) (lf 3211543)) (node (node (lf 85232590831888008332066826) (lf 6715425585324827770924) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622837) (lf 8486511185782886891584) (lf 16711622837) (lf 16711622837)) (node (lf 7181492323) (lf 6124985639985762959368) (lf 7181492323) (lf 7181492323)) (lf 3391829))) (node (node (node (lf 1335443) (lf 918828891312324652) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 112162266251316) (lf 11208532131) (lf 11208532131)) (node (lf 40136939708425) (lf 1117012562812010586) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911023) (lf 6272559594774731063308) (lf 16040911023) (lf 16040911023))) (node (node (lf 112711552966797) (lf 900825487650652224) (lf 112711552966797) (lf 112711552966797)) (node (lf 1044936279761125512) (lf 8412616117599299239990) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1513252360850833424) (lf 1130491477466808342) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 2105589) (lf 792718201510559770) (lf 2105589) (lf 2105589))) (node (node (lf 99516339626131) (lf 98966515908636) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686289) (lf 14227947604) (lf 11879686289) (lf 11879686289)) (node (lf 122610245066955) (lf 1130514568553513002) (lf 122610245066955) (lf 122610245066955)) (lf 3195173)) (node (node (lf 18143888187405) (lf 819749697295401004) (lf 18143888187405) (lf 18143888187405)) (node (lf 8523276335) (lf 9150539933640156676168) (lf 8523276335) (lf 8523276335)) (node (lf 1099005867797004484) (lf 8191029983444245594120) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3514795))) (node (node (node (lf 13221568645) (lf 954862086109429812) (lf 13221568645) (lf 13221568645)) (node (lf 125906229436579) (lf 8412580087702768582708) (lf 125906229436579) (lf 125906229436579)) (node (lf 58829979639883) (lf 1130488177992351752) (lf 58829979639883) (lf 58829979639883)) (node (lf 679987) (lf 7453205258689818394636) (lf 679987) (lf 679987))) (node (node (lf 1302663) (lf 1035937874518523976) (lf 1302663) (lf 1302663)) (node (lf 24741897609229) (lf 8412679167994082541622) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569875) (lf 1130494776270176282) (lf 14698569875) (lf 14698569875)) (node (lf 3195139) (lf 999887084515278880) (lf 3195139) (lf 3195139))) (node (node (lf 10256632915856606773254) (lf 125354795368476) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 169328347856932) (lf 126458870415456) (lf 169328347856932) (lf 169328347856932)) (node (lf 14832803997) (lf 138003608961118) (lf 14832803997) (lf 14832803997)) (lf 3522869)) (node (node (lf 8117288054694580748428) (lf 8412580083304722071596) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1153027619828400288) (lf 8043744298613848326220) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1108016365787996386) (lf 720650711867850760) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3252619))) (node (node (node (lf 1122313) (lf 963870384875814966) (lf 1122313) (lf 1122313)) (node (lf 10847144912192639614982) (lf 8043744285419708792884) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5167996941) (lf 1130514566271811592) (lf 5167996941) (lf 5167996941)) (node (lf 2040053) (lf 828753600833699860) (lf 2040053) (lf 2040053))) (node (node (lf 270353) (lf 116557293273172) (lf 270353) (lf 270353)) (node (lf 846773498580074636) (lf 109964048269376) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 52232641372183) (lf 134700912394272) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178765) (lf 8560199070791429079082) (lf 3178765) (lf 3178765))) (node (node (lf 12416458903) (lf 8412634117704157593628) (lf 12416458903) (lf 12416458903)) (node (lf 135801968320663) (lf 8412616123096857378880) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008928926708973774) (lf 1130534361910591562) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3293511)) (node (node (lf 10805829787) (lf 8412634126500250615852) (lf 10805829787) (lf 10805829787)) (node (lf 112713432342723) (lf 1117004865827848268) (lf 112713432342723) (lf 112713432342723)) (node (lf 128108608659657) (lf 6494019600652427411464) (lf 128108608659657) (lf 128108608659657)) (lf 100064618266635)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116978478823964700) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 94566456573996) (lf 10805813393) (lf 10805813393)) (node (lf 47834058006599) (lf 8486529212276024311894) (lf 47834058006599) (lf 47834058006599)) (node (lf 827437) (lf 999873890375745544) (lf 827437) (lf 827437))) (node (node (lf 1155085) (lf 15301640203) (lf 1155085) (lf 1155085)) (node (lf 11879620745) (lf 126456051843126) (lf 11879620745) (lf 11879620745)) (node (lf 6375989319) (lf 1130491477332590612) (lf 6375989319) (lf 6375989319)) (node (lf 1117028512710705334) (lf 999900282413105174) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1220629) (lf 126452897923174) (lf 1220629) (lf 1220629)) (node (lf 11215908654132681342992) (lf 116561923440716) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 2040021) (lf 138001058676774) (lf 2040021) (lf 2040021)) (lf 3326231)) (node (node (lf 120407194837147) (lf 7527082324569524437036) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953559221) (lf 1026926276613275712) (lf 12953559221) (lf 12953559221)) (node (lf 15369789603) (lf 666607516339306504) (lf 15369789603) (lf 15369789603)) (lf 3359063))) (node (node (node (lf 1089541) (lf 1026915279751708683) (lf 1089541) (lf 1089541)) (node (lf 11476983971) (lf 123157382692916) (lf 11476983971) (lf 11476983971)) (node (lf 7047028805) (lf 1035951068054077536) (lf 7047028805) (lf 7047028805)) (node (lf 17248936113) (lf 7453151215494289850380) (lf 17248936113) (lf 17248936113))) (node (node (lf 7527046286980976582794) (lf 918839886428602432) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 10994466657705893576714) (lf 7896125297933001785398) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5839167571) (lf 1130500273559961622) (lf 5839167571) (lf 5839167571)) (node (lf 2007229) (lf 909811792090808346) (lf 2007229) (lf 2007229))) (node (node (lf 12147990677) (lf 7379517370382741323804) (lf 12147990677) (lf 12147990677)) (node (lf 1466419) (lf 123159664394326) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 134702523875376) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3260711)) (node (node (lf 1279039888305586188) (lf 112161729380396) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1432213954360623134) (lf 981894678385999944) (lf 1432213954360623134) (lf 1432213954360623134)) (node (lf 1099005867796758692) (lf 828747002958528520) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3228009))) (node (node (node (lf 11074183301) (lf 1026919680415924276) (lf 11074183301) (lf 11074183301)) (node (lf 12148056197) (lf 8265042163909842763828) (lf 12148056197) (lf 12148056197)) (node (lf 99740291233317385855918090) (lf 1103473177297993736) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007251) (lf 101164465569804) (lf 2007251) (lf 2007251))) (node (node (lf 1695903) (lf 1117002667811340360) (lf 1695903) (lf 1695903)) (node (lf 3288702989) (lf 8265123229802647207990) (lf 3288702989) (lf 3288702989)) (node (lf 186922681647124) (lf 1130511268944838682) (lf 186922681647124) (lf 186922681647124)) (node (lf 3293443) (lf 1044936279626416164) (lf 3293443) (lf 3293443))) (node (node (lf 10671546515) (lf 7379562406379015110684) (lf 10671546515) (lf 10671546515)) (node (lf 99517816152213) (lf 126459138850916) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825498701915) (lf 134703328313412) (lf 69825498701915) (lf 69825498701915)) (lf 3350935)) (node (node (lf 8117414157133615890572) (lf 7527172396562072010796) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5033730115) (lf 8265123241897275113548) (lf 5033730115) (lf 5033730115)) (node (lf 1108016365787996326) (lf 8781370829800298774536) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3449251))) (node (node (node (lf 1188989884648439812) (lf 1035927978913873974) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12282355879) (lf 8265123228703135580212) (lf 12282355879) (lf 12282355879)) (node (lf 112713566560397) (lf 1130534357481406472) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023543) (lf 101165002440724) (lf 2023543) (lf 2023543))) (node (node (lf 11879456909) (lf 1117010364392734806) (lf 11879456909) (lf 11879456909)) (node (lf 401455) (lf 119859653066816) (lf 401455) (lf 401455)) (node (lf 12618104419007622332438) (lf 1130531060557086752) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293453) (lf 1044942878038360132) (lf 3293453) (lf 3293453))) (node (node (lf 12416458901) (lf 8043744272225569259548) (lf 12416458901) (lf 12416458901)) (node (lf 9076626847213796245654) (lf 8412634137495366893632) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008928926440472734) (lf 5460866824533992112136) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3162443)) (node (node (lf 14966579355) (lf 7896161321232462676012) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182403) (lf 9150548947436481200212) (lf 125908377182403) (lf 125908377182403)) (node (lf 16712016101) (lf 828759097586614280) (lf 16712016101) (lf 16712016101)) (lf 117656804573195)))) (node (node (node (node (lf 1335429) (lf 819749693805658123) (lf 1335429) (lf 1335429)) (node (lf 15101075617) (lf 7822239241346715402292) (lf 15101075617) (lf 15101075617)) (node (lf 98530627489893313900199942) (lf 1035945570495938646) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076833871) (lf 8781559980984648679432) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 81000834017446539126980612) (lf 868359) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15637717129) (lf 7379562420672666271798) (lf 15637717129) (lf 15637717129)) (node (lf 16040714443) (lf 1130500273425743892) (lf 16040714443) (lf 16040714443)) (node (lf 25233924214) (lf 999881586957139990) (lf 25233924214) (lf 25233924214))) (node (node (lf 29139004465157) (lf 6715389547731715719196) (lf 29139004465157) (lf 29139004465157)) (node (lf 11879702701) (lf 125358016593996) (lf 11879702701) (lf 11879702701)) (node (lf 1117015867253227720) (lf 1130514568285077542) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 3277083)) (node (node (lf 8043492070650799079562) (lf 100067101294636) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12685058205) (lf 8265060189303468556360) (lf 12685058205) (lf 12685058205)) (node (lf 1876069) (lf 5903633718300100444168) (lf 1876069) (lf 1876069)) (lf 3391835))) (node (node (node (lf 4630585349) (lf 94567328989228) (lf 4630585349) (lf 4630585349)) (node (lf 1351717) (lf 136351522422836) (lf 1351717) (lf 1351717)) (node (lf 12101532526851584983048) (lf 125352782151780) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 15973810352) (lf 828744804203675660) (lf 15973810352) (lf 15973810352))) (node (node (lf 1187979) (lf 1026926274868150283) (lf 1187979) (lf 1187979)) (node (lf 783720904639398026) (lf 7896161326730020814902) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5839151123) (lf 134700241305622) (lf 5839151123) (lf 5839151123)) (node (lf 1720444884563640414) (lf 828753601639006240) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14295670933) (lf 8412535038512355262492) (lf 14295670933) (lf 14295670933)) (node (lf 3691405347) (lf 14362329174) (lf 3691405347) (lf 3691405347)) (node (lf 15101305051) (lf 1130514568956166192) (lf 15101305051) (lf 15101305051)) (lf 3244331)) (node (node (lf 103914386186389) (lf 125355869110316) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557171361) (lf 1026930674659786824) (lf 106115557171361) (lf 106115557171361)) (node (lf 57731273252903) (lf 8191047997842755108872) (lf 57731273252903) (lf 57731273252903)) (lf 3244399))) (node (node (node (lf 1105927) (lf 98965107228724) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 9150485879449511854132) (lf 125906229502117) (lf 125906229502117)) (node (lf 120410282221763) (lf 1103478674856214536) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023603) (lf 7231817312605183361044) (lf 2023603) (lf 2023603))) (node (node (lf 1140957193) (lf 1026932871938015243) (lf 1140957193) (lf 1140957193)) (node (lf 103915460059277) (lf 8486529194683838267446) (lf 103915460059277) (lf 103915460059277)) (node (lf 14295916741) (lf 1130531060154433562) (lf 14295916741) (lf 14295916741)) (node (lf 3514795) (lf 882806693175001126) (lf 3514795) (lf 3514795))) (node (node (lf 14429905047) (lf 8412580074508629049372) (lf 14429905047) (lf 14429905047)) (node (lf 9002857884217955877012) (lf 15435907174) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 69825364451415) (lf 134703730999366) (lf 69825364451415) (lf 69825364451415)) (lf 3547567)) (node (node (lf 270367) (lf 8486403088396713525292) (lf 270367) (lf 270367)) (node (lf 15235326147) (lf 1008918473831350348) (lf 15235326147) (lf 15235326147)) (node (lf 57731273498697) (lf 6494001586253917896712) (lf 57731273498697) (lf 57731273498697)) (lf 3187075))) (node (node (node (lf 13490069641) (lf 12885426187) (lf 13490069641) (lf 13490069641)) (node (lf 8486322024707295297670) (lf 1026919678201331764) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713499443340) (lf 1130488178260787212) (lf 112713499443340) (lf 112713499443340)) (node (lf 8121147447) (lf 909808493555925012) (lf 8121147447) (lf 8121147447))) (node (node (lf 792721505079361672) (lf 1035951068658057312) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 7449468971) (lf 12885770304) (lf 7449468971) (lf 7449468971)) (node (lf 16577716439) (lf 1130500274499485732) (lf 16577716439) (lf 16577716439)) (node (lf 3244303) (lf 130854232637510) (lf 3244303) (lf 3244303))) (node (node (lf 12416458889) (lf 9150566931048665137180) (lf 12416458889) (lf 12416458889)) (node (lf 12416639157) (lf 7896161332227578953792) (lf 12416639157) (lf 12416639157)) (node (lf 193520556818464) (lf 6493884492663606050824) (lf 193520556818464) (lf 193520556818464)) (lf 3342667)) (node (node (lf 53328528793629) (lf 963864885371519020) (lf 53328528793629) (lf 53328528793629)) (node (lf 125908377247941) (lf 981901275455766612) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241481) (lf 8781442887394336833544) (lf 15638241481) (lf 15638241481)) (lf 774704907143184412))))))
set_option maxRecDepth 524288 in
private def p30520 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aa48319056a0b31ab4049808f05d620fa82bcb6715fe0ea482e8a98a09f0e0c1b94f4780ca3e341358fed19a11d0e14182e68cab0e0419589c087030e045b386550cca19843a18cd5052a0a8c66685b116b2090451e8f4706fa413a3a1cb670cca19647c5905706ea1d0a82bcf8b16ce199432c828906f61d0e54c83a906622bfa1c0cb670caa199433086590e863e2c832905707022bfc1d48a9906f60df41418291147a33fc2d8824116b10e0616390611a4e3e2c65b90650d5a1aa41c083cd153207bc82c83670506344a82bd065058e418435686a920ce2bfc1c0839307120f3454c8b65147a07bc19c8fb5203a08fc82b50699ee60d3a833d0651f162d9c33286590d520ea454c837b0522190a832cf8b16ce1ab433286590d520f241ba904f95fe227e1d48a988e873354669904f0e8633341648cd1061e3f723a1ccd311460b1c141829b189e03a48328ccf19a60bdc450889f16ce1d0c668504f85ee2284451889f16ce0b1c1608cd10592413c6668c4f050603a4667874384520aec39f873d0f9e1f8439a87431f1a0ea418e506181224182832c2310585418e1c883c8a0c30b0c160802f01aa3dfa366c6cd0e61417e01f8074a0bb0e0c66a505b86620f3282cc2b507863ed480e8c89059e33fa82bc34f0e9e1d7c3ee8f16a0ab0cc41e4505383de3ed2828c74f0ebe1f7434f504f85420a6c66982c919993e2e0fa8f8aa09b02443538109037a068a0e2c0f50389412e668860b19b53c9e7938c4ea0931aa432150478cc2196431885f30ba9411617982f51a21410e24b8d1ca07303cc8024f83818603247c14fc99f9201943808737017a188c139501da07240746435041807201c281fc7cf0e6940f60a78cb4a07703a40718c46a0730b4c1658cfca06f1c9c373c7cf0dcd40d6032901aa067182c68f503189323472817c063017a3f3c0aa502d8d4e13ac27785791a4140ae05e90298df61b3636687410639409e07880bca04b16f42e08d668da71d1436986e700e1408e39a86d30f7e189a810c0ed01d2314280fcf730d3940761648c82a03700ec03850199a3e17046b050178fc21bc280acccf2027170466c501180a602c2801d00320093f367e68734a01f08741e84feb80ca3faa806c1db035602f404e900b8df61f7c377500980aa02d2803c0e305a60c62802c08f009a02c2801c6ad0d5605b40b381d0a00300e436c807504da1b8c00a86cd0ece10827ffc495093235827fec7710dbb02f436e87048db31cc439c86cd0db21b8c3b78fc69ff71bfc05e4ff9817a1bec37f86cd0da61b8c3b58fc79f8e01d27fbc7cf0ed53fd616e82c09fe71ce43d3876e9fe301940338d1c9fdf09b47f6c22305893fae114826c9fd3041c7f3cfc90e6d3f961ec84ef084d3f8e01782c49fc33ed46744f8b81223e2a7efc5850ae93f7635486409fb702f437d86cd0e820c627ecc071000a053a7ebc09b062e3f5637887e10e853f4e7e780bc9f973f2c05e4fd18f9e1c427e7c7111f9b1f3c37f4fcb8e023f267a1814e8e8f1b643a34fc7801210827e2c60b19853f0e044808b19a1340e7e18d02838b023c0e28f829f870b246944fc18fbe1c327dfc063007a039c7dec0711f7702f47c3cf870dc51c7e3e0871e9a0b341462a842f1a113ee611b82c49f6f078c0a74fb583763e8a7d9c7df0e613ec61778faf84620b12797c46b0d4e11dc6b48d5d00ce122c1ea842b1f5635cc24e85750af215ec2758f2e9f5b1f7c3b34fab8916019c0f380bd0df61bfc36686d30f021dac2568555083d3ea638d87e10df93e9e39182089f4b081c05e8f870e453e8e35381a1812206827c2cf850356023c6494fa18d9a1b8c0384f9f84d63e7638987c10e6d3e6e0a780711f331c343ef86e28e0f1f843834f9786620f4279fc0951e7d3e5638a822904d63e4e36c87389f231ce405e86d90e053e2e3538f8a9f1f02447c54f8d845209aa7c5c10d03493e2618b80bd0e823e1e3ef86fa9f0b069c0d481ab1956324c7c1c05101613e0624b8d689e3b3c7434d4f7f8d4e3df604881a49ef70cc43214f7989ae1f963c9869f0dbf1b7c3ed46e18dc21f927bbc3310d8e190a052c0a509093dd61f284849ee71f4c3a6c7e30e993dc63e9869e9ecf19d47b347978f2e1b8637087d10d3d3dbe3668f6d8f0212ba7b5c4b709ad3da6342841909e53d9e1a0835a9ecb045c1a84f638cde1b0430086a49ec3193c1a84f5f8cf21a7a7aec2030afd3d6e25c85268ea31f9c3a84f598f1e1f8c3d44f5786720d427aac5430d751e463eb87908f1b1e343cec7e70f393d4e279878d1ea31f9c3cb43359ea219b2192c335064a036a7a8c02f006216727a7c30d057d3d363ea87d70f5516be33885ae9e9712dc26a4f49803a00c42044f478cea0e241cb83589e8b1db47a1c7c10e253d0606680d3006908d611982350cd93cfe24e84689e7b18ec321830b0942036a79dc54909013ce60f985709e6f122425847a38fbe1e8a79ac54909093cce06080cf04413cc606a82209e5f107c796c4ad1e571d9c794c7df0f013c9e637852318e115ce33a82590b6d15be2b980d70add3c96131824f00693c8e2a883a10d753c8618782c0857b08dc15e47b18fc61ec278fc5490d753c763e88f1b8fce1f9278cc67d0d3d3c5e33f869e9e2b131426380349e2708dc186827e9e231554787c4bb0a49) (ReplayFast.packedGroup 6 0x1aac32c86a90cc6022c6738d2d09de140c2c4857d11e533de11390a303de07dc7c58cf720fa339c35586590d52198c2c485031a5a15f42778b3699ef03ac0a590a303b2018467b8005029e0bf47e94fbf80c23ef267bc1d900c203ac7f244239902413464b4227a0fa052c85181ef03ee07640308cf51a62039c04582fd044e02f437d86ff0fbe1f3c391871121360eec6a782891a81089e0fb848b1ac5052e851886703de07dc0ec80d701aa033c06480610d4e0d8c67b8d2119ea41f40738d311a9e022c17e82831a1a00f41138fbf00e21b8c3ef87670d9642fc6b584691ac600cc1e983db04fe005c6ad85b9029610bc21150bf8922358a67bc86703de076406b80d5019201843538cf720a633948218cfd217a344483082c5058e00bc01981a308d2069c68f808d217e1f84378809b190a422468983bb21830bdc7c450bf8dfa1c9405e83a5040d42f64338cfd2086414c0ec806101163f9617e8fbc99fb00e401d8c85209a326a67bc48d19fa00f467b87670fbe1b8c83e81ef00c23f9467380e700e142961828d349fcb33dc3b587cf0dfe07bc0ec806100de022c17e90a5017a039c810828919d133f667b876b0f9e1bfc0f781d900c242f41418cfd19c6022c17e8fe4a17b33dc3b587cf0dfe41f40f781d91a52022c852c06105fa33b47f2c0e7017934161dd831c99ef0d8c85180d701aa033c06480610d4e3f9467b8d05045e0a0c13f8d4d050e16e42348d531a960f4c21a84209a0b035c064806100de1a9c68584691a120f4c1ed84ef1a0a107a67ed07d1a520a0c67e4cf7a14601847f2907d01ae03243538cf71a5234bc696829108d213bc69983d3214933de0458fe5214607bc0ec80d70192018435382fd1f7e33b4679829108d233dc67883d309de429621a841e9fcb41f48518189070207bc0ec808d1fca182c67383051a520a0c7df8cfc9fcb0d8c8518061214a42f42dc8fe51a120a0c6a550bd81ae0354067827f0c6208bc68750a5811a41f485181ef03b2035c06a90bd0c62023483e80610b723f9467890a51a5942f667c8d35214b0bf47df50a390ce06241c081ef03ee3e2c0ec8061196632bc662907d01ce427465a808b05fa02f437d86ff0fbe1f3c371876b214a0d8c85e8cc30c16428c66450bd81ae035406780c900c21a9c2348cc100660f4c1ed827f197a16e485dc42f084142967c581f7198a42744338cb320fa32d417e81ef195e039c0ec8061011602f438087c10eaa1bfc3e7876b0df61f7c37190a319921af41da83bb19760a2465b50a381ae035403086311fce16e46608cc7086a3f1a850c57d09653f9e06b80d50b9218c2433c1ef03ee3e2c0ec80d500c2428c7f38caf198a039c180909d10ce428405e86ff0f9e1cd47f6c0d501923e341358fed1969219e7c58fe7060207bc65780e72146199432c826706f6018435686a9079a32dc1dd886721493f9e0f7806f1fce42ec073902119d142ee85181d921730c047cd50b181aa03247c6826b1fda339a7cdc0611fb21e9c39c826b0022001c7cd4fe7a14607dc0ec80d5019201841808fe721623f643d387391f1a09ac7f68d309fb3018437587151fb13f9e18090a303de076406a806101ce037c640904d2112325c67381031fce3e32858c3012146076406b80d500c242c43e087010e6e09ac138800d0b7202f431890b789363e02858d0a31f16199432c826706f642c485590b715393f367e68270a16f196413381ef01ae035433086bd19f242d631890b38c6a1752858d0a31f16199432c826706f642b2857ccf70c6a33e2856c6a7152142ae394871303b2032403086a7029e054c08085550346069c10450a98f821d52853cce705b2338a84dc1d901920184353814f040e040484d50a386ce07bc7c580610d5a1aa465780e70602428c1e69099077621fc852cf8b03de32bc1dd81f7198a42740ec902aa1473e2c8518c7d007207dc662909d060207bc65780e703b2018406a90a11f793e867d086faa1473e2c0fb8cc5213a0c040f78caf01ce076403080d5214202f437d87df0dc6413480d8c94a143022c0438cb5213f422463e509d892e330284dc1a7034542661b38cb6a12f041c0f1808b06ce42560c6907521273f4438e509199fe349c7d7c0931f5d423e185863085b308c416c47658f9e1d92846c23105d5422e3ab8770a113023c16d82c0a10f40c431a8d24a017402c05e50858fc2420e37e80bc9f5302f47d4818c9e5302f42598f290df54206185863aa0a7039c06f8ce520a6321283fc1050206333c7c58cb2a0fb024c835507b8eb60ef216cc09305b20b0a83cc06101be41e264cc0390076326463d906d193d41e604d807320ef1b9c3795075820e053a839c555186941c603080e703ba081c0a78fd10e4d41be3c586f98eae1be2836c08f01ee0b84808475b8faa1d6a36ec6dd0f1541ae11b830d0589419e3d386d6a0cb331435e8cc8a0c7196433181710a05417605e8f879f0e01ca36fc6df0f25415e7a6857e8faf19e434e479f8fc61e7a3eac7d70fa91e3e38180bc8e871e6c3d787ea8cab1f8c3c74381870219543a19056a0b31aa43188fb98be6190a3a1cf8b20b21ab435386a90e86270457f83c9079a07bc0d28fb5005e0bac17782c5053a0c3c31e4743a0b21ab433286591382227c1bd837504ee3ee43a1489f913e2d9a82bc6550d5a)) (q (ReplayFast.packedGroup 6 0x18404480bd0dfe1f3c3b581fb04de1c043e087a50df61f7c37780d501921af42b185231a5e0b0484482c710ce323a2b1c1d90afa158a1d9c6a71a5e1af42918c2884df035c06a80c900c21a9c234803307a60f6c1628d2b1a2234b42e090ba83f71af43038b6682ef08440fd814b03b203540308cad19663314044826f213a05dc65a873119920c0c1d9870d01d2037c84f8cb68e6307ec0a58cad0422331406480d701aa05dc65a8cb305824274137808903b2018431885b901d61c3417a832b196d1c367c8826c82ef07ec1088cc5213a32cc137814b195a02240ec80d701aa018417d8177199218c42dc826d0e721e9c381862181d602f20bbc1fb19660bec1088cc5213a052c65686a702ee330c291860b0d7a30b20bbc26f029632b404481d901ae032403086a708d233041e983db0b8232f401f842f08421da43b587e10f9e1b3c37f8017017a04140738c95195e05dc65d43b58cc219642ec8b5e842307ec0fc8cb303e632bc32c80d701aa198410883bb196e0ed465d83bb196e09bc0a58cad01120c0407381d900c2188439c87a70e06123c05e4621860209b42de82a3198d08460fd81f9196609bc18080d701aa0184108826d0b7218c466483b38b823302137c0d50192088c11482c51969084603081fb03f232cc0f98caf01ce084418087310fbe1d04137831d213109be0fc81fb03e632bc073814b195a0224659830103b2018439c87a70e0602f439a87cf0ea61cfc37b80d701aa198432c826f196a08a41d982bb0c420ed685a8cc884df052c0fc8cad011207cc65780e701aa03241609089058e219c63e4211860207647f687350f9e1d4c1d841fb8cca19640a4826f042223cc1bd8a9d03f508560ec86a70e721cd43d387cf0e2a1d4c0aa83b50ab2157c369821515ad07ee1b3814902963e0c0fd870d029607ec6a78d4107862a1a54ec26f042223cc1b381490cca19641bd8ccd00c203a47f48a9d1f070d9c7c18ccc953b02241808a9d20622a627f4c30106ce33343868fe8999b0c040a581d901aa03246668f470e721cc439a87a70fbe1f3c38186eb0e821d4c1da86bd19c2411466980e9063941160a581d900c218d466f80eb091a10f405e800300e940ae181806101d240aa366c2f501ae035431885b90d9a09b2820c2c519cd1f263f187c90ca1404619582c09fd301840ec8fe9216123ce108826f0292052c332865906f6227c4798ccd1f064042818c1d901ae035481882710e721e9c38180bd0c42411c6b9503181ae0354818501186ce0c040ec80d701aa018454e90110f4e1ce413890318b7218743188d72a023018438a90749f070d9c1808f829fcb08a416382b69f0707cc0448cf103e6076403080eb091602f437f87cf0e6a42c2666ccdd03e6332a479c3670292052c2a981fb0e1b42b454e855704262a4a108c26f0292199432c866319ca07cc1bd8d210422347428184ef151e0ea459f46f58d4e42b41d48b4a842309bc67281f31a42410c06a814b199e02240ec80d70192018435382111a220b141608033058e11a468f85230da60cb468980e921811b4e3538af6842309bc67281f31a42052435386590cc608445818af70abe140c57a421184de339417e81f31a42410c10886d31a260f0c68b46d38296333c04481d90186032403080e91f120b1c16582c9190a404467d431780c23332137c1d90da609bc07390b884df1b4c0fe8149029607ec13780e703b203540308ccf020e41d447990710e2232140d381a90f9e326c3a98f83062e344417e83b08da707f40a4814b03f60d9c6678d170dea1c3218bc2c700c2422416e8d1319f60bdc01e86d3062d1c360a58ccf01ce0764030870c91e7052c66780e703b201840d5870d820e0224479818c84df09bc1b3870c80f33eec03c4fd981ce33f6030807891e71a9c38e871b0f9e1f84388872502a2082439bc4eb0af615ba386c26f03fa052c35686ab0752345c386817d03a11c360a58ccf12aa1bd60d4817d193509be073814b03b2018437a826f199e022483a870d0e261f7c3e086e30e021cdc05e88f319ef33ec666c03d00e123ce07380c30192018403880370072321483680b11a260b74822486780723f9239bc0d701aa198432c90311a4a18c41dd8d13210e1752137c0e70296076467b873719a609bc66682d911e63342137c0e70296076406b80d500c208947cd8fd906061e9c670873904dd1cde0ec8cf710ce039c03090750e1a1f7c37187372082322267bc0e705ea3e6a39bc06103b241d438987c10e6e1c343ef86e301ce035c06a8cf71f3601c41818007007a33f4137c26f20a716e43184fe58356026a67ecd3505b2343a67bc1d901ce23ce17d8f9a8deb1bd435686ab03fa052c0e9886780c2076443390750e1a1f7c37187130f821cdc07381d901ae03540308f9b00e20bd417d8303000e00f4848826f211216e43188d3490cf039c0a581d901aa3e6c17a82fb19a6422466846f58296069c0ec8061199e02240839094844f10cc82f414b83b2035c06a80c90d4e199432c8f8b03ee07bc43390a30296089c1bd90531a42339467e90bd1a22418416282c7005e00cc0d18469034e347c04688f3077642b468990ab21121f0464286f5013523ce67e9053040e41c4394907f0f82326c37a904d01363212113d0a303de07dc7c5907d044e23cc2468cf691e7) (ReplayFast.packedGroup 6 0x416c82f8095093e009c234507180d6052c35586a720be0bf48388095093e1194234904581b60f6c8228484a0e3148c0f3808900c203ac24680bd0df61bfc3ef87cf0f021dac838907f8c6216e46b09075891a03ac03084330966155421250718112148c07581e700c2123405e86fd0fc21cf438d86fb0fbe1e0437180cd018e3584219826f056e2c9c0c69065800a01ca137c06104dd2c9e0d386ab058e2c9c05880b700aa11f2593c48d0d5612046478099164e155c256505f8a46079c044905b208641068208d2ca0b712348188d60a08b03dc82c504381260c3c16280330d4e127c2345041892e148c044814b0d561a9c820903180c234bc049906b061e03ac8185041812a127c232846908d600cc1e983db090a41047d5c08901d610cc7d5504185e20bdc06d82c501ee349a818c2c50866347c11883011a163e1e05e803d1f0d052e075814aa05335cc2778cc88e0b198c32c85030d4e32d46988d3509de1af46094211801201ca0bbc7050179052e0a58211205205da65ec60b171632f2815ccc50a46330a814c2891a95404e17e907d1a593ffe2478d688da31f3c3684ff9891a358a7f6cfc30d4e2d2c0c9810720c93fa606b80c301921aac35380b1016e008402a846908f9052e0bb821102963f9e354828d0c753e0e23584ac9f0301840a8403780c200dc03a4d6d8702412c67045638c1611621d7c2fd2149052e24580d701aa18c42dc81771fce052c83e8fc303b2032403086a7075e34cc17e8433017a3ca437f84af0f9e11ac3b5846508420f646b643af81ae035431885b9029605dc83e8fc303b2032403086a7086a3ca47c08563075e109421084ef07a60f642348cc303e233ca1d7cfc303b2035c06486a70ed61db43e787c10dfe1c4c05e82fd19ce33440f884af196a11ac08384ef08ca055469783af0a462d2a2b1c0610192035c0ec817720fa052c7e180d50c6216e421a8f291f0607cc2b18d309f073e0403080c901ae07640bb907d02963f0c06a86310b7210d47948ce70ac70bf425980bd0af61c1484585629f03018406480d703b205dc83e814b1f86035431885b9086a3ca43538f81096615ec2b1876b0eda1f3c3e086ff0e2602f417e8cd11a6207e42b78cb509d6041c0a8456380c21a9c212842109d60f642b785629f03018406480d703b205dc83e814b1f86035431885b9086a4284794c6a70f0a1e2c3e787570ed61c1421080bd07a60f6417e84691a5d337e2be8f28999b1b9c3c24cbd8572186422a4b8b85fa004c00a819308a20aea56bc4350e7f01847fc456381ae032403086a71ad611a46b183d307b6158a398c4ef205d08461088fdc8dbb3ffc6b484911add08460bb86a904211b3637d80bc84df001c03a42119fce190a0bbc14b03b20184108817703e21cc43668ccf19ca3484821808901ce02f437d87df0e8209bc6828d1284df05dc0f886cd19ca039c0a58ccf01121cc40ec80610422348482180bd0df61f7c3c0826f0c6a348c2be843d09651b3606a826f02ee07c410880c900c21b7467a80e70e7e35041dd86cd044608a41628d308dbb1cc406b80d504de18c42dc817703e2052c0ec80c900c21a9c36e8ccb01ce123454e82c50066088c234870d011a336a54ecfc319a208a438646dd8e62035c06a826f0c6216e40bb81f103b2018404486dd0ea603ac386849719e11d4e06a80c9044608a482046dd81ae035413786310cc2196436e85db0ba91b7607380890e6209bc0ec80610e7e1d4c36e88c7817a0eec814475381aa032424b8d3d07761b341118229058a34b236ec14b04de2a74044817703e2186c463873103b2018436e8752953b334c479c63519bd231e8578ce88ea709bc39f8d3d0afa10cc259473f81ae035431886610cb242ca398c30101aa032417e82f71a224044689426f84de126e18283011a4909be075817703e208440a581d901ae035406480610d5a1a9c354826f1a4a338467c8d731f02022405e86ff0f9e1cd424d8d35058a00cc11184691ade148c13583630dea416c369449b8296338404481d900c23e0405e86fd0fc21cf438d80d7018603243538229056e0b1c7c2818d0322004c2918d6f08ca11a46b4846b07b635742178faa84df03ac108826f1a42126c24c8d628937126c69882290296337404481d901ae032403086a7017a1bf437f87e10f9e1cf43b582bb0c1635ac2348d6307a60f6c2e08563a176356a24dc14b19ba02240ec80d701aa032403086a7058a00cc11184691ad6125438685c11ac509be075817703e2076403086ad0d4e1aa424d8563079a07ec3988089017a1bfc3e7876b04de1cfc6728d1f1a261af43a9473f8e7e1aa435681f1079a035406486a70446089416290910d7a339c69787538776148c5c5473f893607640308089017a1bfc3e787350d521ab40f883cd04d60d8c35e873f0ea633cc29186f490cf0b1c18c473f8d7a1d4c1dd873f0de91d4e044849b0d4e2e2c815873f8a4634fa398c6a90d5a05dc0f883cd0936052c0ec8ccf1996334c35e83bb118e40aa2b1c49b01d6052c0ec80d70192018435385630702333c3988fc3209602f423486ff202a33641e983db0f9e335c3b590ba8e63052c0ec80d5019201841629089044631fc04390130e19158e24d80eb02ee07c40ec8061011202f437d87df0dc607ec2b18317214d158e24d80eb03b2))) (q (q (ReplayFast.packedGroup 6 0x112e0448061017a1bfc3e7876b02961a9c1ec844b1906036467bc57909d6418a641c0930df61f7c3718061058a08c467b444b87b2024c03080bd0dfe1f3c3b5814b0d4e170421384eb0af2036416282230e19062e049808900c202f418382d91e5e0b0416282c70446062c6b086fd0fc21b3c37d87df0dde02240308d09191a00f4225418b8112018405e86fd0fc21b3c37d87df0dde320c01e8fc71a3e32141ec818a9f8f01847e34c838dfa1f8436786fb0fbe1bbc04480611a16320c1ec80390317062c04d4d0f860a02240f28061017a1bfc3e7876b1a5e344469685c120b5324e0658d331ade122469a809320d6126c0f2808900c202f437d86ff0fbe1f3c371876b1ad20f64219809302960184353841f00ea13ac01c803d0af2324c68780d91fe934ce0f2808902961a9c25085750af6421c83e83110c6234b484885c920fe34cc3b38435212b1f7c3c084b2a10f41148449091210d3e6e1b38f9aa123122c2448d60a1130bdc1808d12a10f12840f2808900c202f437f87cf0ed61cd483f8fef9a5a3fbc18790529fdf018468e8d2d01260c3c7f7507f8d4e052c250857909d6018481883d920c710cc20f5045894218a63308659061642d20f3c10706ce40ba065c0cb03ce1cfc3144fe784523f1e2e0870c8e7f03ac04481e51fba41146b98d6309320bfc03080bd0df61f7c37186ff0f9e1dac7f38d731ac612640308d210b823f1a314c0cb03ce35cc3148d63093202540448d3120d6348418185c101d60794822873f1ac541162198d628c5303ac31450098b762d7a7d5cd211ae6198432c8d630bb23e0e2e08b5e9e5f0c1c844462983ce35ac06581e71ae61254044806103ca0c1405e86fd0fc21c6c39e87790c5241f465e8d308c53032c0f38d73092a02240f28061060a02f437e87e10e7a34843148d310c1608a415d462983ce032c6b98495011207940308305017a18a46a08093060a3f6c16382c304620b54686462981261bf43f086cf0df61f7c37781e701120184183908905820b1464882c7044600e4225cfa10136112c0c5c18b002d079e065862903cd07ee219809500c21a9c0fd4d4b817a1bec3ef87810dfe1f3c3b580950d4e10cc25984af0aaa11ac20f83d308cd350e14685ce8c533f9c7ee41fba0be10941e985551f06119a0f3c0cb03f618a40f3808905fa350c07586a90c8242dc03080bd0df61f7c3c08d4a9aab0f6c07b84849a971af432c86610bb22d8c85b86a90c7635541518d4a9aab170421984b3214215546729063167d350e0758d2504520bf432c86a70cc2176404a90b700c202f437d86fd0dfe1f7c3f087cf0dc61e0439e876b056e35546a1822705960f6c649847708cd35566b490b71aaa01842198f2e9aab2d8c2df8d7505463552797c0950d4e157c2ab841f095a0f4c23584668c5318a4797830701963f72113c0611ad2089c6ae4f2f83f60254353862901b211a41e9846508d60bc47d58d2c8c53032c075862920fa34b483e90b70112079c03083af017a1c0c3d387c31a6a1af4354862b0b7634cc14686409ab7184425746298196126c35381fb012a42dc0f3808900c21aa405e86fb0fbe1bbc3148d5b05820b14163803308ce11ac32090891e5e3e8601c809e9e5f321464684330b821cfa6adc6bd019642dc04481e70936018405e87030f4e1f0c6968d110b8218aa314c0950112052c3538d3505820b1416380330462119c687846b1e5e00f404f8c92857335bc33086591ab507ee0658523057218a40fd4d5b8bb240645b14629a16e02240f380eb00c20bc405e87030f4e1f0c6b783071a7e1af431486131fb50ae629180eb019635bc85b81e70112052c03082b91ab634bc17f80bd0dfa1f8439e8fa100da35bc35486bd115a036c80480fd0c81402635586a90b1233cc2be8b549f43347c11482ff01123cae82282b69ab70184049906b058a347c111830320321c3215cc52301d6032c15c81fb9a5e148c0fd8d6e8573033406585231ade42dc0f3808900c241ac1628d1f04620c0c68580bd007a3e82065c6a701960ae404a849f08ca11a46b1846b07a60f6c6ad803f085e022403080eb09163cac17881e520b93cae24580eb0c6216e42578f2b20bd0ae60658d6b01120184075848905720bc4185830f1a8234c40f282cd1fb50ae606582b9201234c40f280cb20e235aa82dc48900c20f6482d50718c6216e424480eb0112018417e80bd0dfa1bfc3f087cf0e361cf43b58b8b1ac6417e030905b88661082804c63102961aa404982c1058a009406d832f1f710ae60658d6b0196358c21980c7019a1224075808900c207947c38d3105fa02f437d86fd0fbe1f843c0873d095e11ac226846d08de0ae46ad8c91058e40227c3c06120d60b14690823106023e1c686504181d2037c6444b27859a0ada065cb2706220c2c17880d90196148c0f380890d4e410482d846508d211ac1e983db03ce022403080eb091a3eac05e8d590df610e47b7505b80c234fc68f80eb091a08a405e86fb0dfa1f7c3f087410e7a0c64822c61305754106593830f01a2079c8204b2782961aac3538b27012a127c2328469004e4112593d05b05fa41c429181e701120184815810701d6123405e86fb0dfa1bfc3ef87e10f9e1b8c3c0871b0e7a1dac0c6907f01d603340638d61086609bc59382b6a0b7148c0f380890d4e) (ReplayFast.packedGroup 6 0x22403080bd0dfa1f8438d86fb0fbe1b8c2198b8a9f9b05a483e80cb0d4e127c0f28fcd08af34b422b8d609f9b02240309065017a0bf40b4907d1f9a34a2832cfcd0866128437d87df0f0212cc6a78fff88663fd606586a720d615645a54fcd851205a27e3c2fd19cd324e37f87cf0ed61bf43f0871b1fea417a3b4cfcd01791be617d8f8c88af18245a342bb8ed205be3f0877882d305a4243848b091e18a46b4416982d205bc314849b0d4e052c2bc84eb0c5202240f28061017a1bfc3e7876b044e0aec68e441b812a1192113c06108661be20b7c1e502d2032c04480610942127424d80bd0df61bf437f87df0fc21f3c3c087790ed605bc68e8d1f1a4a0f647e3822682df02240f28061017a1bf43f087790e7a1bec3ef86ef093a036406680cb192610cc65e8d6102de115c229860b0012106a649c08903ca018405e86fd0fc21c6c37d87df0dc62e2e0658ffe82d32e2c0b480cb0c52324a7ffd06503253fb603080bd0df61f7c3718075000e1c327f2c0930582357619780da971705a406580611716032c649c6a71ac635a4646c6bd16952e2e0f2848701b20334044849f1ac2347418080bd0df61bf43ef87e10dde1c6c39e877902de114c0048b8b083734b479782c1191a0b1c04f416f8602031c066808908d611b42378d59191a3cbc02a8d2d1fca02d20b4c1690c52126c219848b019602240c4814b00c21a9c332865903ca02f437e86ff0fc21f3c38d876b0df213ac64980fd0836025423480270062036c1838fed02c605bc1b9441b8dfe1f3c3b586fd0fc21de432c86610bb2122c06580890836417c6ae90190b82114c7e3c56308de3e1e6888f2f1909357637f87cf0ed6122c06586590cc2176420d905f0dfa1f843bc843301121a9c6b78d2508a616fc2368d75161211046ae441b8d4e0f6420d8d6b1ade326e35e8c28992718a437f87cf0ed61bec3ef87810dc6324c5eb4c9988d612ba649c4330916324c82f85c11a4242846724bd78d521aac2c480cb0d4e35cc67c87718afa2d0237cc41f084a0f4c1ec8d5b203235ba0b4c43309160c4c044806103ca1be424d80bd0df61bf437f87df0fc21f3c371871b0ed61dc42758bd702d2059403980090076417c65585c1193505a606980cb0312052c03086ad0d56199432c8fff02c60dcc0b4807303a200f464c4bd78112079403080bd0dfa1f8438d80d9019a032c0c48fed20523e1c16284ef04463f1c65947718dfe1f3c3b586fb0fbe1b8c219848b0423018410846f983ca122c044806117ae1be43b880bd06023484277817119651dc637c8bd709161bf437f87e10f9e1c6c3b58ff520be18d40b88cc68df3127c0f280d9019a10cc245808900c241ac05e82fd060240c468883d91e5e0b0420f8c85058e1dc423786f91f4141ae03086fd0dfe1f843e7871b0ed63fd420f4bd7893e079424580cb0112018435586a70d52162483580bd05fa0c048188d211a223394797857d090232142378bd6a0d710cc24580cb0296018437e86ff0fc21f3c38d876b1fea107c82f84eb0c6a418c663ccc70b7e34842778cb2998f35c42778cc6a0c7034c33286591ffe058c0ba83729fff0794044810103253fd60f280cb01123cb600981929e5702f47e781508e6f1aa439b4d67817a1bec37f87df0f9e1b8c3b582118422107a3b3c311091618c42dc87669ab71a9c699c09508d11d9e21290950ecd346630e8b20819703ac0654c8386ce1cee3058a9884df01b418480da83171c6c39e87791905032e065814b0d4e062c17e826f093a15d468c8d330e763424354848f0e6e35a239dc0950d4e032c24e846907b635640448d1d045200fc030843900ea1b8c3ef873b1e5534ce2458d198d4e032c0a5826f093a15d42bd809508d20f6c1e9846508d6062c17e81e50112018405e86fb0dfe1f7c3e787810ed6089c6ac8d0f887212b2684c0950d4e11a41ed802708ca0c2406d80f71e690aee0f38501198109be137848b1ac21224137c18b05fa07940448061017a1bf43f0871b0e7a1de413782bb1906358215dc26f03160bf404481e500c202f437d87df0f02032c65e8d690b920aec6b045c98d4e052c2ba857b062218c467b85c9209133de31a84b3087a359a15dc6a70196052c65e85750af6062c17e808903ca018405e86fd0fc21cf437d87df0f02347411482bb089a3cda0f3c1e50112079a65ec4a11ad109be0c582fd0112079403080bd0dfa1f8439e86fb0fbe1e04371843304de356c15d4c9380c20842641c2fd03ca022465e4737862218c42e48642844f01843538433083e1cdc256418b83ca032c044818b044e320c821848b1ffd320e2458d2c88970eec4ab42278d4e052c24e857909d6025423483db07a600cc030844b20d6410c162849b060e02f437d86ff0fbe1f3c371876b044e320c030841f084e10bc2e08d1888971a9c0a5849d0aea15ec04a846907b60f4c232846b1a5a34ac225842f1e59062e0658d330dba324c18281e50196022403080bd0df61bfc3ef87cf0f021dac0c5907d1a5e34b403086a707b210cc2598737083d112e0a580610d4e33da0c5cc93060a07940658d0f0316112c0f28089060a018405e8c8381261bec3ef87410dc634f464182c7058608c418b8d0899070c1418c444b860a02240f28061017a1bfc3e787350df61f7c371844b1a3e4064136800700e1)) (q (ReplayFast.packedGroup 6 0x1764075848701b203340308b091ade347c6848cc30452022c59a41fb9f16199432c837b01b20334353814b034a00bc16283af020200c421980eb090e00dc0308bb70946119c2358c9303f61c140458b26992700dc5db86590cc217641d780611ae634c46908cc5011617041148b3586ce3f2457441fb875e03ac03081fb11e6022c6a548f39a6a170468841fb8cb219842ec83af01d6018446e808b03f5237669a8d11196a1af41b38ae88c0f00dc1c08ce111ba41f43038cd091bb00dc6708305086603ac24383810d4e198432c85d9199e1704479904b093a337446e8c9a91e700dc0308f2f200231fa46ec03719c2333c2e086590cc2176418280eb090e01845db84a319ba1af448c81fb817a1bec37f87df0f9e1e043b581fa8ecf23cc3b3803711ba2cd431448dd8d561a9c048808f012a31fc24088dd19b52cd60a5833304dd23ce479803709422edc24380cd01d60c2c0308cf701160bf405e86fb0fbe1b8c7b748f3806e128424f87670d4e196433188f319b635ac7c58cc30a0613bc59a48f391e641f401b84a1176e121c06980cd01d60c2c0a580610d4e324c7c581a5005e040469585b920b62c243b682fd0f8234c465a871320c934ae332865904fe0a241ba4c9391e641f401b84a1176e121c06380cd01d6334417e8b8b08d611b42378cd718fe015419580b491e700dc2508bb7093e121c06680eb0616052c35388f31a3e342466d8d6b0602022c69548f3806e12845db8487019a0c2c0a586a711e63e2c0d2802f058a324c663c2fd06023442649c3d9011a10cc0758061161202f437f87cf0c6a1dac663841e91e700dc2508bb7090e03ac6678301161216fc4794bd781223e8c0d2802302123ca406d476781d63cb401b814b0d5a1aac353876717ae33640488fa3034a09bc0848f2897af03ac79686288ecf0c2c0758f2d0c6216e45eb82fd011600dc03086a7091610cc3148767176e02f464986fb0dfe1f7c3e787810ed641d42578cdd1ad611ac04884649e5b00dc2508bb7093e121c0668bd705fa022c03080bd0df61bfc3ef87cf0dc61c447968f6f806e052c03086a719b20694084901b194d3cb601b814b00c21a9c6498cdb1ad63e2c0d28cc3020241926b8c03709422edc24f8487019a052c3538c9319b635ac68f8d2b9f16069466181010e630d9c3984bd7861600dc0a586ad0d561a9c0758d2b20fa33445eb80911f4606940848d7104de3ca607b80fd03ad35c601b8cd11f1632d43538091029606940848c9d00760e04030849f094234246988cf708a210cc2778073083e35667d686e29a5718a4075830b006e033424f84a11a5633dc6848bb70602121c6494cf7806e052c3538cd919ee34b2695c03702961a9c6678cf71a21342601b814b0d4e336c6978cf79fc60692649c037070211345c54bb783d207b46628f8b19b92e2e046843300c22c9e05e8f6f0df52c26030808d1ffa416a01bc0eb006d1de619180da8da71bd436945c987761b4a0b4d0432121032e8198d2480e30184038403782d21aa401b86430916122424380cb0d4e358404a846907b6356421c85c888af0d9c548403782d21aa4320803702d2032c353877920fa1cdc24f84568ef3079401b87790196022403082f7017a1bf43f0871b0e7a2c240c98011164d2c260448061006e1de417b80bd0dfe1f3c39a8fef0196022403080cd01b2079468e8301017a1bec37f87df0f9e1d0439a8fdb063a0b1c37a82c106c63e34696477982d234f201bc1690d5200dc32044598d7a1704614403782d200dc39b81e502d242245c5403782d21aa432081e5093e128406380cd0866032c044806108b20bf405e86fb0dfa1f7c3f086e30f021c6c01b84b3095e11ac7ff8d6b08de32440c881a70165116624f84a108b241f421981690196022403086a70d5234c46938d2f05ee0f6405e86fb0dfa41ac3ef87e10f021de4229864308da12cc695855908822eda22cc1690d5219040f284a10866032c04486a708b234841808fed0b7e35c42e4c6031611116624f85c902d2032c0448061211240c405e83d90dfa1f843bc84590c22114a2e4c4330112018417e80bd0df61f7c3c08ff5096505a60a581690b922f5e24386a7091612247fc85751a12358239fc0bd02de1bf22e4c1e51f9a05a404480610e7e404c05e86fb0fbe1e045eb85c920fa032c0a586a71ac615d46b48d091a5a2d1c646c60b1ac117262e48d6297af022403081690e7e404c05e86fb0fbe1e045eb8fcd02d20c2403680cb02961a9c67b857d1e5233c239fcfcd02d241f404480610866323464983af017a1bfc3e7876b0dfa1f8438d816920fa032c044814b00c21a9c39f857909d63cb420f473f8e7e34c2649c43302d20c2483e863519261d9e219814b00c21a9c2bc857509d615ec3b34c93819601bc3538d3120e242546b54c8d99262f5e7e68169061201b4065814b0d4e3ca42a980cb0d4e32345eb48dd88de2372649c16906123f3431885b920fa01b4065814b0d4e324c794c0fd1126036a649c5530866032c04480610d561aa42c48f291f8e324c05e509591262c24232846907de111a794c6a70afa428447c8f288ac70f642b150878d4e2d2c5a085591669419627781509f9b05a483e8fcd20ca032c3538d6920fe34b45a3860b1ac612746b0507f8d4e3232832c1e502d241f47e683af1717) (ReplayFast.packedGroup 6 0x31347938456829708740a58d6d02ce11a2310c2a50c7511a623486590cc2176407d806b0c42347c6b08d6f0b8222743bc46218d4e062c28085788317062c3058b670d7a3eaa0c5c6590cc217646b48d730a460a94310416782960874234816d043a052c2438cc71f863fc40b38d1f1ac2181c7f38d6e82cf052c7e1821d08d2331c32c86610bb23fc424381670c16062c5af87e10dfa02f40778ce50b8233c20b3c487018e349467c822901de02f437e87e10e361cf415b82c71f0a0634082816719551c2e077908503151886353907f168a34942df8d7488d300dc330865918b231bc63b860b0bb23e0c635414b82e218a466384690295181e0778cf288d305cc1d9c03701de314210ec03718ba0a8469441939a6a198432c8d2d0bb223cc1d9414b9fe212842438fc3006e02f40a5833103260874113cc4f0542335210ec4a106c600dc3698f27054235340fdc5231a9d064e2438ff1017a1bfc3e78735019a0c2c0c98f47199d064e2438ff1017a1bfc3e787350942199432c819306e63e3468f8d210a461b4a0c9c4871fe202f437f87cf0e6a1bf43f0871b094200dc0c982a104d631620c9c0110452064c68f85231a41052e38087c10f4a1bf43f0871b090e34bc6688d3119ce148c2be856109d6418a065c7c10e1501d62508736806f07ec10e80371fba127c39b40378d4e087401b814b00ea2edc24e85790a02181a03ac1fb211200dc03a8d3d19b234740748f8b0c4101d60fd821d211201d435380950296089c0d28031019611a2113d08900ea00dc0308ce119a6333c80a849901d22a741138d5b07b6335c2178fed0db200341364227806e338424c9015044e333a03ac0370296018424f90431ab600c41ed8f7f19ae334c66c8fc3007e10bc07480750dc61f7c37d848b01791c161dd8206875f0ebc664421d843a07ec7ee42278126018406c82c5044609b421986d8843b07ec10e8737044d0c763018642844f07ec10e8227166a3e2c18e90891a3a181c310cf9b198109be66886090701089e10e81fb0e6e08741138f8b0c0e07ec18e9089208e0c3c1378d1f1f36330a303c03702961a9c0f481df176e3f7c657431d8296039c0748fe1208109be1ec8491011a42243538091029606940808f8b00c202f437d86fd0dfe1f7c3f087cf0dc61b3c388873504de0c74659902d02a10c7635380910296069408481011f1601841148017007632541b38f8c84df1a9c048814b034a042464e90351a21089e10e81fb006e336c39b81fb006e334c0a586ad0d4e199432c86a9199e089c2bc85750a0214242c28cad06f60f34665836708660eec54f4227806e333c823830f19a208a4248808d05ee03a41c080610d4e2edc05e86fb0dfe1f7c3e787410f021cd418e826b075210cc257844d169508760fd80370296018435380cd01b2121c25080eb176e089c0d2802f02120b14232821d1ac2329c046803b1f7908760fd80d9019a1a9c0a58227034a00bc162846502123e2c01b84a1176e034c10e826f0b72181a232c2fd05ee349a137c6650cb21aa413f864305220dd210ec0d9019a1a9c0a581fb044e069401782c5021204047c5803709422edc075848700c2422464d808b017a1bec3ef86e3043a347c81a8ca8843b121c0fd9089006e12845db80eb01b20334353814b044e069401782c51f16040464d808b0cca19641bd86630a063e8c35686a91ae22e2c369846f079a3ed410e90871921089e01b84a1176e03ac243806119a6336c66e8cd905ee023421983d9017a1bfc3e7876b083e13bc656817519a907ee3b3814b0d561a9c0fd822720fa0c245eb8cbd012a11942348d5504dd089e0fd803702961a9c1138621012a11a466c8031034918861138767093607ec01b838102961a9c59a80911f1606945eb8101060e1c146468f8b1a5e32d40f486208e0b01846648d351a4a07a41b38f950e0918863538091029606940808f8b006e0e04030808d092a182c6888cb506ce053c38987c10e0202f407380df19ce3ed4643422783f61a9c0a58227094715e42858574844f19643b386610bb2126c0fd8037029601843538bb7044e0254234803107a60f6c7bf8cd719c2337480a842f09321af421089190ed61f3c37f8620844f1d9c36e8037176e126c0fd83810296018435386650cb203ac58480911f1606945eb837b02020c1c2518c93011602f437f87cf0ed61c44113870509de3f12584c0eb0dba00dc6708ccf19b617045844bd78d5a1aac3538bd6997b00dc6b648dd811640ba251c6590cc2176469888f311b907ee06c80d3019a1d9c0a586a70cc219642518cbd166a3e2c0d2802f03f532f601b84a3197a2edc3b3849b1a1132f606c80cd006e0e0465e849d191a33da684c0eb090e0364066814b00c21a9c59a8f8b034a00bc08082c51a5a3474660808b06ce3f2a382c06119921c146924c9b890e036406680611a12344465a808d06ce02f47e7903c966b00dc66c4607886603ac24380d9019a01845848d091952022c01d905c894719643b386071f16032c06986a7019a052c0d2802f0cc203640fdcd431a55032e06c80cd0d4e052c0d2802f058a04047c580370702199432c837b03f6127406581e91992330c1d7c60b1969032e1d780eb090e00dc1c08061094623cc04580bd0dfe1f3c38880cb00c21704664870586ce053a251c6590cc2)))) (q (q (q (ReplayFast.packedGroup 6 0x24c790422785923f6a10ac30f0c61064e16489ba83230194136416981261ab47d882c081331aa40a58641029600dc04c8169209231bc1538d4c8133052c04c8093061e0b140c982232112199432c80d703e218c41bd85b9030207cc0f8803718b23c9c6388c4d00ca1bd4136810706ce08520b4c6ad02960264049830f05820b1411882ef032603d4012908903ca02240b480db09423fc48248191061e024c16082c703f703c47ed4191806e31840c88d4083270264187809305820b1c0a5908903ca02240c98d1f1a7e33cc03283bb01da05a47c4419382960264187819301ae41620c9c6ad01260c3c16082c504620bbc01282c721120794044803702d2064c25080db01e6089c6304193a11207940448193044e3fc404481e5211207ec37d87df0e821aa432182b50323148c1538190856b33d40768d04844f00dc62c8c51204201941dd8f8883271aac35386a919d2350429185890ee1026604c80d701aa18c4354814b1f7102660a58099032600dc0c08c6e843b03c424680bc832734fc35686a70d520f3467983bb03261a9c57b8b031ad6157c2ab8af50a162be20b3c701017902660a58167030202640a58d130d5a1a9c35483cd19ca0eec57b85230326348204cc14b02ce060404c41c58912409a0c8c6ad0cca1964354837307921b4a04cc14b02ce422435686a70d520f3404c819103271284251419181e601940f28089032608a40fd86fd0fc21c6c39e82b7058e40140e281a703220634083902a83f7122405e80f101de33a20e2c0f32005064e35486ab0b121a9c6938ce71a620eec291857d170d026635486ad02960f3435586a70cca196424081d3013212842bc850106f607ea04cc6ad05d61aac35386a90b120874291894b16362d0457b89bb0132080c6404167a1120794044803718b23174630806501e2122411480bd0dfa1c043f087c10e361cf43aa82b7058e0b2c1648c4718aa023c0298167038a03d462480b1020a069c0c6416783ca00dc3538c5103260eec250857907620d9c2808c4c8297052c06480d502ce089c8088d6c844f333c180806519b602340ec80d701aa032431885b90912089c79782c518fe088c15a422799b6122406a80d70c6216e466781d9057203940778c7f1996083c11342b98602019454e42b581ca1c32137c065212d089e1958fe883f71ab4355848103a6062c113836719ca07ec6424227995e07ec63e421d992233d40fdc1ab08de251a0c9c6a90d56162401b86a71e4e31c43b88c5083171a9c54c8a91089a2a2a0b3c6590296035c31486610bb219940b38d1f1ade406413780d70c5235bc0fc8d6b0d7a0ae20b3c14b01ae18a424d86590cc2176436e8ff10112076406a80c90d5a1aac33281fb06f6059c0f9819303160ad416c8f2f05820b140e982c7044608741138d1d196633947c38cfb07b2041c0d5804301c2005c368809a844f0d9c6608caf18fa1704070870c843b00dc54b821d1a3a31642dd82a51a45087654b821d054a409210ec03718d6311c62885c1035625020c5c6590cc217640c58227054a0ebc68e8d111a46182c80441938cb219842ec803718ee34946648d69054a0d9c6ba85bf152d059e332865903f60dec0a580d70c520354064816708b2064c152821d058107ee32c814b01ae18a435686650d5207c40fc845905420dcc1e581fb0da509be1bd84691985089e39d8456831700dc0c58c5c8327064c698414b829600dc113414b81120ed40a58093060e0b041638f2f05b21aa40f28621006e31bc01b8c77092a3164032870a843b09bc10e876684df196433085d90d4e09bc6928d1d1a42348c29185bb15b109be33186590a061a9c1378ad9159640948148d6884df148c6b9902504dd116632c86610bb200dc3538c5918ee31ac793845918e10ed60a58f2f006e1aac33286590cc6120438984a1076a337466c8cdb189e333c63f817308de0dec656850306ce13bc55b471381260c1c16280251fc90ed604483b50296024c18382c1058e3cbc16c8ff1208a424438981730e62347c6618d61191e35ac1808367020e13bc072902e8e63411432c866506f63fc40448f2f01260c1c162822305820b1c16c8731020e1cdc2918767864e1b4a39bcd631a1a32441ec804308de039404f80170da31b4437947318d561204353902b18fa11bc58d4713806e31bc385c03718b231546238301008611bc0728607a016027a0a5c14b076a07946b643b583ca41145db421d8a4640ac1b38d208297196410e86610bb219940a5837b076a347c6618d6f203211a61b38a96876b11a410e8d6d0cca19640a5837b198e3f0c1da43c392660ea44a243b583160ed430386590cc217641d78d250c16227c68b83c315fd0ebe1b38cc119920ebc7c143b583161b747f88607076a34943858ce4876b0d9c6608cc9075e17041da46078cb219842ec8a99152e182c6928d690b7e0a946ba418b806e31646268c8318ed059e0c5816688d30874332865902960dec6978d11196a0d9c22bcd350cc2196469685d911e609be3028ae4843b08741378cda843b052c332865906f6331c7e1904502ce411431481810cc6196428184871fe21aac354858908ae40ac10e81071a3e35846b586070e61115e3538a91210e34841b38cc4843b121c291902b1a4233d4083836701de3f2a0b3c6650cb20dec01b86a718b2) (ReplayFast.packedGroup 6 0x1032394c6e719f91c8637380708e373e64038471987be0f743364711891e12ba1bcc0e300860b4c388437186e2197c1bc47139fe610820d2c0f103491c460438fd68c0f021c303470d80ca1c32385c0650ed11c26070900c8db3019c36c470381d6343a380c48d21411bfe17b8d048ac702342b141e78602079a37ec08720f10ae60ee82b88df707747c046f98916417a37ac0871f4101de030807680e70184039418d81120632135c06504d5027e043809e831f02240c7442180ce108204dc087013511560468454883f019c20f442780ce109a212c067084909ce032827284e30194138415580c605520a8c06302a1054e0318152829f018c0a74453811a114a04ec0870139028604380a08de31f8c39046dd8f9e1eda36dc7cf0e111b363ef86cc8a6b1f7c29a46d78fbe1ef236ac7df0eed1b4e3af875c8da31d7c3a746cf8f5e1eb2365c7af0f351aae3d787928d4b1ebc3ba46638f8a1ed2328c7c50ee514ee3f3853a8c531f9c3d946218eae1e2a304c7a70f8517263d387b88b6f1f0439445378fc214da2dac7e10ec516ce3f0872e8b631f34328453d8f96194229dc7c70ca1005e36d80168a731b5400b45378d9e005a29ac6cb002d13a603286f88947041c0318fb6859f076c167449b81263d3a230c09508c102e604780b8816b023c05a44698ce216c21aec67506b90d7e33a835e88c702542314467812a119a13fc06d04fd0b1604982c4857f024c15f42bd81260af2161c09305851196353853688af1a9c29c44518d4e14ea227c6a70a69058e03581628167023c05940b1811e02c205bc08f016d108e33885b6879f19c42d943c98ce216d21e3c67309d10d6e33a835a86c319d41b043598cea0d621dac66f0d49067e048819e833b02440ce41a38122068a1d9c6a70a790ec60368f12875f00dc6384381806e312218dc727040d0b3e0448105035206320e7c0e9206907360e786b903990ad615a81ab035238da15ace4f035a39aa10ec2f7038b03b41dd831a834b0874246857d0df61f7c0c9c7810961062e17b831a82ff15d42bb84c90a7505a61e786b3078d052e3ab877e817b1f7c38c40999f2209ca03ac0bd1a9a01d404c814b030207120a5c075013202f4114808d0312199432c8f8b06ea0e0435486ad07921b4c227814b20fa0a14232816908ca34e467681e900c603b41dd8d031f1105a60468f8b07620eca0a5c0750cca19647c580bd06ea1aa404c86ad0792064c69c814b19d902f604c80751f1600dc05e8c6f1a7e330c147829b2112018c68f8d0b06ce089413587390f4e1bdc0b481ef1f6a3e8c64781a7010e038c1698043013505a603a8099017a00dc637828f1a3e3e2c66183670cca19641bd8d3f0d5a1aa41e68cf302970eec54340bd875e0a3c14d817f0d521ab41e68f8b0296199432c837b075e02340c4838121121b4c2278451089a0ecc0f481a501aa030c0b48ce919ca338c1b3875321621ce43d387030dae02f407184230206062a0b4c1e921123e2c0a58169209a0ed407683bb017a3e2437d82c70fbe401439181a7040d05a615a8169059e0eec80e8f88859f322467f8d27059e010c30341a59f16052c84483b301221a9c0d281010212115c6728ce3192e0d9c112804704d6116600b90670e71115e3538091034a04247d181a703d242247c5814b076a03b41dd8fa4876b052c6898c9f19fe42641128f9f05710ece7c58caf196e32c40ef80ed07763e2416382c920c232d21d7c08d03120e047c580370d5a1aa46308c4d038a0bdc03181e9079a408462883af077641841638f89089e17220e2c08d03de3e8c0dc81a71f6a3e2c01b8c61189a40ec6238c4905ee018c0f480410766026c37887e10dfa07121d9c037058e0b2c8308c5c8763019c66043af811a3e2c01b8c6120423134628806303d20eec1d78c4902060ec40fb8c71092602f437d86ff0fbe1f3c3918711041a053c0a883630aaa1b4a1d8c0371f163134031808d0d4e3e8c0d382070e4e1ca43e787c10e221c040a880bd09d6121c249857918e10ebe01b8c5d18c21ab48268c4705d60b2c30489c08573040c0a74099806e0264144828b18c9062e0238016813301d47c586650cb20dec04c81ef1f6a3e2c0c581810451062e150818a8327064c65d4229806e31920c5c0370d5631646378c4d06ce12040c5409980ea3e2c332865906f60264150832b20c21ab435483cb00ea3e2c332865906f6331c6a686d31f16052c0c483810d5602342278d29197607a40c9818b0902413468b8f8d0e721e9c3818715017a053c08180ef192d064e1b38d168297018c0328cb2813306241c08f8b012200dc3538c5918de31446268065060202340ef8367013231dc24a860b18ba418416c8f2f060e0b141638c55188e00bc07080430c0e3dfc22681f715b61af46384099811a019401b830b0766122405e86ff0f9e1cd404c8273044608a41628c5c813300dc31a8c750b7e31aa03ac0990d520ae40a583af0572026483e80371fba01d40c9828318c9064e01b8c610d5a1a9c62a82e7032501d601b80751e4d0ebe04c907d006e31741478d288573026414582b8858307c406d42b9806e0a2463242b782b2045215ac0ed01c232220a5c2930c8502660a58099006e0604627414b8132336c0a5908919a6332c66782b50922336215ac08d01da077c03288c684db)) (q (ReplayFast.packedGroup 6 0xb8e3a6834e85bf139427183bf0ce61aec16f880907fe202c307881085bf033c060822109be1394036806b00d2017c01180190ffa0b1c0ce8d611aaa02cc17182df08ee17146b18dc51b3e371c6da8dc901160bec0f18fda9ac7034c0678069035236fc28385709ac301a46c6820310f91ff606780c100d2008c00c80b1033a35721dfc6730d76033c0608069004600641df8399073602c40ce87fd1abb35546c68d770356362a6aacd551af606b46da4d55835e06a46bc47fd8ffa20241ff86171015353e21980691c0e141c6a6c0d3019e15da3b3c09d0ece049a6a5c069010e02343fa8d8108ee38126a1cc9b0a0e1fda31ac30305ea382c31a8df69a7b34fc70143938c020e4a69ac0691c0610c47044d2f80d236742188d968f8f005400387c69a5301ac0348db1086236aa467c0691baa10c46e74393872a0e4c3608d3487270e4c1ca8d270a3a236c6948d428d8707f40c3439387261b0c30083b50d1634bc69c88cf1a7a3bea6a1c51d10d134f60368d3d1dc9233e28e88ce9a83350421984391cf935060348d970856365269fc43308723bd269ec5bf1e0534e60348d319a623c3421e8e169a6b01a41da8d2f1df634c621984311c411f2e1ea87ca9a5f034c067868d0aed34b61398f9d02a934ae035806906ce36ba694c3a9115d245e46083a9122d349e036806b06e1321e1d08c869a4b1d341a84d238a8a1aea690c06d1a3f164c2ea42118dd21db421982108db31b640c84d1d8222042c0e84d138606064239dc4ad0e761e123e0c0c7018a18c23bec4770c130f6c230445588aa189c304877c8ee7150c22e87c08e7b078c08381a90e79182e3058772837f06fc6404d11893e0f8c2314d0f8d2a19b2686c15f0d2a341266ac6470c923352685c54b0b1134261bf8c8c9a0b132428145ef8b2617ba63ac4690b5e016c63a4d03868a04cc1af4cff874202bc17543f187e20ff401a4cf999f220a267dc08f0126097c1764cf9811e024c193825105d133de12883609147020c1594829914620a2482cf5109e917be2f785ae91f70254048854508ad23e648288f90ab223ea482c5550abe241267ac0cd01920254048865d0aee0eca679c54919b933c610f83d08b6316c435584d499db154424048e18c322382674c5fb1eed33967328e5d035638ca417cce5105d339e828835099cb184441f4ce384aa0ba2451c6131145337604a808f0901238630988e099af12e426b4913812a02442a0891299ab135c669c35119971b443ca4cc9811e024c175491389861142456c39911591f3e24887ce9027184c40948ad811e024c456481d903a184c42d483b9226184c41d48ad864e0baa449c4c908a1218e01c807320ee1bd21e5c3cb100a13f6047809102d605c40e643cb90c600a40648163012a024445688810a1e229c33f86c709fa140428381710766223444984b90d3e1f4c32a84d702460f2c42448ad872222064408863075222b2663c05501693316322864b09e5330e11d823d0cd933062c28576997b01941128534997712541ec85c1084d32de2a18c82996b023424986cc996703dc16d80b4996303f4657c1f301b51f163e2841e995b00e4237809c8a47148c229418d83c6041c0c64cab80e632a666684ae994f040c0838e26993f14dc3724c9d807601c264dc0631e55325e02d8034992b1a4c3364c93893216ec2104c9183ea04340b14c8f83ba3f4c0a94c8d86820e7c1ad4c8981ee02d2643c551015e075a3f5c6cf0fd50e2e09f838b06b532162a386ba990713242324c818212067263ec66f18f931fe05782ee882317f42344407880e00842084c7d8d821aea63bc05508ee31d61ed840898e31e5419c86d1069d31be33483c898d7155c2bf4c658caa1352630c4c3078d317612f835e98b317e42d74c5587160d82628c15f189f1a542814c4d8d2a0dd2624c5590afd311e33384690b5e016c1ee840897af0d041ae4bb7872e0d6a5c5c3ff07912e1e34a815f06e92d7e2a98464968b1b1435d4b418b2e00d259ac6b30c7514a62ab852896131b1c7cb4b038f521eac32a87d509ae191c34f4ad982820f1a565c5970b2a00d255bcf7509a92a7e261844e953b19c435d494b8642357248cc14306bd06d609181b491e708c415f48c78112021c0d9c20303650f2e1cb83ca913f1f5434f489d897214aa3f3c0650ede3fdc7c98ffb001a06423f1c08f01ea036a2e2c54308a114f62e286630a791f8602a80b28fbf106c69983db1e691f3e1ec84350f8d1f367e086ee8f9700fc21787c788421f166ac80728f87013405947c18ad6132422747bd83ea04340ce47b98b76189a3dbc635055d1ed6088819c8f6707a41b3814e8f5f03940228473013d116622c81908b3b167433647ad8a9e1aea3d3c08b05fa3ea23d2c39f06b11e6e2a4847c878b1c6420443c1878a0f0435d47938cb60ed23c5c34106b11dfe24686cc8eef00e421c847300e61dd683b809c8c6f18dc35d4773a0463faa160c06b05810bfe17f8ffa8ee30e84176476b87aa107a3b4c05b08111c96104809d202e1c923b3c6db0de51d8e81b82088ebf11cc04e453982a23d0c29c475d85ca1aea3abc6b30c851d5627781548ea71b347d3474f834e051a39ec1512126063a39dc6e700e51ce62d682b08e6f14ec3a547358d9a064a398c3d50841071e02980f505ca071c058472f8b5a) (ReplayFast.packedGroup 6 0x1954384842f0a0e10b2384c2d502fa1c841c98901069623fc2f0867b0d361f4c32a84d905aa01a42158e0109ca10b626e88e686970b5439084d90be60d2c1c980690e1205f4704842d1c011c26480842900d205f42728e0911fa147a1a5c3930852009c00c85f302fa0d2c272851f0e7e103226cc70905aa13640be8d3e8e130b54034870891fb178448a44d985aa1394013801908521034034817d1c0610f42fd8efc87031f4c3a68f5685ab10a40348027003213646cb8d41087a3a0c3fa872109b201a46cb843d1d0639dc351838112021fe421c80eb1a8201b4738805f05aa141c1ff88f1193e23f216ac0691b2e10f47418d4108520b521c0c4d900d2365c21e8e8301d635046528e8100d6396c0368e7107021c842148027003216142c085831cd2077428982d1081a323c7364c9f8cfa1a6c3e987d10f623d4466284f30b4e12f425f803d044a327c18b4c9d80d2365c21e8e831a822026214880889b310cc26c4c8f8d76167c01e8225062e1b9437485b30b6e09141218209041a0d3416381a707720e8a48ac5e311fe1cfc47e44d98e4201a426c850b0ff213ac0368d8f00d636246c9805f0916060c6c680ef0c712446034806d1b1e0bd41518d90845b08b4115853a91eb1a6c29d87d089b301a46c984d90e5f060c6c644d98e5e01a40358d410a2610a4697802700321034077842b0862122c28d8d8911ea10642f884d891eb01a40368d8f00d63624460c05f0fee18e226cc91511d223d427684f109b21b7c34d472f80d235346cd47218af6032a38dc76d1fee3d0c7fd800b02a11c260be8e028d4b164c234460b8d4a1f6a2ebc0890e11174e1808f9a8b531d341aa443b8bae196c2e9434b869610ec2178efc86973bd421a8ef685a3009c00c872e837f003c2134153819e06fa065c42905a20e4c036806b00d2009c0118019004a12a416680cb1a92380c7708e951df610f469f8efd0c1639dc272851f02f2103427584ff09f63b242cf85a90b5a07743368ed5007a0c5c11286e30dca3f042d98153048a0d8c1a6834a8c17032c166806b1d2a01b477084a9020624440348c9d1c05032e166806b0196230474f40cb8e3612a425382cd0c1605f421e84a501a6033c0658e811d0615c42908c8f002600140838e610a6239fc22987210ef5323e6478317053a39b2647c06d1ce224463718fc10f65032e38d8429072612a425382cd0c16147c26881830872033c0608023003200ec08188c11d9e3c2426f84e30ece396406581a7035202cc75c8477089e067a065c06d1dd600ec09380cb0dd20c5c0e78ed9052a3bca3b3c1af0ecd230638d8d4c90730674408c8111d4e06b47264811835e06a4722480f8d42202e36f8f4a9013009c00c87f58bf6102a38dc4eb0c1610e416684a9085201ac013801902fa141c3fa840d0e351fd63fa84eb087201ac38dcd411d3a060c01d81030e363b323fac4eb087a01ac3fa8ea11d06060c01d81030e363b423fac4eb00da01ac0c187f51d1e3b04738803b02061c6e38d86fa8feb060c2d6806b0fea3a2474583170dd61d1c03586ff05463a4a3fac4eb03d21fd43718317193a39b23facfc106ce054a39fc5eb0d22348239ec6790d7d18e61b38301191d182e16680691c2e182c25284a901a6033c0be81831b2e373c31c84eb0aed18e6034806b1b560774081806d1bca0c0464d460b80d202340448e151b760ebe29883ae877f02bc24242cd886610c425284a701a6033c03482cd1a7238246a684eb0aea10c4219806902fa36746948d39077e060c46743bf83ba1484081873d02a23704387853102de1ff470e42cd885610cc25284a7095210a41c980d3019e01ac034805f059a1ac431986390c16202440583bf0aee381c7088daf1bfa147c26f817d0306113c6cd8dd30206077439f8d2b1c460be47e5473f80d2021c3fa84771b090efe25484a7094a10cc16686c70c6618e421486b10c16202440584310e7e0efa405c52100da01ac034805f1bc237a46d18ded1bbe14c417c8de7011a0f64229814b02ee07740c18dc48e7f1324275852100d601a440585310e7e36cc4088dac901701ac0348e230a06170434a86911a5621da39fc5210726009c00c85070812103424085eb1072077439f85c11182202c10180af101d1cfe034805f1bfe387c17a808d07b21cfc229483980d220e42e08e0b0306375a41cc915104b415c350481187b232ec15d8452877f10ac21984a5094e0e4c0348e01077e3842404c429094a10cc21582cd0d6218cc30584a70726034c0678069101215dc4088e01077f141c1df48118a0e0b52405c9110c2620e2404ce1108ca320c26f851e8c17034c06880cf00da01a401380250aea37a471183030b8234cc70d860b058a37d2166c42b08661294253839301a6033c03482cd1c0238441df8575098615040be83c6877f01a4215806b086636a4214851f030605f42758dcd1a82077408181510e1e05bc1df85210e7a36e42988e0f0ffb0f6422943bf81a6033c2ba43af819e008c7be42d5804e006416a42df83860672166c027003210a416682d58bf61032166c2cd05a3034c06780690d4e15d41d742cd89c6353c2198673094a129c25480d100d2009435d82df07420afc151829d0bf60b341df82d505a237ba1dfc8350c1e20f2166c0691bb601a401283a101a20afc6ec82cd1049))) (q (q (ReplayFast.packedGroup 6 0x1fd416681831222054c081834b077603b40ee8cb50419105e39387231fa21b3420b81508e7f219c16682a312011c3e03680690856378a384c6a109721cfa31ac8e5083223a2271c851083221621e0c38310f10b360128153085201ac03488671b4e040c215848b1a6a380416681eb09de20e46fb887107821e5c03488670852054c0358da702060094245842b1c020b340f584ef0f661c3c69a806d1bc2017c27182d11bba089429b83d91c0a11dc6c080e50c6a326a271c06900d6369c0368de10a0e0dc41b3886e878301a4433842902a601ac6d38103004a122c2158e01059a07ac27788391bee1ecc38787070e1234d46318229004e0064204840b09a2138c2d683c11bba011c09381a70a263cca3cbc7b30e1e1c1c4338069004a10ac700815300d6369c0818429010e000c6a58d8108d61e5a41cc06900d6369c0368de1004e006417a80f11936350c6a5846b08110b36384886700d20094036806b1c0e1614166883900d201ac6d3806d06ce37823d9c86700d2054c0358da7020601b43d98de090e3011c14c8ddc90cf10cc012470980d2054c08b806b030d07160f584ef02a1009638481c502a601ac74a8103004a03ac433858510e1219e0e2870902a601ac74a80eb0206219c438cefb03d612340358e9500da3b8402f837106020d9c3f78fca90cf1c240358e9500da3b842a980cb06ce20e61b888708f2f03040138019016610240d3879681370b4c04d471583d6053a384c183004901c621c843d1e1500960e280711d920094763843d05463b420e7c1e90ba500960a98071038a033c0118025034e20e40a981c500e200940d3806d1d82073c375874705ea03a4060801910ce02c2012c06b1d12040c0368ec1039e1b942d987070076049c268806d1d8210a406880270032009421c843d0e123b44168840d1d7a167c1128243058e0b2415f8ec480e31c540ef81c502a6039c01d834b00e11e5e2688126869715ec1a547158046069c0678153038a10e421e819d0352069c07380c100da01ac02f801910223ab47588e871d6a3aec05981dd08ee3adc151808d09123abc0e782f51f75182e33e879709e50b7e067802305bd071603481531c06060c6e781c50af603bc64e41c580d201ac6d581531c06182c0c18dcf03ba040c0a88fd10e4e03bc1a58209034e06bc0e28d82869715f406541c580d201ac6d581dd0206054438a8747069607146f9434b81de01a40358dab03ba040c0a88fd10e4e01b46f280cf0046022c17d8c9b094a0d2c10441c58182006405882c700da01a46f282db1bf60bd40e24547835e038404e442d804e00642a3842c8c17054c0348e030c16060c64f4c9d80d201ac6d581dd020601b46f28c9d041232d63938fd10f65327e0348dcf01de01ac6d581dd0af6327c7e88727193a082264fc06900d636ac081806d0f66379264ec0cf00d2008c0d3834b83520d2a392c1af0e491d9e02080e10ecd323e2d7877d8cce0f1a305c0691c06060c6e7860b0afa01b40348de500d636ac701838306ce21c2305c06909d6034c06785771c2d069634d860b087d054e0d2815300d21df47018915885638023bec1530ef924460348dcd0856373a480c0691202383421b8e18920310c447ec42b1c251fd62158df88f470a8c6e4477d82fa35023b1c06b00d210ac6d441a588720692038c76300e11cbe169809e848b1b142c441a582a610cc77a817d1cf9054e0d28153048a10cc2148027003210242728d2e848b10a401380190fea054e122817d02a51586036806901de37120a9c1a508660914218806902a601ac6c484ef08d6125c39780691b3a24440358d8903d6034c02f81831b1a03bc25887810f4632d436685611b32021c290877d1aed1cbe12281a500d210cc0a9857d0e5d0696122815311fa06942be81831cd106960348d97087a3a0c647806b1cb607ac24680eb0852017c0138019034a24047fd81770dce188448a840b08d612c248ac5ad122906960348d97087a3a0c21481831cd232740358e5b00d2365c64781eb01d6154c02f846b0a86069471a84771cfe113c65a84c30dc60b4448ac3171cd906960358e5b191e07ac02f8087034a2452647c06d1ce20bd448ac2a31ce924060698087011a38d43be8e7e91fb05f412248e780d6199c32d85028f2b1e543688354848b01a412284e50f6f364c2198e76848b054c122842900d210cc6c981791b9603bc03481791b9601ac6d384ef004e0064204846b1a9601b46f0849700be18e2122c1531cee05e4764857d00d2380c1228ec88e9f19ac32f85028e7f1b7c26a44d985f63faa216c54908110d2e0ce8dba85ab009c00c86730ce210320a9c42d05aa01a40a9817d1c0d054e16a834b085a1364218842900da01ac03485850b02160c215817d0a2608a46f08da71c12318c7008dcb05a21aec0a98db7020e1cfc18182f51c161edc6fb473f885601a47008429004e0064204846b1a9601b46f08e0905a2377411280ef00d6369c0ee848b193610643864721998a170a216c34b05aa1c8421685850e7e05f42898d3f048b009c00c8429081a167c073806d00d6008c219843d1d2a3bf477081dd05a23b5401e8225062e1b9437485b30b6e0914104834d0e9d1cfe0be84331d911c262198ecc885b10cc0be8efa86971c841c9890109b20d2c47f84190bc219ec478869b0fa6) (ReplayFast.packedGroup 6 0x3614619861517bd3616308860f17b92dde308860f16ed298e3088a629b07048c66a8d6c9aff08fc1a74d7d88c635ee1f183db1af317ec2d74c9f8b26327a6baca650c2229fa26dcf6109b535ce19586429ae318445bb496f8c1e18444b74d6f893e18c2445c25505cd200e19c9068836b200c0da888a9adb334434f4d6b826200d26b4cf730d41358e2bf8f4d0d35303e2ac8c0e95b315342008ad891af005c46b48af802e22ba469c01711a5358625c8d55815e353e55b86a09a9b0ce41a94d4b87f20efa6a1d07b0d3d3506327834e9a730cac1774d358cfe1a72697c20f01b52ade2a887d30caa2ada47ac58f0cf623d2694c49f061e34a2695c3e307b616ba11ec23d046211a2694c2c5006634ca39bc3390e6e3d5a690c3f90bdd344e1f285ae9a1307d4086819e99f71a7c3fcc7d30e9a19543fc4cf59996135a670d0690d41336e2f885ae8f2b1e5426b4cd98c1e2a025f9c5570ab22fca668c5a90fa5313e26a842b09e522760ad85028f1b12e444e878d09a905862658161189d333e0788b268eb70ef43ad869c993b12dc64e4cc18c1e2e3265dc58f0c3a183265ac3e91e9532760918c9c993f17c42344c9d8cfa3de21c0c3811e2d25962018261079124462fc83f9088d24060f780da91ff178461848f18b7e1052474c0171095239612a8422919f095423448c182461e5426e4871840606c22fac5f50875219e2ff842290b317ec234483983de0882404c32905dd1fee2fd84228ff33d8426b473b8c1e293a24ac0eb0e75115624a84548f4f07943d3409b81da026a065c0e10195084607582108f7312643dc46358cfa18d2397c0430e5d1d7e072875e8fef07cc66047f58d8a190a3bbc0e50eed1c0607787008dff03b437f45638922158a37ec0390df90b4624482d0832707dc0c945478082151a1dfc551077d1f1e3468cf487170e5c1c542b980c60ae237ac0df0de91766044808d19b633640458cd120fa333c8218ce10cc219642ec47c38d4e068c01881a101ae34cc03a47a3873a33ea3cbc1371a111d8e15082a70c7d1cfe2e086528e4b180c223471789420c3c06d45d98b82176444d46df8dbe3c62387c34f0c9e1352370c66b06ed1b667cc80728caf0b2410e46538f8e1b6231cc057028d18d625b84f68b471a1433e86831885166e21980708ac329645d4812312c9138e112830104d5126e07987c288b3130c232442d8cda1c6420bc59b0069105633c8f1d0d7d0d2e363864085a30f5c2368452859b08dc24d404b809610dc2d183ec8327127429885748323152c1d08b4482a708bc13f402780aa02c2012c5c11a25005e0358069002e0b3401280270866060c6cf4027804a10cc01340bb8aa2075a013c069002e01ac0368da3004e0b340128415091634a41a582a31b4a0bd40a9846b0175054e4048d2881771fe4077805f03be1cd204dc1af0135009e00b8867059a009420a81531a5210a42bd806b00d2009c00c81830a26142c6cf840905a211ac6d080bb0546369205dc06900d601b46d18225008e122c17a81931f6602ec0c8419381de064a0c8c05f1f6606442dc84190c6a1fdc29a838d023a138a20ac4330ec50ebe2a683c685bf195c329850285ab06ec059426989721352090c4b918c9034637086be8197010439240bb882a064200bc02502a60b3443383af0862060c0368069002e15846e28de71bd60d2c04680bb0546377a05dc06900da060c6e282f703ba040c02f84170776083200bc153004a0b34433870f075e10a40c1810300d2017c0658513002e374446780d1011a0f6416882a30832370c6e48047044a0bd422c401788521c3c01380190196144c204846b004a219c1d7842d0902142c2bd848b00ea0b54034863909de005c05d808d0112386c6de858305bd02ee07781dd0916017c39a4017804a054c08182cd0e1e122c065850b0852009c00c8513081218e420980ef03ba15ec02f80bb0e7e1c5c39582b9041209a400b8121023e0e34427473f804a03bc235857b09161e5a31cc0ef1181032e0128153059a219c38783af0916060c02f80cb09d6141c06880ef06961fe431c40d18852122c08180d301a201a402f8dd1119e02341ec82d11b86011c1128017211632ec21390531bad032e0128153059a219c1d7848b0306040c03487f51ba2233c046873f019612a40f584ef19360bd43d1473f859a060c433802500d2034c06788f109de1cfa3fac0250e1e10a406980cf004e00641a588f1083213bc47f87f508d6102c2f585771a711fd6012834b0ff203bc0ee848b00be0c0439a47978c4212c239fc5771ba50b7e16f86ba875f034c01384630e1e11ac23b83af0e7e054c0208867059a060c07282a3119e07743fa473f90ce0b34012806908620a8c6c343af8e1e11dc2148867059a060c0128069004e00641d780871af610c41a58d870ff2144c285840d0fee10642f887fa875f1c3c23b846b10ce0b340c1802502a601a439f8dc91af6122c46780f10f2e07ac0f18dd3075e36d23cbc04100d201b46e282f500be181c16987968e7f1c3c23b846b10ce0b340c1815302060094067806d00d2017c01181dd107235f46bf848b01de0d2c17a873f082e13bc1048d85034e3554428c531033d20e60ee8153008203843fac34b0e491ece281851e8f2f0a746e1473f83ba03b464d470f804a219c38780690e7e)) (q (ReplayFast.packedGroup 6 0x2d243198eb896f72dec4d94f0b82e60dc22e6c5cd0cd904863e9812113cd3b162fd8d889d833b147604f098bf61ac431d4eaf80fa03fa52ac69f0fa6195452a88031d5d3bd62a781391bd93bce2cb824d08d13bb683e8ed90ba108f611e82c49dd719a432d83729db318bc1624ed583de3df26c7c41b00e91f7e2cb8d8e8b47168c3ef4ed18f821902766c2ed05de0c8416249c98c222722764ca830bc22982763c3f7098a0f1a762c6190c262c8a760c9c10c2226da319c6190c652dee30c861316f53af635981d68f231e445984eb38f8218fa473c0951d650f2e333865b0b2e2fec28183cb11cd3aee359863c9af735ec6e18d3296971a9c5a5461d965a18745974eb98752267a5a5cbf51a1d09a65a5826916653ade5158803150d1af60c18f030d7a3c1273bc1991ced343e2648d0e88af05fc22b4eb580b616ba3afc0450ebd3ace1ed80349b1f007c0198d8e9d63040c0a84eaf95b609a45644d5b9ab601d22bcc0c30af13ab625c85b09bf337e42284ea795fa17845774af795f2155c57b48e78cb6199c44e88e695230ea435e8a911eb62a32473cf4111ce00d2750c545099e066473689fb08a139b62a28e7f08ca118c0cc8f40982339b46088bfc9d3b065c2324e9b8d262fd43364e959a5e2c0268cc6790d3e03443e885531e3634645a44e93807601ca52aca6d04d229e23d6c7ad14a93a3e218843d1c053a2e234866906b13a261a1834500692fd61a38bf49d0f056c0c34d19899239fa5fac349006909be7598eed1dd209bc74d40d18cf203425f9cbf317e92aae681835f068600d252aca5508292aa6555861d1551295657f861d15f9294e52a8a528f5b1f5c3e883a91e362a646dc8a968c673464591420f8ce20c3c10a82c5093e00cc11e8075081218cc3d641cd832a04a410781cc96932d2435f4b458a962d125a4c3a91526155c548479196a62d242ab87909d0702bc6764c5182be0dc21b0c13706c12fee628851e951f0ea45474bf597ea157c5fd4d2f87522a6a10bc2171a5d39fe2a2844e9cfb0ce45494e77899e11923efc67b183d116e79d87df08b63cfa415c017105539d623684949a1707f42a98d0a9ce3393c1ac47438d061d0c35f4579818e15e24fbc4b913ed39b625c84bb17ed39ae2f18a42882f166420b4e5d87e60f1a3a1c74309e9396e0778b268fd319543f44e598d8e4152482c9050fa1393e124825700692c261c88b089c9b184c5ca4e45941e184c61e4e21a0de12b250ac6170c1e28526dbc67f1b6d284605580ba8c8f284461f45278c8e149a70fc3e904d1387624e85708f231e447ad4e1b8aaa15fa70ac643052e111a709c29708d1365e063857694bb12842b847e98fd2365a4cac49d08350f3e12c83ce8f4326543098a5c8f231e843c882689b2f1a0c2ac8d969c230e541da4e0f87e216ba533c3e5084527ee24e846293cf279c30c861113f5279e5e5861313cd265e4cb8a66992b007c01984089407013c15641218242280a504c6710b263252501ca030c22184c4f549ed93da2822700c5fb1bff096c2114dfd87ea0f226fdc67f0cf62b1a6fcc49d0aed234e46980170c2620aa6fbc6790cfe19ec5744df582720f1a6f9cdf314f2155453a4df38ab2155c53748e7819e15d44734def818e15c26f6c091011e0752183c307057d37ae1ff8de787b6118a50bca170c22184c4fa4a17942e18645f84bef85060ed25f2cbe517dd2f6634982790b2617c42e84a03940618645ec4ddf896a193c6ef4de58abe1cf24f6c6130c2227b26f1c559082917be1fd85ee9bbf3d941e34ddd87b6119a6edcd6906a928265ef86191411274e30b89d29bb3165c6bc4c0f8aae303a6ebc0830e49375609c8c8e9ba7045c6b6475b84061d6a60ac55f1829374682b869e9b9f045c7ab4dcd8b2e092c2344cd18d3e08fc6684cdb8b26336a6e4c6790cf62fb26e3c58f1b593716348866c9b87127c31f442d8d2610b24fbc4bb13ed361e1898d869b83362c4af4c11896e3042052c5510149365e6cb86be9b7f0fa426a4dbd86561fd26ddc05b081936e630e86810d7d36de19c87c91ee128463098a109b6b36a46b74db3893e18ea669ccd309b917262e4876e9b63156435f4dad8832178434f87d90cc6170a6cfc60f1b3d36ae19c86870a752d06211846908062d024fcc9f91b56185c6014dab8c2627e64fc860f13f536a684086429b4b17ec3214c4fa11e190a365c6cb0d561a0c6274da3924a184c4b44c4f896e15646274cf58d260dda5cdc61317352e7625b8cf51ead27565ce861313a936864c9861314a536262c9892b8d263622494c9290c1e24aa494c92913090906120880390063c5a495c6171255367e30989ce9b3b183c494c6131251366e3608d9a94ff025c0db434b86620d2a4cec999133a185c53f4d8783fa0ef23bcc3330ef129566c38a549b371a3c3008d99870a0ed24ccc60f0c2626626cbc61b0c75365630d86409b27014c05c4d9186720d3a5f2c6110c2627ca506c6c10bee18ea4f8c5eb193e10ec140863e932f184c308899693df27bc50686170c2a27c2506ca0d0c322f925f7ca150c322fba4f7c6110c1e184c4f74a67933a18645334d8f879211a42fc84089b1b014c0594d7f867235fa5b9c61116e52f26308860f1791362e0918cfa9b1309e42ea4cfb99aa33ea445c32b1115361e30e8a509b0b) (ReplayFast.packedGroup 6 0x23a43f68f510fa6195433e806d00d2017c28a884f096e3dac7a58dd109ea13cc25f81dd01de122c7fd86fb0dce2a445424099911e0f0406980cf0aee225404c811d040a05f40c1838311f608b443d4205912a0e0c00b88fb10f621a443b80d10c360812116caa9002e01b403580690ab2034415c8e911d8637a41168e72857301ac2e08af71d9e3a7c740822d81ce0ae401d86d8823b0f044478099112a3c6400b80d3019e15dc45485590752034430d867d072222bc08e8917040b01b42fa4099912a3c643e98655002e034c0678577013208143a1822c840b026444a8f190fa6195400b80d3019e15dc102822d9032236a102c01700da01ac2ac80d11df63b9430d88f106e221dc2fa88688133225478c87d10cfa034c067857700da01ac02f8d270a7623ec3f7887b10ca034474b8efb1dca08141828499075a13b4478822d013114ee44a8f190fa61d3433e806d00d601a419c8743118a3644673823f022e061c0fe853b1a851d0e036855916810f061e08c4311ed0f0606980cf0aee2254036806b078205f43cc839310ba1d0c1b888788e8705f4476891d102a1d0c1b3889c8f33225446589d4878322546068017078222e41c943c1923a0e4446183a907811d0e25b868300da01ac03484f50e8636bc7488e9f0f3212642e080e70caa1f2c7a54c0d912a01ac034818703fa310c4ea885d102a23b660688ec902b01b4035857f0f5219547b5881511862e6e1b88b9a988722544658392981b145446b4b9b90f20ea448e48cb802e22e628e88ca8fe30e0c1b842058fba1b4c10280f1077912fe08184bf09e914ee18982a8823b1fc43e88f510fa61954036806900be145445c8f6b096e3d2c08e84f509e60f541b3853b1bd1009624c822500492d060358e9706ce3b9257bc0691c2e170471148ef82463d5a40cc51500d601a44778f6b022e048c0c3821910312bb625b84f28a771f4c3e887db0caa1b3c7a5857f007e039c03986e30a6a0cfc2c8853a9553186c06848f18b8223c2548c367120a3c6240ac06b00d2045c091818704322052103c0e7040e40dc0394a5587222952542c3cb1bd1232e465855911b5295603680690662180c1584a5387f631624eac91d0ab223da47dc86f0ab221ea469c12309b922760368ee109de3b923e2c23f1bb51ece334865b06ed1eb62a086ba8f2302cc177478d8efa0f2204dc041013508462458210838f17cc0e34361873e0d82397c6031eed1c6e071872e8e27151473b46fb80c63f2a35ec0630e3500962e087130049140e0ee8eb0879710e401f807286f708442198f430df6004c00287c484df0cac12882b284d316bc6e683f0841f01642044195989e18ea086c5fb021a0e7c12c8e8b08d219a40be835e821b083c0868157874202bc12a8d38821b083c2a885fb021a06540ab8017110506563628da90c76336c6b7847c82af17ec1078551021a33cc7968dcd07ea00d42fd86c50c860ccc6d4863b043604a41228f3d094206540ab826f0c62327c2c981cd850217520bfc08f012a120a0b0c091012a11420adc37505060dea086c20f0aa217ec08683ff1ba90436469820f1e5a15442fd8dcd02c216bc33386610cd21654086815b006a3d040488095019205fc47d410d8bf605842d785950cd2199c6e6820f1e5a1544242808f006a04a413485fb0b5e1544086851f0b2a196c333850308f905861078f2d0bf637341fa81610cce19a40e6815b11ce00d404885c482b715440948e7703320454228815b02ae11742bb41cd82c2083c1fa8f2d039a032406683ca8a073cfc28143cb8aea0f2c28f463782b20dda0e6c5fb041e05842d583f5168204a43348667039a09a608a815b0a3d07362fd820f02c216ac1fa8b410b26196c334858b0cce0f946748189021a0734134838306e909a628f82690f222bb46178c0d18862a1434383391d5909a66fb869f0fa619543cf82690c6e2a4468c463795ee3a9c3d641cd821a083c1fa8f3f0f650586107855119ba05820e3c3230c5e18fa0b0c20f1e5a17ec6e683f5006a11a40b086b3038e133c0cc85c518ee11746d481cc838f147c31b86b3025233b40e38643052e0a5474346379a66127c59a4161841e3cb42fd8dcd07ea00d4094855102c2133c0cc85c518ee07520b0c1610a3d09be32e865f022905861078f2d0bf637341fa803508d233a4338815b02c209bc1c18bf5189909be01a878d00ea0f942a884810d7a056c2658129058615440d381fd0376045432f818104de18dc1588311042e128444e426f847e18fc18982810ba209bc52989d516d237dc6a14a5394a6270c6978b9a94a737dc34f87dd0da60ef4554880314a51af603a84cb025208fc7438d1d052e19b431f86770c361af23c6c551047e0f9414a863f0c36060c03a84cb1a3a19b433b86bd94aa3c7474a4161899604a411f820f07ea0f9467485510bf6112463b8d7b1a663cfc0ea81d706260a5c14a849f113a05840c481fd0cee295435e8eb716621e345da4eb79a863ada52aca5516d11af674786bc9e5f0ffc2d74f2d88063802757c3831a4d073604a88e7039a036c10b83331d5d083e2fd8ec107420954195888b193e108c1778055041e18fa795c0f301693ca62ca83f70b5d3c9e21184690b2a1022790c4051c013c7668c8eb69e270dc414084691e1b19a432d83748c673d7c3e88f1b16f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10ac3b541e78916087471681d903ce38a407781ef09de38e40fb8e27194e0c041b380890df507be0f38e29091603bc1bd8d77043a38b4180800b0b7e35620f3c48b043a38b40c081ef03e635dc7138e3901d613bc0f342a7854e35da16cc2d91c5d087610e8d98863303b407482bd863238a210ec0d51c660a3c1418d771c56232c37587470b9238940f88e290cae087471782c705791726719828f1b5e38e42e48fc10e8a38a40f78ca7038a38d22e4c6e30b92232e6e28e3b051a0a1c71888cb1c5537166cc80e919fa10d471a4daf83e636ba2e4c5c91aed36be3a28e289b330a247184d0799da38ea3a2cd7701ce0a2471886ff0e8a341c37383171c550a261448e329b1303ac15c4d2d829e07740c18e288bcf0a2c1498e31075a38ea2e4c28f1c6509ce1518e32809717242f3400d87ae012a005c1e900c60d9c0058ffb205e40fc00882728017002c0068d2c85930bcc1644d7b8af608323dfc4eb09de1efa0b6c1eb03c23894714816d1a3a35da66fc48d19bd35be0ef82f70d99325e04582fd1ff51c6638c8c9686d738cc1b58e249acb10c46acc2a71c7534be0b98e249a3b1d2471880f1007a01cc3718fad0f7238f4250849f1c7238dc10284ef1a3305c471247bf82c638923a4c433063306046bb42c985920c621f0c49d07c118ae36b862a8e7f061471946d781e20c0c219873e8c5735dc14d8e328c4f07640f281e91c4e38942988f8e8bcb339471243ad85f203c41d683190b76122c2f287bf0c4d179617c80f1075a0c642dd84310dba185c2f243ad8b7610c417c80f109161d143a087491fee1b5c3108c93084a18ac1d684b307a60f642ac846b1c6e27ec71c47b99c620be407884330e7e38b43dc8d07850638ca3dcce311a0e38ec21982f9091603c4715803d00e61b8c37686d70c421ee430883ac9a0f0be407884330e7e38b4676c2911c6533960ba8e32854f0a9c719435186560d42664c87b19c932366268c8d0c2e2d72646c61715fb2bec1d48a94952f2bf41d48a96989b26cc4e2ceb913892fbe74a8b6893e718544f94a898a8a3a724fac55108f923f61c18c4c91e305d4631486381be218a475c46313f6119c06b819d08c9238602881469103015433886731101235602c814691030f6c47847ed88da1fb2176cc8d05d9216e83784ae90ab27d4218843d18d120fe1ed840c9063326c35e882d8026107a414c3a9152515d62ba80cd01b520761d48a88902718644f247e9896e1fa426a4801886623f23ffc51b0a1e15ba22bc83f100220a434c8457021a20bc671882d0bc220ec64f823f04b2207440987ff1b0620c2409c8130c26360c475482d905a184c46a44c18982371222bc83f08ae2154440882e90ab20fc22b88e0907f226442a860f0c2e20fa426c1431099215641488990bc62fbc30788d4909b0e7c2a78dec8057006c0158265191a3322400c32b11010ad642a8801109a216c22682b499cf096464f42b5812a023c04882b519ce3aa40d78e4699cf02540478091056a398a671c54d07fe05fa3b8c08f01261dc2646c01b00563232664c3a119912386195882f91c220ba646c32b04c9115e04a808f07f211fa066c6a7019a032404a809108ad313e04780930d660bb25f7c32b16823322038c5db086a01c2446c5db1b112046408888c914f1b042c9868b0baa2fbc3524881811e024c67147c7812a024432e87c70a7e1142414c8291b36229a414c8291101310e0d58208981b1394206437384f21754334837296831acc47d4b0984a20d823bec54d07fe1df45c5484f806213342e2884f089d2bde17680f701652aa62cb824d17150d461ce825105cd0cf619e811906a127d64fa8c7295230b6c81c4a858866341a414c8ad10510c76357831c93eb10cc6b245a78f620b8e171864d0b4d27562988f3884570894115834e923b19fc80f8d90922f169c326834e91f7180c6b9429d853a318a47bcd5900ed23c623b840e879703ac1e548ed88de1252297c611131909de191827705610f861f0852f1a65232e07483168173014405c468f8d1e3662462c083055910b65fa842c8a23103c288840a841715f4105437987760bdc1bc47ad8ce61a9c3d648b98aae1cf2026c04d1e5522767a584b71ea521ee45c887b1139230e2a783c68f170df43c548b9835e227239fc4990e7d22be06f80728f3b0c3c16245278aae3c6c3ce85270d7d22a645481ad0352392a454ce43035e3a92446c8a91c6921264468123109122a673481ab1cc1227672481a91c8121ee0d68ea290f3041c0a84877820e063a432ccc3057d217e24e85310c1121761ec84910841213e0fb819c9033164c2f684688e1b1f9c2108015801e005438646278c26189a40ac3db13f50da6031806506d1202e1cc83911cb11b7e36f8f4a8fdf08641cd8b088fdb1224257438f871e09643f683590d661e4e3c984688fdb19a42344743871a1d0a3ccc3a913e90d6e744803502560d6a3aac6c50c750e261cb83891cb11d0e12c8dcd0ae611a41ae83df00b204ac01a46d98286323229dc66708ca11441f189fa88b3127423043cd87320cb436383cc8783202c7af43ad81e212ba15cc06120b908b60788319095e18843a4404b88da012a102c49107b2107a08ec1eb0ea9034e2a084588133415c78c405f912a034c06785770782223c04c885f1e321f442ac80d1060a) (ReplayFast.packedGroup 6 0xfc46ff436b8d8e0cb43214367873a3a241af4319872e3152186c34106fe04ec1ae430986820dfc5c342d987063142153c3a103a10a3e13c85f485130e7462e4273873a09443c5427185d20bbc35c8d29090109be04a849d195d09760fb8e1c846f19743358374845f17ec3a1422787ee10142738aaa825f0e741a2812f18b907c61c6826e83d70e7c48c41e78db6049a0dfc60f16a105b62a78df482ab08fc5c5414d9a42043208ec25d028a0d7a07fc255193d01e624681ed0d9900a63588ebc801703bc3bf400780aa239a002c0071c5a0a2439f800b01fe001200ac585037d001e6728e2503d2001406e873f0ba635da002ce350052001471682f50e7e35dc18c81e70dae001c219848b1c7a194c2df8e3b002a38bc049830f01b601ac71281e900f2180c3f941138a5a067a03cc06100f100560028e2d0116122c39f8d77086600a417a831900c201e40f485e4800b00a4189873f1aee00141888e3d0f7238d2002c06d00521cfc6bb81e719da38ec22b843d01b6005471a83ad1c7a0474250849f04fe38e471b836303da0dac2778155040a001484586ed00ed005671d8e350b721cfc6bb843d00520c641d68e3d093e38dc00a905a805300a47184077886601da014c11319be00a42df8e348053053439f8d7700da38b40358029039e38920a6ccdf029a38f439f8d77060607c471a8499086a194a0a6c4570e7e35dc0f3830b01b607c424f8e351c6e416c3b78f930f9e00f471582811c5a136416c414b886e1fb2004c48b08561cc2003ce351c5a001c715814d1c7a1b5c1d68270800f0bd403381f1090e00240f3862b1c7a127c2508e371c7202341ec874502da1c343c786cd1ff616fc7c986e31fee38ec20f87bf06c6001c0a5416d83c207ac68c8e28829b0bd4189849f1c6e128471c8745011a07c4243873f1aee00f468e82b903c238a208ec3131c7a128471c806703e2121c11782371c5638bc179816d044d044e1398e3a8053039c714800b830638ca004c0311c6a00a47138009090e125c248811d1c71002600484cb03e2044c6728e250b9a04040058e2903ba326a005c1f11c6a06043a48d770016005684586ed19f9002e71a8749002a38e40c08d7719ca38942e68063022600240f884cb1ace08143138e368013044c0048e2d1c6a339471285cd03e2053471e85c10015053608980091c5a339471285cd02020c3c71781e906ce2372089c1f11c6a339471284eb001238b400a8e390052389c080811303ba053471481810b0a0a3c6bb81bf1c7a38dc2e083d90df21db47a18d2d1c6509c61538e3a822738d46728e25001238b403185cd06ce044c2658ffb0dce40fc13885bf083238ec2718007029638aa138c5cd00121c2c716414b853e35da089c0151c7200a4713803101b2044c046811d9c6e14c46994113801238b46728e2500c617347fd903f022638f418784e91c5d044e71a85cd0b8209c2004c0151c7200241868e2f062238f404585cd061238c418c8ce51c4a018c0f4817702960474366872301b204040f381131c520eec64d81e909d635ec2b8411d8052389c71a85210a62158c71b411380120c34717808b0b9a0c24718831919ca389403181e902ee052c1888e3d01b2005471c80291c4e38d408984eb0b0a06fc79c8e370a42158a089c009061238c418c8ce51c4a07a41868e2f0116109a004c0291c4e044c0888ce51c4a1734080802f18f631e40f88009023a38f42e584cb04fe0d8c0f4902e823b04746bb8e3505121ee2004c1f10052389c089811119ca38942e68101005e31ec63c80091aee060471481dd023a38f42e584cb04fe0d8c37d411d8bce38d2004ce3519ca389427581f10b9a0404017811d03d20022147c4a10fed06fe24e89d4823b38d421980151c7200a4713803103ce02340018e3700e6127429884610dda15c423586210af612b2004c0630df605dc7df83632116002413f85b90df100560f88e350202339471281bf023a3f4400a8e2d03d613bc03185cd205e325c717830d099506fe00a8e2d19ca38940f58e3509de17341b182891c6238cc18c828f050615e46bb8e2b007a01cc3768d2f0572422c2dc81be8af30a441478e3b086a35da00ac1f10029132e017808b058a38ba213c5cd084d00566728e2503d638d427785cd005e00542e08e3d0996022c3ce8e2e8997339471285cd03d638d427784278202326a00ac7e7002a109a014c0291c5a339471281e3011238d42e6810103e2122c1b386fa805307c40c48d070052339471281e3011238d42e684cb1c7a38cc148828f1c7635dc2dd8ad6899702246728e2503c6173403181891a0e00a40b38f43020200bc188827f06c6053a014ce3519ca008c014802f03ce121c24c84971c7a38e4188827f01b60d2408a84cf099615e2683cd071c6a122c0f885b919ca38940f180891c6a1734719828f15ae35da697c5cd076238bc04582b8800f01cc003826a99bf0a247164ca79a66118c2a1846482ab05547a282048e8b10cc6b28d768b9b0bc401782c50e89172e2e585cc9197078466f43178dc60c5a3a2c2fd1c5d1af624783051ff5089e04582268caf1af420f45c999fa1bb415ec6210e01087631084ac83e303ac07782bc83cf38d40f38e2503e238a407781f51c4e02240ec821d1c5a019418081f91c7217246bb843319bd17260f38d2e83df)) (q (ReplayFast.packedGroup 6 0xf0e1e189548ebb29ec2af8a708eb3305461a472d891e333a355c42f0d551be604582f31ff51aae3b5803f11ed1a8e36285490c86120407b80268acb17e42b28ef307e1009e240802708f919263248be70c32283a324c61713e515e650a8e448a5f0ffc472439386920ada174c52f12e509c628783a1012e0ba419a827085d3142c04b850f16a60e4c04b850f05d230ac307833518490e4e1c9864909a215e410183a10a1e1a8c32a87a918d62bf2351c6490726048c66b46498a0e025c2878b30866b0cac19a4579812e0e642878b008727143c1ce8097147d0cd63598da4834307dc0d04271930e183c4c641b182be23f2071c71b1faa401a04bc5070a160e4c2bc809719f62ca204bc2e90af20e4c28380e3074233ec04b894881c7141c2bc839307320cd204bc203012e0ef46a187590c92349204bc6b306261be410182f706261acc16386a11bb61f4c3ed823f0de21b3c0d881b71eba079404b804301c6123423a8607110a09c43204627903a2c522bcc3930a160ba41ce83990af228dc5158a350c4e141c518462784062c0c3134579873a0e8449744838e5a090a1c9c50707320e741d0857905d2142c1c98a37125e28d451882030972120c1f284d50caa1ea4313cc6b1481120e1ce83a10d32120c1ce839314620ba451a84b90a1a28b46df85e30d561f6c3eb8a408907239447c439387420e741c9848302be0e841c18699073a2464786860f0c4e23e21c9c399073a0e842bc850707520e4a2bcc9451456048c2838af28aeb0cac6d245658aca16ba2b6c23f0d4915ae3078a3c8acb2b2c13084228a472a1c4778a2a89072864499812315190e4e520895502462cca1c2c24704a600d21bacf4911a90cd667d8af2863f1ed419a819c85d314341d086b913aa0ba45af856d0ad6159454d869509921ae40b083831a4e0dd418f848285d30ba41c28b5f074215942a98a9b0a0e23ac1ce83991b362f9c5f08973179a2df45348ba507d227d47ae42e98d720e844ea8b5f0ada15ac2b28a9b0d2a23ac2648161073a0e4c1c18d2706ea0c7c19b87b51126120c6e48a2f0d3e1f4c3a6834f047e0e84359857513f60ba40108ed10165120e69383a10d72117c5fa8575015a094c17443938d722a6c1d089d5070609e41b8438595360e0c2838b5f070a1ae41d089d50ada2a6c34a88eb099205841ce8d2706ea19a43da889307260f6c2bc8a2f164a2c5c6c58946872719a454d88eb09921ae40b0839d0d6e1ab435983c9047e1d741308bf50b5e120c2ed8a2f164a0cdc67043858d720e8428384c9070a00c42ca845f0a4617f463a438587422d7c2b2855307261ae44ea8a9b0d2a13240b086a317ea0e141ba46a38d720e844ea8b5f15361a54264801d04c2148c208866906ea27ec351840308452d7e54d869507421ae464187bd1a092a6e28383a1073a0e6454d4b4b8bfa233a584ccc117212aae1f288e495372a6c5798a2b128a048c2878cfb16012a6e54d8a410752286254dc50f16122a6c0918aaa953733ec54d8b6896132b5c5464aab92922aac4994a9b87522a3467d8a9a95fb25545998d8b16d12b5e1d48b329557048c1d48954953f28f448cc95302462cba2bad07d06e10ca6146907d05d10bf618082fd1db50c7e18f83290ae923ae283891911d623962fd88e491d72d0423584c907421ae47a4852307b623aa1a9cccb06a5246628386150c220e841ce850f123127d67ac88d293ab14043de8c8293a72bf45ae4919930a28f461e8d8b180524160c48b5e91f328e4595894f1b162d6a332c6690cbe19943358cc31dd9239e48988f88a47148c22844f38976157c27948dd8cfe19e456a48af97aa185460d487990f22f6c2538c2290f315642538bce909f04b409e8034885b056421640e183b60382400c6831b611ff62188800898319cc260445f88be213a3dcc02f0f711fde24887fc89971b1c26541ef891607ba08ec39d02391fce2a68e5c8fcf0e3458447cf807222ba2d1c6990b451efe2a08a9e83eb07d47c7438f8bfa0e3a3dcc01d1d411e3e3538d0e8b4719e42d1478b81ea1f8216ac0f505a90976298825c81c30384621477f8a0e31da3b7c1e310f11db603181e90f1d070602a83db08ee102a089c1f70212070408946e18cba1b82292c1410262105a224c525089227d23a4c4b7156d1b6e1ff8f290b5e199c2cb88c315b235aa27ac2310f3912fe34586a50506347a18dc4b70cfa1a7c6e887d30fa219547a88f6b1e9613d425f804903ba049407786db06351d161d08c7c8e7f186c31f42698bfe09a2398c9050d351c861fc85ff11c91c362ff85708e17087c36b439f8ce60e7a37cc5db0c851b5e36285490b11194e1ff8cda8907150c22f83f5090518ae30789d28c5315b454446278bf6233a2fac0591819179e3538d228bcb183c4f045d3891612ba2e6c443080d0dee245837a8b97077410445b98cd20d241a38e0e8af319c44b28b4a8ae30fe421145638d0a3d4431487208a5b1a1466285c68a4706740d181f7089d13a624285431a6611fa273c5f908d1138e2498522819302fc064822089b318543088c3e89970e643d6443d9596097c1e444358212067a213c0510165089e12f86b9044e31bc1af43f7899e133479242c380660b0a1b0c38d06c10f8e1f18466875b1b1478f439f8d8a32121bfc2531a7109a61348dcd1596) (ReplayFast.packedGroup 6 0x1da42344a0f96f218445cc48cd8aee35f43df4221919a1f0411086309417363417549d588ae176c4a4c03510de17561fa85ae82b71a641b9815b0baa147a4a2c5db06d51afe2ac8f5c8bab115c2ed81b19e520ffc48c85af0b2e213a0adc37308ae056c1fa8403109606c20adc15f0d2a0dcc2ed84230b5e19a40ad427b8d320dcc0868cdb193e275402d85930d26115c2ed851f1e521754425827b141e00d42f2884f0f860ada305c0c70443035c1104373928a182c28c894906e61784586437394c20dcc5158949156a182c2ed8c3b182e282c78c87d11e361afa505cc011306327453e827314162a6c51846bf8cf21b143aa86430c360c4c35f8d0b1a852ad65c985e116dd25261b985dd0bc62eac530894917652a6e36287551b6a1a8a47fc5e311fd29ee3088be294ef282c3098c3894e318543078bea94ab185c3078a128c17182c4a2ca550bc2251428a8b0c8c1725145a6894514aa298430549fd93fa184c60c4a69937e184c5ac460b96ba2cac59c8559096e182c4744a6194aa17844a2850d161929564a2837316ad28c630c8be2928b28c4286894506e6177452a8515181129562ee83731292307a4a2ca310a1a0dcc7af87d30caa177459d89450a2a2cb251fcf5f0fb61b3c5a78b3b0ab23d744a84a3186e6178c2ee8b0e8c1716ec3054a2d8a7e1aea515c5db1eed1d663ac8c208c53132431445cf8c5a173a50cc0c31b2d285633986a7098619b2507c6730bca21f2501c4d917d127d65f9873c93e72e3445c8b88828b1abc3214133828a04ca4f2cb6d0bc62e02444c3331111278e358863c93bb016c50149d584f20b624e7ce6b149d23562f188d4930f29842f18a8092ab2ec42f18c048c5718ac186437387061a4c2ed8372929709e43498341209d252678c87d30caa25162d08f4a8c6f157c33e8f1b1ea21cf42dd84f2826704cc01a4349869218da484c131006923ae0988016861b39344e7425784ae0c32474c55901a1236e2ac809891af300453e8d8b13051b261c886c8879b07f41e64069843e01a246ac60f178d1b263648cf091a710341ed8f3a8c4f189c57740cf819e2ef2466c0c51e61225611f8894919307b47ed489f9b223d5c11f8117112b321c6c381ba86330c6452c40b781ee02da447c23f065606ea00bc01711d51c5e00b87169113005c4694883802e2352266c01709990e1600b8384909f005c4274565802e1592216c0170859149600b85248db7005c36d4779802e1de2113c017044d16e600b85b886cf005c1b343f7802e0fda21ec017087908be00b822e84df005c1374417802e105a003c017000d1c6600b871890fb005c74d486f802e2b2a3a1c0170e850d6e00b835a84d3005c1344217802e085a434c0171d11212e00b8bf4900f005c72743f1802e0fc23fec01719611f8e00b894a8f57005c3f14325802e0c923a7c0171e49036e00b80da806b005c01a45e5802e3c5214cc2990c81158670d87ab0cfa227a1e8c4b70d0a16342d841d58c2a07521cbc9e30c262f121c5c7fd0643185c2f243198ac233ea120cb0d0c1e2c42060c0c1174207563078ba2824b3ebc17540cf8c1e2f12060c6150c222eea036cab504822792035c0171ce101a61c881688033005c05781bb06420cbc2a88c8703aa234c741845d1d9a00bc76a40178032005c28e888280470f541f5401981820cc400c8a550181006600c85130045017e37083c6804703041c880190a0e008c00c805f01820c6412c838a8047235c00b811700da01a4154823f1d5e21a478b87d30e9a353447480cf04b2049200cc74f00d600640608179072e0f4200cc74f0182008c00c8147073608641e8c6c707a11d3e1c880c080d7235c060806d00d601a44378895030e147c0fe8219002e232440382b10bb63abc434867f0d36358c3e985530e9a1d3c5db88ef109521be46b80c100da01a443780171192201c154887d047e360c425487d81821b241cb8cf090df1b241cd900e83d7050c0f5866b118520f66e5857d1c0d1d3e035874e819f03040368069064e033a41ac4b70b6120ae2a08c608d87122c20f4125919a185c41540c181820e0c09244d787420b9a092c125106906ee1d08c7e824b146444a80c1071a15ec4a240cf84a20aa2060c0c11112145446d40c190fa20f4060806d00d62e6a060c0c1112a146446d40c180d601b41b888db0182143444740c180d601a478c84b70fa6195426b81170d8612dc78c87d30caa135c7a58049022e13ac2bd8949019e0304035806910de24241e586e50e0e061c11081a70eee049408181051c7e06ec742494991b60d3428c89458a1a017a437c86f1ba124be0f08208921301ac0348da709de380a46dcd27106920f6693851d106b21f400b88690752236a1c5c38b0a26141c02f438b87220e2c18c8cf9103a0d144978e4f107a20d43098908907b183c30b883c90df19f433f886e925f0e4440e838b0cd61fcc4f747fd9776184c4ee459b8b361ff470c491987fe15346474901869206c237ac46f0de91e6e3cd849a91fb41f417348d3812224023aecdf30eba29da418c0e501e2395232bc6c70c790d4e469812306a5003e418800f0cad237633e88dc91ef022c043808d1ca523ae78a83c691ab1a9c33684cd899e133401a4893891e12ca442c2dd118920761ce8cf68f53127c231414b81e2052a38bc0930e2d))) (q (q (ReplayFast.packedGroup 6 0x176c6b943378b8a17842f180970bb60cdc1d0888b109e21e453e488b874217842f185db180221e6195825503760bbc0548f26909f1a6408683a10bc2178c04b802115be30e433f869f0fa61d3467d8d910c22045c11f801917c5204e4a28ab4866f171404b80210bb60cdc19a832b0d4b095444583b105560614156461d80421a922e2c61d0f4218742e287eb8d321f9608682408d232ac430989a28b8b187434883811b46048c2e2469180422ab46c589368c3b025c30e86910e9f1a64086473d9732184c4e846a595ca184c4d646918bc2178c53b461d8bc2025c30e8675947a184c4cd461d812e1784010861d0cea0e0409189508ceb025c596461d958e362c4a043378bc2178c46b4097812e03fc19b8240898f093c2f244c1898e1d3a04bc61d066e176c04b84c10c3318644eb861113c1186630986191745187619b838a8983164c797436184b20d82252c67f04060e941d38d43095212947ed4337866e03fc26045cf8e7a27cc1d48c0f15b901c60388431086e3832260c4c10d4916e62ed863e8983251419bc3370a26025a19bc675193e096433a8c9f047e176c04b85931e5e16e433a80210bb6025c2c98f2f10260cdc01086990cea043451585db012e164c79788131266130433c89f10c3627b45bd8b490fd621e2260ccdb098218b44f844c19bd61f9219bc5db0b263cbc64f823f1e521a442e78d5b09820cdc30e4813957a18644d847e589861504227845103ee2332352c0210bc6274a33ac5e314d11996389813286a71a7c3e986550e9a164c2d786a507ca08fc3874097812e03fc1a9463794da200c564462f95422b0c49c86bf157d0d4e04b8ce706a511fe30e864f08fd129e46e869f0fa619547a584a715a918767af9069132d0d4e04b8a2b193e08fc01083531006187452044a7894e200c25b8a748c3b0ea44018da08b8b2eb430989d88b73200c4cb4373899a066c2e243539532184c4cf409784820dcc1a98021128a025c56289550752279204bc353012e176c30e862f130d025e04b835306e625142dc802111ba176c195869f0fb618dc36583a90fea2e3231bc3a9170916e601085db159e0cac2dc8f188c5f0e741ac45b98fb61b2c3fa8adc812f0d4c04b85b90bb60d6633a8251071a0d4433283588b730d4c2dc8955130e187601088d515c60cac6c58989100608fc0dd8a028b730dcc1a985b907520d4c1958373128a16e45c089cf172a3d7c3e9874d11de257c401823f037635c22dcc0970042289c5628ae11b163d7c49f87d30e9a184467d8ab9022e0064057823f1a822ada1b9c5e304810d4e120830d8bc60c345ae406d861a261c32380210bc601b2186c02106a628ac190830d155d0d4e01085e314560d4c186c3a906190d4e4d5861315c10d2619a888a85371a6428f41d7842e075a142ccd10845096e2c58d128267096c1258034825316542cb81328043008428c8128850314fc2b4858882530084289812882bf0ddc5f586191425056e5e0861313bd04a61b980210d8a15d41b980210d32043476286c505360d4c2ed8643052a0a04142825b02b6057c2d783e5142e1a64086812882bf0dcc22b865b069221ba0aec15d02bd0d4e1b980210d320434762828502b60a6c1a943778c22184c4db43538d3204342ed842307ca04a450b429b8a160082142c5db153508de1a984d482bf084c0c3412988fe057c4cb89e7096e048c493861312f10086010837308ae09a40ac802106e604a4529865b0bb60fec21184570b7208dc1bb829b0e4908de142872482530dcc2ed8dcd02520886195833504aa0b9c3ce863e82bf18bc3e98f5f142d04a611083730042187422b826904f6176c2dc838302be0564094850d1e1a08dc2738115047e06641d58a16844318dc010837308ae09a40ac815f0706020c515861d04f6176c28682210fca061a110cf1304411f9611f81170b463c342d783e50ae518de1b980210bb60e0c041845704d2056478982b28c3b22341b943ab8c3a168c1d5461d8b461a7c3e88f1b147a1d746dc8a3a87571a7c3e986550e9a1f441a7864f075611c458d8b190c6e2c821d5c4d50c3a0eaa317c65509ba279a2e8c7e101ee3aca2b9c69f0fa6195426e8d6d14c628f2110c2210c7d13a62538353897212dc537864f097212dc1a98976894f1f9426a427d8d2618bc13e85d088ff3d7c3e98c6513cd0eae7af80d10fa631945f942d788fe13a4242849f1e1109ee0418910845b02c48368eb282b7176c6e6845706fa0d0412c857308d20d742ca8133041d00862ed837302b609ec1c182d7004208b44098ba6845b178461b84a717d900861b9827b02b628ac34c810d0bb60e0c6e680211e52115c790803502b21794427884b022a0b5c28385a30312233c1168a3085af0cac19a825505ce41f4155422d85ae08b45cf861913b50b5e492861912c508b67af87db0d9e1f4c378820303663d746a1848d07560b5c23a822c919f09ec1b9802102b628ac34c810d0a0e178451f8a0e90f3080c7ae8c6b10f100861b9815f00411da64b38bab1b16296a0afc4570bb60d043a140218d320dcc13d815b021a0084764815f0bc22ec46c5896c82bf30246c5898a80431a6428f815f07060dcc2ed87690cf21a7c3e9874d0d32147c1c180210b2a3c9c467823f170e0cdc1a789968ed33c343b44a3196d618445b847698b5e) (ReplayFast.packedGroup 6 0x1e346ec8595028224221bfc61313990dee3078b8486ef0ffc3fd43738fa61d343e88ddf1b5504a65c58ce302521df208ec39d1a0608dc1e4866902390d7620c8efc832f17fc0cb4019874200621adc6c50c810d660788892868b1a0c279420b81de082a197c0e706f5050e4268142810317e4040403180621ee2193c5950ba90c7e26287f286230be4396430d8bda12fa155c0ed1add002e0f0800a84170784105426999c61b6a113c7a3044d08de3d1843c842f17c42b68802842b0e8c54e41f18c2229120e3c1c7073a17cc1ac41eb814e20220e3cce712960e24646402f871a21a4017406b8272153c153402f86b600bc035419784b2065c1c6835d025609a20a1c14303d6230c13184c6832f19a41a1834507e20f3a0adc2e11911049634f8d430fa60c4c3788a7f05dd03661cc83270d91028e5628a271b1624fa040c3fb084501b6036851502b6176c04080a301b23a0c1958cff0c7e370c10a40d9814602040ad85db015e0e84195861d0c7d028e0ad80a30fce0202068cc0f0eb1028e0ad8081074201b401085db0656035406880c50146049417740d5865603fc12a80d481a3056c04085db00da0cac1d0802106d6034406a823f06ee07c454185dd150103460ad832b0bb618fc30d86430d620dac04080a900da36f41d08457038e18b406d830d048e03440cb84cd08a2118c1ed8dd681a3008406c8a3d19b219e47af80d10fa228dc78d85571692292a06cc06d0a1a008411f88dd042e1a7c0c487d30fa21d3406c81bf0c1e2d9c2938b46842f008411f88dd08ae085c6e982a683e3008430c80d90da21f7434f867f0cf62b7a06ccd911529035646283b105cd02a61d080a906fd02060ad85db01aa0cbc3ab863f0102029c17784f505d5020606a815b00da176c19787570102036412882ac81b3176c036815b06220354197875706d6008428688dd07de0c3206ac0d9004203540ad85db00da0cac47d8dc30c7e1ac423e84810c5a0f94155806d0bb6056c195863f0c5a2d04188802106d607c4173823f06ee143425341f18762221206cc15b0bb601b406a836b01b200841958dbd06222d04321863f0bde020c358861b0c5a128424f827f03e21c94462850d07ca277420783dd047e113c11b84a681ab056c03685db01aa0c4607f872106690c3647e88c4846f008446e869f0fa23c6c2e789f50b4213a206ac15b0bb601b404181f11b7a1a64397832b0042115c297823706e61a5c18882ad0bde1a9411f8253042a0b1431e89e301aa1aa43578577063e0eac186880314810c462ed806d02b6008446e808303e20cac75d863106220fbc462437382b608dc19583730bde1a9476c85b887df08fc01083c313a618542d0860f0ae62f2c0918a3c86e7056c5a0806c846f14bc0ad85db00da020c0f8872f0656008447d86b3055a08fc11b872507ca0ddc253431f899a0c7c23242378a5e115c0e380db00da020c1f785db02b60cac47d86b3055a08fc31f861b0d62008446e81f11b7a0dcc34f87d30fa2195478d8d3308fa0f94253823713e90dce0ad806d11f61acc19585db0c7e18740568083055a091c358845708be0e141b984770e490ab647e82ac8c3b0cac17782eb048e3b6230cc5dd14e117be00f82470f2108b62b2839d0459129e2538636845b097c116812b06bd174654b8b628a5f143403643379806362c4c2415b82b6174450b415b80da14640ad422d8cd20d0c1a283f118b1056e297822d02b6174401083371bee01b422b826900621ee431945d1845a01b42ed83f905af020c223422d866e0b5c11643778042274c2ee8a96861b008457185dd15d108b611685dd0c8d08b652a8c3a82b7056c50b815b0a5e2dec1d4802106ee2a620adc52f066e01b4010822d02b601b419b822d05af14bc010830c845b115c2ed82690ae20fe401882d700a608b2297c06d00420cdc2ed83910106054e19882b30562054c1888656866f01b419b85ef0a5d17164018a4c88ff15a43bc4337866e14bc66d8c9f07ca08fc12c847f142d14be19b89ee837f06fc5a643ef87de1c9219bc33700da34840108c8c861b0c3431543378e5e01b218cc6551e96279a186c3a9012d056e5ae86171899025e04b89ab0c1e26ba04bc6130c2e2b82036c06d012e115c2ed825908d219a43a140978482025c036815b00420aae2ed828586a2094419583b1071a0aaa0adc09702b617840af415b861a01b422b85db1e5a37344ea83450e8501b619b8319012e176c0368a5b0bba29640ad88e507fe171419a415b866e1e84036c3370d321f9418c80970bb601b42978337048101b619b861900da056c33d828482b70cdc04b815a866f0c6404b86990bc6178419b8a7d021a178c2f08a7d0bb614bc2f08674866f17842f180970d32174419b810d187217842f180210d32043456f867f0d3e1f4c3a68a7b0bc2178c0108adf065635fc0dd45d186320cdc42780970c3a176c297c52f066b0cac19a88e504aa1744177461d858e178444d85e30042241c56f898311fe12944094337861a025c2f083370cfe057c142c3190bb60ffc48c811705090cde2f0861c86330cdc3f583188b8b1a6452d85dd021a296218cc5c5066e025c010831917562ab42ee8ba90aea1b1c5d883a916d91a9650582e68633171419b80970042176c3b485dd06560c6419a86a490f3048c669484f8d8a)) (q (ReplayFast.packedGroup 6 0x1b40498507025e19fc34d87d30e9a0a12097c11d025e057e34c8364825f18ac049c6990126046408e806d0cfe0d94283869d0fa61d3457985230785024e097806d02320474049822e825f141c08c40938a0e024c3078b891ac22e02049c271012619fc31487730fc606ec11f869d0fa61d343078d91149d024e049808f05da0baa08ec12f04560472097c15f066a04ba0afc119025e141c06a8352825f04bc08ec45f023a0cd45bb411d82322ddc34c810d01ab09c406a41198426046408e801b02bd04660af811900da08b40f8824f0cfe1a743ed86cf0fa61bc430982630512080c7ae88c71a86123441183a7074a07ea144c6131379098e3098920849f1e8c0d2422d82be0d84109c11903e3183c0f8411d82be04fc109811d0252338c2a683ff049e098c00b411d8232057c109813f023a08ae30986110f31084e0af822b051107c61d48b5c81ab17e406a415f82be07c418c822d19e6096c10943698a320432116c319045a07c413d829a8633057c0f88319132e0cd607f83348633057c11681f10cfe01b434e87d3123a08fc3098611193e1fec19a83e506310cd62fd833486330c644f4415f83e21a640af836584f604321a9c25506e5057e1a981f1045a01b448e823f193e0d9435c85450c2618441b4815f06e717ec0548f2686d308fc2fc84e70b1636dc06a837286cb07c4116806d123a08fc3ef874f09ce162c6db83650c2618441b4837393ee27aa1b4c5f9074203521b2c03106d1057e33f806d0d3a1f447a887d90cc6184c30889e713ae057c1b289e886d317e427384230cce05841f8422d8a2608b40f8811900da0da41348373146619fc34e87db0d9e0dfc51b8f5d0aaa28d21bfc3ff19c620ac096813d10de35e21bdcf5d120a21c21b9c3a9126109a62fd826886d308b41a9c611145d08b6289867f023201b448e823f03e20204116869d0fa61d347ab81170efa19fc34e87d10ea20ce4308861306d2251c5828887094a2c72116c1f10a2a1d3a0f8c22d03e2183c34c88f8862f2f246c5896e845b183c0f8806d045a29cc53584b70c2226646aa8a64845b183c33f811900da1a743ee86d30fa61d3430989bf0c22227c25f41f18a2607c408c8515045a183c3098d9d071620dc5038833094908b628a81f10232183c0368317045a19fc34e87d10ea21f4c378833906d2183c5a6860f058e0ea44c488c709490c5e1d48bbe83e3046403681f10513183c30989be83e307c411f891d0c1e08b61d48a8083e304e400c812f8c1e184425f4119845a04640f8812f003709640d285190ff6006c0168cf3081104be0f88119025e19fc036869d0fa61d3412d822d050b184c14242138bf60c9c35187550fea127c3bc8d33042615a436b42859326248c47789ca84b71b142ba41f18c1e2e141168b8100da19fc34d87d30caa3dac08b825b03e218aa12dc22d025e01b4117c67f0d3a1f4c3a6860f149e257c4778b80845b144c08c41a5845e096433488588233069408c867f00da1a6c3ec87d10cc63d4411684a704b60dfc30989cb138e1b7c1b283e519b61cf212dc22d0232097c64f8284844f0ffc094831f09820eba08ec2270f46097c08e82891d8e1014434422d86f608b4036867f034a1a6c3e88f510fa619543078b0916de2e047a5831708562bb2116c1190c5608ae09f81f1871a20720d2c1430232069413d845e834b1e8c116411983e204bc03681a504b619fc34d87d11ea21f6433187d30caa04645248a43148e3d2c1b283e519b6294208cc59f0cfe1a6c3e88f510fb2198c3e9874d1eae364411f80470c26327c1a988ef02322db45bf88bb1706163c20c822b1b550d4e4ab895d12b60d944b0425b834a096c3088a450c260ffc472899284b7167c036867f0d361f6433187d30e9a1f447ab8d91022e08fc3be8c9f1eae011c309861116d622d45ba8b7912b2163c20c8dab023208ae2e384bd197a08ac24141a586a61cec036867f16ee1a6c3e9874d0c563d5c3e8854d1e36183c5848b8512be2dbc08c825b03490c5e2ac8b9684b70cac2f98b970e7e20020d2c8bf0cfe1a6c3e9874d1b223d5c02387d90cc61f445c983730b1e10646d583e50b8e12f40d28cbd09520c5a0f8c12f00da0e042fc851504f619fc34d87d303e21d3433f833916e6096c477895c870304bc28a83538e76183c6e08b80825f04bc0a1831b8a321d3a12dc655096e3d2c12d87c88287183c57d412f825e1d3c224412f95f211240978d4b0c2626ca097c44900da19fc0a1869b0fa619540d3838116e6184422f8b75116e17e42b284b700620d4c097875d06350d4e33f833906a61312097c7a304be04bc144866906860fc41e444c591ea2de2224c06d02862ddc3078b81170a12dc6aa8d9e8703045c09b8381148e3dac5244143898e04e422484c507fe1df40a1823f0b891126036867f0d361f4c3cf8139098a0ffc3be816d028620ac11f84b51006292c52485550891131634c861108be22dc26244c78c1e274a0a0cd4b021904c60a0813110dd13162a7810d0bf202042b283fb1de6098447544bf87522fa2253c1c7050a0964094845f8c262722228c611163d10f62178e08850b17ec1424365896e19fc1b2441d883218d21f7c5ff04b215c21e7c2590ff50d962c788f50832171c1b2863486e7293c5c9858f06e50ec62c7861f083a170a1d5c54f0792) (ReplayFast.packedGroup 6 0x365445c40cd8736179a040cc9f00630a141448031074202041fd8ef5075502061428289006217e41d0825706560d24156823d04f60c3c3b140318512020414488670d3209c414483fd07ca0a1403682370fbe19a432d81210ce200c42a280cd044d048609086a085131d3c1424271850a152c6748699021a09c40cb86c50bf20e84189863b032a1284122850903fa168c6a18b7a83e301440f84285866a3b02098c6670262230a13dd07d1dd611a211ec23d058a17fc64a8dd884e7020408642718ce22d14330823684bf048c66a87f90d3509666b488ee84af33a400d42498882147a0f8c1f1084e0314162423789ce0432097c6c5025d08d629f8464845719f4398422790de220a0e3c6b10a75065e2fc87f482b7030c6f74155893601c20a1c2350b390506029815a8127024c569868515cd024e34386891839009e0e3802680ef01547664027804e366c11b4027804e1e5c11b4027828608dc13980270af208dc049807704e60fbc2fd8a9b0a3d024e11b8077012609cc0a04143861208da0a0c0270af1007e00f80b0827f2fdc6038419175d01de1c681551b360e340aa827300ee0e340aa8273004e0e3c5f2412995f62d34101894e80ef1924013c02704e60502013c1c7004e096403b812907de05041a0837d0f4a0c242fd8a9b053501de01383cf004e09640a0837d17ae04fc03b8059044d01de4178196807b00f403b4027838e009c1848140804f08ac2898141071a08ac4f780210b461a6c3e88f1b004e244c128883b16b2243c0688db8804f04fc5eb82491ece1acc18f82570a9a1b641a083890bca201c0ac82b702861f040138839093e061c14f8194845727bc0a0879704ae097c2a4851904d208ac116c333045909a605880f70459097e34c851f028200842d1869b0fa619544fc82511bae0f947a589fc84a3183c30b89c0849f19f433d8c16846f0e340aa422f96aa20a457c422d8f820d6a115cf35107e009a113c5fb1e4d084e00d8be483f72cfc5478af483e32bdc173415582aa2074128832b06a241f40bd82a8836f006c5f741b396662bcc0d2c3a9151905561c48155071e32320aac38902822fba0a1c2990c7505061c4801a82770ecc6d98ca6826f1a2c7b1412f8d4e28b2096c307059a0ac2095d073184d04966fc8464800b20446ae842f1152001409281ab1cbd0496733842f1cd1047e2a78551080d046e08d8de0823b04742de85bf1dfd047677085bb1dd1046e2198ee08233016420640d5807600e4002407180e2166a05dce8f0175028e0518d3c817738242198efc814734fc48a402f8cfa371a00dc02f1532028c28580a30176035400d802f01aa0464309811b123e26944c78c9d134d046e05d825b01450466051831b0175035628980a3805e01b40db80a301760354309882103490356049839d025e097c08b8137025604ec11b83e50d421f4c32a84dd15422b0c49c8203024a327c6fd40bb805e183c54a40a3814602ec0db802f01aa046430989a88233289456186991b16050449e40d58176028c06a81b7005e1a6430989a5131e362c1b2891e81ab046416380bb014606dc017806d0d421f6c3ee86cf0da6046c096811d1086211449682031eba03541de848d143a12a417b88c8823b01b401781b70176028c08c812d023a362c1e1411d823604b435087dd0da61f6c36787d30de20b1c235886b10da24e406a82031eba2ab41de82f703da154c24684a902ce420c8549017023a047c30381b3031232dc0a18ac0825b1a640a0411b8d32286c5508d8b06ca24d208cc0bb014606dc017806d0d32046c08c8ac3144a2b3464e83651279046e309802f133d046635087dd0da61f6c36787d11ea21f4c32a846b0232057c0968843108a287c510892d1ed63d2c1018f5d02360f941de848d0ab6336c17b80f114521bec20e8b26825b057c0968abf1b1624ea096c15f0d421f6c36787d30caa04b45558f4a825b18bc564411994362a845518d8b096e355449a40a3817606dc017806d0d421f4c3ee874d0da6183c04b8aa7144e028c5628d5519f6193c08b8895069d02ee01781b70176338c1ff854d00da184c0f88a2513522aa408c8117025a04f46ed886f02a907c6036802f0d421f6c36787d11ea21f6433187d30e9a06dc05d861307fe141c2a681f1131e269c4d0881f04d2336c6ef867d04f6247c4d6875b0d220cf47ae858f076236b420c82f90ab613dc25486fa83e301b401786a10fb61b3c3e986f1036e338c1ff85070a9a2aa40f881fb0232045c096813d042621bc51087c51715046608c878c842719f4671854d022e04b409e84e110de2e2c11f8d6d125a080c1bd8561144507ee0178a8683e30ffc1df40bb836e00bc036860f0c26025c5538add0176141c56740bb90ea21cc35087db0d9e19f405d893f1eba1d6c17b848d0ab607ea05dc0af02720e8405d8ae303fa31220dbc02f0c222a2a0a1cc6b076d047635087d30de2376c38d81b68127338c09f8226805f00bc04983a916cd0466130801681272bfc017c093005e184c4e2402f823204742638271005e0474049806d098e04640a18699028219fc34e87d30e9a0f0c47783a91481050e2838ad68127024c3098c4c8127046408e809304e2050c017c7a3025e04ec095823707ea00ba097c25f06be04bc3348dfc825f097c3d1835f06ce19a44b240938232)))) (q (q (q (ReplayFast.packedGroup 6 0xbfc37987270ef61e141a08edf02b612b4070846b08de0cde755885f1dc5056e2bd815b0a4211d406e80c30a8e02743fb83368683122c23984ae867b026c07980f51bc23afc7ec80f51d7e03dc76e86eb0e8e1bfa17fc4eb0a020cbc74642dd87760aac0b488b083eb03cc6f08ee10136037401f80730dc61bb43108fad03de13ac07a8ebf01ee3b742458067013603743f684b31dc615ec12e8eab01120aaa019c09b01ba32a43e7400380063b8406180c5018e3b942be8ebf0f5639440198ee303ea030c06280c70afa3afc3d58e5101fa3b7419e80c3018a031c2be8ebf0f56394407c8de1047b026c43140338afa3afc07e8edd0186031406387ab1ca203e46f0848d01360f6423780330dea1bcc3778ff70daa08142aa84528067031419e40039dca3b840018e5100663afc07c823d06823b8a11ec0f91bc200e4246809b092a07d6063846b08e6379c76f4033810e019c04d823d0066123404d835f1bc203ec76e82f31db60d2c3c287831fee05bc80b82dd1dc60f64237820509c6114c2778eab0a4207d474642dd84621c6c27a8ed2846311ac23987a907b63b7a019cee900663b7407d8de101fa3afc04d87010f0a00f604d83528067021c033809b05f20d6411e87851d7e1b9c07c82fe80073b8477280031dc603cc6f08ee5013600f40198ede807b123401f8e7480673b8c04680f51d7e03dc76e8067013600cc76d82f3047900ce02a80f701e600cc01e82dd0e7208c201ecde1007a3b4a001c00300671bb431080328007123404d80dd000612ca019c09b091a0d22001c0f51d7e03cc6f0809b01ba000c07b8edd018e0be41798ee91db60d4423180330f390d460798de108ee0d421afc48d01360d2c3c283538dce1f3a1a8c3cb1dbd000e03087850f021b9c005800300e50d2e04d834981ba12ca1a0cde10072123404d88ec867b0b1c16982cb1da623cc76d43379cde0424771409b8852046c770842b08623b7c04d8ee6866b0774196409b81f63b74033848b01f23afc0798e51010e026c15586ee865b05cc7464329818e11ac2378de71dc5026e027832908d611bc77183db013610242728e6e86531c6c14f8ed281370bec04d85ad1da504260d381ab1d56042442842ff8f9e378217dc40b0bea11ac2a38e6e85d717e408641e583be0794751429b8972048c39b428f9b1e1aea098c10d0bf204c213cc0e70ea509ce2988458831f06b402081050112019c24c82f902ce420c38f9017031e0274290846b08c1099626f840c84c3022c17f402584c20a941458297023a3b5c77380251e09098670585bb0b8238241468de0849b14842b740659bc2372c7028e07107a37c4032808d03c203bc17d8752846b2f6400d419b8d160baa0c9c6550e9a0a6a099c60106d5035e69584671a56035c3d4863e81af0cc406b8133046a064c69580950cca066a0cec261049a00d20cdc0d7026634ac04a819b19021ef4695823508c6182c0ce424b82061c520e3c0d500e5067614b8295030d035e6958469084602042cb8d1108c6283459a80c701ae09cc0e340d788d23444695846301ae2cd45068597084604cc29982350326092c7a4810d0339092e04080c708460ff473681c78fc23b345f24133838e04cc23441c79a56199c4fd81c7027504ce0998d2b0f5104ce69580950c76118c358849d08ca133c0994235812a1b14321863b1b52127c68885af08d2182402d82350a7e14c44448244846b11fc11a824b0999066e0cd81328153019c04684911ff500ae13282b10be624ac013859f015200ac3b889ee8153199c2a78525078e1664158859f0152102c2888505051e186c307861517be2f4c4748bf08153167c05489ee84cb0ac42a7812b0cce09940bf852511850996158812b0cce2b642cc866104f219cc1c187b309fa10b2095c5f31255034609580d1183508c6118802704c90c6e1fc810c863312242368702862f10ac2e9431381e23f6c59382c708d60132187cfc11f5a13bc24b882d038904ae068812a861335742198810860f395c2198d80857301840338e0283d307a415c40318e1a00c2176c77d00610bae2f683b485672ebc002897482630fec09885ae816f40e405b8d9305650b162fd8dcd1e5a252215dc37701010ade1fa8403109504d61d08513043602bc09a88d31e69056625b86850b6104f634084190ab22272092c5410986049203dc27919e9017603d805c815b05641c98839030d0176056813d08020172158c12100350ab66668cfc85130aec42e422b82f6060464342038ab208aa09ac135142104863f7801b0242178c2cf872f048104863078b670c1e009c1018a3d12a609443eb87d11e361f4c3a686c7065a2a644778b2f09962d440908b468407080c113c61b0695080e10184150aa61c2a101c02700da15ac30a8129047e183c48e8aba825302041018b1f004e02041448203044e0ab426c8129169a236c59c42ad8102080c30882271aea30644c28c9d0a26300a113c0270a0e080c04082271ae907c60f88ecc840718543078bf105620ab430a8289128e2bc458e82030a0e236c58c42b18a260ab60138615055a15ac3078d8b17950ab630789708537048c1aa85a509b50a662038ef68513020440589ee850f180c4514285804e15aa13dc3e9101d075e6f681d684e34184432423d81de232a11bc2870651089e18b83368243) (ReplayFast.packedGroup 6 0x26c6f086e302361f3a04dc0bd031901fe0bd81a70eee378202cc7cf01be1dd202bcfad1f82107c0098150807303bc01c87cf0dca1ba480b85b7013a32b4070846b066d00fe07782ac80473b840bc8ebf02d63a340ee817b1bc2018407780230a1a10a4245832f09de3b9401f80590882015c755808900fa1bcc7fd82f71dba01fc7288039035611d404e407f82f6008c01f84411dce147415782e102820fe4036857880fb1ca46f040579dce37840308023085209740fb8ee30e52011622b848b00021e1405482f101b61284774871104c20be4235846f1db63b746598e50807f05ac74681791d7e05ec6f0832f09de3b9424580ef0046143421480011dbe111c01f83cb07aa1f2c2ed86e30dca1bb43738fc10c420d0472880451d5606f4089825d08fa109a022c32f09da13c40ee806101de022408384a30a6e0cfc2c886bd0a79010e077857d061e1c8c2e540238046010a01ec00108d6109c2398e508047008c000817b1bc2039c01e8edf008a0f2c376862100ae109c23583171dc1015e76f83cb0dda18840738e5106823b82011c17b1bc2008c01e8edf034e015c3bb8e5080af345c0e481cb18f9008e011817b1bc205e475f851f007a3b7c022803f01ce01cc376862104621c04772403d80ae11ac011803d02f23afc0b58e8d02f63784073851f1dc2046c245832f09de3b9403e811907b61ffc77185210fee1b547b6407d8096147a02bc17b1bc2008c01e81791d7e05ac746851f1dc2101c19784ef1dca012e2fb8a0d0d8212840cd8194807b05ec01e8de0808705e475f403d89d63b840bc8ebf065e00f2011c04309ca3b7c02284d102f6378401f83cb0dca16d40118ee0808b10e40bd8de0808713942388ede807b05ac746403381ca216c04e400b82e23a32001cee11dd204740258c928003000419e8e508003011477280031d7e15f4246809b01ba021c23a84ad0f061e043c390170b6e00cc105809d0002010c01c800b1da6378414b8edd062a0282019c03d1cde000c75f80570186069c0d58032807b011477280031d7e15f4246809b01ba01040d780a51dbe0ca4710809c8007000c06380c3018a1eac07e8e511dba0b2c01e86f30186031406387ab1ca203e46f0803900ae03743d786f5013e3b7c771846b0c1100f606180c5018e1eac72880f9007a378202bc52100fa01fc75580b91ca206ac0d68ebf1cde03e407e80bf00ae0aa205fc0030a4201f403f8eab017239440d68e6f02160114069814681730114001866b0a4201fc23285430d72034c755807d034e03d475f81a91cde042c05c88e106ae0d0c0f8407f80fa069c00180c30f6901f604d807d1ca201fc75f80f91bc202fc0b88e8d01f621dc0798eaa81f70d4c38e40f381fa3b7407c8de1013609c437e40bf808a07b477240a588e638843af407f808a3b940f0857d01ba08240228ee501360af4395407d808a3b94246809b01ba03cc07b80f51bc23b7475f80610afa05a41dd82f704161c8c16e80790a3222f2022c09b017e3afc0ef807d1dbe01fc6f083cb007e1b9480b80450ebe07a2022c0451ca201f40fa8ede808b01f476f80bf00fe37841e586e30daa011475f8003018606ac0848eab1dc604440cf852105a101fe02280bf1d7e000c06180f31ca2056c07d8045017e026c03f8162808b01f476f80bf1d7e043c755818b01f603cc76e8e51008a11cc052816907760bdc45983490bad062e0d3807d03163b7a0f4c2071ca203dc1dd8edc821f069c03e8edf021e062e6f0877703ea3942087c1a700fa3b7c05f8ebf01ba03ec0798edd1ca21d7c13886f70e8e0eec0c5407d821e01f46f041639dba3afc0b4844a82b706ac3da8eaa821306bc084410f817e3afc0878e8d03ba01bc030800301ba3b84245815b01ee3b7412086e70df23b6c11d8163011a02247718eab0222001a0b1c06f017e3afc770815b01ee3b74245806105561b8c17f410f80de018405f8ebf03d2000c04d80dd0186043c0b1834702d639bc01d80731dc21b8c245815b01ee001c76e8ee3011a0aaa05fc23d1dbe02fc06380c50ffa3b7406187ab1ca203e46f0823308d611bc40a8ee28467026c3e786e5202e000c06288630e360b1c119423d8186031406387ab1ca203e46f080bf0ffa3b74001823d05970b1c169823385963b4c76d8233057d08f6239823c84e3000c32f866b018a345416382cb04e107a60f4834989163b82138c2711db50bfe6f0824181363f620a3c1a7004e051a0f4c0bf018e031417f8ebf0ffa3b7417b82411ca203e46f08039010e026c06e850103d23a3217fc4eb013603740ef82311bc203ec76e82f70a023b840078e8c848303cc07a8de11d7e08c617f8ee0831f12247714109821239ba019c4351d55000e770833d1ca200cc0018edf00ce122c23980f91d7e03ec76e80870136037417b81df164d000e01980f91d7e03ec76e833d1ca23b8400180dd018e013c221824108d611bc77183db04e6102475584e503b639bc0c782311dd1090601980fb1dba0cf47288ee10916026c06e82411da6216c38d424180660cf47288ee10006026c68a8d17048203e475f848b0136037450c857b095a1e0c80b854702f639ba120c44309fe13ec33685ab048100ce19e8e511dc2122c6f0803308d6000c19e8e5108de3b8c23988151dbd056e7288de10072122c04d80dd007a)) (q (ReplayFast.packedGroup 6 0xb42006cee1000e3b8c011801f1cdd002677080071dc6008c7378429001a1464004801f89d61404102807f1d19003621480071dc63b841ec849100ce008c7378001088611046f08ee701de00ec039807d0dc61c747d68421023a077c64b8edb0e2e002e0fb80b280133b7c0038ee31dc203bc2368009088a37841e586ed0c420c5a004cedf000e3b8c23680ef08523b84773844700163aac0fb83170f0a1e0c7fb816f00120b4408e852114b9002e0038ee308da03bc0118e6f00920f642488067011a04140d480331ca2007c0a5871100163b747748ed3061600343b087a70a6a3b6c11182db057d007e236804907b21e143b285a107d9002e0038ee302960a5c76e4007804639bc0058ebf000e394400ac1af0065001e0038ee0801f018c0308e8d02e63782003c00b1d7e013423580071dbe003c755808903b6005401f800105e20bf417b8edd05b6007c15f403f80163afc0078eab03b60224026846b000e3b7c1df8015060a0bf41368ee8802b10ac24580671cb5003e00a8043009a001c76f842b0916002c75f80ef08f202540008d151a2e07dc06d82f1007e070c35d858304ba13ac2808e8d03ba003a01fc0150a62068200ac04d000e3b7c215848b00163afc077846b1dca15f42568785007e3fdc00a8de0808701340038edf0856122c0058ebf01de11ac0118e6f093a1174772804303c215f410484ad034e06a43c08eab061e3424746404d80163afc0038edf01de013424e8058809b002c75f80071dbe008c7378079009a13ac2808ee11d1a122c215876b00ff3d14281404d9dc201e4005802300fe378424d804d017e16041538531132902fe03f8de1009a126c03c800b004609741538545083501fe0038edf00f2002c75f80231cde0f2c37180bd00fe15ec12e80b3859e3aaa03fc0071dbe0f2c37485b70916019c03c800b1d7e03bc04a80231cde000403f80db05e202cc7558531083502ce04481db035209e203cc00b1d7e03bc0038edf00b33b940f0857d008608240d3849b1bc210e42e440439dc2001c76f87270dce0f2c6f08ff71dca005605c81ee802310ac770400b9dc20044005401388d632ca008c48b0022004c0038edf030237841e586e31f821b9c075806100020714772858504ba09bc75582f10112078c7fd4013804639bc081800a8023001c76f80110dc60f2c028401189d6001c76f8fad03de3b82003c0231cde001c72880131dc200cc07281af035a3afc75581811bc2046c0e386e302e23a3418780151dc9001e1ed847700aa00440038515081d001e0088441000211dc6638ef3000e010c02a800108ee02cc24e87131bb9010e23b8de68023000423b8cc700aa02cc1ed84090382167c26880231cde010c6f0803b034e3b841638095086603ac03986e50e0e16cc0938101002206741218ed280870154000847701660f6c04a84430812070428b81308073144c203403381ca008c73780410072010c2758ee100663b7c0c080131d7e05cc7718e8d08de140c3e6809c8067122c019404380863b8202bc1811d7d010e0118e6f0082122c0218edf006711cc21580328087122c01c80231cde01040c08ebf02e63a3408181dd00863b8c237803301961d9c218857b09a23b9c30082488087008c737803902e63a3408181811d7e110c027804107b6010c2188ee70bf60bec20686f309a2079a021c3db0916008c73780410066010c23589fb1dc900e60118e6f0082378408d847500b1004e1ed84eb012a000404380570852110c2208ee11bc20ae477380eb0f9e122c03e86e30f0a3eb420f842500260474061849f1d1a140477280391d7e01e41604057817e37842838056817f039405f8ee10916008c737804107b613ac03986e30dda3eb4310841f0026030c74685011dca00e40628ebe8073008c73781af0afa00e2062c4eb07b63b8405f80e5004639bc02080730dda188424586e31f5a107c00980c3001501e61788078818708447a1848b0ede07147558ee5193209ca02bcc771ca202fc1ed8ee1091613ac027840908d6008c737818102e63afc746854703ba015c37740bf87b613ac0118e6f0852046c027877f0302141c2048e511d7e05cc23585471d1a1bcc7e8850281530c2c76e80ed0e09029674681030389000e00182a5053e3b8458380b91dca0d6c2bd848b1da63b74078800109661e243c387470b6e0b2403f87171db5000e1f28ee109163b9c2188b07014a0f4c05480b91dca128408e843b00062eac1e08bc2817313bc19640a989163b9c21880a507b60f7c77384570af61b14054840708d615243fa84ab0902060419587790f0e40e475f81d90b6e069c07782088153384c32140a59dce013c2bd840d0812167c23584ab01431e1436e806d0bd101fe0118e6f03f207cc0fb8e8d1d7e3aac0d485ca80a306046f0403d8796333418c4023804605ec6f0857b1dc201fc08d848b01d600f476f84e500a211ac256807d0f09014601e8edf01d60144011857b00021f841078e5107b61f3c77186ed08de087203fc519004500f602880230af600f41e58ccd0e05014668b8d15004601fc728800100a2028403f8e510046072468a8d17075902860c880b4813f11ac23b818f095901fe01181a70af601fc76f817b1bc2027c75f811b0073037c3e780390dd23b942db892e813f05ec0d381b91d56027c0b28e8c813f) (ReplayFast.packedGroup 6 0x12dc6d5858f16a1001e1c18d50800b164c2f6868b08221b0468f82830335000e2fd8005032e004464f8593000619740e64003801a000c29f8005032e1b142c48567050205843bc4005800614fc003800b000a113c2b3856902c21b143bc8da4800b34ac0024011800614fc00686c50b12159c0ca400b8986311a002c0030a7e001c00689fb0489000e2fd8003000e196c002839100210016001865b0b5e001c2898519002a10240168f49192a31d4234865f0cb2311c28d8013001600340028a09021a009c12a812d04ee08b405b863911ee061c0ae8d0906de036c6648001090e0c040f28065017603546c44005800e000c32d8469000a006c28d825517c9000e0018005866201a2001c0050006001c008c4690a36007a002c003000e144c28c8c7500ea19c400580070a32144c6238003002600342d78f49004e11a428d801508120da431c81871a12095464a812d18ea02dc47b802d0b3e19b40028ec504ee05741b68cc9045a036c0f282fd090e02ec008806500763622002c007001a006c66482e88007146c28c810d0a26001c28c801d1e4e146c009800d000a000c68481870722007e12a8383042500160be816b0cc2001c33886690a26146400e83c50b260f8c009800b000a01b47048f011e063bf477b8e99092613bc355400582fa045c28980070a323c9c11f850b0a363044002879517fa302c5e6813f089a3be2002c51b0a3200cc00980708007144c0038519003a3c9c11f86610ce219a41e285930a160f8c2cb85950b16311c28d8013001a007c01180350726006c5b08093004a00cc0aa8005056626344bf8973000611341f38f068067009c52f4025804a2ebc5da896b05362aca012c155000a0acc4b9894312f60f9c19c81588047115c01186a10fa61d3401382b5069a0d5442488048047023c46c8005102d007e33485930b2e1654623801f006a22b4417401f822a0e4c0ba8152803b380428d8519021a001c02d808100aa165428c8513041e007428d8013001a0ba40d183091625005675a84688027146400386710bf6004c23484230cc219a432d804f0a260f12009c5fb052e1fd2008ce791cf6399405087008017146400885fb0d8a002a008c6c50b02001c2fd8643065618ec2508f77004e19c408683a3051d001e00686d70d8a001c007c5f7001728340258da909420c3431840078d8a001c175810d063638542b840078016327c362800f000e096c79680b0801f002c00686c50dae327c2a48481093a17ec0ca400b801a1b5c67985490ce21b1400786ad0016120479a845b07b60f8424e85ab0b5a016c14087f5032a0c9443e81b68017003c2a486c505ca002a007c00d0dae152433886c5025e116c2ba800ba0da002c321400d804e087c10d86c50b0e06040c1825b04520852005c5ad0bd612140298268800f03dc768400392f610644b5400180023afc0b8800b1bc2000c08d80231cde00ec0038ee31dc212440758caa8007000c746400b8002015a001c46b000e3b8c0008ebf08de11b47288edf00aa1e2c16a81a71d56000c07580508007008c73780011d7e06046f0811b007601cc04d86e28003008c73780010006078400a80ef0afa39440058edf001e11ac3f081a704121c9c7e88ee1001a0292007c00f000615f407780071dc6124c0f0808d0e6a00447468013001b3b840068173023500360038ee307b21b9c7fb80ef004639bc361800d1d263782009c0030afa03bc0038ee30f0a3cda008c0231cde040c001857d01de001c771849303c212c43c287871fa216dc0a783a50419002e00580151ca2000c2be80071dc6124c0f080231cde0f5c236803d1bc20044013804907ca03bc25687850f0e1d942db83eb0412048c0d3879b14ad002e77084290026002c76f4013800e3b8c1ec80030afa03bc249846d007a12b46f08785001a3fdc361400b8852005472880030afa03bc0f08001088601f4393878500160822006c0b90005002e0d3809f0fc1000e0038ee31dc2019c2488003023610c477382a51dba001c771808d00131bfc15587408007008c7378ee50006378401d80e700e61bb431086e3017a1b9c00f8ee1002a394402a800d1d1a07740058008801b3b9400f80151ca2015477080231cde000c6f0803b01ce01cc37186ed0c421b9c0fc81df0013023c0038ee30922019c04680010d9a0bc417b80db1dba128477482611db6004c2574003803e00340048ee1004639bc000806f066a00547288003004a069c0d487e11d5611ac0fb80071dc615bc2bb852109421fdc01982888007144c0014025802a39440778009003e0cd4027806f001a001c7718ee107b2124403381fd011a00fc75581f700861284774804d1dba0a940128ee710ba3fdc022404d85f20c4a021c08f01de01bc0038ee307b21244033808d0002036c178817702ce422c2db8421015200941898edc807f023c0008173009e008c0c4803f0fc202d4153806b023e3d2428f886f169500fe0118e6f1d1a040c0038ee30922019c23d803f02c61e9c5488eda807f062401181d107360dc43134033800e3b8c1ec8067011a3ba401283111db9005601180151cdd007e0038ee3001a3b7c019801f0f0603bc3f640339dbe001c7718ee10922008c737857b01de11b401e84ad1bc21e0c3c390170b6e151c728879b034e05cc2e58e8c803f001c771816f049a))) (q (q (ReplayFast.packedGroup 6 0xbcc62b82cd18b5009600980250872004c3388673080e0142012c013004a10e40288012804b00940038d3b01d219cc011866f028a00b428f8501197e01240e78d1a80930a446a4402d8ce619c400980230b0a33bc0248d5f07b6220408c8dbb1916329454281af00590126011858519de15ec0038d3b01d211ac03084891e6e00ae0358780804700ac631802b004605d4625402b80920b7c28681750055012600381450c06008c35786b50cde19cc0248c4b0a3e05c42c4404980261ad4357866f0ce6147c2c48171086632fa011c007063a004c024807300461ad4357866f0ce601a2039c049000e0c7435a86af0cde19cc63180698a3e060c2c440519aae10cc633404982920b7a01ec2f5007a315a01fc00701d603c462f403d8522318a016c0071a7633bc1bc8c8a804b10cc0094007800e004c016802510a900b61508d4905420a94003801308623542012c02505463522012c007002610cc016802518e60a846a8402d800e10c400940078c06001a012c2a3054a318a003c331004a006c03680068057008c0094025865619bc3388578804710cc6a44013804600940998012804b189c6cd8012802b0774039401380a2004c01680150b3e0ac402187d30c2e0304307803d12d2064c2898bac802b009c01f8a3c8027009402882b1004e010c3e987d10fb63c6c36781d508d60c8430788d117722f1c51e801312d2064c5d68507160e20046248015091e0c14100806880270ac40138a3d08d6010c3e986550e9a1ec403680af00262eb467d80491a9d004e5e388d100da141c0158b0700262f0203cc559079a0262024c4d3009101de09c81d6807b2c3428980210a1604d4583803d13b101461cb801f019d01166dd8050801f01b44ce8097125209644fc400d84c6254a002c0050d82003a002c50f0a3a01f41988027001a1b042fb8671008a1a9c0028295076a1f1c03b8f55058a1c4c1d140778bee1b0403e8005052a0ed432d8d790cba01fc0228d9b06660cc4013800300f2035c03b8e7f192220e41ba8186800b01f42fb807f1b9a0c8c6cd800504fe0e54157407f8d8217dc14b82a10f25011636085f71c22196c6bc83e500fa104414b85171b360014198800303f6189c0d985d1045e34c409e8555008901f636085f70c8501e606b87be80ef04ec69583b280eb0ddc28f403d84f626d2009c01300790026009800880e7004c29c407180261db2035c013055501a60098b2680c7004c0b3405b80263f6a025cef7087a3bf2019c5fb006501160228c2f00b6012c613405b808a30bc1ca802714f2145c6cd850f026e2ffc56d8c1318520fa419c83d08097143c6098395004e29e428b8d9b1ec62ffc56d865b096e35e442c83e5047e012a022c05b008a281202dc613185901160138a7900c626046c58bff00b60112031c69908520434022405b84aa0aea022cc270c1e30b200ac1ff0aba15fa009c06b1142016c03680130f761f54350401380b6004c1dc801b00d2226c00a807100b6004c1dc801b0b26327c2f5827d00b601b4046808b1f5e035c777401580b6004c1dc801b00d2226c34c808501120234039858b0c8a192c32680450fa61d343cf88970ce2053464f85eb00c608fc00a83270a5621f41a7807507ee211a03ac02710a501ce02d80130772006c034889b011a022c306861b112e016c00983b9046901a602d8013011a022c33d8cbb008a24343e986130c22000c378884111c6240c0ab88c71035004e02d806900e601b400980751a6a21d2009c05b00d221fc090860f0026246a03ac05b00d2004c486807399d221fa034c87f00d201ac44b40718c22237a035c60f114101a633887d30f3e1bc4044808d010e1b1c001800b004e211c0348399115614a444880cd0f5a06d2034c8270c26228202dc8a500b621fc4558d9b07522182032c54503a6034c0f9812480c71f0c2ec405b914a228430788970bee0dac309882680b3104c22a4057a11a0bba029cca119461aea028c40d00aa0bba026c6c10c0235ca025cc7109a9012626d8117003208fc48b404580421a72021c0210d4100fe307802c807b19f434d87db0d9e31246f181df0c4a188c72d403b87ba0992018cc9f006100ce67181b0805b000c5864025961a007c011cb110c2626d200fc5fb1b9a0882009c0210fad004636086011ef5002e0df800b002214745a94011801600440188255004500460058d21163a18445a8400b837e002c00e8b5316522c2c0088b4f0bc2009c51b825f021a2532008c01d0016004c59481bf19b604341f2894d11820042005c1bf0bee002c4538b4e8017004c0138d9b146e2a4c6c8874b1b362a4c0138a37003a143c0054013802608fc00f8023937a184c5a8401f837e00740ab83a101021f7c5a985f7084601dc793401380220074594894d024608fc00f8b5300261b042ed801d165206fc21183e519a61a3c73e4013847e253400f8b53037e206400e8b29129a048c11f801f16a606fc2fe81bf14ce0074594801319a60e1c73e401f803a2ca4013806d04be28da00ec51716a606fc5858027146e0074549867f003e2d3c2f0869b0fa61d346bf8dcf05d9007e0138217146d00760df801d0ca606fc07f89ec803b145c5a98021037e2c2c5a785fb0a0e2cdc20c83831df9004e5a78b0b0a1e0d7459b4011804e28da006c5f70d8235ca005cb371652) (ReplayFast.packedGroup 6 0x600d801d0c2600e40068019137e0e8477a8031015e0e840068507004a00fc20083f31096001c000832b0ade06ec02b86a700ca066401e401d807200645ac4007801a141c0148025000e04ac003803900320034018803f080200ac012804311322d745ac84170e260054023801c800f00e400c8b570056004c20c8007004a0e0c77d4007801a00ac0128031007e10041f9854f00861f6432883e50026008401c84eb08323374425843f006e01bc00c800101a2130c3898a151cfe2a240038035047211743bc83830551000601c802b004a010c3e880210026006433b86950d26006c01480410002186c028802f083230cc61f85590ac5010601c802b0032154c5ab802500861f447a887d90cc6008400984190a5a13e413381490fe100a601c801916710006000802b004a1a4c01c80130032011477d841916ad000600d8031001a00ac0128695007e0fcc32e8401007211ac1b18013034e006447380d10e2639fc54480350382117411182750ef21904359805305e201140008831027209ac01487330302405c18387b700820272029c00d0a9e01da028c0250d261a5401c8019167630ec4748c30808b0e0c012403f801a05b4018854f090a00c4006854f02fe19ac32e80250156179413a904e8073057c018c059006200344898044806300ac34c810d002a003401580190a0e280c018861116b100c60128043002600640288bd080571454006400f801e33a4034401b8a260032007c0d90016007c006850700322ce403c8b5c801b003400f802b001a0064018801b0086018c08b8039015e321c0078749167100e6015801b00861f4c32a874d07060034030803f00721354327806b069d00e602d801b007200fc0158063022e014c1c18083030e0064005814909a61434010847104062f42035c32b047e0a1a02dc0191405014e00d803f0a1a00e402187db0d9e07f4238801917d2016c5ee403f802600e400d8043003200ac018803f047e1f6c0068d8514060cac26b86cb00a62ce201fc0430fa619543a6806100320d3c327806d09a900e6018801b007200341c18229007d00e6018801b00560e0c28c8013001a0064115803900d601b61f38b1e80d7351c01f401b80361fbc018c02b00da018400c825f129d00ae006801f00322caa006c06d00c201c402187d30e9a1954039802b047e01f403880430fa61d34030802b047e01a403986990bf60d54091800d05ae0432015c0690ff601a4018808100d61a6403a8069010201cc1f28709002a150c02187d30caa135425a8161056e100c015890110dd01f61f2870e80e726e43098b2e80e3095c034406b800601a600c8a6880c733ec030c027003228e400f8027147a184c4c840518fa23c6c3e9879f00a2157c78786051bc9016e6248bd080b300642288b58809f010c3e88f510fb2198c010836308323da42e185c709ee0c0c1358f9d0495006630a860f1646006400982850562010c3e9802104a2013c3078059167a141c4478b2f07d2169a02cc0590c1e254a02cc60f050a0ac402187d300b2141c0c98b2e80b3183c59e804f80b20ac402187d30caa00640098cb5009e0a14010825100c2045c3078b2f00b620ac1f285a680c3016415880430fa60a1412885a90c1e016e447895280b30ac402187d30caa00640098cb50c1e2cbc15880590086013c30787db0d9e09442cf84cb0a262bfc35f81be80b3183c5b3404f8562010c0278507002a0064009846b0c1e2cf40288b66809f0ac402187d30caa006400980151c3e013a02ac29306e1014e83e82d880330ac41288019047e0cac1c182868033006428a8285069a0ac402187d30c1e2a7c2d44019850a0ac402187d30f6200841288053003208fc1df83e505c5014e12882850562010c3e98117111e16a2028c7d11ea23c6c3e9879f1bca157c18284bb068a3da402c8f0e809307ac094400f801e012410d800a809307f4283821900a2010c3ee86d300420d8c412848d0092014c4858b97077a03c417b81ed00c642a41db405383fa010c3ed86cf004220942a98c6b1a1a0052024c507043600840fe88250aa61a6402484c90a1a2fea024c0430fa6195400a8e1f00910146595804f8c1e2cba024c50d0025011e3e987d10f3e3c6c78886051001011634c8130800f001c0a1403f800e064201ec0070e3100b60038f228057001c3c74025803633a4007c01b001e144c090880b0c8e0094016802b001500b60908b388057089c47440258a0e003e1c4880b0fde003a011c3e90025005600a8b470c26007c4dd4015968e183c5a14007800e061401140078046020c00380251aa235243378013004619cc033851f02e613ac65c80150856351200ac0230d6a19c435b86af0ce6013c20683d302f60a7c149818100a634040008ceb008e08940818014804b004c2188d48800f35240038145004611140098d3701e215ec338867300ce122c2158d450b9a06042358ceb005612c2011c023000e0c72011c02518d2004c011842b18cd008e012802311e2312a011c6710ce6101c0128c6900ce001c62f86af009200b402a88810c82103401f829d007a314c6368489000e317c01182c318b60b243a380708047008c00386b7058e07ac173805b03b21c5a016c025188a19c4339840708d6001c62f86b50d6e12041ed8dbb008a00b46294049800e0512016c0e305ea)) (q (ReplayFast.packedGroup 5 0x54011889c8003009c00980010ad5001e00680168003004c00580030002185c1d480091351000600d800f0026008c005800d004a006401580171676001c14c80130036003c011800b004a003400b860f0c2e000432c802f13fe2b44016833910f225e200bc02f0fd1004e007802b0016009400e801b000600640098acf15be2b7400a855900862272009c3a90015003e00c800b034a00ea005c0490036011c005800f000e00bc0068001008200645fc8ad500460ce430b8d53140222bc016887912f9003e0128c1a801700640058ae30c1e2baa005c01b00520124001801b173a048c19c8047002a1a1400680010cb2005c4c48efd0016003c02286468017002c009889c8093009c2b58a80808f00ac61d860f1881002e2aa800a8087010c008c023002100067b18000808b1d1400040118022274a021c011036501063468000807f00445c7403d80222bd201dc01115e500e60088b8c806f004452840358022293a019c011154900c61ca8000805f1b04000402b826e0002014cc050002180409b8c09002a001c77e40258a1e0002010c3390d0e008c2c68834803f366c000401d8d021a0c59d401b8a3a0002008c0110001006628b8000801b18040004009809a0002002c0050003000400f800d0011005e01183d0802710dc00940158832004a007c54500290036309800c8007146c0018001801a183c0008b5a801b00045b240098002270a003c5df00250006003800100d1001e0008ec100660032000c007000204a412a8058800f002400685130002009428a8507000e09541c18253047e004c00c801b063e005c42581890f7a01ec4a78019049e010c3e9874d00161bc4007801d069e2ce45ab864d0c9e0cec027401d8032009c51c400f801e009c00c835510e2293a00dc02500861f4c3a680270032045c1aa8a38802f001c1298247001a00242f28025063e0e4c1c24009801a144c0128383000e095411f80430fa61d34000800f004e0064048808f101a215c1aa80c910f5001e006854d19ba017400d8017000e0a2c1468008802f003401283830a2a004c272817b0145001e006801b0a26001c321800d063e009413a85e50526005c0538236803700941c1832b1e160aa2004c00d004a145400983830175001e0068515000e100400f803b09ca009462783f307ca000435980490d52010c3ec86510042004c195839f0706005c037818102e610fc033801b1d96122c0048ef08037015401240178706000400782a904ea02b401a4007989e0034012851500261534003838301460a4c0bd817300bd001e006802500421454009854d07060174025817b02e60f1c00b82750dc1) (ReplayFast.packedGroup 1 0x18801f000a003c015800b004a007400d8003000200f40048007007e00e40108032800f00440034009804e28dc01b80350ab2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30520 : (runProg 6 (evenMask 217) (s30520,get4 s30520 0) p30520).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h28 h29 h30 h31 h40 h46 h54 h64 h76 h84 h93 h99 h104 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s30520 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4060,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z773,(R Z5284 u127 127),Z773,Z773⟩,⟨Z1756,Z5774,Z1756,Z1756⟩,⟨(R u120 (R u84 Z2710 84) 120),(R Z6840 u28 28),(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4372 u29 29) u93 93),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z997 84),(R Z5407 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6044,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u57 Z3029 57),(R Z7155 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z387,Z4666,Z387,Z387⟩,⟨(R u31 (R u7 Z1146 7) 31),(R (R Z5519 u29 29) u93 93),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R u108 Z2222 108),(R Z6362 u28 28),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3386,(R Z7757 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z5035 u127 127),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R u84 Z1425 84),Z5611,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 Z2481 108),(R Z6721 u28 28),(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4196,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z808,Z5318,Z808,Z808⟩,⟨Z1788,Z5817,Z1788,Z1788⟩,⟨Z2839,Z6881,Z2839,Z2839⟩⟩,⟨⟨Z271,(R (R (R Z4407 u29 29) u93 93) u117 117),Z271,Z271⟩,⟨(R u84 Z1013 84),Z5433,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2023 71),(R Z6130 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7276 u99 99),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z458,(R (R Z4923 u29 29) u93 93),Z458,Z458⟩,⟨(R u120 Z1212 120),(R (R Z5537 u29 29) u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2295,Z6440,Z2295,Z2295⟩,Z3452⟩,⟨⟨(R Z649 u93 93),Z5209,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u126 Z1546 126),Z5657,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u54 Z2572 54),Z6750,(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4251 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z882,(R (R (R Z5339 u29 29) u93 93) u127 127),Z882,Z882⟩,⟨(R u108 Z1858 108),(R (R Z5865 u117 117) u127 127),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R Z6922 u28 28),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4450,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5465,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 Z2112 121),(R Z6208 u99 99),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7416 u99 99),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z484,Z4961,Z484,Z484⟩,⟨(R u121 Z1265 121),(R (R Z5559 u29 29) u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 Z2380 126),Z6524,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3545⟩,⟨⟨Z685,(R (R (R Z5231 u29 29) u93 93) u117 117),Z685,Z685⟩,⟨Z1646,(R Z5698 u117 117),Z1646,Z1646⟩,⟨Z2632,Z6777,Z2632,Z2632⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4315 u29 29) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z909,(R Z5362 u127 127),Z909,Z909⟩,⟨Z1919,Z5988,Z1919,Z1919⟩,⟨(R u121 Z2958 121),(R Z7061 u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4540 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1114,(R Z5495 u117 117),Z1114,Z1114⟩,⟨(R u108 Z2166 108),Z6292,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3341,(R (R Z7590 u28 28) u99 99),Z3341,Z3341⟩⟩,⟨⟨Z535,Z4986,Z535,Z535⟩,⟨Z1340,(R (R Z5579 u29 29) u93 93),Z1340,Z1340⟩,⟨Z2423,(R Z6632 u99 99),Z2423,Z2423⟩,Z3632⟩,⟨⟨(R u7 Z714 7),(R Z5254 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),Z5736,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2674,(R Z6808 u28 28),Z2674,Z2674⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4078,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z780 u12 12),(R Z5294 u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1760,(R Z5782 u127 127),Z1760,Z1760⟩,⟨(R u54 Z2729 54),(R Z6846 u28 28),(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4382 u29 29) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1001 84),(R (R Z5419 u29 29) u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6060,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u57 Z3034 57),(R Z7195 u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4678 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1161 71),(R (R Z5524 u29 29) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2273 108),(R Z6376 u99 99),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3415,(R Z7800 u99 99),Z3415,Z3415⟩⟩,⟨⟨Z599,(R Z5046 u127 127),Z599,Z599⟩,⟨(R u84 Z1431 84),Z5626,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2504 u104 104),Z6731,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4200 u29 29) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z823 1),Z5322,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,(R Z5831 u127 127),Z1818,Z1818⟩,⟨(R Z2849 u56 56),Z6886,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z290,(R (R (R Z4418 u29 29) u93 93) u127 127),Z290,Z290⟩,⟨(R u84 Z1017 84),Z5438,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u40 Z2048 40),Z6148,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u126 Z3195 126),Z7301,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z467 76),Z4931,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u84 Z1220 84),(R (R Z5544 u29 29) u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6456 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3472⟩,⟨⟨Z653,Z5215,Z653,Z653⟩,⟨(R u31 Z1560 31),Z5666,(R u31 Z1560 31),(R u31 Z1560 31)⟩,⟨Z2589,Z6756,Z2589,Z2589⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4260 u29 29) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z892 84),Z5343,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1871,Z5960,Z1871,Z1871⟩,⟨(R u57 Z2941 57),(R Z6936 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4474,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1077,(R Z5472 u127 127),Z1077,Z1077⟩,⟨(R u121 Z2121 121),Z6232,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3306 126),(R (R Z7446 u28 28) u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z493,(R (R Z4969 u29 29) u93 93),Z493,Z493⟩,⟨(R u121 Z1277 121),(R (R Z5564 u29 29) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2388 126),(R (R Z6542 u28 28) u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3551⟩,⟨⟨Z695,Z5236,Z695,Z695⟩,⟨(R Z1654 u95 95),Z5711,(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨Z2646,Z6782,Z2646,Z2646⟩,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4322,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z928,Z5371,Z928,Z928⟩,⟨(R Z1923 u117 117),(R Z6002 u99 99),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2962 121),(R Z7075 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4570,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1125 u118 118),(R Z5502 u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2187,Z6308,Z2187,Z2187⟩,⟨Z3355,(R Z7596 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z575 76),(R Z4998 u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1365 u28 28),(R (R (R Z5586 u29 29) u93 93) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2431,(R Z6652 u99 99),Z2431,Z2431⟩,Z3644⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z5259,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1726,(R Z5742 u127 127),Z1726,Z1726⟩,⟨(R (R Z2692 u20 20) u56 56),Z6815,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4106 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z787,(R Z5302 u127 127),Z787,Z787⟩,⟨Z1764,Z5794,Z1764,Z1764⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6860,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4391 u29 29) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1005 84),(R (R Z5423 u29 29) u93 93),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u7 Z1990 7),Z6092,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3058 121),Z7224,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4694 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1174 71),(R (R (R Z5528 u29 29) u93 93) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2279 108),Z6404,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3425⟩,⟨⟨(R Z623 u29 29),(R (R Z5194 u29 29) u93 93),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5634 u117 117),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u57 Z2522 57),Z6737,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4216,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),(R (R Z5330 u29 29) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u40 Z1824 40),Z5838,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6890,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z294,Z4423,Z294,Z294⟩,⟨(R u84 Z1021 84),(R Z5450 u117 117),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R u40 Z2054 40) u56 56),Z6180,(R (R u40 Z2054 40) u56 56),(R (R u40 Z2054 40) u56 56)⟩,⟨(R u126 Z3202 126),(R (R Z7355 u28 28) u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z473,(R Z4951 u127 127),Z473,Z473⟩,⟨(R u120 (R u84 Z1226 84) 120),(R (R Z5549 u29 29) u93 93),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z2336,Z6484,Z2336,Z2336⟩,Z3498⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5221 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u31 (R Z1574 u29 29) 31),(R Z5671 u127 127),(R u31 (R Z1574 u29 29) 31),(R u31 (R Z1574 u29 29) 31)⟩,⟨(R Z2608 u118 118),Z6762,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4278,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z901 84),Z5347,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1888,Z5972,Z1888,Z1888⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6961 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4497 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u54 Z1083 54),(R Z5477 u117 117),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2136,Z6248,Z2136,Z2136⟩,⟨Z3321,(R Z7472 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4974 u29 29) u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5568 u29 29) u93 93) u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2394 126),(R Z6562 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3572⟩,⟨⟨Z701,Z5242,Z701,Z701⟩,⟨Z1658,Z5719,Z1658,Z1658⟩,⟨Z2661,Z6787,Z2661,Z2661⟩,Z3858⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4342,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z942 u20 20),Z5383,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u54 (R u40 Z1936 40) 54),Z6020,(R u54 (R u40 Z1936 40) 54),(R u54 (R u40 Z1936 40) 54)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7100 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4594,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1129,(R (R Z5510 u29 29) u93 93),Z1129,Z1129⟩,⟨Z2209,(R Z6324 u99 99),Z2209,Z2209⟩,⟨Z3373,(R Z7695 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z5008 u117 117),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R Z1388 u95 95),(R Z5594 u117 117),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2449,Z6704,Z2449,Z2449⟩,Z3651⟩,⟨⟨(R u71 Z736 71),(R Z5264 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1741,(R (R Z5749 u117 117) u127 127),Z1741,Z1741⟩,⟨(R u84 Z2696 84),(R Z6819 u28 28),(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4118 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z796 76),(R (R Z5313 u29 29) u93 93),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1773,(R Z5803 u117 117),Z1773,Z1773⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6867 u99 99),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z267,(R (R Z4400 u29 29) u93 93),Z267,Z267⟩,⟨(R u84 Z1009 84),(R (R (R Z5427 u29 29) u93 93) u117 117),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u7 Z1996 7),Z6116,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,(R Z7255 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z446,(R Z4707 u127 127),Z446,Z446⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5533 u29 29) u93 93),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z6420,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,Z3441⟩,⟨⟨Z632,Z5202,Z632,Z632⟩,⟨(R u126 Z1541 126),(R Z5643 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2547 121),Z6742,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4234,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z853 65),(R (R Z5334 u29 29) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u40 Z1831 40),(R Z5853 u117 117),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u120 Z2922 120),Z6898,(R u120 Z2922 120),(R u120 Z2922 120)⟩⟩,⟨⟨Z298,Z4430,Z298,Z298⟩,⟨(R Z1047 u29 29),Z5458,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u57 Z2089 57),(R Z6194 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3209 126),(R Z7380 u99 99),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z479 76),Z4956,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1239 57),(R (R Z5553 u29 29) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2345,(R Z6496 u28 28),Z2345,Z2345⟩,Z3505⟩,⟨⟨Z679,(R (R Z5225 u29 29) u93 93),Z679,Z679⟩,⟨Z1606,(R Z5689 u117 117),Z1606,Z1606⟩,⟨Z2613,Z6771,Z2613,Z2613⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4294,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z905 84),Z5357,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1897,Z5980,Z1897,Z1897⟩,⟨(R u121 Z2954 121),(R Z7019 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4508,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1103,Z5483,Z1103,Z1103⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6268 u99 99),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3326,(R Z7549 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z522 76),Z4980,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1336,(R (R (R Z5573 u29 29) u93 93) u117 117),Z1336,Z1336⟩,⟨Z2407,(R Z6604 u99 99),Z2407,Z2407⟩,Z3615⟩,⟨⟨Z705,Z5248,Z705,Z705⟩,⟨(R u1 Z1672 1),(R Z5728 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2665 u99 99),Z6794,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3862⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4362,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z952 84),(R Z5396 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1959,Z6030,Z1959,Z1959⟩,⟨(R u57 Z3019 57),(R Z7134 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4624,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1139 7),(R (R Z5514 u29 29) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2214 u44 44),Z6348,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3380,(R (R Z7748 u28 28) u99 99),Z3380,Z3380⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z5025 u117 117),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R Z1392 u95 95),Z5603,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2453 u127 127),Z6715,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3663⟩,⟨⟨(R u71 Z749 71),Z5271,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1750,(R Z5760 u127 127),Z1750,Z1750⟩,⟨(R u120 Z2704 120),Z6831,(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4067 u29 29) u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z774,(R Z5288 u117 117),Z774,Z774⟩,⟨Z1757,(R Z5775 u117 117),Z1757,Z1757⟩,⟨(R u120 (R u84 Z2711 84) 120),(R (R Z6841 u28 28) u99 99),(R u120 (R u84 Z2711 84) 120),(R u120 (R u84 Z2711 84) 120)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),(R (R Z4374 u29 29) u93 93),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z998 84),(R Z5411 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1975 u118 118),Z6048,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3030 57),(R Z7156 u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4671 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1148 7),(R (R (R Z5520 u29 29) u93 93) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2241 u99 99),(R Z6364 u28 28),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3388,(R Z7766 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z5042,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5612,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u108 Z2486 108),(R Z6724 u99 99),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4197 u29 29) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z811,Z5319,Z811,Z811⟩,⟨Z1789,(R Z5822 u127 127),Z1789,Z1789⟩,⟨Z2842,Z6882,Z2842,Z2842⟩⟩,⟨⟨Z287,(R (R (R Z4408 u29 29) u93 93) u117 117),Z287,Z287⟩,⟨(R u84 Z1014 84),Z5434,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z6132 u28 28),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u108 Z3117 108),(R Z7297 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z459,Z4924,Z459,Z459⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R (R Z5538 u29 29) u93 93) u117 117),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2310,Z6444,Z2310,Z2310⟩,Z3469⟩,⟨⟨(R Z650 u93 93),Z5210,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1547 u93 93),(R Z5659 u117 117),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2576,Z6751,Z2576,Z2576⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4253,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z887 u20 20),Z5340,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u108 Z1859 108),(R Z5868 u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u120 (R (R Z2930 u104 104) u118 118) 120),Z6924,(R u120 (R (R Z2930 u104 104) u118 118) 120),(R u120 (R (R Z2930 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4462,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5466,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2115 121),Z6212,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3303 126),Z7420,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z485,Z4964,Z485,Z485⟩,⟨(R u121 Z1270 121),(R (R Z5560 u29 29) u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2382 126),Z6532,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3546⟩,⟨⟨Z686,(R (R Z5233 u29 29) u93 93),Z686,Z686⟩,⟨Z1649,(R Z5701 u127 127),Z1649,Z1649⟩,⟨Z2634,Z6779,Z2634,Z2634⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4316 u29 29) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z910,Z5363,Z910,Z910⟩,⟨(R Z1920 u117 117),(R Z5990 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2959 121),Z7062,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4551 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1116,(R Z5498 u127 127),Z1116,Z1116⟩,⟨(R u108 Z2173 108),Z6296,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3351,(R Z7591 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z545,Z4991,Z545,Z545⟩,⟨Z1341,(R (R (R Z5580 u29 29) u93 93) u127 127),Z1341,Z1341⟩,⟨Z2425,(R Z6644 u99 99),Z2425,Z2425⟩,Z3633⟩,⟨⟨(R u7 Z716 7),Z5256,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),Z5738,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2680,Z6810,Z2680,Z2680⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4098,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z782,Z5298,Z782,Z782⟩,⟨Z1761,(R Z5784 u117 117),Z1761,Z1761⟩,⟨Z2735,(R Z6847 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4383 u29 29) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1002 84),(R (R Z5420 u29 29) u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z6074 u99 99),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u121 Z3046 121),(R Z7208 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4689 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1165 71),(R (R Z5525 u29 29) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6380,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3417,(R Z7801 u99 99),Z3417,Z3417⟩⟩,⟨⟨Z606,(R Z5050 u127 127),Z606,Z606⟩,⟨(R u76 Z1432 76),(R Z5631 u127 127),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2507,Z6732,Z2507,Z2507⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4206,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z825 1),(R (R Z5327 u29 29) u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u40 Z1819 40),(R Z5833 u117 117),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2850 u56 56),Z6887,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z291,(R (R (R Z4419 u29 29) u93 93) u127 127),Z291,Z291⟩,⟨(R u84 Z1018 84),(R Z5439 u117 117),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R u40 Z2051 40) u56 56),Z6168,(R (R u40 Z2051 40) u56 56),(R (R u40 Z2051 40) u56 56)⟩,⟨(R u126 Z3198 126),(R Z7322 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4933 u117 117),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R Z5545 u29 29) u93 93),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6464,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3475⟩,⟨⟨Z654,Z5216,Z654,Z654⟩,⟨(R u31 Z1562 31),Z5667,(R u31 Z1562 31),(R u31 Z1562 31)⟩,⟨Z2596,(R Z6757 u99 99),Z2596,Z2596⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4266,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z894 84),Z5344,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1876,Z5962,Z1876,Z1876⟩,⟨(R u57 Z2945 57),Z6938,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4478,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1079,Z5473,Z1079,Z1079⟩,⟨(R u121 Z2125 121),Z6236,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3317,(R Z7451 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z509,(R (R Z4971 u29 29) u93 93),Z509,Z509⟩,⟨(R Z1282 u93 93),(R (R (R Z5565 u29 29) u93 93) u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u126 Z2390 126),(R (R Z6544 u28 28) u99 99),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3563⟩,⟨⟨Z696,Z5237,Z696,Z696⟩,⟨(R Z1655 u95 95),(R Z5713 u117 117),(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨Z2652,(R Z6783 u28 28),Z2652,Z2652⟩,Z3839⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4329,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z938 u20 20),Z5376,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1924,(R Z6004 u99 99),Z1924,Z1924⟩,⟨(R u121 Z2963 121),Z7076,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4576 u117 117),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R Z1126 u118 118),(R (R Z5505 u117 117) u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2189,(R Z6310 u28 28),Z2189,Z2189⟩,⟨Z3357,(R Z7615 u99 99),Z3357,Z3357⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z5000,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1375,Z5587,Z1375,Z1375⟩,⟨Z2438,Z6664,Z2438,Z2438⟩,Z3645⟩,⟨⟨(R u7 Z723 7),Z5260,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1734,(R Z5743 u117 117),Z1734,Z1734⟩,⟨(R u120 Z2693 120),Z6816,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4108 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u76 Z791 76),(R Z5303 u117 117),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1767,(R Z5795 u127 127),Z1767,Z1767⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6861,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4392 u29 29) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1006 84),(R (R Z5424 u29 29) u93 93),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u7 Z1992 7),Z6100,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3059 121),(R Z7241 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4696 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1182,(R (R Z5530 u29 29) u93 93),Z1182,Z1182⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6408,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3427⟩,⟨⟨(R Z625 u29 29),Z5195,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u84 Z1438 84),Z5638,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2535 121),(R Z6738 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4229,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z845 65),(R (R Z5331 u29 29) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 Z1825 40),(R Z5839 u117 117),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u120 Z2909 120),(R Z6891 u28 28),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z295,Z4425,Z295,Z295⟩,⟨(R u84 Z1022 84),Z5452,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R u40 Z2055 40) u56 56),Z6184,(R (R u40 Z2055 40) u56 56),(R (R u40 Z2055 40) u56 56)⟩,⟨(R u126 Z3203 126),(R Z7361 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z476,(R (R Z4952 u29 29) u93 93),Z476,Z476⟩,⟨(R u120 (R u84 Z1227 84) 120),(R (R (R Z5550 u29 29) u93 93) u127 127),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2339,Z6488,Z2339,Z2339⟩,Z3500⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5222 u29 29) u93 93),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u31 (R Z1577 u29 29) 31),Z5675,(R u31 (R Z1577 u29 29) 31),(R u31 (R Z1577 u29 29) 31)⟩,⟨Z2610,Z6763,Z2610,Z2610⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4283,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z902 84),(R Z5348 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1893,Z5974,Z1893,Z1893⟩,⟨(R u121 Z2949 121),Z6976,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4498 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1088,Z5479,Z1088,Z1088⟩,⟨Z2145,Z6252,Z2145,Z2145⟩,⟨Z3322,(R Z7491 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4975 u29 29) u93 93) u117 117),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5570 u29 29) u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2401,(R Z6564 u28 28),Z2401,Z2401⟩,Z3609⟩,⟨⟨Z702,(R Z5243 u117 117),Z702,Z702⟩,⟨Z1659,(R Z5721 u117 117),Z1659,Z1659⟩,⟨(R Z2662 u99 99),Z6790,(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3859⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4345,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z943,Z5384,Z943,Z943⟩,⟨(R u40 Z1937 40),Z6022,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7104,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4595,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1132 7),(R (R Z5511 u29 29) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2210 u44 44),Z6328,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3375,(R Z7715 u99 99),Z3375,Z3375⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z5010,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R Z1389 u95 95),Z5598,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2450 u127 127),Z6708,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3656⟩,⟨⟨(R u71 Z740 71),Z5266,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1743,Z5753,Z1743,Z1743⟩,⟨(R u120 (R u84 Z2699 84) 120),(R Z6822 u99 99),(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4119 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z797 76),Z5314,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1779,(R Z5806 u127 127),Z1779,Z1779⟩,⟨Z2825,Z6871,Z2825,Z2825⟩⟩,⟨⟨Z268,(R (R Z4403 u29 29) u93 93),Z268,Z268⟩,⟨(R u84 Z1010 84),(R (R Z5429 u29 29) u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1997 7),Z6120,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7256 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z447,(R (R Z4719 u117 117) u127 127),Z447,Z447⟩,⟨(R Z1206 u56 56),(R (R Z5534 u29 29) u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z6422 u99 99),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3443⟩,⟨⟨Z638,Z5203,Z638,Z638⟩,⟨(R u126 Z1542 126),(R Z5648 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2548 121),Z6745,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4236,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),(R (R Z5335 u29 29) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1834,(R Z5856 u127 127),Z1834,Z1834⟩,⟨(R u120 (R (R Z2925 u104 104) u118 118) 120),Z6899,(R u120 (R (R Z2925 u104 104) u118 118) 120),(R u120 (R (R Z2925 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u7 Z309 7),Z4431,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1049 u29 29),(R Z5460 u117 117),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u57 Z2095 57),(R Z6196 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z7381 u99 99),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u76 Z480 76),Z4957,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u57 Z1244 57),(R (R Z5554 u29 29) u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2346,(R Z6506 u99 99),Z2346,Z2346⟩,Z3517⟩,⟨⟨Z680,(R (R Z5227 u29 29) u93 93),Z680,Z680⟩,⟨(R u31 Z1614 31),(R Z5694 u117 117),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2619,(R Z6772 u99 99),Z2619,Z2619⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4300 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z906 84),Z5358,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1898,Z5982,Z1898,Z1898⟩,⟨(R u121 Z2955 121),(R Z7046 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4510 u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1105,(R Z5487 u127 127),Z1105,Z1105⟩,⟨(R (R Z2161 u46 46) u58 58),Z6272,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3327,(R Z7568 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u76 Z523 76),Z4981,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1337,(R (R Z5575 u29 29) u93 93),Z1337,Z1337⟩,⟨Z2408,Z6620,Z2408,Z2408⟩,Z3616⟩,⟨⟨(R u7 Z707 7),Z5251,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),(R Z5731 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2666,Z6795,Z2666,Z2666⟩,Z3863⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4366 u127 127),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z958,(R Z5402 u127 127),Z958,Z958⟩,⟨Z1968,Z6032,Z1968,Z1968⟩,⟨(R u57 Z3020 57),(R Z7135 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4648 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1141 7),(R (R Z5515 u29 29) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2216 108),Z6352,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3382,(R (R Z7751 u28 28) u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z5027,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R Z1393 u95 95),(R Z5604 u117 117),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2454,Z6716,Z2454,Z2454⟩,Z3665⟩,⟨⟨(R Z754 u95 95),(R Z5273 u117 117),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1752,Z5761,Z1752,Z1752⟩,⟨(R u120 (R u84 Z2705 84) 120),(R Z6832 u99 99),(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4068 u29 29) u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z778,(R Z5291 u127 127),Z778,Z778⟩,⟨Z1758,(R Z5778 u127 127),Z1758,Z1758⟩,⟨(R u54 Z2722 54),(R Z6842 u28 28),(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨Z194,(R (R Z4377 u29 29) u93 93),Z194,Z194⟩,⟨(R u84 Z999 84),(R Z5417 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6052,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u57 Z3032 57),(R Z7178 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4672 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R (R Z5521 u29 29) u93 93),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R u108 Z2270 108),Z6372,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3390,(R Z7768 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z5043 u117 117),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R u84 Z1429 84),Z5619,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 Z2487 108),Z6728,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4198 u29 29) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z814 1),Z5320,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1790,Z5826,Z1790,Z1790⟩,⟨Z2843,Z6884,Z2843,Z2843⟩⟩,⟨⟨Z288,(R (R Z4415 u29 29) u93 93),Z288,Z288⟩,⟨(R u84 Z1015 84),Z5436,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u40 Z2035 40),(R Z6142 u99 99),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z3119,Z7299,Z3119,Z3119⟩⟩,⟨⟨(R Z461 u12 12),Z4925,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u120 Z1217 120),(R (R Z5540 u29 29) u93 93),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6448,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3470⟩,⟨⟨(R Z651 u93 93),Z5212,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u31 Z1558 31),Z5661,(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R u54 Z2579 54),Z6753,(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4255,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z888 u20 20),Z5341,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u108 Z1864 108),Z5954,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u57 Z2939 57),(R Z6925 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4466 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5467,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 Z2117 121),Z6224,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7427 u99 99),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z486,(R (R Z4966 u29 29) u93 93),Z486,Z486⟩,⟨(R u121 Z1271 121),(R (R Z5561 u29 29) u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2384 126),(R Z6538 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3547⟩,⟨⟨Z689,(R (R (R Z5234 u29 29) u93 93) u127 127),Z689,Z689⟩,⟨Z1652,(R Z5703 u117 117),Z1652,Z1652⟩,⟨Z2635,Z6780,Z2635,Z2635⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4318,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z915,Z5367,Z915,Z915⟩,⟨(R Z1921 u117 117),(R Z5992 u28 28),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2960 121),(R Z7072 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4554,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1119,(R Z5499 u117 117),Z1119,Z1119⟩,⟨(R u108 Z2177 108),Z6300,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3352,(R Z7594 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z573 76),Z4996,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1355,(R (R (R Z5582 u29 29) u93 93) u117 117),Z1355,Z1355⟩,⟨Z2428,(R Z6646 u99 99),Z2428,Z2428⟩,Z3635⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z5257 u127 127),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1712,(R Z5739 u117 117),Z1712,Z1712⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6811 u99 99),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4100,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z783 u12 12),(R Z5299 u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1762,(R Z5788 u127 127),Z1762,Z1762⟩,⟨(R Z2745 u61 61),(R Z6856 u99 99),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4384 u29 29) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1003 84),(R (R Z5421 u29 29) u93 93),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z6076 u99 99),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u121 Z3047 121),(R Z7217 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4691 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1167 71),(R (R Z5526 u29 29) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z6392,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3422,(R Z7830 u99 99),Z3422,Z3422⟩⟩,⟨⟨(R Z620 u29 29),(R Z5052 u117 117),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5632,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u57 Z2509 57),Z6733,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4208,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z827 1),(R (R Z5328 u29 29) u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1821,(R (R Z5834 u117 117) u127 127),Z1821,Z1821⟩,⟨(R u120 Z2857 120),Z6888,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z292,(R (R (R Z4420 u29 29) u93 93) u127 127),Z292,Z292⟩,⟨(R u84 Z1019 84),Z5444,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u40 Z2052 40),Z6172,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u126 Z3199 126),(R Z7325 u99 99),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z470 76),Z4937,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u120 Z1223 120),(R (R Z5546 u29 29) u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2325,(R Z6468 u99 99),Z2325,Z2325⟩,Z3488⟩,⟨⟨Z657,Z5217,Z657,Z657⟩,⟨(R u31 Z1563 31),(R Z5668 u117 117),(R u31 Z1563 31),(R u31 Z1563 31)⟩,⟨Z2602,Z6758,Z2602,Z2602⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4272,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z897,Z5345,Z897,Z897⟩,⟨Z1879,Z5964,Z1879,Z1879⟩,⟨(R u57 Z2946 57),(R Z6939 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4490,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u54 Z1080 54),Z5474,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u121 Z2126 121),Z6240,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3318,(R Z7461 u99 99),Z3318,Z3318⟩⟩,⟨⟨Z512,(R (R Z4972 u29 29) u93 93),Z512,Z512⟩,⟨Z1288,(R (R Z5566 u29 29) u93 93),Z1288,Z1288⟩,⟨(R u126 Z2391 126),(R Z6548 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3564⟩,⟨⟨Z699,Z5238,Z699,Z699⟩,⟨(R Z1656 u95 95),Z5715,(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨Z2657,Z6785,Z2657,Z2657⟩,Z3840⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4331,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z940 u20 20),(R Z5381 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 Z1925 40),Z6006,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u121 Z2964 121),(R Z7088 u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4582,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1127 u118 118),(R Z5508 u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2204,(R Z6312 u28 28),Z2204,Z2204⟩,⟨Z3359,(R Z7651 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z577 76),(R Z5001 u127 127),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1381,Z5588,Z1381,Z1381⟩,⟨Z2440,Z6668,Z2440,Z2440⟩,Z3647⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z5261,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1735,(R Z5746 u127 127),Z1735,Z1735⟩,⟨Z2694,Z6817,Z2694,Z2694⟩,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4114,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z794,(R Z5308 u117 117),Z794,Z794⟩,⟨Z1768,Z5796,Z1768,Z1768⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6863 u99 99),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4394 u29 29) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1007 84),(R (R Z5425 u29 29) u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1993 7),Z6104,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3060 121),(R (R Z7250 u28 28) u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z436,Z4702,Z436,Z436⟩,⟨Z1184,(R (R (R Z5531 u29 29) u93 93) u127 127),Z1184,Z1184⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z6410 u28 28),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,Z3428⟩,⟨⟨Z626,Z5196,Z626,Z626⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5639 u117 117),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u121 Z2541 121),Z6740,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4230,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z847 65),(R (R Z5332 u29 29) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1828,(R Z5842 u127 127),Z1828,Z1828⟩,⟨(R u120 Z2911 120),(R Z6894 u99 99),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z296,Z4427,Z296,Z296⟩,⟨Z1023,(R Z5453 u127 127),Z1023,Z1023⟩,⟨Z2083,Z6188,Z2083,Z2083⟩,⟨(R u126 Z3205 126),(R Z7370 u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z477 76),Z4953,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u120 Z1228 120),(R (R Z5551 u29 29) u93 93),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2342,Z6492,Z2342,Z2342⟩,Z3501⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5223 u29 29) u93 93),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u31 Z1578 31),Z5685,(R u31 Z1578 31),(R u31 Z1578 31)⟩,⟨(R Z2611 u118 118),Z6764,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4284,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z903 84),(R Z5351 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1894,Z5976,Z1894,Z1894⟩,⟨(R u121 Z2950 121),(R Z6982 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4500 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u54 Z1089 54),(R Z5480 u127 127),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6256 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3323,(R (R Z7524 u28 28) u99 99),Z3323,Z3323⟩⟩,⟨⟨Z519,(R (R (R Z4978 u29 29) u93 93) u127 127),Z519,Z519⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5571 u29 29) u93 93) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2402,(R Z6568 u28 28),Z2402,Z2402⟩,Z3610⟩,⟨⟨Z703,(R Z5246 u127 127),Z703,Z703⟩,⟨(R u1 Z1663 1),(R Z5724 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2663 u99 99),Z6791,(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3860⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4347,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z945 84),(R Z5389 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u54 (R u40 Z1940 40) 54),Z6024,(R u54 (R u40 Z1940 40) 54),(R u54 (R u40 Z1940 40) 54)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7121 u99 99),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4602,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1135 7),(R (R Z5512 u29 29) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2212 u44 44),Z6340,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3376,(R (R Z7741 u28 28) u99 99),Z3376,Z3376⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z5019,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R Z1390 u95 95),Z5599,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2451 u127 127),Z6712,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3658⟩,⟨⟨(R u71 Z742 71),(R Z5267 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1744,Z5754,Z1744,Z1744⟩,⟨(R u84 Z2702 84),Z6826,(R u84 Z2702 84),(R u84 Z2702 84)⟩,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4192,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z800,Z5315,Z800,Z800⟩,⟨Z1782,Z5809,Z1782,Z1782⟩,⟨Z2836,Z6872,Z2836,Z2836⟩⟩,⟨⟨Z269,(R (R Z4404 u29 29) u93 93),Z269,Z269⟩,⟨(R u84 Z1011 84),(R (R (R Z5430 u29 29) u93 93) u127 127),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u71 Z2018 71),Z6124,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7265 u99 99),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z450,(R Z4730 u127 127),Z450,Z450⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5535 u29 29) u93 93),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z6424 u99 99),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,Z3445⟩,⟨⟨(R Z646 u93 93),(R Z5204 u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u126 Z1544 126),(R (R Z5649 u117 117) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2556 u117 117),Z6746,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4238 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5336 u29 29) u93 93) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u40 Z1837 40),(R Z5858 u117 117),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u120 (R Z2926 u118 118) 120),Z6900,(R u120 (R Z2926 u118 118) 120),(R u120 (R Z2926 u118 118) 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4443,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1070 u93 93),(R Z5463 u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u57 Z2097 57),Z6204,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u31 Z3231 31),(R Z7404 u99 99),(R u31 Z3231 31),(R u31 Z3231 31)⟩⟩,⟨⟨(R u76 Z481 76),Z4959,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u57 Z1245 57),(R (R (R Z5555 u29 29) u93 93) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2347,(R Z6508 u99 99),Z2347,Z2347⟩,Z3519⟩,⟨⟨Z683,(R (R Z5228 u29 29) u93 93),Z683,Z683⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5696,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2620,Z6773,Z2620,Z2620⟩,Z3818⟩⟩,⟨⟨⟨Z87,Z4306,Z87,Z87⟩,⟨Z907,(R Z5359 u117 117),Z907,Z907⟩,⟨Z1899,Z5984,Z1899,Z1899⟩,⟨(R u121 Z2956 121),(R Z7058 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z334,Z4524,Z334,Z334⟩,⟨Z1108,Z5488,Z1108,Z1108⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6284,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3328,(R Z7578 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z525 76),Z4982,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1338,(R (R (R Z5576 u29 29) u93 93) u127 127),Z1338,Z1338⟩,⟨Z2411,Z6628,Z2411,Z2411⟩,Z3619⟩,⟨⟨(R u7 Z710 7),Z5252,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),Z5732,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2668,(R Z6796 u28 28),Z2668,Z2668⟩,Z3864⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R (R Z4370 u29 29) u93 93),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z961,Z5403,Z961,Z961⟩,⟨(R (R Z1971 u104 104) u118 118),Z6036,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u57 Z3021 57),(R Z7145 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4650,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R (R Z5516 u29 29) u93 93),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u108 Z2219 108),Z6356,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3384,(R (R Z7752 u28 28) u99 99),Z3384,Z3384⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z5028 u127 127),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R u84 Z1422 84),Z5606,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u40 Z2463 40),Z6718,(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3668⟩,⟨⟨Z758,Z5279,Z758,Z758⟩,⟨Z1754,Z5766,Z1754,Z1754⟩,⟨(R u84 Z2707 84),Z6836,(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4074,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z779 u12 12),Z5292,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1759,Z5781,Z1759,Z1759⟩,⟨(R u54 Z2723 54),(R Z6845 u28 28),(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4379 u29 29) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1000 84),(R (R Z5418 u29 29) u93 93),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1977,Z6056,Z1977,Z1977⟩,⟨(R u57 Z3033 57),(R Z7181 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4673,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1158 71),(R (R Z5523 u29 29) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z6374 u99 99),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3413,(R Z7797 u99 99),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z593 76),Z5045,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u76 Z1430 76),Z5625,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u108 Z2493 108),Z6729,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4199 u29 29) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z817 1),Z5321,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1791,(R Z5827 u127 127),Z1791,Z1791⟩,⟨(R Z2848 u56 56),Z6885,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z289,(R (R Z4416 u29 29) u93 93),Z289,Z289⟩,⟨(R u84 Z1016 84),Z5437,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u40 Z2041 40),(R Z6144 u99 99),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7300 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4928,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u84 Z1219 84),(R (R (R Z5541 u29 29) u93 93) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6452,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3471⟩,⟨⟨Z652,Z5213,Z652,Z652⟩,⟨(R u31 Z1559 31),(R Z5662 u127 127),(R u31 Z1559 31),(R u31 Z1559 31)⟩,⟨(R Z2584 u58 58),(R Z6754 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4259 u29 29) u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z891 84),Z5342,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1867 u99 99) u104 104),Z5956,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u57 Z2940 57),Z6926,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4467 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1076,Z5468,Z1076,Z1076⟩,⟨(R u121 Z2119 121),Z6228,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7437 u99 99),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z491,(R (R Z4968 u29 29) u93 93),Z491,Z491⟩,⟨(R u121 Z1276 121),(R (R (R Z5562 u29 29) u93 93) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2386 126),(R Z6540 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3550⟩,⟨⟨Z692,Z5235,Z692,Z692⟩,⟨(R Z1653 u95 95),(R (R Z5704 u117 117) u127 127),(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨Z2637,Z6781,Z2637,Z2637⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4319,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z917,(R Z5369 u117 117),Z917,Z917⟩,⟨(R Z1922 u117 117),Z5998,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2961 121),Z7074,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4562,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1124 u118 118),Z5501,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2180,Z6304,Z2180,Z2180⟩,⟨Z3353,(R Z7595 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z574 76),Z4997,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u31 Z1358 31),(R (R (R (R Z5583 u29 29) u93 93) u117 117) u127 127),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2429,(R Z6648 u99 99),Z2429,Z2429⟩,Z3642⟩,⟨⟨(R u7 Z720 7),Z5258,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1723,Z5741,Z1723,Z1723⟩,⟨(R (R Z2691 u20 20) u56 56),Z6812,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4102,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z785 76),Z5301,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1763,Z5790,Z1763,Z1763⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6857,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4386 u29 29) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1004 84),(R (R Z5422 u29 29) u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6080,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u121 Z3048 121),(R Z7220 u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4692 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1171 71),(R (R Z5527 u29 29) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6400,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3424⟩,⟨⟨Z621,Z5193,Z621,Z621⟩,⟨(R u84 Z1435 84),Z5633,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2518 57),Z6735,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4212,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),(R (R Z5329 u29 29) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1822,(R Z5837 u127 127),Z1822,Z1822⟩,⟨(R u120 Z2858 120),Z6889,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z293,Z4422,Z293,Z293⟩,⟨(R u84 Z1020 84),Z5448,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R u40 Z2053 40) u56 56),Z6176,(R (R u40 Z2053 40) u56 56),(R (R u40 Z2053 40) u56 56)⟩,⟨(R u126 Z3200 126),(R Z7346 u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z472,(R (R Z4938 u29 29) u93 93),Z472,Z472⟩,⟨(R u120 Z1224 120),(R (R (R Z5547 u29 29) u93 93) u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2332,Z6472,Z2332,Z2332⟩,Z3489⟩,⟨⟨Z663,(R Z5218 u117 117),Z663,Z663⟩,⟨(R u31 Z1571 31),Z5670,(R u31 Z1571 31),(R u31 Z1571 31)⟩,⟨(R Z2607 u118 118),Z6761,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4274,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z899,Z5346,Z899,Z899⟩,⟨Z1885,Z5968,Z1885,Z1885⟩,⟨(R u57 Z2947 57),Z6940,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4494,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1082,Z5475,Z1082,Z1082⟩,⟨(R u121 Z2128 121),Z6244,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3319,(R Z7471 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4973 u29 29) u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5567 u29 29) u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2393 126),(R Z6560 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3570⟩,⟨⟨Z700,Z5241,Z700,Z700⟩,⟨(R Z1657 u95 95),Z5717,(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨(R Z2660 u99 99),(R Z6786 u99 99),(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3854⟩⟩,⟨⟨⟨Z141,Z4334,Z141,Z141⟩,⟨(R Z941 u20 20),Z5382,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 Z1928 40),Z6008,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7097 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4586 u127 127),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R Z1128 u118 118),(R (R Z5509 u29 29) u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2207,(R Z6322 u99 99),Z2207,Z2207⟩,⟨Z3372,Z7676,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z578 76),Z5006,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1387,Z5592,Z1387,Z1387⟩,⟨(R Z2448 u127 127),Z6672,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3649⟩,⟨⟨(R u71 Z733 71),Z5262,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1739,(R Z5748 u117 117),Z1739,Z1739⟩,⟨Z2695,Z6818,Z2695,Z2695⟩,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4116,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z795 76),(R (R Z5309 u117 117) u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1770,Z5802,Z1770,Z1770⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6866 u99 99),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z247,(R (R Z4399 u29 29) u93 93),Z247,Z247⟩,⟨(R u84 Z1008 84),(R (R Z5426 u29 29) u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1995 7),Z6112,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3069 u127 127),(R Z7254 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z440,(R Z4706 u127 127),Z440,Z440⟩,⟨(R Z1203 u20 20),(R (R Z5532 u29 29) u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6412 u28 28),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z3430⟩,⟨⟨Z629,Z5197,Z629,Z629⟩,⟨(R u126 Z1539 126),(R Z5642 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2542 121),(R Z6741 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3716⟩⟩,⟨⟨⟨Z35,Z4231,Z35,Z35⟩,⟨(R u65 Z849 65),(R (R Z5333 u29 29) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u40 Z1830 40),(R Z5846 u127 127),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u120 Z2913 120),Z6895,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z297,Z4428,Z297,Z297⟩,⟨(R Z1044 u29 29),Z5455,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u57 Z2086 57),Z6192,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3206 126),(R Z7377 u99 99),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z478 76),Z4954,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1235,(R (R Z5552 u29 29) u93 93),Z1235,Z1235⟩,⟨Z2344,(R Z6494 u28 28),Z2344,Z2344⟩,Z3503⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5224 u29 29) u93 93),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u31 (R Z1579 u29 29) 31),(R Z5686 u127 127),(R u31 (R Z1579 u29 29) 31),(R u31 (R Z1579 u29 29) 31)⟩,⟨(R Z2612 u118 118),(R Z6769 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4292,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z904 84),Z5356,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1895,Z5978,Z1895,Z1895⟩,⟨(R u121 Z2952 121),(R (R Z6994 u28 28) u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4506,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u54 Z1092 54),Z5481,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6264,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3325,(R Z7529 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u76 Z520 76),Z4979,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1322,(R (R Z5572 u29 29) u93 93),Z1322,Z1322⟩,⟨Z2404,(R Z6602 u99 99),Z2404,Z2404⟩,Z3613⟩,⟨⟨Z704,Z5247,Z704,Z704⟩,⟨(R u1 Z1666 1),Z5725,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2664 u99 99),Z6792,(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4350,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z948 84),Z5390,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1957,Z6028,Z1957,Z1957⟩,⟨Z3018,(R (R Z7130 u28 28) u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z363 71),Z4614,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R (R Z5513 u29 29) u93 93),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R Z2213 u44 44),Z6344,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3378,(R Z7746 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z584 76),Z5021,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1391,Z5602,Z1391,Z1391⟩,⟨(R Z2452 u127 127),Z6713,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3661⟩,⟨⟨(R u71 Z746 71),Z5268,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1746,Z5759,Z1746,Z1746⟩,⟨(R u120 Z2703 120),(R Z6829 u28 28),(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4195,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z803 76),Z5317,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1787,(R Z5810 u127 127),Z1787,Z1787⟩,⟨Z2837,Z6873,Z2837,Z2837⟩⟩,⟨⟨Z270,(R (R (R Z4405 u29 29) u93 93) u117 117),Z270,Z270⟩,⟨(R u84 Z1012 84),Z5431,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u71 Z2019 71),Z6128,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7275 u99 99),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z457,Z4922,Z457,Z457⟩,⟨(R u84 Z1209 84),(R (R Z5536 u29 29) u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 Z2289 108),Z6428,(R u108 Z2289 108),(R u108 Z2289 108)⟩,Z3446⟩,⟨⟨Z647,(R (R Z5208 u29 29) u93 93),Z647,Z647⟩,⟨(R u126 Z1545 126),Z5656,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2560,Z6749,Z2560,Z2560⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4240 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z864,(R (R Z5338 u29 29) u93 93),Z864,Z864⟩,⟨(R Z1842 u44 44),(R (R Z5859 u117 117) u127 127),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u120 (R (R Z2927 u104 104) u118 118) 120),(R Z6907 u28 28),(R u120 (R (R Z2927 u104 104) u118 118) 120),(R u120 (R (R Z2927 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4447,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1072 u117 117),Z5464,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2099 57),(R Z6206 u99 99),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7413 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z482 76),Z4960,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u57 Z1250 57),(R (R (R Z5558 u29 29) u93 93) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u126 Z2377 126),Z6512,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3521⟩,⟨⟨Z684,(R (R Z5229 u29 29) u93 93),Z684,Z684⟩,⟨Z1644,(R Z5697 u127 127),Z1644,Z1644⟩,⟨Z2623,Z6776,Z2623,Z2623⟩,Z3821⟩⟩,⟨⟨⟨Z88,(R Z4310 u127 127),Z88,Z88⟩,⟨Z908,Z5361,Z908,Z908⟩,⟨Z1902,Z5986,Z1902,Z1902⟩,⟨(R u121 Z2957 121),Z7060,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4531,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1110,Z5494,Z1110,Z1110⟩,⟨(R u108 Z2164 108),Z6288,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3337,(R Z7589 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z529 76),Z4985,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1339,(R (R (R Z5577 u29 29) u93 93) u117 117),Z1339,Z1339⟩,⟨Z2413,(R Z6630 u99 99),Z2413,Z2413⟩,Z3620⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z5253,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R u65 Z1695 65),(R Z5734 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2669,Z6807,Z2669,Z2669⟩,Z3866⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4371 u29 29) u93 93),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z969,(R Z5404 u117 117),Z969,Z969⟩,⟨(R (R Z1973 u104 104) u118 118),Z6040,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u57 Z3022 57),(R Z7152 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z386 u104 104),Z4654,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u7 Z1145 7),(R (R (R Z5517 u29 29) u93 93) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2221 108),Z6360,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3385,(R (R Z7753 u28 28) u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z589 76),Z5034,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u76 Z1423 76),Z5608,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6720,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3670⟩,⟨⟨Z762,(R Z5281 u117 117),Z762,Z762⟩,⟨Z1755,(R Z5767 u127 127),Z1755,Z1755⟩,⟨(R u84 Z2708 84),Z6838,(R u84 Z2708 84),(R u84 Z2708 84)⟩,Z4056⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30520 ok30520)
