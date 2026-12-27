import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s17111 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136354475016282) (lf 155653) (lf 155653)) (lf 3288719403) (lf 136904298930391) (lf 3457387)) (node (node (lf 7527046286980976582794) (lf 8191020978444014092300) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 12752142506) (lf 16040878279) (lf 136352328024092)) (node (lf 270359) (lf 1663051) (lf 132507057660081) (lf 963875884916981804)) (node (lf 8338730055520019054755) (lf 1080987069898670284) (lf 3293467) (lf 136354475720800))) (node (node (node (lf 1335435) (lf 1103489670777962516) (lf 1335435) (lf 1335435)) (lf 16040452267) (lf 14832803997) (lf 3219847)) (node (node (lf 927837190414745734) (lf 8191237155624174780436) (lf 927837190414745734) (lf 927837190414745734)) (lf 106115624206496) (lf 16712081641) (lf 1053928081826021404)) (node (lf 1286173) (lf 1495237412451287052) (lf 2007251) (lf 8265096202707324796972)) (node (lf 12282306727) (lf 1531272257522515988) (lf 3457325) (lf 1008923977160851542))) (node (node (node (lf 13221798021) (lf 7674521149379438624776) (lf 13221798021) (lf 13221798021)) (lf 132504104607917) (lf 53332287299617) (lf 12886278279)) (node (node (lf 14027071633) (lf 8560262110191096102934) (lf 14027071633) (lf 14027071633)) (lf 6778626117) (lf 1071986469458493610) (lf 12215189604)) (node (lf 6375612447) (lf 5436465223) (lf 2023607) (lf 1117021361991925804)) (node (lf 1044928033423917192) (lf 119311441748167) (lf 3342663) (lf 136355146891370))) (node (node (node (lf 352267) (lf 8560226073697495678984) (lf 352267) (lf 352267)) (lf 499749) (lf 1859779) (lf 16644571275)) (node (node (lf 117108525670533) (lf 8191327255104513048646) (lf 117108525670533) (lf 117108525670533)) (lf 7047012421) (lf 132507192090799) (lf 11275108442)) (node (lf 123156108116112) (lf 14966972615) (lf 210014640521278) (lf 1053958873251922004)) (node (lf 33538124898341) (lf 9076770979996205891734) (lf 3440987) (lf 1117015867118059604)))) (node (node (node (node (lf 286739) (lf 1080992560946430042) (lf 286739) (lf 286739)) (lf 3154468903) (lf 136354476007638) (lf 3342703)) (node (node (lf 385031) (lf 7969732107153134878732) (lf 385031) (lf 385031)) (lf 104465551409306) (lf 16577847463) (lf 954848889621086236)) (node (lf 270357) (lf 113813212455107) (lf 1085498367919390896) (lf 1053947877464555564)) (node (lf 95119098552483) (lf 1080987069898653840) (lf 3490077) (lf 954875284074168396))) (node (node (node (lf 1597603) (lf 7969624018563054534664) (lf 1597603) (lf 1597603)) (lf 1450033) (lf 53332690034775) (lf 3441021)) (node (node (lf 3288473609) (lf 8191291198819703324692) (lf 3288473609) (lf 3288473609)) (lf 5033746499) (lf 136355549880488) (lf 1117021360918183964)) (node (lf 88521223397525) (lf 121509793849485) (lf 2023603) (lf 1117010366875484204)) (node (lf 6715398561535624495238) (lf 119311307530389) (lf 3309873) (lf 123158187999322))) (node (node (node (lf 581639) (lf 6051252706886319079432) (lf 581639) (lf 581639)) (lf 132503030800529) (lf 123710025179345) (lf 131952670539787)) (node (node (lf 1812127763) (lf 8191327234213792120864) (lf 1812127763) (lf 1812127763)) (lf 117111747289221) (lf 15906726093) (lf 117660630450262)) (node (lf 4228112407) (lf 6375989323) (lf 136905708437736) (lf 12886392932)) (node (lf 10994466657705893576714) (lf 122610110881943) (lf 3440973) (lf 963882476483821644))) (node (node (node (lf 1400971) (lf 5682263784414951669772) (lf 1400971) (lf 1400971)) (lf 1387141673934684180) (lf 57731139018789) (lf 16644104282)) (node (lf 954848892909928580) (lf 5436399625) (lf 16040943791) (lf 136354475606112)) (node (lf 2617548835) (lf 6510223437) (lf 3318163) (lf 1008923976489762902)) (node (lf 11068316686594672459788) (lf 53332287348821) (lf 3408225) (lf 8855491114249139077204)))) (node (node (node (node (lf 1138821) (lf 136354475049056) (lf 1138821) (lf 1138821)) (lf 7449468967) (lf 1558297154224275530) (lf 3457393)) (node (node (lf 1187979) (lf 7231862348601457147924) (lf 1187979) (lf 1187979)) (lf 174826577051678) (lf 1108016365787955366) (lf 1117010365801742364)) (node (lf 5972959241) (lf 1053955576194228362) (lf 974931) (lf 7896125292435443646508)) (node (lf 94569074278532) (lf 6107619411) (lf 3162407) (lf 1053954475876499532))) (node (node (node (lf 9463472261) (lf 7305577260705321746440) (lf 9463472261) (lf 9463472261)) (lf 1369155862660497424) (lf 6510338127) (lf 3359103)) (node (node (lf 5436219409) (lf 7969732112650693017622) (lf 5436219409) (lf 5436219409)) (lf 15235326147) (lf 1630363545429098570) (lf 94569275015212)) (node (lf 720662262378037388) (lf 8707854109071898132676) (lf 1108019663920054450) (lf 1080958476085837868)) (node (lf 128104984289447) (lf 9003002018649834406036) (lf 3522869) (lf 16644571226))) (node (node (node (lf 1630343) (lf 7305793433487435923464) (lf 1630343) (lf 1630343)) (lf 8855301943827497287824) (lf 123709622460577) (lf 12886392967)) (node (node (lf 12013723795) (lf 8560226089090658467876) (lf 12013723795) (lf 12013723795)) (lf 116561924366468) (lf 15906480301) (lf 128655746728042)) (node (lf 6509830175) (lf 7449862223) (lf 3113020) (lf 954875283403079756)) (node (lf 11611234467) (lf 122609976631495) (lf 3375445) (lf 136353132871756))) (node (node (node (lf 95118293082253) (lf 6272559594774731063308) (lf 95118293082253) (lf 95118293082253)) (lf 1107989974220161190) (lf 1603338648727093284) (lf 105564391833628)) (node (lf 10256777031044682629126) (lf 5436383241) (lf 62129856913457) (lf 105565331488812)) (node (lf 11476967587) (lf 101553901350691461298487312) (lf 3244303) (lf 136353804632150)) (node (lf 130304007577741) (lf 6510288983) (lf 3424613) (lf 1053959967663145046)))) (node (node (node (node (lf 1204359) (lf 136355146186852) (lf 1204359) (lf 1204359)) (lf 12819243183) (lf 15101305045) (lf 3391859)) (node (node (lf 1433739) (lf 7305793440084505690132) (lf 1433739) (lf 1433739)) (lf 105565935550638) (lf 1108016365385072806) (lf 136349911564316)) (node (lf 10404098780955983101962) (lf 44535388921869) (lf 679987) (lf 8633995055385167888428)) (node (lf 161631296610310) (lf 14430134467) (lf 3309863) (lf 1053958873923010644))) (node (node (node (lf 10000375941) (lf 5903633718300100444168) (lf 10000375941) (lf 10000375941)) (lf 132504104607919) (lf 15034212558) (lf 3473791)) (node (node (lf 10805715081) (lf 7674737329858134196246) (lf 10805715081) (lf 10805715081)) (lf 15235375299) (lf 131407411765419) (lf 12886393000)) (node (lf 990879889489035404) (lf 8707854107422429315212) (lf 2040055) (lf 8855446056262632734764)) (node (lf 128104447385737) (lf 48934106488855) (lf 3350935) (lf 128655746220132))) (node (node (node (lf 92368171745412) (lf 7674737322161552801800) (lf 92368171745412) (lf 92368171745412)) (lf 12282388643) (lf 1013431976446263456) (lf 16644489227)) (node (node (lf 237589) (lf 7969930296323065118788) (lf 237589) (lf 237589)) (lf 14430101703) (lf 7449960495) (lf 963886879764824148)) (node (lf 123705863938193) (lf 16040730831) (lf 16376496348) (lf 1053954475205410892)) (node (lf 8633859947400709554314) (lf 135804653068439) (lf 3490133) (lf 8634040113371674230868))) (node (node (node (lf 112710479093893) (lf 7305577262904345001996) (lf 112710479093893) (lf 112710479093893)) (lf 9076653868811560468630) (lf 16040927431) (lf 136351656935452)) (node (lf 963870385950048390) (lf 5973352457) (lf 1657386792662138928) (lf 1053942379906416684)) (node (lf 12013854883) (lf 132506252353741) (lf 3277079) (lf 131953610063962)) (node (lf 1062946280693907596) (lf 729173) (lf 3342697) (lf 1080981565830103126))))) (node (node (node (node (node (lf 155659) (lf 128649974808666) (lf 155659) (lf 155659)) (lf 3288719399) (lf 136904298930389) (lf 3506539)) (node (node (lf 253969) (lf 8559955859918876213260) (lf 253969) (lf 253969)) (lf 12752142490) (lf 16040878247) (lf 1117004868243521564)) (node (lf 188425) (lf 58829979623499) (lf 132506789224625) (lf 105564659728428)) (node (lf 1351717) (lf 1008921229322190992) (lf 3326235) (lf 16644489316))) (node (node (node (lf 1597579) (lf 1103512765488545886) (lf 1597579) (lf 1597579)) (lf 12819226791) (lf 14832738461) (lf 3375485)) (node (node (lf 1187857) (lf 8781532965983954173972) (lf 1187857) (lf 1187857)) (lf 12953452704) (lf 16175145129) (lf 1080949679992897564)) (node (lf 10478020867438799962132) (lf 114912724082885) (lf 2007219) (lf 1117009267363840044)) (node (lf 100617059360931) (lf 1531270608053633044) (lf 3178801) (lf 1053959973434638422))) (node (node (node (lf 73735) (lf 7969669054559328321544) (lf 73735) (lf 73735)) (lf 132503030833297) (lf 1585320401457315920) (lf 123156577706080)) (node (node (lf 14027202705) (lf 7969732114849716273178) (lf 14027202705) (lf 14027202705)) (lf 6778691653) (lf 1062978719843958954) (lf 131953610522736)) (node (lf 2080595991) (lf 6376005711) (lf 16577650871) (lf 1117024660526858284)) (node (lf 1044931881915957384) (lf 119311441748119) (lf 3408201) (lf 136355549544560))) (node (node (node (lf 614411) (lf 8191327221019652587528) (lf 614411) (lf 614411)) (lf 499733) (lf 1859747) (lf 136353670029396)) (node (lf 85771907383428) (lf 4765294601) (lf 16175194319) (lf 128654135607386)) (node (lf 123158188531868) (lf 16040714439) (lf 210014103650366) (lf 1080980471016194132)) (node (lf 24741897609229) (lf 9076798002144061472918) (lf 3473755) (lf 1053958868151599188)))) (node (node (node (node (lf 548899) (lf 136355146186842) (lf 548899) (lf 548899)) (lf 4228243499) (lf 136354476007636) (lf 3375473)) (node (node (lf 647199) (lf 5903633724897170210836) (lf 647199) (lf 647199)) (lf 499757) (lf 16040648871) (lf 8634031075386093895708)) (node (lf 172041) (lf 129206509478091) (lf 1085498367650955440) (lf 1080969475228827692)) (node (lf 95119098552453) (lf 1728595) (lf 3522845) (lf 963882483328925772))) (node (node (node (lf 7158066364012550996100) (lf 5534689829625983565832) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1369121227842879504) (lf 6510338139) (lf 3473789)) (node (node (lf 5435957257) (lf 6051252714582900473878) (lf 5435957257) (lf 5435957257)) (lf 13356277955) (lf 1925227) (lf 1117024659453116444)) (node (lf 88521223397517) (lf 130306155323589) (lf 1859795) (lf 1008900880974168108)) (node (lf 92919941079177) (lf 117112149942421) (lf 3391797) (lf 12885721178))) (node (node (node (lf 1122439) (lf 7674566185375712411656) (lf 1122439) (lf 1122439)) (lf 132504104607889) (lf 123710025179297) (lf 16644374667)) (node (node (lf 10134659219) (lf 7969903257133114802212) (lf 10134659219) (lf 10134659219)) (lf 116561924366530) (lf 15906726061) (lf 12886278234)) (node (lf 6375596055) (lf 7449731147) (lf 136905708437720) (lf 128655746842730)) (node (lf 90068884478223274941366282) (lf 135804250415303) (lf 3457357) (lf 963882477154910284))) (node (node (node (lf 1663115) (lf 5903624713299868942348) (lf 1663115) (lf 1663115)) (lf 100617327796375) (lf 1603338648727339076) (lf 136354475335776)) (node (lf 116558702747780) (lf 5973270537) (lf 1080995317913600174) (lf 16644374628)) (node (lf 2885984291) (lf 7583965261) (lf 3416479) (lf 117659958804566)) (node (lf 97318390292645) (lf 5973401685) (lf 3490145) (lf 1117021364676280404)))) (node (node (node (node (lf 1204357) (lf 1117021365481586784) (lf 1204357) (lf 1204357)) (lf 7449600047) (lf 1558297154224275482) (lf 3482023)) (node (node (lf 1187975) (lf 7305649324896429572116) (lf 1187975) (lf 1187975)) (lf 12953575607) (lf 1071984269831225510) (lf 85768618590236)) (node (lf 729121) (lf 1053954476615417994) (lf 974899) (lf 918828888023990316)) (node (lf 94569275629700) (lf 14430150867) (lf 3211559) (lf 136353133625420))) (node (node (node (lf 10000343173) (lf 7674512142180183867400) (lf 10000343173) (lf 10000343173)) (lf 132503030849709) (lf 6376087639) (lf 3383707)) (node (node (lf 9731940489) (lf 7305793441184017317910) (lf 9731940489) (lf 9731940489)) (lf 13624729795) (lf 1630363545429098538) (lf 1008900885806055468)) (node (lf 990879889489084564) (lf 8117504253868195217548) (lf 2040053) (lf 136350985306156)) (node (lf 128104447402121) (lf 9003002017000365523092) (lf 3244351) (lf 123158188032096))) (node (node (node (lf 756683911430455428) (lf 7674728314962298044424) (lf 756683911430455428) (lf 756683911430455428)) (lf 1466419) (lf 1013431976714764496) (lf 117659959091286)) (node (node (lf 14161207443) (lf 8560262117887677497380) (lf 14161207443) (lf 14161207443)) (lf 1630279) (lf 1080994218401956012) (lf 131954281611376)) (node (lf 6509830173) (lf 14027448523) (lf 2007277) (lf 963882482657837132)) (node (lf 15772000427) (lf 118211661586583) (lf 3391829) (lf 1117021364139409484))) (node (node (node (lf 112710479126669) (lf 6493920523659648335884) (lf 112710479126669) (lf 112710479126669)) (lf 1107989974220161174) (lf 15638225095) (lf 136350717411356)) (node (lf 118209782145171) (lf 7047159877) (lf 62129856716849) (lf 954863188104085548)) (node (lf 12013838499) (lf 123709085573325) (lf 3260687) (lf 123157516910682)) (node (lf 130303739076749) (lf 729175) (lf 3457381) (lf 136353803878486)))) (node (node (node (node (lf 1335431) (lf 136355548889188) (lf 1335431) (lf 1335431)) (lf 16040468655) (lf 15101305037) (lf 3252619)) (node (node (lf 1695883) (lf 7453367392674450538516) (lf 1695883) (lf 1695883)) (lf 106115691323553) (lf 1908841) (lf 1008892085149630492)) (node (lf 10404368998033136959498) (lf 42336231399437) (lf 1666396739890462770) (lf 1117004869317263404)) (node (lf 100616656707747) (lf 14430134419) (lf 3326247) (lf 1080980471687282772))) (node (node (node (lf 13221601413) (lf 6051207670890045292552) (lf 13221601413) (lf 13221601413)) (lf 106114751766697) (lf 123160269340878) (lf 3506559)) (node (node (lf 11879456905) (lf 8191246163922941165590) (lf 11879456905) (lf 11879456905)) (lf 8338874188302428700867) (lf 129207851638955) (lf 116560447733844)) (node (lf 2214846491) (lf 8707854109071898083468) (lf 16712130775) (lf 1117015864433705004)) (node (lf 128104984289417) (lf 52232641372183) (lf 3547567) (lf 131954281152612))) (node (node (node (lf 92368641532038) (lf 8191246156226359771144) (lf 92368641532038) (lf 92368641532038)) (lf 12282388627) (lf 1013430876934635680) (lf 16644489355)) (node (node (lf 696341) (lf 8191291225207982391364) (lf 696341) (lf 696341)) (lf 963883583311200390) (lf 13503521126143666798638) (lf 1053958872312397908)) (node (lf 123708011454621) (lf 13893198023) (lf 7449862207) (lf 136353133543500)) (node (lf 1417261) (lf 9076798002144061571270) (lf 3424599) (lf 1117010369559838804))) (node (node (node (lf 112711552966797) (lf 7453151215494289850380) (lf 112711552966797) (lf 112711552966797)) (lf 12819259563) (lf 16040927399) (lf 105563585986588)) (node (lf 117659959222406) (lf 7047094281) (lf 1657386792259289136) (lf 136351657066540)) (node (lf 15235080355) (lf 123709085556881) (lf 3293463) (lf 16644489306)) (node (lf 1062944631225090188) (lf 794713) (lf 3359083) (lf 8855491115348650704982))))) (node (node (node (node (node (lf 286731) (lf 131948912345178) (lf 286731) (lf 286731)) (lf 4228259887) (lf 123159866687700) (lf 3285391)) (node (node (lf 385041) (lf 8781316788803793485836) (lf 385041) (lf 385041)) (lf 12752076954) (lf 15235342503) (lf 954848888949997596)) (node (lf 5972877321) (lf 99739700883462732043010058) (lf 1085498367919587536) (lf 1008911881190768684)) (node (lf 6778363941) (lf 1080978823360118928) (lf 3375389) (lf 136355146809450))) (node (node (node (lf 1335443) (lf 5460866824533992112136) (lf 1335443) (lf 1335443)) (lf 16040452263) (lf 1008927826794610844) (lf 3391869)) (node (node (lf 5435957261) (lf 7674737328758622568468) (lf 5435957261) (lf 5435957261)) (lf 4765294659) (lf 16712016041) (lf 136349911646236)) (node (lf 10478020865789331144716) (lf 121510062301387) (lf 2023651) (lf 963864884297777196)) (node (lf 11745419427) (lf 1531272257522401300) (lf 3211569) (lf 1080981571198910550))) (node (node (node (lf 188423) (lf 8191029983444245594120) (lf 188423) (lf 188423)) (lf 106114751733905) (lf 1585320401457315872) (lf 128654135877738)) (node (node (lf 7674638256168252833928) (lf 7453367399271520305184) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 55531042086981) (lf 1071985919098699946) (lf 16644489384)) (node (lf 4228112411) (lf 7449747535) (lf 136905775456473) (lf 116561118937172)) (node (lf 1044931881915941000) (lf 122610110881991) (lf 3195211) (lf 8265096220299510841420))) (node (node (node (lf 1155211) (lf 8560262102494514708488) (lf 1155211) (lf 1155211)) (lf 303125) (lf 15772442819) (lf 117656804606038)) (node (lf 116558702747794) (lf 5973352519) (lf 16175194287) (lf 16644374618)) (node (lf 123158188531856) (lf 16040845519) (lf 3227907) (lf 136353670414420)) (node (lf 33538393350181) (lf 9076798001593970114710) (lf 3490139) (lf 1080980466318475348)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136355548889178) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 7449468971) (lf 52232909840411) (lf 3408241)) (node (node (lf 647215) (lf 7674521155976508391444) (lf 647215) (lf 647215)) (lf 499741) (lf 16577519783) (lf 8855392004271011168284)) (node (lf 729109) (lf 927853687049044106) (lf 1085497268139327664) (lf 136352328155180)) (node (lf 94569275629730) (lf 5839167571) (lf 3195173) (lf 112163071672396))) (node (node (node (lf 1089541) (lf 5903624711100845686792) (lf 1089541) (lf 1089541)) (lf 1369155862660497452) (lf 53332690034719) (lf 3506557)) (node (node (lf 3288604689) (lf 7674566193072293806102) (lf 3288604689) (lf 3288604689)) (lf 13624713411) (lf 61030076801099) (lf 100067102228524)) (node (lf 86322065875085) (lf 130306155323533) (lf 1859763) (lf 94564711612460)) (node (lf 128104447402149) (lf 119311307415701) (lf 3424565) (lf 128655746220122))) (node (node (node (lf 1237127) (lf 7969714090555602108424) (lf 1237127) (lf 1237127)) (lf 7084346957107568115856) (lf 123710025113761) (lf 105564660097068)) (node (node (lf 10403094675) (lf 8191264186018032074788) (lf 10403094675) (lf 10403094675)) (lf 112163408068740) (lf 16175177933) (lf 123158188589152)) (node (lf 6375858207) (lf 6375989319) (lf 1121531563521933528) (lf 131954281726064)) (node (lf 10994736874783047434250) (lf 119311441649815) (lf 3490125) (lf 136353132789836))) (node (node (node (lf 1155085) (lf 6051198665889813790732) (lf 1155085) (lf 1155085)) (lf 105015642742935) (lf 1603338648727339044) (lf 136355146424426)) (node (lf 1237015) (lf 7047012361) (lf 1974385) (lf 136355146694762)) (node (lf 2886000675) (lf 62128917192781) (lf 3482023) (lf 1053959972763549782)) (node (lf 97318390292621) (lf 5973401685) (lf 3514795) (lf 1117024663211212884)))) (node (node (node (node (lf 1335429) (lf 1117024664016519264) (lf 1335429) (lf 1335429)) (lf 11879702699) (lf 1558297154224209946) (lf 3506545)) (node (node (lf 1433745) (lf 7969732111551181389844) (lf 1433745) (lf 1433745)) (lf 106115691372719) (lf 1108013066850189478) (lf 1053928081825939484)) (node (lf 729097) (lf 1053955576127045770) (lf 811091) (lf 8265060173910305767468)) (node (lf 1324083581831888902) (lf 14295916739) (lf 3227943) (lf 116561118183508))) (node (node (node (lf 11074084997) (lf 7969660047360073564168) (lf 11074084997) (lf 11074084997)) (lf 106114751783081) (lf 123710025162959) (lf 3408255)) (node (node (lf 10805715085) (lf 7453367393773962166294) (lf 10805715085) (lf 10805715085)) (lf 14161600707) (lf 1630363545428901930) (lf 1053936882079842348)) (node (lf 990879889489084556) (lf 8707800064226900869260) (lf 2007253) (lf 1008900881242652716)) (node (lf 97318121808009) (lf 9003002018649834291348) (lf 3277119) (lf 1053965470992777312))) (node (node (node (lf 79174032212100) (lf 8191237149027105013768) (lf 79174032212100) (lf 79174032212100)) (lf 417811) (lf 1013431976714764448) (lf 16644489223)) (node (node (lf 7748434236364146507923) (lf 7674737355146901635140) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12027664488512300269574) (lf 1957999) (lf 16644571304)) (node (lf 6509830161) (lf 14027448519) (lf 2007261) (lf 112162400583756)) (node (lf 11745452195) (lf 135804653068487) (lf 3424597) (lf 1117024662674341964))) (node (node (node (lf 112711552868493) (lf 7010429357724455305228) (lf 112711552868493) (lf 112711552868493)) (lf 1107986125593821334) (lf 15638225063) (lf 8633850931400998748188)) (node (lf 100065692762246) (lf 5973254153) (lf 62129454063665) (lf 100067101589548)) (node (lf 15235063971) (lf 132505178595533) (lf 3293455) (lf 12214632538)) (node (lf 792728653582860428) (lf 6510288981) (lf 3506533) (lf 1117015867252277334)))) (node (node (node (node (lf 1597575) (lf 1103463281961631756) (lf 1597575) (lf 1597575)) (lf 11745452199) (lf 15101304989) (lf 3449251)) (node (node (lf 1695879) (lf 7674728321559367811092) (lf 1695879) (lf 1695879)) (lf 12953567408) (lf 7584161893) (lf 8634085118581622439964)) (node (lf 10537361555) (lf 44535388872717) (lf 2023669) (lf 7896161321232462676012)) (node (lf 11342766243) (lf 963886882651390098) (lf 3195179) (lf 136353670496340))) (node (node (node (lf 11074183301) (lf 7231799291609604079624) (lf 11074183301) (lf 11074183301)) (lf 97318390276241) (lf 14967029966) (lf 954848891969896476)) (node (node (lf 14026940553) (lf 8191291199919214952470) (lf 14026940553) (lf 14026940553)) (lf 1613893) (lf 1071986469458690250) (lf 117659959361622)) (node (lf 2214846487) (lf 1695823) (lf 16712130743) (lf 1053936877919043628)) (node (lf 792726454291169416) (lf 103367511432038939215151174) (lf 3227975) (lf 16644571236))) (node (node (node (lf 92368641532036) (lf 8560181037701221892104) (lf 92368641532036) (lf 92368641532036)) (lf 1466531) (lf 7181475939) (lf 12886007908)) (node (node (lf 5704491029) (lf 8560226106682844512324) (lf 5704491029) (lf 5704491029)) (lf 5436399685) (lf 16175194347) (lf 136353670299732)) (node (lf 123708011454609) (lf 14966972619) (lf 210014640652382) (lf 116560447094868)) (node (lf 26941055131685) (lf 8191327264458147414166) (lf 3359067) (lf 1053958868151517268))) (node (node (node (lf 6346382602072256233604) (lf 7674512144379207122956) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 12819259547) (lf 16577798343) (lf 105563586068508)) (node (lf 188437) (lf 7047159817) (lf 132507192074449) (lf 918839888643194924)) (node (lf 12013887651) (lf 132505178579089) (lf 3244315) (lf 123157516943456)) (node (lf 1062946280693858444) (lf 123709622509781) (lf 3391851) (lf 1117021364810498134))))) (node (node (node (node (node (lf 548875) (lf 16643817562) (lf 548875) (lf 548875)) (lf 7449485359) (lf 136354006221012) (lf 3309935)) (node (node (lf 385035) (lf 7969669056758351577100) (lf 385035) (lf 385035)) (lf 11946770586) (lf 16577847495) (lf 8265096193911231774748)) (node (lf 729111) (lf 99740291233317385788735498) (lf 1085498367919587504) (lf 105564659810348)) (node (lf 10773348923200854310916) (lf 1080987069898670224) (lf 3440925) (lf 136355549462640))) (node (node (node (lf 1597587) (lf 5534653800828964536328) (lf 1597587) (lf 1597587)) (lf 16040583343) (lf 1826911) (lf 3416479)) (node (node (lf 2214731785) (lf 7674755343157132083220) (lf 2214731785) (lf 2214731785)) (lf 5033730115) (lf 136905372803241) (lf 8855491083462813499420)) (node (lf 10478020867438799912972) (lf 121509793849541) (lf 2023635) (lf 8634040091381441675308)) (node (lf 12282290339) (lf 119311307530437) (lf 3244337) (lf 136353804714070))) (node (node (node (lf 319495) (lf 8559964864919107715080) (lf 319495) (lf 319495)) (lf 132504104607913) (lf 1585320401054597152) (lf 131952670539783)) (node (node (lf 1204243) (lf 7969930276531855818784) (lf 1204243) (lf 1204243)) (lf 117111747289283) (lf 16175177963) (lf 116561118822484)) (node (lf 6375596059) (lf 5302214727) (lf 1121531563521933528) (lf 123158188703840)) (node (lf 1400875) (lf 135804653084887) (lf 3342667) (lf 1117009269511323724))) (node (node (node (lf 1269899) (lf 5534689831825006821388) (lf 1269899) (lf 1269899)) (lf 4093943829) (lf 15772442787) (lf 136353804247126)) (node (lf 116558232961156) (lf 7047094343) (lf 16040943823) (lf 1053965469382164576)) (node (lf 1335331) (lf 1712209) (lf 3252619) (lf 117659958722646)) (node (lf 11068316684945203691532) (lf 1777753) (lf 3318163) (lf 136353669742676)))) (node (node (node (node (lf 1106053) (lf 1080987063388242016) (lf 1106053) (lf 1106053)) (lf 4228243495) (lf 50033349713947) (lf 3441009)) (node (node (lf 81605370723245044590002182) (lf 7969669061156398088212) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 1564735) (lf 1108016365787955398) (lf 1117009266290098204)) (node (lf 270345) (lf 8634004080183119200394) (lf 974947) (lf 7822338316140471222316)) (node (lf 92370051022980) (lf 6107603027) (lf 3227941) (lf 112163071754316))) (node (node (node (lf 2483101701) (lf 7231790284410349322248) (lf 2483101701) (lf 2483101701)) (lf 11216124826914795126800) (lf 6510338135) (lf 3539325)) (node (node (lf 5436088337) (lf 7969714098252183502870) (lf 5436088337) (lf 5436088337)) (lf 14161584323) (lf 61030076604459) (lf 105564660367404)) (node (lf 88521223348365) (lf 130305886822541) (lf 1728691) (lf 1053936877918961708)) (node (lf 97318121824393) (lf 9003002018649834406084) (lf 3473717) (lf 131954281152602))) (node (node (node (lf 1368199) (lf 8560027915313891016712) (lf 1368199) (lf 1368199)) (lf 8855234388183685070992) (lf 123709890896033) (lf 136350985674796)) (node (node (lf 10403111059) (lf 7969930278730879074340) (lf 10403111059) (lf 10403111059)) (lf 116561454579844) (lf 16175177901) (lf 12886278244)) (node (lf 1318945) (lf 7449731143) (lf 136905574121688) (lf 16644571318)) (node (lf 11745468587) (lf 135804250415255) (lf 3342673) (lf 1117015866581188684))) (node (node (node (lf 42334217805837) (lf 6124985642184786214924) (lf 42334217805837) (lf 42334217805837)) (lf 855784546461073558) (lf 1603336999258325028) (lf 136355549077616)) (node (lf 5838725143) (lf 7047094341) (lf 62129856913489) (lf 136355549347952)) (node (lf 11208532131) (lf 7584096337) (lf 3162383) (lf 1080981570527821910)) (node (lf 95119232770189) (lf 6510288983) (lf 3391845) (lf 117654455795798)))) (node (node (node (node (lf 1597573) (lf 1080992560946430052) (lf 1597573) (lf 1597573)) (lf 11879702695) (lf 1558295504352788506) (lf 3359091)) (node (node (lf 1695889) (lf 7231979442191768993812) (lf 1695889) (lf 1695889)) (lf 12819292335) (lf 1108016365787725990) (lf 1080949679992815644)) (node (lf 1269787) (lf 44535388921925) (lf 811059) (lf 918828888695078956)) (node (lf 1324083581831888902) (lf 14295916691) (lf 3260711) (lf 116561118265428))) (node (node (node (lf 13221568645) (lf 8191020976244990836744) (lf 13221568645) (lf 13221568645)) (lf 132503030849705) (lf 15034212566) (lf 3441023)) (node (node (lf 11879456909) (lf 7674728322658879438870) (lf 11879456909) (lf 11879456909)) (lf 14161633475) (lf 1630361895557480490) (lf 136350985945132)) (node (lf 990878240020267148) (lf 8707854109071898132620) (lf 974935) (lf 8634085127377715462188)) (node (lf 128104984289445) (lf 1761367) (lf 3309887) (lf 136354475802720))) (node (node (node (lf 756683911430455428) (lf 8560172030501967134728) (lf 756683911430455428) (lf 756683911430455428)) (lf 1499315) (lf 1013431976714698912) (lf 16644489351)) (node (node (lf 1220629) (lf 8560181070686570725444) (lf 1220629) (lf 1220629)) (lf 14430036163) (lf 7584211051) (lf 136353133428812)) (node (lf 106113677893777) (lf 14966989007) (lf 1941725) (lf 112162400665676)) (node (lf 15772016811) (lf 122609976533143) (lf 3473749) (lf 963886874530332756))) (node (node (node (lf 95118293049477) (lf 7231790286609372577804) (lf 95118293049477) (lf 95118293049477)) (lf 1107989974220062870) (lf 16577847529) (lf 1116987276057215004)) (node (lf 117657878806662) (lf 7046995977) (lf 1657386792662138960) (lf 1008906383632629804)) (node (lf 11476983971) (lf 132506252353743) (lf 3227927) (lf 128655075131482)) (node (lf 1062946280693907620) (lf 6510288981) (lf 3539301) (lf 1053959967663226966)))) (node (node (node (node (lf 1204363) (lf 1103472078591655956) (lf 1204363) (lf 1204363)) (lf 12819226795) (lf 14832804045) (lf 3187075)) (node (node (lf 1695919) (lf 7969876226739257507860) (lf 1695919) (lf 1695919)) (lf 12953567392) (lf 197919610052708) (lf 1117015863359963164)) (node (lf 85772310036618) (lf 1495239061920104516) (lf 2007267) (lf 954857685043019820)) (node (lf 11745435815) (lf 1531272257522516036) (lf 3375405) (lf 117660629811286))) (node (node (node (lf 13221666949) (lf 7305586267904576503816) (lf 13221666949) (lf 13221666949)) (lf 132503030833321) (lf 1843297) (lf 12215189639)) (node (node (lf 11879587985) (lf 8191327228716233981974) (lf 11879587985) (lf 11879587985)) (lf 5704884293) (lf 1071986469458690218) (lf 123157517500512)) (node (lf 4228128799) (lf 5436465227) (lf 2023639) (lf 136350985388076)) (node (lf 1044931881915957412) (lf 103367511432038389123694614) (lf 3293511) (lf 1080992566315188330))) (node (node (node (lf 221195) (lf 8191291192222633558024) (lf 221195) (lf 221195)) (lf 1466515) (lf 1925347) (lf 16644571271)) (node (node (lf 117108525670547) (lf 8560226107782356140102) (lf 117108525670547) (lf 117108525670547)) (lf 5973270597) (lf 132507192090831) (lf 136353804517462)) (node (lf 105563922071696) (lf 16040714443) (lf 210014640652350) (lf 116560447176788)) (node (lf 33538393350187) (lf 9076798002144061571222) (lf 3391835) (lf 136353669660756))) (node (node (node (lf 7527046280383705464964) (lf 7969660049559096819724) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 12819194011) (lf 15637995687) (lf 1053947876390813724)) (node (lf 2214780937) (lf 12101532535098593280008) (lf 132507057856721) (lf 954868685662224428)) (node (lf 15235113123) (lf 132506252353681) (lf 3277083) (lf 1053965470321688672)) (node (lf 1433647) (lf 136903762043093) (lf 3441003) (lf 1117024663345430614))))))
set_option maxRecDepth 524288 in
private def p17111 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15424e0c0e1076526fe2fd8622848708cc12149bd8a3a15620acc159014126ee06e81249373090415149b783a612fa4dac2410a1126ce11d829c9363117425b49af899615624d6c38f082d26ae02385bf0b7a25042b88005032d26a6031834b0add242e1888315055a242a4d3c0c112e1262e20e8138890f033c07a405d81760172117c1dd02d608ba233c4671315120624084870a6124de20f8936934b10842ac49a381ce108409a4251818609424d0c04d014114062808558933f107c2ac499d8532095c143499b843225ca4ccc0bb1219137e26f80a0932f0edc07b499581ee009c16d499385560b6a4bbc20309e2136a489c227122525261eb82da923f13fc2ac463385560f1416d462f8a6615622c8c20309e216440cb422f840208bc0e5462d899607e2310c03500a50abe15882af0a6107ce0f985588c3f18c42ae461d8bd6110a30dc035121909de2c9894f039909be137852904ed159e02385668333011c0cc461380662432304c2050461181e1a489488be3108c48f405780a2015a2f6c05112ed046602f8118839701840e5411b80be046a16ac04905a9065e023819681e30114078430580c60c120e6c06103990c1e03183068bb718742ed45bb8c3a17c2006c61b0019163e30d858e8adf187c2b745b18b7616c22c5c5bb0b1517ae2f685ea8bcb17b42f245d98bda17622e6c5ed0b9916262f685888c03184c30045cb8c26172a2f9c6130be517ee31985fa8b7316e430445f98b7217e22e7c5b90b9d179e2f386068b1b18842c645518c5e1542315c62d0aa115963158550801b15940064195808e06524b2c04f12c9152e29d854a871301a41c448f780a223da47ec0bd11f9241e0608906861b01ac186407f80ca01fa0d4c04f03510c3e035830e862701ac18941d980d207621d8c535076103ee02680fa80b7012c02d407d80ca01f2040c065010103e602680f881ef013407b43b58a6a0ed21d7c535075d0ece29a83b28a9314cc2a4454d8a66153208fc067023d0b6e02882da8a8f14e42a34915856624524c8c0bd1201263e01b890e931b089c4ad498b88ca00aa4c4c4c90ab1168630985a08513034414440f5809a03d22d2c205015a08aa2cec5a50b39261e01a890e930b11441c34983889605822dbc5e70b6d260621787248b8f16e42e3497f804e004c1674903806a240a4bec1af017e013c02d497b89da136a4bcc03711f1103e20786168ae700d447c408f8ae6023a4bbc0c306aa02824bac39111e525ce061897186ae028202bc1bb00ad017601b81bb00b90156050801100a925be22583e0833306640474195841206524b6c36106ca1262313c0c30c31171631085c48c3301a410a80a0862301ac18842438486028218ac06b062918160278217014116a61be80a08adf15bc04745678ace023a28dc6270c32146a128c50304a106662d481988b6b18142da496b809a0f2407b4581828a017c2c045c18b7217022c0c291023216dc2f3858092d30e442148412839301840e4496781b2036c3454965842e06a24a1c04d1285258e26a849892c318d42efc6270bbd15d62ba808e8ba7189c2e9495f8a6e10bc2b0495d842a0a72018c031016624324adc359014125661b28438924300d44904957808e06622cac61b0b2915de022808f0aee03c24aac0c108a20592117c59d0b4a08ba477c93d045d185e28d855111de185a4a9c5610c631544477863092a305d423646298c5215424a7c6210b3916a62d48594929b056c15145718ae2023a2dec61b0b7916662cc85e70b7d252e1ae843c92930aa41dd82d48acf15c42b38595032d240601a89008b4b18842d2494780d625161a980a08aef15dc2d4c61b0ae115a62b485a88aff18142bf40538096014a4a1c0cb01e915e62bc86050b2d25062b485988bfb18d40c9c6270bf906360c68015032506560b68194927f08ac49ec08f0b46187c2b74611836e0a8a02cc04b00b115b62b6861091f700dc47d493b86c210f22a5c53507fe152a49cc17902f614c249bc5350ab124d60a98444926701cc19d45ab8c4e16aa311c6230aa10936253824c92631894221492f8a7a1772312c5e90ad715ac31285508a8f14cc2a3417382e600aa496c5d30c4e17a22eec5330a95161e2c385d58c3a17522c2c5dd0c661612495c533094214e42a449298ba2249e31985dc8a8f12842a3492582b6116a2d6c283050a09740ec424b8c3a16b211cc24b04720282491c28f0ac5147e28f88f4871308740ec43818702025c1c443eb87d60e341cf417185060a1c0348171043e076206ac3d707a20352490c04b0372016248fc41b02c10f8e15983e2923b01ac1ad82b30629164611785910c3e168a48dc09702c111ce239847d0a61246604d809d0055245e23881758aa217c430e862882e705cc0ba8530922b01441ad82da92270d94050491188360cda1b8c33f06e1243e05c890d80960152485c41b0675242626885588a9f14cc2a74907889a24161ab83869207012c05d81b500ad240602581b900ad0f8e035835b06190f761f1852707b923fe29f83de91fb0d541c348fb809602f402b48f9809602f402a48f786aa0b6a47ac4230ab123ce181841111e315442ee88ef8c66188a2f7c6270bdd23b629084d111d7106c2ac48e98606105a473c6330c610e5e1ca83970055239621483910821238e1b5836f0f9d) (ReplayFast.packedGroup 6 0x11dc2984ac58b520cea561c241158201ac03ac07501412b061ba8abf86be14220acc21f02b228221f5c2c307d52af61f385dc93e3275c4df881a8fcb275c4df87e493db19fc4f887a2901f275c2b289ed101d2aee1f3854c85a30b442364ab988ba12dc2ff8ab78b762ad61618a1293c70a3433f458781ba0e942c381228fc71f8c4f187e895670dbc4f04ab184820a724ebc45d13ad049614680dd02492abe11084ea937f26fc25a4aad8162280250cc04714312a2e1b38a8a94ff132c53f449785da125a2fec4d70bf9046e0a3811a942f086450b420b84160722555c0ad0c11181e0248606854f0cfc1534837884620da02bc0bb00ad22f61ff88bc954b133c26384cd1556025c5524aab898e13341884aa983b2009408f4aa7855a0eca552c07f002e0c4a551c22101412a861ae83108c670d843194a9f82b627f254ec25704e12a6e06d83ec9533135c27c4a97894a291254ac49b0a912a4e0128013031d2a462968494951f14bc13a45a583ba1692546c03d01d120d61628a128af315e442180fd106920ae20c83b0821b04344154975886625d2545c2e9113107ae14381eb02e127c606e89f092770f4449d4a8982d2083c0cb4a878e6a0b143904a858a620abc182c46300550a9e153831706090e260bb83889507083c0cc4a818172016a425c41d109529fe0e981f694fb00ec03e488f906a040c4474a7b806e243253cc0bb14e9290e02d8059012e005c16d49dd884604e242ac04d10aa0b8c17488b691c3107c1d948d7871e0e7a46ac16914e5111e31284469133226417882f711bd226646a82fb11ad216e2058409083e0e4c1d94855809a012c41e82dd1081125e173849690a705b42b3484b899e156224bc2e110a5124e24b85250925211620f89d4906f134403d833a9063061423845f18be20144026804b0032003c41b80e7117620bc085883105ba03f441f4831809a012c07e883c905f014441782e905e22262417c051009620c416e882e905b0134025882c906f212c2f8809d07fe10ec42d804d00960ba416e884510aa03f41d6883691670ba445948bb803a003c167485b80a20134025885b020622ea431c0db0749212e4ee85f100a2012c425886305d223824eec5f110961774026805107ba14f432982f910bd22f629d888b80a201341c983e090bf0144026804b10c621141dc885a8be317c4520484b813a277421d4839820e20e22f8c84b0be120b62bc882d02120404415482d809a15e4025883901fa20b22bcc10f0216040c44540f1832e15e4078484b813a10e22f8c5f10a660274049884b0706267c04e8093070e13341c1484b809a012c42f45f1809614cc02684050a761524425885f012602741c383830be2247a425c4050a761524026805107ca013c295884b1486126242fc8bd0206217a30ec5610c3a18ea53bc53d0a9122b6007801b09a20642425c04d009622b44208101109522b608781031159290e04e8093148529d60dd805a94e7080c2b34a7184ae0a0a537c3cd01ed29b60b48a6b8422065a534c421075d299e01b805894cb24e40d4414380fa23d403f411b881a046a064c143019203c2531c0b5025601f2530c39914bf0ae42984a5d829203c252dc15d06f6115a0acc37b02b227f252cc5650c0212c2344c0d901b61a2231ec0d901b618f252bc2c314ab117423549fd883a115a2fec42b13fa145428884b10bfa15724fec42b13fa293a2e9c3f5093a0b0c2e94a53826a04cc01c807e94a317342fa49e589ae11744f284b0949f10ac2084a4d821e04542234a4b89a201ec0fc460f8b76183a524c4a30351291e2508548948b14e42a44a4389fa0e1a4efc9df145d290629c85dc947f10044ee4a3d8bb20e7a51dc423066d28e626e85068b5f17cc2d74a2980ca01a41208a28946301940338a30946f035c09b4a3588320ff44ea41258aa2162c0924a3388ba11b2518c41d02b604d2517c3f7145b0e3c1d043ed871a0fb41d049a380ca007c0088067134604c2515c5650ada13da514c4cf03f118c630084b28abf18c42af4a278856104a512c38f138f271c3144a2393be0e7a0bfc03b00fd05f60be817f0a612886298817f050d287e03082010ae92876225843a94370d2c15482d48adf018c1a4856e9433083c0a6857083db02dc0f6807e942f02fc0504a158586245a509c45d08dd284650480a100ce0a1a507c319062e21da082c87f020a219a4b0c9610825283606080b510f9282e01e80e68233050c0648118941301a410f80a087c724741f18a07899212fa502c4610a8214c20e5c20102d607740e54a03802a014a500c4f3046127fe259828f038e0a024fec5e50c76178c30084d7096227ee287855c93f307c405b807e93ef0a4c12b828093eb108c03d813893370a8c4cd845a93e30e344f849f3888a17ac31d49f187d2257c1d085d50c6d27be20c855881d710641d740e581d6004c07249ed8c0212d24f5c21f053127a6263855893cf149c2ee49e588d60b462dd85fe85970b2c00b82d093c70dbc24e89e18aca15b427d49df8bb218aa4eec53b0bb9276e21584448ba7174c2f7846b0a2a0e7a4ecc54307c9275e2b28601096d27561c983b08b3f17ec2cf49d383a60a1a4e8c3e708a512d626b84b4939f056c14f49cd8bd2110a20ac42b0829272e1c789c98bc2271e2ea83a0938b091c15149c38b16)) (q (ReplayFast.packedGroup 6 0x143403684d5045212c42cf81e88bb3176454d49f181ba18bc1d249ed92561e0a1d2c2c314ae0e9424d83f50a0a0de439d49cd86f227424e5c53d0b0d272614782808493092411b80a09387150452349c187122a72190c32114a211ba33dc06f0cf5180e22e85f30b96180452a831f0c0612c24dfc5bb152a11b22e6c3e70a8d078e162862b0c52275c2e685bb0642078c41a473d81ba0a340fc83010d0a1cf4037862b0b9a26fa33dc2c50cf51cf63e987590a6627dc12b853d049a0c3c38bc2b714bd1a1638c873d0e820b1431585d9074a0e8c1f3838b071a1a14393424d812e09322c3c4a70a910ca618083290b0e24ac39f432983f20c0438b871b11b6135425082430a0a0ae41944587858a1174315862911b617342dd84d5063e161c23549bf857e0c824ddc28b0dfd25962dd88348fd3150454e467d830a20d2126c09f06a60d7c1ba824d0a0919ee31585cd064116be2d7826883ef060c0fb823f0da917de2fa85f70b62176413485190745180e26a858786ce126c28245558bb20e921cdc1cf04ae2b3a1bac353157d0ca61a9830e848712843f4423384ae28120fcc2b306b60c3a092c07503e6049419481f903f608cc11f8a9304860c9e08f899c84870a04142825d0c06063a092c07503e60c04317812506f2115c2298559029e0f9c2918287022e1e74121828d0cfa19ec161892884870c9c3d5867b0586161a092c075024a0a1c2918558824b18bc03a81f3123a045c301811f004e097c18a8281013e0a3c14c839b0f3a0c0403a8027062a0dd41af802504862b342aa823f031e07ec036862b024a17944d6867a8aab07dc0fc850b030601b424d89450aa907ce12081f703f22b0419481f3062a148c013811f050d251622e895091b7117452c48a986a60e1a411c53f0931205e0358397075e0ec415680df0055203e29b843312a52016252854c8fdf0c541a9833a8fcb054c22347e380d600ac0718aa68d5710bc3f746038026047a2ffc41f0592270225ac5ff0b762952222c5df13990c26373881280eb01d41848445039e108c33484b50c0618bc3ce460388460c0431787e50fda1f7c2fe87e0896b11140e384230c5e0c043558603096e117425a881a8d57108c3178301100e203425a81930c1a12744024669803a1aaa2d4c23b03f9111621187e3088a18bc3f54445839e108c4f6838f08460c04317866d0fca11121ccc39900550c2603a81cf038e0c242d48691084618bc3ce86910602180c4d884230c5e1ef22d4c1cf0b5219a2348c5a904821a44560801d062919a6211862f0cd21a443d8430980ea108c31787e30fd601ec2118301071e20242c28379061220dc22982bd07ce0e7c16785d1007e249c09b8117135920261c784230c5e0c04222c8130856293c2f085df0baa17a41fb84450742053c06b89f48fc7108c317880a8c070e3c03d8423060217fc30185d50bca26b408b813701ae0e8c15e883706a61f8a402c4d713ca13dc15e8367106d1f96211806b02b6296c4a289fc8b5301ac1af8315003a0ab42d488368fc70c5409b8027002e039a355c09d06291a4603d842300d609044da8ac106462b12345c41b0c5d1a1629d83da882317642fa432791e226b2133c0cf023d01d61938075039e2474180869f038e1a1420d88ed0ab21474208868b04ce1f94146868e84cf14744f8828d0d321a941c784b509ae17fc41185d508661a441ed83e70742099c55c468b838e1a2a351c29314e11a7e1af84ea8d17201435544118fd623b440586a9071e0a3406e86290c46175449383a108220f9c21983db0ff91a163f186850d16203c146869e8d171a2c40285fd0d311a2e402868b0d45201614689f08fc71fac40986a9051a1b9e34b880a8d4f045c14146a19386049a34dc3f513962b2234bc8f115910c9e34d835300ea0c9a349c25305051a3630684f68d0f0dbc27b43278a66156420d81c706020c9c522849b0d0a1a1c407828d0d191a1e34385fd137e0a3456186928d0f1a2c40286a315920e3c1fa89c88d0b1f9414686850d0d1a2e22e89d7096e0a343018acb0d2d0c9e52285330ab2106c194832709361294373868b03062a4c54686a712ce205c35088090fb91a86350828d14291a2e0fe82290d16039435386a1051a2aca345c68b051a1f8a40bc80310130dbc21588a88d431a54350842b06de0b0c46d469b80ea14cc2ac841b06522594252869a8fd314e424746a7902e1fa440486a71375259618a801705720adc55781d1123a063c4b281fc959f14cc29882830a7a0a62353c6a701ba1fa24b2c5330a721264298825712c9099e344826713ad1a6e2a4854f0a761012346cac30d351a1634285fd0d1901d60e3830108ee01d41ba835f0a12141411f84a10f821b3c4eb8acd851a1a02565c5e515930e3c527415f82be115a494c38f125226b24f6c62f0f8124a6494839e8487090c3cc439b873603cc4ec424393da1ed2062c041059d01d60358315003a090c23b807503de16140b181ef062a005c0e8818f003a073c03580c501410df62948282818b0df406281b90a1901d618a801d039e01ac03a81fc958f14742474ac388ba12dc2ff85bb14ad272606e89c8937710ac16188a08b0b0de448545558f6619f43cb87ab082a16144dd4477839e01ac1208ac1062a007415b82b9055a2b0c5628555064a14242868ab104f6) (ReplayFast.packedGroup 6 0x1ac2258c519048511de0d3849888df045c1d2c28f0509057e20c815e873701d4193c535099a267a192c6290487092c2dd8269048611ba184c53f0a61057e04b835302bd090e15e80d7076507ce2a08a84824b010401e83b280eb090c266807503e60c2429988f5024a1e645388760861301d40f987ea848701d40f9831305720c441af891d04861faa0f9c92b03e5093629982570a7a14c20f9c24d00ea19a40358301061213340f987e70e460a2c25841f3899a0c9423b81f2864b090426683248613093403a891d06220c4c04f835306be00a416f81d913ee1f9c16f8723084a126c2858493048e06a216fc4cf1369093603a879c83c708fc0fe415994ae050e51e85f481d3061435740dd884624ca03ac91d00ea1334188831306be0ae41218075099a0c441a9855701ba133c1898029002e06441568027154a2474180814310320564074896703c60a2c16f41e38d0a19d20acc45307ce206440580e7026e045c49489ad058a179438c828b0c55050e03a8557099e2a9426680dd06220d4c22983e7013e0c4c01481d9002e064415682b7004e247418081e302b20c9c0738137022e050c14580db05bd050e0a18929058a1bf20a1c1430e25078e03a8557099e2a9426680dd06220d4c22983e7013e0c4c01481d9002e009c180873f051618ac2f281e3153e1a242fb41e3864e039c09b8117135a201a0acca9f13ee047c07a82870a520f9420340dd80ea1334188831305720d7c48e824301b9050e1cd870281bb01d426783010b0a0c0403a84cf099a0c441af8313013e154c37080dd02861cd44eb8ac90516078c3e741438f9a0e6c39940dd8052076415c82b7123a08cc14c82810a5201f62478a49093101d603a8143123a056403e407580ea050c29980dd0602056418488f504990c2634e8695074a19d20acc1590287037403a830902861aa454f87c0861301d418483010b0b204c3a0828b0dcd0c2603a85cd061209042c245cd86220d4c1af89b50f81161603a80dd0cfe20243d64075925601d203ec67b00fa07da126c91d03ed0566299891d0ab205640fbc31106260d7c2e641598846049203ec143153e161203ac1f70286037403a807c82870d4c126407d8286106c22b845300fa0f9c1af8505093605640ad870d0516109406d85f682b319dc21286a482870c04188835f0a0a126c0a18a9f0d0619dc1cd86a482871ef4212870c80fb19a403583151216005c05a814314c601f4291828702b20a0a03ac1f701ba01d430140c5855a0312301c30106220d4c1af89b50f620e3c3de87930d02180c20e89d080eb0de403a8125106e01ec15680c503f51a2e1c78a2283ef037448e830103ee1a2c37086990e6a2b244d681170d461e0239ac5e30bca180431589b10516071c4fb86fa8d331ccc34c828b030a078c46d89450f9a135424d851f08462b1c2ac46e18e7e0a2c370469b85261a5e0d087e88d232adc31443a18baa036c1d0442585161092301c2c50c06175c1cf468b83ee0c043d8870d0f6e0e96145869687370a2c0f14375933a16b20fbc1f704820dd41848310864b292c0e786908613049403a8a4a83ef07dc3db8301024a01d403d81fb03061ef43d88ac9156e17820fbc3010f6e1ef43d88ac90bc2178c2dd86011362071c3c981f7106903761cd832501ba0484180828d061229c41d285850c46249c3bf8ac90eed0c26146812106020c242c283a586220c4c04f802903b21cf2126c37906210376090832513c60e6c1d2824d062a00a40138017032203a41268315055a037448e83010cf61ee434582df830a18a4449889104961754134851905be0e82345c0dd0e5e1a6c39b467b849a1a2c18843a581ba0c043a08819101619ec1c786290dce1f4c2ea88130742106c4e6439b8242049418980270622027c1a9835f136a0c9c192801701d2047c15682b9056e03743e08acf073609ec3dc8759058a228c450855b112d0ca60378126864b04841948125074a1614146866900d60c0419287350963236c0c284d50962251239ac301051a1b8453889ec8e5b045c1424325851a0374180872d11b6135414686290baa16ec4f883250a12141412384a10d6d1616035841b06f216142ac8457013e2b04291829b0b5a2aa414044b189361414283835304710e960908329024a0a3406e83010962106c1bc845307ce1a2c2fb88db0c5213542dd85d514b20e922fbca25100d12c614680dd060212c446d862909aa16ec2ea85f7123a0e9412683150b9b0ae412144b1923a0c04370824d062a0ae431486230baa17ec12184d5096214542e683a08e5b1cb434d873493af1ccc564873a8dc3204434b88068bef061416185f6884b06144a24329851a0374090806b06220c4c04f835306be00a4013811f13ae0764314824b0baa296c28485ad050e091c14d82530a4609a42ac842508b20f9c1d0838f065206143704a5b813e048419349d786260ae4013831106be0d4c04f828d0242247418089b5064e071c12189d70f79161618a80170836161452d807c864f047c1938284951b071c4d8467b851a19ea342c28d01ba1a1246ac8d510dd17de06e85f7142515562aa85f494e3095c4fb82930a7a0e241384a5f8a7a09c252cc18503d1294614982470539285612b89f58a8209d22ecc5d90c55167e4fb8293138107a622e8a1308da0af424d833b0a0a))) (q (q (ReplayFast.packedGroup 6 0x29c41458a970d5911164af876c882f108c0fb427185161cba0dec9fb0965024604881bd04e21ee43c787590f5509c638381bd812206f42888417085609c42b585e9088a0da44dd44458f22182c2e5878884e3024428882710b9611122a3c1850bf9109654a8424881f188c493856b0c6a14dc4af89690c76103a20bc42b082e1934380870b0e120c0c47285df0a8e17a41f385cc8c9b0a2c3ac856b0f4618d44af828f0e95105e21587910dfa1e2c22e853707220a2c4a984170c2e18ee14781170d25144604885108c1714ec21083ff0d56153415e849b138117f61608a128a231e343d68703051615942f98934837b02440de446f88560a04143828f022e254c288841285a325a4237895e837b158c0de842b09da0b44451870c8ac71eb424e899c86db0fbc22142d18516143a119c36d088d06f637e85fd0e11024621181f705a21eec1688423037a024429d85330f721eac32e84d70e0e158c3cb839307fe1aac4ea80df01c21d24119869c8ac710ac2b586870c6a27ea168c42303ee06f416887af0f7e1c2c14581850aca18a42f985d514260af435588090f35143e2b586230c6a249c2fd842b08ba135c2b186e70ab90b4621181bd01220b4438187090856143c37f80db145e1bc42e88257124e225c305450f89ae1934211850e85a3024421181bd05a210ac2f8863b05161ac606d89de8d0f10ac2b586230c6a249c2fd85630fde12cc14786e08c77108c31d87990516061435582bd093a245a31dc42309ae18ec287c3ff0d56275407082c70e5a143a31dc49d11fd0b463d684d705a2268c3ca42d18d560af424e863b0c1e29520efc45d09f2077c0f282d113ad143e287863b893a1a1a20ac4150fe21d9c26b892306f9105629b895f0aba0a3c26b837d0eed0ade24e8424837b06f408b842303ee105415b87010e1623c43814415837a045c21181f7082a1ac4145856b0c4618d4493874d11e2104c3d185110c751d363cf87ad0a6e18ee26b855c882b1e943d789690bca18ec4af84150e9923c629b89690bca18ec4af855d051e135c3a5c37d0e95201647889688ed714dc3b5440589ae275a15bc42b1301079e0c281e6837b278c2948257037a201435c41bd93c614bc12b809104ba10142ff8191056e025448689eb050a0e2410a81bc93d7088c10c81bc8d6310ac35841bd837a1ae24f1c9e30a6614e44e649e38bea009429382870712274438c49d788ba12ca4e8c0f704e91c1e1458706939b28842fa49c182ea29524ddc3fb088526d62ff82c70e5926b6161868a816b0b0c05a49a386de12742e9868c933f0b0c24e838f02b118c62b2845d0c61267638184250f55182e30585f48e1f1c3c1458185112326fc31440b5912202d249ac2c11426061438144458a6626ec14584210dfa15641b4830307f6134c222870107fe151a2e5c9350b961bf41fa896785860a2c345496592ca18a249ac3f712670b0c138868a92530c0c16288d71252175c08b8601151a0a1a157c2af059923fe3cb84250dfd0e762fa8287004a00a41ce817c91b7104423843df87be0f841b08438807304cc09a803901cd228e3df836d0f21228630a8442912f045c3f748938866249c20948918bc2175446b46158bd6185201dc03b026d1c6614389eb0505182e00a80250e31143e306860b0326239c2ae85630a1e27fa404c0db145d172e1c7830307ea0afc1b4839f063e172c2eb40b5871e104a03fc133026e02d403f47ef871e289a3f4c94311fd1c6607387188fc7257c3b847cf871a288a010c067004217d206ec0c101b91d6618183a4812302440b289a28e7b1cb40158737823a17d239ac73312d21ca2396c25d04be00aa032c06700ca04da341c91d0d05105e311892712d2105c3c583030f451c660998137016a0592389c7ef067119d633a8278861f0ab4187470d85160fec49845fd860617f2382c49b14891116214844511c91b9e288828f0966104c370c1c70e591ac6217879e8d570e4c1ff83ae8923125424884b786c60b6a20ac28f06f90e9631189270aca18042158415149e045c28a8511096e254c0e383a48b430a4c4fb85431381092e24d8aba83cf18a42b2824b0b4209a40f3806d146d1aa60c2828b122d1a96217844286fb095c29e837c8d3b00ac12e8a848b3f15042cf4699885e24d234ac293053d1a260ec89f68d0b0e24137468381ea0f92138c28b0e1107de266862e834709fc138411f83460a5c1374075823e01d448e832703ed19fe1458704864b0a2c0c283248cef10ac35546698496180e28b826887370a2c33b437d93820a021bac28b0e190ae62a084630a610ade14c85ac82bf10cc21587f4823f0e6c18982b9056e005c013802906220d7c1a9809f0cd2247403a815f05be0dd40ec89f7023e108433f8816823f0c4404f831300520d7c1a982df03b227dc15c8027123a047c301415f87360c4c15682b700520c441a9809f00ea14d4035815f07360c4c15c82b7002e00a4188835f013e19a448e80750a6a0df42108817046619fe03e867b8a7e10221bec31305720adc013802906220d7c04f891d023e0df233ac389050111de295852708ed180e2fa8529093201f41c48223050917de09683b28beb0a1c141821f03b10dd620c8a9f0fc5057e20c845702be0ecc0948559099e07641ba437d84660a641be807c8b9b0da42214585830a) (ReplayFast.packedGroup 6 0x7b415141e98f3a1ec43c989290f81079636d86d9072210cc209837b0bc1064e3ae86e30ece0b0c1c6839f0bae17cc2c28a1282b3024420e82d10c5d050e1c68185028501f6048841d02b207940ad819306f2133422b843d013e0d741b2836106620cdc26682550a3a147c03c82cf00521a2403e419383261d043fe880b05160e2a0c9c1e9037a064c3ff840f0fb5064e29b838b0326135c145874283d31f7c3f9880d071a103a0f2c7c1012207941ba83790f6206f420e81f70fb61ca40c281e883ef0dd41c587b083d313345118565057a17cc0f441e58f621f0c26b87a70a6e064a0efc5370ee101d62668379122201d41ae890a82b3024420e81f706da077c1388a71073a045c0ac8761071e0b0c1cf85d70ba217cc4938413084e10cc54f87fb0e4e0d9c24e8471071e0e7c2eb856d0d16079427d41598122077c138841d03ee05621d2c43d06e6116a1cec09102b6107401c41598a72056429c8a710a660e7408b83a50ec509c60ef82710a721e64299839d022e0e3c161839f0ba2224c3d142718a72077c1388159871e0b0c54a8158881f0b0c24e815884e3024420e81f70f3614e42074193886609c42ae81170c6a064c143440f8a660e7408b83a589ae09c4207871c84e314dc219839112c215720efc091083a07dc258853914e2077c3f887dd04e217620efc1df0e3e1c94398838d0749077e3bc84d7152a077a258c091083a07dc25844f989ae157a258c5630f5d0dee2dd86f30a8e1d420dec38f07221f6a0d1c37b06e60282048c1a3037a0244408446f88420ec20dec1a3037a024440c41e180da04e20dec1bd04ae068c0488782837b068c048873f05160784403842b0eb215ac2b286230fa218d43008927064e11bc40d81c709ae06f2192c9b50765068e19281a304ae02443c244ad830a0a2c2d78a12882b2a84341440f893a077a192c1a304ae024437d81a304a611740f0852f08420c921c5c4330715068e0d180910f02167c20744118a560e54248440f834602443db430588c20c121dec6350c6e17bc2ed8a33077a284a1c5c3910c56203c2f2828f0d4e104a0c9c1c70326275a0f3ca0505721cf20d1c09103c2103c0f381a30b4214d41c9842108560e2c08b86fb030a0a2c314862b0bca1054209438b8a7e27320d1c1e103ce0e4c207853501220e2c2a189cd06ea18ac2f2846f0712068a1c5c0910e9d079e0f3859f01220e2c08b84110ee10e2e141828f0fc618d4256856a83cf103c0f0842101220dd43148623124e10ac23781c703ce045c39a8413030a0e2c20ac5150961079e2b5863505060a3c407856103ce1ca2207c40f0122167c3bd440f81221ec2121c6350c6e090c28d43bd85c20ef21bec0f70f4e0df4147867484f30e2413c41e1812207843f3873f10221ef4403828b0c46249c3f781170d461e0a0f0c09103c21cec0c2828b10261a4420741e183c21054048859f0df511162a885b101b609a220ac1e1081e0244222880b0516188c49387ef022e1a8c3c241e1881e024420a81e10e651056048840f06ea18a42ea84151012202a20ac091081e0dd420a44d9830a25920f3c51303cd12d616285551069103e04887e10e4612d414587650d46103c2d087da896b02443ce41e186ea1ac20efc1df0ad6188c4a2860d0bf613e40ee89d683bf077c30685ef032628cc0f089d6896712d44eb41e986620c040f44411882212b614586fa882318ac2f289690ef5103e08b88050fbd095626688f4849710445094143828620d2048c24b01220954538877c84ab02443d9824b84aa29c4048824b0efd095604887b50497024412a824b14e212b437b424b881e0954048867f0c1619fc29d84b30e561c5454387210d16092c4e044b38cfe15942f984b3030a2ad2259c5470f89103e12a8091084607dc2a5840f095b0a2c0c2853b08ba2242222c28b082b0614348440f8e561ce439083e9871e0e9624e82c307f20562168c92b09a5095604882d114e20e943b9812108ba1da4311892711ce14dc1c88433101e185c2ae841304aa13642c043a585161bda1bec537072210cc4b0856085a302443a3837d051e0b421b6c0250e6d0b463d487a10a6e10cc33f895281230db404882d1096629c42a586290baa1dd4404875e86db0b44259809114e20db453886290baa1ddc404854b0ec10db629d860b0c5217541b6850f0eb2202422e870f084607dc3b1436d86da061437a436d88ba26fa168c4b301220b441b68803088a1fda1b6c09114e212cc168876b0cee1dd41d2856b0eb218d42ae84d7095a103c3e584170ff10b462598091086e0b42121c38b04850b4653883e908420db43bb876d0c46249c2b5863512d223941688117081e071c28b81e70df10db6538845d06da143c3ac83a5081e1dbc20b875286db29c43b385650be615ac31a85e914e214dc21784150ef2105c03a85110eaa06342c28a13119a0c5c1b643e987d229c431485d50eee111440487d8888b29c42b58635088a0a3c311892712d20b4408b806912ba16b21f4ca7108ba18a42e5841707d21d641d2840f0e2214e40c289be87d315942f983e90e4a1f5c33e87c887d31d543ae82c507d21f3a2e5c56b0c6a117453885cb0a1e0e94207876e8b9729c43b3842f082a1de21f0c0f507c10ffe1ff89d48a23271412384a7029e0a742a7828f07ce27cc2b044b38122)) (q (ReplayFast.packedGroup 6 0x2d60af80b51001056626e84be825f019c034828680d701ac0974143911e042c07e8842825f0ab4015412d809a034c1cc80f882571504298811f84b2047a090c3c30a61047e12d802a82330d5c1c140b5885e1fca052c3f907f61f8203fc421072e00ac06f83b080fb01ec51d4075883a18ba039c0cd026901961b482bf07ea236201cc2c30d510086048802102b61a540108091083a00e429a855900ca134c0ad80730122056c201807480f322dc459883c80eb271436240658122056c34a809100ca100c3c284030cae0ff429a82551462056c20e82a3053e08a410c828f03462a7c21381df0ac218e42b680750e86127454c407588ba0a2c0c282430a320ef43b8407388b6140415140658122107429a855902b6116c195832d075e04d41c9807280430194010852904ae0562010c0390a6a0244010825500ca107403a8a35072603841d780790a860aba03cc0390a6a0084048825500ea28d4070841d00ca0e4c1d7874f0a760aba03ac0390a6a0244010825506da019408f80f700fa01e43a780a5105601fc08b8074814b0244276843f024204bc0948171050617d4461888911620a5c00d8029023202d41898583119e232c2e780a506320dc203ec09100ca008401c807d023e24bc0ba411f8122107422a845b06ee10f2010c065007214d4048841d0286095c010836d023e28d41c9854301c20ebc4458a84823f047c01c84d30a6a024420e8558823f050c12b836d00ca024420e8193023e04e401880f70af1047e0c98091083a00e4095814304ae0db4010806501c2075409680f700e6069c1d782c7037a1cf408f81a308b2252c19b41d584ae0db4143838901ee28520d3c39507561c4a039c41d074a01ca0c9c091083a00e4095814304ae0db4010806501ee064c41583b50a4e0e541648275037a069c39e419384ae04a41438389142905d6094871882871d3c095c065028601944978091083a18bc269806500721c640958a350d5604a4195845a8257024401c841d0c5e0194269871900e610f41b9845b025201f64f3882a80cb00e429a809107fa100c1ba806504aa01f412b812b00f2095c03f81d5022e0db4048841d00ea0ecc15e8175142501d612b852700e904ae03e825706da00e404883fd01ee04ac34282808257024401c83fd0a6a019403e8257025604a41d480e1083a0a5c0ec8457087a02740c941d98a02247c05a801b009e19040c881be82570ea412b85350a82273203cc3750255019601c80910a6a10740fb81d900720244201841d00f2197c0324079812201e401c83fd06da0a041c480f704de01f20ecc0390122100c0ec80910072100c03c83fd01be03dc140838904de1d3a03cc0790072024420181d984ae1d3a0eac80b07161ff20c9c02103cd04ae0c2872907161cca03cc36d004200e404884030a6a10742ac84d300f217fc03e829702560a1c0de81a3032607cc1d941bd8cde19b415b864e83270ff420e83ad025204b44fe894b066504ae14b85350572076203ec0390122100c3a740798122107401c85350ab2134c1b6840307fa0e541d4874f025604e403e8079087a24ec48c836508ed04ae048803907fa100c293852b03261d3c14b836d01ee0e9c20e895502560ccc48e869f04ea0684254848e83270db42fa828703aa0e244e8829880ff024420e85f5002a01fa0acc5dd0e9d01ce20e8073025211520a1c5290bb902d61bb837f142101962978065064901d61be87b080e70ed41958452807301cc129852304ae00e403a8255016a050c3c2877b058607a40c286fa828702440ad841d0e461fac3e3818508ba1f7c18182c1095a0c8406b81e0816b148c12a825706ea1e743e081ed0df606140f482c50f2501d6039803904ae1d9403a81bd0ef501f620e8559065a27f201cc091147e01f4048841d0c5e134c12b825f0a4602d40ad89c50072045c13e8193054214040f28a9f071e109c20983a10bc102d603e8091083a18bc26982570a52152425386b880fb024412f80b500fa095c3b089330f5901f6048825f00fa02d60ad839d04fa0a7a03ec52304aa01f40ac8529084901f612b874480e701f40398143016a08e43e9880b058a235c2ea8741051618a211cc0b500fa01cc0a1823912521c6c161818503d108e605a807300fa050c39987cd051613620fbc4d30ab107b639984d90f9902d603e8073028602441b687230fd61f1c3ef8303016a0d9c160831f0b9216ec0c28a12816b1f1c3f587df060610743ce815b153e116c21a896b06220b2c16088c5020222d2039c07d028601cc3f580758e82259c405407383da0244039807506f202d40dec38f0586103c0f481850e8502d63bd880d13ee0b0c26b849d038e12ca03ac09102b60db420e8a9f08b6109c1e3896b007209e408b80b50ef501ce048872300e60de40de40738cc602440ad8021153e10d40fb84cd047201d428482a100e6244a13cc9f7052609e2138c5f308e1092e2f7868c83ef06f439141ed8f3a1ec41ba89ac83d3092c46b41bd856e1fb20acc703133e1c2a0a1ca3f012101f603e815903d206f40a187fd0fa6202c1c682c508660e7c2e889270826045c0f641438122056c0fb8929058a1ccc0a187f283ef1a543ad41bd80fa05640f487eb0f8e07b408b87df037a0c0c47485e30c0226c40e389f70ec907b6048815b083a17d41438135002a) (ReplayFast.packedGroup 6 0x2554058c2ef10f900064c7890314f2220c1d58877017603b414780b110f20004487805b076e005c0d7891511ee09bc0f383170ead02c653c84b311050006481886d0176000402d857b035e2504544886e8007000c004c1031049000e11480b902f2186c02d88810ab6221423c848b037d00060288149008a032452e88690202040c0018001001221ac4128179131e02e4440861b00b621b41dc85b30b6e163c2ca8a8910de06cc0d7888310e60eac102818703ba21c4157833d06aa15d4058887c8773040c412810110d602e402d861b00ce05241dc8873035e21bc107829087730144114855b110a0d8c23c80a1033e06fa0eac3630172072e02580691545072605c890110da2a242c9894f037621cc1078169037222140e48871044201a405c804b03aa21f407c80a0839302e4480886d03ba072202ac0b90096072c43c81b9110a089c02a41cb809602e45048871120221b454081bb10e608240b481970b26253c0e584ab08f2116c44242a7854e0dc623f886e854f0d6c1aa8361067a11e444282a7077221ca153c211017224044368169008e21ec031888110fa02c4279898f10ee283c0cb85930b3616542e285cf0ae20a9c216837081e322142798345016207fc04f83b7087e219c0228149000a21bc10e848510e2287c2f384db095e0f8c43d40058292011400285710aee16540048196800b000c00280f0887f0b5c21f450f80c205b45394509921a2092283c105104904f609e813f0a03219c136887489130bb4441445981fe219a1ddc0f510cd00a61db83bb0051110602580bb0141105e13683d18202219a1e0c2e905d621f4224887e855b080c10488730c4e21c20bcc98f10ee112c0bc88790172260c15682dd10f90ab61568905082e216a0bcc3c514862a5c204405d815e0b74172817710ee21fc440805d10e605e419fc13d0276219c43483c9062105ee136886e82f30cfc031892110da05ec0bc887882f711fc46a4179924221b419f806302f2299c2444179836623520bbc4ad10d6050403182dd10ee0b9c441805d10e600dc057834100b224840d988d510d903e604b82dd14f621da014c0f910cd00560b7886d1406207400a802902f605e41e081770306025c05c80bd017621cc0fa817710e2077443f887d10d61104014881d05b60f4422c86b287830f0416d809700a513660dc847b110906e61dc81b910e50ee60dd8a80837302e41dc88f900a606e443e43b9817229ec43b83b9006a21b4152886f0366016a152c2a50b7e250453644b194f221ca1dcc3b70772136443343b987760ee44408a7906ae21cc258887c89b302e407b801311f2014c43e81b9037621ca1dcc3b707720eec43f8a1d110112ce4c7849089630b9c44181b9150112b617482dd104a263c43b41b983721256174882489230b8443b448985ba21da23bc06110a50c3e191830e88e30c8c43b446984fe21c40ca859b0b72136c255845b895e247443d41db8406011c2b3857511de059c0b685e703b621c426d827f095609ec2fa41f986b601442788203141221c40b681950b22166c0ee85b910da136c25581f9064621dc17b861b1049114e1b0805108f2220c1d28453134e028443e80b908af0bec41244558206219a229c4791106122c43782270442139443a8871032a16542d3890710fa13d43044267829e04f409d886710d2277413341b9840e13cc05881b3037221bc4368a6d0b2a169c118443f88020b6a212c55b10e9104e1d284ef09e221f443982190bd90a96152834f05a910061eb83d58ab622021e5c96f07c90f061e583c10a610f461e883d512710c7618e884d020622ba18ec11510710c6e507889c862f0c5c453831b10f90c5e18e831710f50fd601b805287bf02ec53d43a985d20b7442b430987260c2214cc1a103850a1604c806900ce0ea414c8284878f126c1768898877b14a454843ab90da11a443b43a984ae04ba1d2c70500ce01a414382570cb50cee19d8337057a0c044f242c5893a0b121d0c36313410e7e0ad8454873b074c4fb439981b61a3a196c0b106590e3629a89a487170f1448a438983a20a1a1bfca3508320ff41bec03f075d056622f815886f710841d941d580d208840ea436d8dd6127437743358202043c0898842866714d44f7430f86a60c3a195c01306550cb6103893d03d90cae01382cc864b018410081dd127d0c8605e805a863f132c03a431982ee08740d44311819e03da0b2c0b902c9002e06181af00a5001e003800b0acd0c0e020819085a3118416b84948497135c1258a32858b0dac16084f70c1e11aa0fbc28f03ed075e2f48635088613bc2ae41cf83ae073c04842b7817a012c4b842af80d2087405042ad817a112408c428188be07ca121c281048617c42044243850217c43338281013a10ec121804d10be0fc408188be85430b8c46e4281848610bc215866484f309e414085410cad0a0612185f10a7a10bc32942798a8614ec32b4275809e0134296852504e9090e121866a84ab129453b4243952e190a11cc4cf0482141a0fbc229053907ce26589b683db081c55641d98a7607620acc4c702b107a606580f683cf0cd42ab833283cb286c2cc895683c300d40b941d9880215320eac0c112b506f629483de834f15040d0849083271224298417582b6262a0b8c5410929033609c8135019a282a0afc03f01cd)))) (q (q (q (ReplayFast.packedGroup 6 0x652005c00d003e21cc10a8871042e21bc0b6809f0016009c4a781cd095612bc0f5401f819e003400f886f04460874144401f803e0034067886900be002c017888106a2080423b8871043e2a0c43a40878ae621f2017c027005e0d141a7887d015221e2017c0470402007c00680cf10d2017c0058575128200bc43a801f019e21a402f8a82805f087c438816d14d5007e006809f012a033c43480d301a2006400f808b028e04ec0a2888110d621d44898001110a2094017887905d621fc1e4843c805f20740b58473110500360678869004e029c0478879001a051c4a48880801b007c00c80a7014200bc4358a0d03f22214064887309e60d14051808910ea003443780cf10d2017c0ed402f83f22214043802e81530f5c47b402f819e21a409d800d10de011c067886900be002c00f8019014e028405185750bce023c43c802f10f607e4442808910ea034c0688027103a11dc4388315095612ec26d8531082611f4441408f83f2221400f8019014e0284051800d10de033c434800b069e02b2017c1f9110a0d2c00f8019014e0284051800d10de011c067886900be034400580c702ee21e401780d5011e2202017c1f9110a0d2c00f8019014e0284051800d10de033c434800b018e02a401741f9903a033c06880d303f2081443d848102ee21e2102c4b9050d07e605380d301a2009c40e848110f205dc0f5c31510f505de00f8019014e0284051800d10de033c434800b068e02b6056813b023721ac2568a0c815b017c0cc40a9808e017c047c147011e15fc08d40a783d6022443a800d015605dc43e80ad104a02a4053887310d60a6c4aa820d10fd02b6055887d06aa000443580ad10e60a9c24941eb819e21a40f5814702762204435836106ae0f8c43c41eb802607e41ad835310f221f404b81ea83f3033c434805f00160cf4006886f008e023c2bf8097018e004c43d811b11020d841ab887910fa07ae174850883930514005802702da11dc0ca83470b2621ec4a78315095607320bbc019003e028c05580a106b221f2044c0cf051e0344141408781a2033c0138351068a0d3c440887d10f2035447b400d8112034c068881d001a21e4016c485091a14c2006c0d301a200940d480cf10d2002c40e8087005a0034412402d910a0d3c02482d300be000410281b310d621cc441813b015a15d42b481c8801b207407d853f0a6211d4244400b903a00340058885005a219c06880d3010d023643580ff1049002e103887309aa05dc00681ff004a02340d482050362002a046c21310ea0234006402d820600b20bbc00d03d605dc0068213091622120f5c00d03fe007c01281a9091611fc4428883040e21cc2f681af08ae21f2005c883104a002c0c9c2fb10f905de43a808d84da219c20b810303f1022612d80cf04da0a0a043c483032500be21e8880801b07fc01380130032007c4378211041e080c442887510e605ec43e800d142e110443588250e5a00bc40e8481017100be0698458801b21bc108888506be21ec1b1887905520d94440801902f621f41048871040621cc1078875011a022404380c7004e004c00f872d04fe21a4206811b0afa160c2e38307095607ac4368169001a00bc0bb882482f70844442835905590116022804702f6219a05fc2fb1105015e05f80b080230d8c10d844100220e9402b888285c30b9443c42a7818629d2116c21b12b50836000820b822a2092102c1bb035e124a057c1ff040e110443940ab815602bc0fc402d805a20920dcc34d10f20d440dc4201815a02a40fcc86b000220920e4c2070391002643380f9001107b6089886a83cf10641d941d5869e0d441a5887911020e2c43d41c989e208c20d5c99310ed05ae02883a5014228240ff8223043221c4437887302da065c054859b0b720bec4bb887d095e07e443d400b874a05ac43881ff093617b443c800b030f0bb4412400b835e002c18c416b84020834439888501860d6430240f9805a219a005c1af11f6220c0058035075629dc37540c9817e268205cc2e910f102c6087886a80ab0bc443b405385ce220a016c001020221aa000c98f10ee00040e488788007188443640018002000c4be8872800702e402a8883074a0004001802d110a263c27880b100a62a02058c88310ee0d540584053800206ac436805310ea081405c804b055e21c40ee816b045a1674105402d844a0e82001c867150200040298875035e000c439400180aa220c05c886f019203e443f898f03ce21e40ea890f0c3621c400b802d10da0eac0b684b7079a065443385930b1a061c0ee800110e5079e4c7887703930154170888281f30154441898f05e621da064c98f110a032402a888310de261c43683ab14da166c2fc849e819321dc02a888309da13bc43e82f310fe114447e82a680ab032443c805501f221d2064c371019206e623c888481932a040648875037621cc0dc88670007000c083887e837302e4480886d1502032443a8a890b2a169c0dd887303da21f41aa8401132903e626c886f03922a0202ac1b9110a014c437805506b203e443e405381720ee402981b31106079c259887887c712b443e43b98772220c23f847b10f206e444243b9806e21dc0f382a785c221e20f3c04b01720e9411180a106aa21f44c7817985de21da064c2a700a900064c78a7910ee220c00088750536) (ReplayFast.packedGroup 6 0x8a40008825060212bc26282e310ee005443681f503ba1ad200ac041031d0046027801110fa251c43d8029002a21e2014c01110fa013c1aa80a1074a11fc4414015802221f40278003060200544408357055e028443883a5015a2214257802906ae000441283c1070d00a61d280ad110621c410084ed09fe08bc260886d035a191200ac01110fa000c000882500160bb40568885002a081c154834700c6080400088250086002c2b885bd0c0e0b54433808f00510056064814b0775004602280108007000c43e8873008a0052001c873002a000c4418001104a140c1aa80a8802b000c4418001104a21e402380150a060124058405f870a029c484405d85c621da029c32307090126000882505d60e1c228887e802b005443c404790f2000c4418001104a027c029804904a2011a024c00300022094058809f013a026c14d887500922214006887d12e60f52029c09f013a026c4418001104a06dc0d8886d10de01244428a6d0b361704174887d12e60d4c440887b0c0e286c04488668093000441280ad008f0ba443e40458002209417c887f08aa002c5374015801a21f2008c879001b000424a4003800600044128051005d000e0068885074a126c000800310de124c00a8619014221c402f821900c2065443a85950002209417b82fd10ee21fc31981d514322202001c011000621e2008c001104a085c1d28010802b0e940008825013e0bb443c80118bda064a006c3a500022094006821b10fa02841b180b88007061c000c0f90092220c00a8885002221cc00080bd10fa0e94025800b091621bc10180030b4e16540cb816702d221b401a802b055605e2001c015110a004443980491106122c4378203000202f443e84f501a5000600a8885002221cc1b1805d0092220c1d2800110d6012c05081ff044a0884113886f10e221d40b681970b2a169c2d28002802b011443e80491106005406a8878808b005443c804900a5005602e80491106005404b835510fa0fd40bc40158092220c1d2804710de005443980bb0c09005602e804710de0054000886b010622040228875027e021443e834500d5021602e832080d7012444184f10452135402e887d0a161924323832c808b012444184f10452135402e83a5000221ac11182b7035221f4285813d008a0d1403540838092220c2788229074a135402e800110d6012c1a881410ab621d411180a1035202f4022887d0a1601ae324832c808f012444183a5015e00044358047011604fc09d887510d2104c23440478092220c1d280af00d621cc10084f101a6011c0248883074a012c00585a70b4616544d4819714da21ec0b3886d056600d4015406b8092220c1d280af009602ec30c844110e2086443a81950b2e16d4148405d8092220c1d2800110d6012c043887301760174055887d001a221404183550bda086411b838710ea156c440844900d5020e0438873036a21b40d7886f0092220c1d2804b00ba02ac43e800d110a29b42cb85b501060214067844104320a4443a40cf90f2021c43981b510da06bc437804911060e94025805d015621f4006888514da166c2e0800b06a60d5c43d88811436181c1db801e80bb021c43981af10de0124441804b019e05ec108887d110a004402e40cf8092220c1d2808710e6012c0678885001a004402e887c819f012444183a5010e21cc0678441067a06bc4378047036a21b4000886b14da16540a28571028222041ab833f06c221f4170887e828b1354031887b06b6124a067c08710e606bc437800110d607fc10d8219042a221443a8871027e11dc0ea806a810f033c43e80bd0c3601244418087110a0e9402580cf10fa02f407c8355014221b40a2819f10dd0516024888309e207fc100800110d605a40cb85910b2a07742d388711556087c43a40878092220c1d2804b019e21f405e80f906aa02841148225037e033c04340f9819e21f443c8049110603564bc8490819f000443583d10002012444180cf00b9034e100823080bb0b9c43c404981f2126c06883b7009221f44c880ad10da221402e887f079a0c844bc8879036621dc152886e80bb00040f6404981a20004435881d0092050409f813b110221d443483d707b221e402e887b06ba099c186827d14c1012602484b081a3002c07b40498002012443c80cf90d6002c07b83cd00d7044c43f4049800221ac02e887b00160b7443b804b006e01ac1a0804901562074172887f124203dc43683cf07860c940be88708193052c0a68500818f0be443f40ad815a220c1b380c7141a02f40588824818f21cc1ac80c710fe033c06880a100d221c4064847b10dd0346025804d0a0d032643f81950406080406440cf840207fc110822510e221bc0ca80c98b2a169c11581dd10da264410540c789fa0d641c3887308921144440886b0372050423d886f0402143c087887103962092056c88309fa0d6406182a7104a02a61c3811510fe114405840a7870a106c1c3408f84da1092044c00b132d017e412802f104a0804439821b110a086443a84550016100407b402f85da21e200fc0f710cd0036061822c800f26ac00382d480170034412800110d6002c1e8400d88aa002e006800b110a0894437822110e2086c4398201044e21d404f80cf10d2034c068881d0902072443c400b801a007c4398215042e21c4437800b0b26)) (q (ReplayFast.packedGroup 6 0x31a045c0030115024e00180b8810b000c042408d8006092203fc00306090106001804080f3000c4a34075800604aa034c00300fd017e00181a280a3000c08f404f80061cb2026c003014d012e00180a08057000c015403f80060e5a010c41d109627a4010401d862209ca00dc53513d100660018466801f01c406a400b858e01a2001c05102360064007801b0006100c22580e71059000e028803f009a012c00c800f000603bc005401b80a200740078019007e006c03580e300f1006e08d853d0036013c0258545038218fa00ec0510236006400785dd0806039c416800f00a2046c00c840301ce00fc00e815b08a218f4167810c80a3046c13c854902360274049801d0032003c02f84a7070e090c45e80e7059e014202fc11b0be2109c07c8242803701d400d8653023628fc45e800f0032039c45d809d012603fc1c380508037046c497853d01d6023402f801a811b046c2f8808d048501d603a83b7007e046c00c800f048603ac2ee81210a4e056c071882a80a3043407e805080eb0edc026804b0032003c12180e700be18f4416800308a2044202fc11b007e003c03a841d02b6253406688ad13f1006e08d88bb0bba003c00c80e70a660274049801b0c7a043407b810501e2017c0c84121807e046c2a7892f0c2218fa07bc09308a2058203cc04d0096000a028c051009a012c42a807901ee22e208dc657007e013c026829304dd0236213808c822322ec086c051009620bc452889d05c620ca085c9e901210416007801b031d03fe2f8842704f2090c2c380f9811a18fa07bc2f1107d03c64e2803e81df056c071402980f600a2046c051009e013404689d881d7100c45e8242807f197c328804f009a023413a824c807700fc01d40b18162218415088de81632a2c058885c81ab074c31640d3866e29f419840d1894628e2067c92d13b5032626b8a2a818f06240c5802a81830e4c07540bf81b20e6205dc3790a1902e6060898c81630b9c1d440af8a6a0c2202ac41b00a900b629f802c815b14fc16840ab87260dfa054c04b03c1029e21088168147096415c409985560ad41d9408f807a05ca046c527151d022e07080df06090226217861c810f133c1c64085883a266c4e7408389a20e3203ec41d124901ae20e839e80d3107c1d7400d84ae0a4c00686a280c7100c2a74061830a17bc2d5860308d901761fb80db088a14644e3405787de10a449840558a3a2422029c4cb03a607ea024c4cd11d5011e267818b03c501161c98395034d010e26782410a19010627084de805f0b24470402d88c20b5c247402989a207f200fc36b14550056013801701c50046008888d02162102008c0fd020620ca006c5330a7a29dc4978a5f04e611d4090831080170cd418e4009823a0a1c0f78130800f08ec151400589a201f2001c143020e045408640018012000c000882500ae03440028879079a21fc000882505f221f4068800510f20f3443f8001104a000c060811110d50016439800510de03441db800711020f2401440078406000c1a680070282046a003c0030146001a002c003000220940028879021e046a002c00b01ea09ac068881d07a600b2001c00b001a21e4001800506c222040a58867002203da002c011000a21f400688790002209417881aa8023000c002887d001a21e400088250022219c0a58881078a031a008c00510fa003443c8001104a0f340634003800a21f4000882500aa003443c82ab002a21c4034800510fa003443c80510006004450480a105b621d411080f080230004412804300060804008886f0406003443c835b10f60d84440856f0b46001443e83631402221200ac015000600444378203040211da002c015001a21e40288003002221bc101820106aa001405683a5014208844388477000a003443c805106aa02b41d280a1044e007a002c00510f62214006887906aa0144017801f141221c4257801110de05b4001820304ee0652017c00510f6018c00a8003002221bc10182010331007e43a83550292053409f8867110221ac1eb844d0875001600f8875001a21e448a801500060804008886f04060edc0028867079a00a643f80010415007e006887905660d5400a805100022094001801110de0804504887111ee00a4287887705ea21fc1e6838b10ce052c44040158002209400a8105002a219c19e800d10f20144000882503aa221400f888106860d2443e887b128e03fc272898510d5007e0ea8885002a219c00688790006080400084530119005600688790002209400580f7079a0f5c43f888106860d4443e888505fa02b2006c00b001a022c00a400d805e003443e8001104a000c008886f04060bb4056888505c621dc4ab859b0b72007c0f2887b06a60c3c02984ab12f5007e00583b701de007a017c00b002b00244cb802f068e0d3443d8015110100be001801110de080c1008006802b003443e83570002209417183c108e20e0a008c001104a004443e80b908fe004443e8001017e2092008c011043a21c41128885000608040008825002a220c278802f10da08bc25584af10f60c3c020402f802a00bc441404185ee21da017c16f000220940088099009e002c17b8877008200ac155802e802b005423f8878802b0044112821d013e000c000882508ea067c0d2801510f60174014c05302b20c3a00ac88510e2) (ReplayFast.packedGroup 6 0xf9c36a86ef0dd200ec01ec6e5085606ac26b839d0dd900ee37786e906de1024254836d031a1adc0c288d107020c84030884f0bd22932007c53d0a921284007853d0bba100c1f38003007600f418f800d0da61b2c363838f081e1b4201ec00f0a7a17740018403147e003436386c90256176201dc53d0a92126c2ee840307ce000c00686c7024204ea00cc36f085e02240fb813e801f14f4523800f0006003400c86cc801f270c007803b00061b34369853d157a000c12b854b007a0984364803306de1b440858088807b18ac2f586c906de1a9201dc53d0a96007200cc6c70da60b0c2e9849d0017170c2f4800a801f14f45238003001a003c00c86cd024201743634019801a152c001812100061b4c36686c906de015c365400f801a000c074400982e20e02002c0051092040c45540058202043c41d40038006019c54b81a48007000c00789cb14a22b341ba84cf047e00643e08009066600143ce879307f2098413184b48013000c0078a511396095c1ba823f159a011c2a081a1142a128c0d48051037e05940f4800913a1006612b823f099e03544e981d300e20064020400f80061a6c12a8acd0f860dd400787c100761a5c14b84d7083a117424e82c50f2601ec268805f067500ee34d825500062b341ba800f0f8211743e187b709ae268c162879d01061e4a007c25713a600640c0823d001d00d624e8142806712740d3401988ca047400c809d00ee014a017c28d0526273c1cd40038d36000a014c717062500960848446803f1084070803b06f5004e264809706160dcc069400b87f20dbc0cd400384aa000c3ce82c30f620fe43454003802600940058a350726150c29a81a1014e128c05680030065002e012801300161f040558a3507fa10643e184d708ba0e4c29a80a701c60b143c980a30069002e00984190a6a27a43e18025002602ac1c983fd0a6a068403a845f00160b5c411849d0f26135400f40258a8200940d087a7002600a43e0803f09461ec4219839111e61e4c05d8045006608fc0c8803d005d00fe29b87c309ae187c21987b080531e9c29b81a10a82117c3d8862908660e4440785db0c3e0a3c26a826f0052126201ac00b00d20b2407083b4802715040d08013006a128c08880ad0d2e285414b80fd01e60314047808d035202f407c80a8806b00d43e180a5011500d600981a10a6a0e4c01f84a30222095c34b8a15052e03cc047808d026a00d40d4403f80261edc3e1849d06de095c0a680c90f81004e065803f081205142518013084210dc05a816302d62322009c0450a8200940d0816d00260ebc05389d100560aac1de40cb8f3a17643d3403f8f86051401f808b82e61e7201fc7c3093a10240a28541004a06840768013007e0ebc1d880a70116038a053c25b0196029a045c1a3011601a40a082ab12c628aa076c41f08420e040a0816302d6231a009c01301da14bc4e84131922e18a413285bb0baa04c20d5c36f0886185427b41a989460a620d3c36f04950506471814110290696351866081af056c34a40a7834227d2050c185033901862f780611062035c15e885b108901460d080ad014e01440d2809c806702840e080a70066079a0aec9b91562057414a804b06ee138c16f401d852600720d2c0f313e9066e52682fe8037106400d4025804a09640cd89d08347002c034419d8c5219a44a8419988460cbc2fb417781d6132450384bd039e05da0cbc25f01390656251804280eb117c03a40d1898e03420c9c293156100561fe80148183118c060418f876e077a005c3950015061e14686a08183097406040898a6e02220bec53502f9060607581f282fb132c4f7417b82b61074529417987e21a62096c12d07b505de185804a82e7127409d406585960e04052840b00c9010602084be82d705ac340416d87622754293841080cb01940b688d882e322a419c416d82da1f9c15f82c30fa105b616082c30f8d05ae0a987b682d314e433d416785761054013831282c30fe436e4159862e0c6c44d414d88be02ba0a5c3fb0dd1052626284d2817302e408a8107108d010e02189b8818f132c2d44079870a0d6403c809b018d019647187d50fda019440a40439452010a08dc4510161025604a81608163046c058413f86de04fa0a3c3f30dbd05161fd83f30fe9050e161855514ad05061b487d4827f228427d413d8586236c1f5413b8aca17cc161846b0a2a288a09aca0500fe01d2098c46b0a2a0e8a096c12d07b904ae146867080c30a2c030400984be0022090c28b0d5d01ce0ad841d00e605d2060c19d03a20602023c077008d005651a80150181047e268893682370f1c24b885105de2162000c0e50001044627182d90925043611d894c812726e41d2849b008708e402180931561042e0e989c8820b0e4c1f240ff898e137428240fd852e012a07cc5530a19022e210852b01160ec200ec257003a0a0a060c0ab018103b61be83b081830b3406040c58a560f4c0b8402985a603b41df400586f200a400280c5106d03de0ae8245054503c603b82cc8177133405d40ef872628d41fe87e8810b01ec211813480d7056c518808500d503ae27384e90095039e04385350842042a066c245046a012a063c019098902e643281031181029e0e08999037d02860e083df037d01162958044811f06fc22081c08007000c047409d8006))) (q (q (ReplayFast.packedGroup 6 0xc01c832b013203d4082895902320b7c0a0801080130e4c0048a6901be005c00f8003004600c40158943146206f40974031872629a406f82ab0a7e0f82011c28500560aac1f085290e31002604383ad07fa005c2108535135e008c268808501ba0022011c0df0a960e4c00b801f0006008c32d802a80470eb400b8393003e037c00180230a7e01fc16b8166801301ec0048836802f152c00b81290061009e01d800e802f0e4c1bd803f05620aac00b8027007a11bc51a8003090e14d40b48105015e09f421c809f006a26cc5324043931e24340598138807f108429a8909072600e401e842107fe00ec210803d07260dec166812503ea09fc14e403d88420ffc007403b84760112015c02b009e0e2201cc0f106f500de14687e4806b026c03f896c80670624060402d80061ae2014c0030d85008606a81b700a5005600186fa800f001c02240138df606143c140018002000c0098a450f01004e52280030f06000402280130f0e008400a80330df600b40178153051a1894014403388be000c0c2828b007e15ac2a887650bd216c40148109022609a400e82530a26075c057842f0ee100b600780030cb608ec06a8071005900560188091002900c60228007001d00a600183fb13b61dea010c14f00061e0c00987870cb6003c000802102ae00a437d80910516117c0bb805707f608ca014c0030cb600b43c2802904c200ca014c5650c0200a2016c0eb050100a600780450476117426b8405038e292c16280568043053c001878300261e1c022865b001e0004017891b012a036414685650ad6154430085e90b1605e409181270ee2045c0368015047603543c284eb080a00b40e38287032e07d200ac003005e036437d849d0039004e00180450f06003c00080430df60a2c01f85510eca162c4e2814f064e039c00a80d9005d000601e81d90006196c01e81d9001e011407b80210006004c309890d146a00dc05f8039000200d441082c30f05000601e81d9001e011407b8613146a00e41fc80210062000405f890d006e186c017800300ae0afc0378821113e1bec00389b3047607d4063845104f6056429f8028802700f40ec800f008a03dc010800300260144003823b038607140b7819f031614fc025843505b203bc09682cb0235004e01e81d9001e011407b80210006004c003823b00aa23b40e1819f0096017c21a82d901de0f2c058897f01e9004e01d841b03b2000c02487870f06033421a801301de1dec3c283e90071012607b829d03860714111816f0096017c18182d9016100d620d8003131201241fc87850f0e00d43c1405180061bec017808100ae01bc0008051146a041c08a8943104d015e001875a80a3000c0008a3507fa250c4148103110d000605f8000808b000c362403d80422914017803d0006036436280450f06000c1468771031e011c37d80510f0e091c06880bb0eb61e143b889750ef50146146849d0141011e1468003136606540be828f0f0e13e43c2404580062914010802f051a1dc42ec87648077091c05d402f800619e2010c0210076003a010c021083a273c4a6806b02b628c410c8045153e012c22080b7027201cc21e83c5005e02c2022c9cf129a086451880210186012a010c41d0006026c04f809700420d4c1ac835700be0ddc1aa803d139e01ac023810d02f6121c08e827f00a2152402285210a5605242ac404580be0f94203838d008a079c070807909a5014601e89cf012e027c04d802100be011c086817b06b209fc1bb8353083a14940a489bc808f000c52286c4807b29140074021948a003c04b807d153e0f9c1b08435080e14d41c68021007a043402280b10062184c0ba404582b610741d683a702ea04cc0cc817e807b056c4a6807d007a016c0f880b1075a05d2010c94d048e0084375403b8a92153c031803a807b0a8c14f8219049d00ee29c853f080d00e60018764805f0eb40af40158cf21bec194875a801f000c3a7400d8f02000e00780030d9e003c001800d0dd5003e00182550d361ef2001c00f0006192c00a401b838e135c3184015802a000c00786d5007200bc06b801b0dba036c04986b7030a0634072881f0b3e126c26385590d2a113c07f401b8126006a017c039002a000c00786d502ba00e400a8003001e1b5400d86dd01b61adc01780a08037006c2cf4039802a000c00786d5007600e404986e90d6e00fc36e40398072000c00786d5002a26e40a7803b0dd21b741fb86e5019e202201cc03b0006003c35b80390db900ee001800f0daa005401d80930dd21adc01e80d902a6061c03783270dad00ee001800f0daa00540c980150006003c35b803b007b039c339403b81b2007614580a0802b00ec001800f0daa011401e806b0ce60a3400a86dd05860db4098401580d6007408f8014807b003c00186d5008a0db400780030dd21bbc0a5803c808b003c001803b0daa063435b81850516011436e80db00ba1ba403580e502c22252022c003001e00ec36a804500d6011c51a80ab00b2038c1b684a901e602e2023c6b7031a0db40c284a9028e234a022c00f00061adc0c2818d0076003c001836d0952052c469403b87ce000c007803b0dba036c1b682c30dca28b434580418bae0984138403b801e000c36a803b07fa007201dc00f0076102a01fc1850516017200ec541003900ee007800306da) (ReplayFast.packedGroup 3 0x126c00683fb06de00dc01780090516098400a824b004e1e140198a7f0042074c22f84cb031601ec261804d00c900262238931145627840aa8151021210c4103801d127d0016001804500021e0c251878709360f9c0088005001a10241b78037005e002400a828b004a0282002c04500220ff400b8005005e007c06c8012803f0114001800f03be011a009c00100061e0c24d8013033900160078001000604344a6815b01f6004c0dd81b70009005e022800f05160a3400a810d005d00461f3800300021e0c24d87650586218c020813b0f0500262a5800f002e1084004853f026e01c403d8393003e0dec0218a350a96)) (q (ReplayFast.packedGroup 2 0x42528005000600045208403000e036c51f849b0d7a0fb436085d5027a09843144009800212940164007894a1aea002c0010936000c007804509461e0c3c380050012005c035802f01b2004c0138007029e067431581830b12049c03680c703ea006c3c24009800a000c02280010f06128c3c386590caa) (ReplayFast.packedGroup 1 0x28009000e29041f380010936000c00686bf125600a4360800b0d76152c00c86bc801b2a5c002400b8ba60b0c0054007800a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17111 : (runProg 6 (evenMask 217) (s17111,get4 s17111 0) p17111).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h12 h26 h28 h36 h46 h54 h63 h64 h76 h79 h93 h94 h100 h109 h114 h115 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u27 := (R u28 (R u26 (R u12 Z1397 12) 26) 28)
  have u32 := (R u28 (R u26 (R u12 Z1406 12) 26) 28)
  have u20 := (R u28 (R u26 (R u12 Z1408 12) 26) 28)
  have u60 := (R u28 (R u26 (R u12 Z1410 12) 26) 28)
  have u29 := (R u93 Z1447 93)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s17111 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5821 u60 60) u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u7 Z1132 7),Z2274,Z3806⟩,⟨⟨Z297,Z6898,Z297,Z297⟩,(R (R (R u93 Z1495 93) u94 94) u125 125),(R u115 Z2651 115),(R (R Z4989 u32 32) u60 60)⟩,⟨(R u28 (R u12 Z552 12) 28),Z1871,Z2920,(R Z5238 u32 32)⟩,⟨Z859,(R Z2077 u100 100),Z3447,(R (R Z5492 u27 27) u60 60)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z6138,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u71 Z1171 71),(R u126 Z2393 126),Z3868⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z7149,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,(R (R Z1656 u94 94) u128 128),(R u115 Z2697 115),(R Z5043 u114 114)⟩,⟨Z652,(R (R Z1949 u46 46) u54 54),(R u121 Z2952 121),Z5270⟩,⟨(R u115 Z952 115),(R (R Z2159 u46 46) u58 58),Z3531,(R Z5618 u32 32)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6759,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1223,Z2472,(R (R Z4138 u20 20) u32 32)⟩,⟨⟨(R u71 Z369 71),Z7288,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u36 Z1724 36),(R Z2769 u125 125),(R (R (R Z5096 u20 20) u27 27) u114 114)⟩,⟨(R u7 Z714 7),(R u7 Z1984 7),(R u121 (R u115 Z3059 115) 121),(R Z5308 u60 60)⟩,⟨(R Z1020 u92 92),Z2217,Z3651,(R (R Z5648 u32 32) u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6876,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u28 (R u26 Z1299 26) 28),(R u121 (R u115 Z2547 115) 121),(R (R Z4464 u32 32) u60 60)⟩,⟨⟨Z484,Z7827,Z484,Z484⟩,(R u36 Z1821 36),Z2855,(R (R (R Z5166 u20 20) u109 109) u114 114)⟩,⟨(R (R Z806 u76 76) u79 79),(R u71 Z2021 71),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z5469 u27 27)⟩,⟨Z1081,Z2239,Z3737,(R Z5772 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5832 u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1141 7),(R (R Z2293 u76 76) u100 100),Z3825⟩,⟨⟨(R u7 Z312 7),Z6955,(R u7 Z312 7),(R u7 Z312 7)⟩,(R (R u93 Z1499 93) u125 125),(R u115 Z2657 115),(R Z5015 u114 114)⟩,⟨(R u28 (R u12 Z558 12) 28),Z1898,(R Z2928 u128 128),(R Z5243 u32 32)⟩,⟨Z891,(R Z2082 u100 100),Z3456,(R Z5598 u32 32)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6727,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1182,Z2402,Z3876⟩,⟨⟨(R u7 Z340 7),Z7164,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u1 Z1672 1),(R (R Z2718 u100 100) u114 114),(R Z5052 u60 60)⟩,⟨Z679,Z1959,(R u121 Z2957 121),(R Z5283 u60 60)⟩,⟨Z964,Z2166,Z3550,(R (R Z5625 u32 32) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6779,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1227,Z2485,(R Z4179 u20 20)⟩,⟨⟨(R u1 Z398 1),Z7483,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1756,(R u126 Z2806 126),(R (R Z5118 u20 20) u32 32)⟩,⟨(R u7 Z722 7),(R u7 Z1992 7),(R (R Z3119 u92 92) u128 128),(R (R (R Z5437 u27 27) u32 32) u114 114)⟩,⟨(R Z1044 u29 29),Z2222,Z3674,(R Z5717 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6885,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R (R u26 Z1313 26) u58 58),Z2576,(R (R Z4642 u60 60) u109 109)⟩,⟨(R Z491 u90 90),(R u36 Z1825 36),(R u115 Z2864 115),(R (R Z5176 u20 20) u60 60)⟩,⟨(R u1 Z814 1),(R u36 Z2041 36),Z3326,(R Z5474 u27 27)⟩,⟨(R Z1102 u54 54),Z2243,Z3759,Z5783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5841 u60 60) u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u7 Z1148 7),(R (R Z2316 u46 46) u61 61),Z3829⟩,⟨⟨(R u71 Z318 71),Z7087,(R u71 Z318 71),(R u71 Z318 71)⟩,(R (R (R Z1574 u27 27) u29 29) u32 32),(R u115 Z2661 115),(R Z5027 u60 60)⟩,⟨(R u12 Z564 12),(R Z1921 u109 109),(R u57 Z2940 57),Z5259⟩,⟨(R (R Z915 u90 90) u114 114),(R u57 Z2095 57),Z3498,(R Z5604 u32 32)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6741,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1207 u20 20) u32 32),(R u63 Z2409 63),Z3880⟩,⟨⟨(R u7 Z344 7),Z7211,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u65 Z1695 65),(R (R Z2740 u54 54) u61 61),(R (R Z5065 u20 20) u109 109)⟩,⟨(R Z699 u94 94),Z1971,(R (R u121 Z2964 121) u125 125),(R Z5289 u109 109)⟩,⟨Z1003,Z2185,Z3570,(R (R (R Z5630 u32 32) u60 60) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6856,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1233,Z2498,(R (R Z4318 u27 27) u32 32)⟩,⟨⟨(R u65 Z427 65),Z7559,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R Z1764 u100 100) u114 114),(R u126 Z2818 126),(R (R Z5123 u20 20) u32 32)⟩,⟨(R u12 Z765 12),(R u7 Z1997 7),(R (R u62 (R (R (R (R Z3194 u46 46) u54 54) u58 58) u61 61) 62) u64 64),(R Z5454 u27 27)⟩,⟨(R u93 Z1054 93),Z2226,Z3707,(R (R Z5741 u60 60) u114 114)⟩⟩,⟨⟨⟨Z287,Z6889,Z287,Z287⟩,(R Z1389 u92 92),(R (R Z2586 u54 54) u58 58),(R (R Z4908 u20 20) u32 32)⟩,⟨(R Z519 u27 27),(R u36 Z1831 36),Z2885,(R (R Z5209 u27 27) u32 32)⟩,⟨(R u65 Z843 65),Z2054,Z3385,(R (R Z5479 u27 27) u60 60)⟩,⟨Z1118,(R u12 Z2249 12),Z3778,(R Z5792 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5858 u60 60) u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1163 71),(R u126 Z2386 126),Z3835⟩,⟨⟨(R u71 Z325 71),Z7145,(R u71 Z325 71),(R u71 Z325 71)⟩,(R (R Z1604 u79 79) u127 127),(R u115 Z2665 115),(R (R Z5034 u60 60) u109 109)⟩,⟨(R Z620 u29 29),Z1928,(R u57 Z2947 57),Z5264⟩,⟨(R (R (R Z942 u20 20) u27 27) u51 51),(R u121 Z2123 121),Z3505,(R Z5613 u32 32)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6749,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1217,(R (R (R Z2451 u79 79) u109 109) u127 127),Z3884⟩,⟨⟨(R u71 Z365 71),Z7273,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u65 Z1704 65),Z2761,(R (R (R Z5089 u20 20) u27 27) u32 32)⟩,⟨(R Z704 u94 94),Z1975,(R u121 (R u115 Z3046 115) 121),Z5295⟩,⟨Z1012,Z2198,Z3613,(R (R Z5639 u32 32) u114 114)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z6864,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u121 Z1276 121),(R Z2505 u128 128),(R (R Z4363 u27 27) u60 60)⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z7808,(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,(R u115 Z1808 115),(R u63 Z2840 63),(R Z5148 u20 20)⟩,⟨Z799,(R u71 Z2013 71),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z5460 u27 27)⟩,⟨Z1072,Z2234,Z3713,Z5757⟩⟩,⟨⟨⟨Z291,Z6894,Z291,Z291⟩,Z1393,(R u115 Z2645 115),(R (R Z4964 u27 27) u60 60)⟩,⟨(R Z543 u76 76),(R u36 Z1836 36),(R (R Z2900 u54 54) u64 64),(R Z5218 u27 27)⟩,⟨(R u65 Z851 65),Z2070,Z3427,(R (R Z5485 u27 27) u109 109)⟩,⟨(R Z1126 u94 94),(R u36 (R u12 Z2257 12) 36),Z3800,(R Z5804 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5824 u109 109) u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u7 Z1135 7),Z2280,Z3808⟩,⟨⟨(R u7 Z304 7),Z6899,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R (R u93 Z1496 93) u94 94) u125 125),(R u115 Z2652 115),(R Z5010 u60 60)⟩,⟨(R u28 (R u12 Z554 12) 28),Z1879,Z2923,(R (R Z5239 u32 32) u109 109)⟩,⟨Z864,(R Z2078 u100 100),Z3449,(R (R (R Z5497 u27 27) u60 60) u114 114)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z6706,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u71 Z1172 71),(R u126 Z2394 126),Z3873⟩,⟨⟨Z334,Z7151,Z334,Z334⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),(R u115 Z2699 115),(R Z5044 u114 114)⟩,⟨(R Z675 u46 46),Z1951,(R u121 Z2953 121),(R Z5275 u60 60)⟩,⟨Z954,(R (R Z2161 u46 46) u58 58),Z3545,(R Z5621 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6760,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1224,(R (R Z2475 u46 46) u64 64),(R Z4162 u20 20)⟩,⟨⟨(R u71 Z370 71),Z7316,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u36 Z1726 36),(R Z2770 u125 125),(R (R Z5099 u20 20) u27 27)⟩,⟨(R u7 Z716 7),(R u7 Z1986 7),(R u121 Z3060 121),(R Z5310 u60 60)⟩,⟨(R Z1021 u92 92),Z2219,Z3653,(R (R Z5650 u32 32) u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6878,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u28 (R u26 Z1300 26) 28),(R u121 (R u115 Z2548 115) 121),(R Z4582 u60 60)⟩,⟨(R (R Z487 u76 76) u90 90),(R u36 Z1822 36),(R u115 Z2857 115),(R (R Z5168 u20 20) u109 109)⟩,⟨(R (R Z807 u76 76) u79 79),(R u71 Z2022 71),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z5470 u27 27)⟩,⟨Z1082,Z2240,Z3738,(R Z5775 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5833 u60 60) u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1143 7),(R (R Z2294 u76 76) u100 100),Z3826⟩,⟨⟨(R u7 Z315 7),Z7038,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u62 (R u26 Z1518 26) 62),(R u115 Z2658 115),Z5017⟩,⟨(R u28 (R u12 Z560 12) 28),Z1900,(R Z2929 u128 128),(R Z5244 u32 32)⟩,⟨Z902,Z2083,Z3458,(R Z5599 u32 32)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6731,(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R Z1203 u20 20) u32 32),(R u63 Z2404 63),Z3877⟩,⟨⟨(R u7 Z341 7),Z7188,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u65 Z1689 65),Z2719,(R Z5054 u60 60)⟩,⟨Z680,Z1962,(R u121 Z2961 121),(R Z5285 u109 109)⟩,⟨Z999,Z2171,Z3564,(R (R (R Z5626 u32 32) u109 109) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6788,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1228,Z2487,(R (R Z4184 u20 20) u60 60)⟩,⟨⟨(R u65 Z415 65),Z7553,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1759 u100 100) u114 114),(R u126 Z2807 126),(R (R (R Z5119 u20 20) u32 32) u109 109)⟩,⟨(R u7 Z723 7),(R u7 Z1993 7),(R (R Z3120 u92 92) u128 128),(R (R Z5439 u27 27) u32 32)⟩,⟨Z1046,Z2223,Z3675,(R Z5719 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6886,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1381,(R (R Z2581 u54 54) u58 58),(R Z4666 u60 60)⟩,⟨(R (R Z492 u76 76) u90 90),(R u36 Z1827 36),(R Z2875 u127 127),(R (R (R Z5181 u20 20) u60 60) u114 114)⟩,⟨(R u1 Z817 1),(R u36 Z2042 36),Z3331,(R (R Z5475 u27 27) u114 114)⟩,⟨Z1103,(R u36 Z2244 36),Z3762,(R Z5784 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5848 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1149 7),(R (R Z2318 u46 46) u61 61),Z3830⟩,⟨⟨(R u71 Z319 71),Z7088,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u93 Z1580 93),(R u115 Z2662 115),(R (R Z5030 u109 109) u114 114)⟩,⟨(R u28 (R u12 Z565 12) 28),(R Z1922 u109 109),(R u57 Z2941 57),(R Z5260 u109 109)⟩,⟨(R (R Z916 u90 90) u114 114),(R u121 Z2112 121),Z3500,(R (R Z5606 u32 32) u60 60)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6743,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1212,(R u63 Z2413 63),Z3881⟩,⟨⟨(R u71 Z361 71),Z7265,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u65 Z1698 65),(R (R Z2741 u54 54) u61 61),(R Z5066 u20 20)⟩,⟨(R Z701 u94 94),Z1972,(R u126 (R u121 Z2992 121) 126),(R (R Z5290 u60 60) u109 109)⟩,⟨Z1006,Z2187,Z3609,(R (R Z5632 u32 32) u114 114)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z6858,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1235,(R Z2501 u128 128),(R Z4334 u27 27)⟩,⟨⟨(R u65 Z428 65),Z7562,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1765,(R Z2821 u114 114),(R (R Z5124 u20 20) u32 32)⟩,⟨(R u12 Z771 12),(R u71 Z2007 71),(R u126 Z3204 126),(R Z5455 u27 27)⟩,⟨(R u93 Z1058 93),Z2230,Z3708,(R Z5748 u60 60)⟩⟩,⟨⟨⟨Z288,Z6890,Z288,Z288⟩,(R Z1390 u92 92),(R u115 Z2642 115),(R (R Z4919 u20 20) u60 60)⟩,⟨Z535,(R u36 Z1832 36),Z2888,(R Z5212 u27 27)⟩,⟨(R u65 Z845 65),Z2058,Z3386,(R (R Z5481 u27 27) u109 109)⟩,⟨Z1121,(R u36 (R u12 Z2251 12) 36),Z3780,(R (R Z5794 u60 60) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5860 u60 60) u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1165 71),(R u126 Z2388 126),Z3854⟩,⟨⟨(R u71 Z326 71),Z7146,(R u71 Z326 71),(R u71 Z326 71)⟩,Z1640,Z2666,(R Z5036 u114 114)⟩,⟨(R Z625 u29 29),Z1931,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5266 u60 60)⟩,⟨Z945,(R u121 Z2125 121),Z3506,(R Z5614 u32 32)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6750,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1219,(R (R Z2452 u79 79) u127 127),Z3885⟩,⟨⟨(R u71 Z366 71),Z7275,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1706,Z2764,(R (R Z5092 u20 20) u27 27)⟩,⟨(R u7 Z707 7),Z1976,(R u121 Z3047 121),(R Z5296 u60 60)⟩,⟨Z1015,Z2207,Z3620,(R (R Z5640 u32 32) u114 114)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z6866,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,(R u121 Z1277 121),(R Z2506 u128 128),(R (R Z4364 u27 27) u60 60)⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z7809,(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,(R Z1813 u100 100),(R Z2848 u51 51),(R Z5153 u20 20)⟩,⟨Z800,(R u71 Z2016 71),(R u63 Z3231 63),(R (R Z5462 u27 27) u60 60)⟩,⟨Z1076,Z2236,Z3719,(R Z5759 u60 60)⟩⟩,⟨⟨⟨Z293,Z6895,Z293,Z293⟩,(R u93 Z1484 93),(R u115 Z2646 115),(R (R Z4983 u32 32) u109 109)⟩,⟨(R (R Z544 u76 76) u79 79),(R u36 Z1837 36),(R (R Z2904 u54 54) u64 64),(R (R Z5220 u27 27) u60 60)⟩,⟨(R u65 Z853 65),Z2071,Z3428,(R (R (R Z5486 u27 27) u60 60) u109 109)⟩,⟨(R Z1127 u94 94),(R u36 (R u12 Z2260 12) 36),Z3801,Z5811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5825 u109 109) u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u7 Z1137 7),(R (R Z2290 u76 76) u100 100),Z3823⟩,⟨⟨(R u7 Z305 7),Z6900,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R (R u93 Z1497 93) u94 94) u125 125),(R u115 Z2655 115),(R Z5013 u109 109)⟩,⟨(R u12 Z555 12),Z1893,(R Z2925 u128 128),(R Z5240 u32 32)⟩,⟨(R u26 Z882 26),(R Z2079 u100 100),Z3451,(R (R Z5504 u27 27) u60 60)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6713,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1174 71),(R Z2396 u109 109),Z3874⟩,⟨⟨(R u7 Z338 7),Z7153,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u1 Z1663 1),(R u115 Z2701 115),(R (R Z5045 u60 60) u114 114)⟩,⟨(R Z677 u46 46),Z1952,(R u121 Z2955 121),(R Z5277 u109 109)⟩,⟨(R u115 Z956 115),(R (R Z2162 u46 46) u58 58),Z3546,(R Z5622 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6761,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1225,(R (R Z2477 u46 46) u64 64),(R Z4176 u20 20)⟩,⟨⟨Z386,Z7462,Z386,Z386⟩,Z1729,(R Z2771 u125 125),(R (R (R Z5100 u20 20) u27 27) u60 60)⟩,⟨(R u7 Z719 7),(R u7 Z1987 7),Z3105,(R (R Z5433 u27 27) u32 32)⟩,⟨(R Z1022 u92 92),Z2220,Z3663,Z5710⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6879,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u28 (R u26 Z1302 26) 28),(R u121 Z2550 121),(R Z4590 u109 109)⟩,⟨(R (R Z489 u76 76) u90 90),(R u36 Z1823 36),(R u115 Z2858 115),(R (R (R Z5170 u20 20) u60 60) u109 109)⟩,⟨(R (R Z809 u76 76) u79 79),(R u71 Z2023 71),Z3321,(R (R Z5471 u27 27) u60 60)⟩,⟨Z1087,Z2241,Z3739,(R Z5776 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5835 u60 60) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u7 Z1145 7),Z2310,Z3827⟩,⟨⟨(R u7 Z316 7),Z7048,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u62 (R u26 Z1519 26) 62),(R u115 Z2659 115),Z5018⟩,⟨(R u28 (R u12 Z562 12) 28),(R Z1919 u109 109),(R Z2930 u128 128),(R (R Z5245 u32 32) u60 60)⟩,⟨(R (R Z912 u90 90) u114 114),(R u57 Z2086 57),Z3489,(R (R Z5600 u32 32) u109 109)⟩⟩,⟨⟨⟨Z35,Z6733,Z35,Z35⟩,(R (R Z1204 u20 20) u32 32),Z2405,Z3878⟩,⟨⟨(R u7 Z342 7),Z7197,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u65 Z1692 65),Z2731,(R (R Z5058 u20 20) u27 27)⟩,⟨Z683,Z1966,(R u121 Z2962 121),(R (R Z5286 u109 109) u114 114)⟩,⟨Z1000,Z2177,Z3566,(R (R Z5628 u32 32) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6789,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1229,Z2489,(R Z4202 u32 32)⟩,⟨⟨(R u65 Z418 65),Z7554,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1761 u100 100) u114 114),(R u126 Z2812 126),(R (R Z5120 u20 20) u32 32)⟩,⟨(R u7 Z725 7),(R u7 Z1995 7),(R Z3121 u92 92),(R (R Z5440 u27 27) u32 32)⟩,⟨(R Z1049 u29 29),Z2224,Z3677,(R (R Z5730 u60 60) u109 109)⟩⟩,⟨⟨⟨Z247,Z6887,Z247,Z247⟩,Z1384,(R (R Z2582 u54 54) u58 58),(R Z4714 u60 60)⟩,⟨Z493,(R u36 Z1828 36),Z2878,(R (R Z5188 u20 20) u60 60)⟩,⟨(R u1 Z823 1),Z2044,Z3335,(R Z5477 u27 27)⟩,⟨Z1105,(R u12 Z2246 12),Z3763,(R Z5786 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5850 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1158 71),(R (R Z2319 u46 46) u61 61),Z3831⟩,⟨⟨(R u71 Z321 71),Z7091,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1584,(R u115 Z2663 115),(R Z5032 u109 109)⟩,⟨(R u28 (R u12 Z566 12) 28),(R Z1923 u109 109),(R u57 Z2945 57),Z5261⟩,⟨(R (R Z938 u20 20) u27 27),(R u121 Z2117 121),Z3501,(R (R Z5609 u32 32) u109 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6744,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1213,Z2432,Z3882⟩,⟨⟨(R u71 Z362 71),Z7266,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u65 Z1700 65),(R (R Z2743 u54 54) u61 61),(R Z5069 u20 20)⟩,⟨(R Z702 u94 94),Z1973,(R u126 (R u121 Z2997 121) 126),(R Z5292 u114 114)⟩,⟨Z1008,Z2188,Z3610,(R Z5634 u32 32)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z6860,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R u57 (R u26 Z1245 26) 57),(R Z2503 u128 128),(R (R Z4361 u27 27) u60 60)⟩,⟨⟨Z436,Z7798,Z436,Z436⟩,(R Z1791 u51 51),Z2825,(R (R (R Z5125 u20 20) u32 32) u60 60)⟩,⟨(R u12 Z776 12),(R u71 Z2010 71),(R u126 Z3205 126),(R (R Z5456 u27 27) u109 109)⟩,⟨(R u93 Z1060 93),Z2232,Z3710,(R Z5750 u60 60)⟩⟩,⟨⟨⟨Z289,Z6892,Z289,Z289⟩,(R Z1391 u92 92),(R u115 Z2643 115),Z4933⟩,⟨(R (R Z540 u76 76) u79 79),(R u36 Z1833 36),Z2897,(R (R Z5214 u27 27) u109 109)⟩,⟨(R u65 Z847 65),Z2059,Z3388,(R (R (R Z5482 u27 27) u109 109) u114 114)⟩,⟨(R Z1123 u94 94),(R u36 Z2253 36),Z3782,(R Z5800 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6030,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1167 71),(R u126 Z2390 126),Z3861⟩,⟨⟨(R u71 Z329 71),Z7147,(R u71 Z329 71),(R u71 Z329 71)⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),(R u36 Z2678 36),Z5038⟩,⟨(R u93 Z631 93),Z1937,(R u121 Z2949 121),Z5268⟩,⟨(R u115 Z947 115),(R Z2131 u109 109),Z3519,(R (R Z5615 u32 32) u60 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6756,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1220,(R (R (R Z2453 u79 79) u109 109) u127 127),Z4082⟩,⟨⟨(R u71 Z367 71),Z7284,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1712,(R Z2766 u125 125),(R (R Z5093 u20 20) u27 27)⟩,⟨(R u7 Z710 7),Z1977,(R u121 Z3048 121),(R Z5299 u114 114)⟩,⟨(R Z1017 u92 92),Z2210,Z3645,(R (R (R Z5641 u32 32) u60 60) u114 114)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z6867,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,(R u121 (R u93 Z1279 93) 121),(R u57 Z2512 57),(R (R Z4446 u32 32) u114 114)⟩,⟨⟨(R u26 Z459 26),Z7810,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u36 Z1819 36),(R u115 Z2852 115),(R (R Z5155 u20 20) u60 60)⟩,⟨Z804,(R u71 Z2018 71),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5465 u27 27) u109 109)⟩,⟨Z1077,Z2237,Z3733,(R Z5764 u109 109)⟩⟩,⟨⟨⟨Z294,Z6896,Z294,Z294⟩,(R u93 Z1485 93),(R u115 Z2647 115),(R (R Z4985 u32 32) u114 114)⟩,⟨(R u28 (R u12 Z549 12) 28),(R u36 Z1838 36),Z2910,(R Z5236 u32 32)⟩,⟨(R u65 Z854 65),Z2072,Z3445,(R (R Z5488 u27 27) u114 114)⟩,⟨(R Z1128 u94 94),Z2269,Z3803,(R Z5812 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5826 u60 60) u109 109) u114 114),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u7 Z1139 7),(R (R Z2292 u76 76) u100 100),Z3824⟩,⟨⟨(R u7 Z309 7),Z6913,(R u7 Z309 7),(R u7 Z309 7)⟩,(R (R (R u93 Z1498 93) u94 94) u125 125),(R u115 Z2656 115),Z5014⟩,⟨(R u28 (R u12 Z556 12) 28),Z1897,(R Z2926 u128 128),(R (R Z5241 u32 32) u114 114)⟩,⟨(R Z887 u20 20),(R Z2081 u100 100),Z3454,(R (R Z5506 u27 27) u60 60)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6714,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1175 71),Z2401,Z3875⟩,⟨⟨(R u7 Z339 7),Z7158,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u1 Z1666 1),Z2710,Z5051⟩,⟨(R Z678 u46 46),Z1955,(R u121 Z2956 121),Z5281⟩,⟨(R u115 Z958 115),Z2164,Z3547,(R (R Z5623 u32 32) u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6762,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1226,(R (R Z2480 u46 46) u64 64),(R Z4177 u20 20)⟩,⟨⟨Z387,Z7479,Z387,Z387⟩,Z1743,(R u126 Z2800 126),(R (R Z5117 u20 20) u32 32)⟩,⟨(R u7 Z720 7),(R u7 Z1990 7),(R Z3118 u128 128),(R (R Z5436 u27 27) u32 32)⟩,⟨Z1023,Z2221,Z3670,(R Z5715 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6884,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u26 Z1305 26),(R u121 Z2551 121),(R Z4614 u60 60)⟩,⟨(R (R Z490 u76 76) u90 90),(R u36 Z1824 36),(R u115 Z2863 115),(R Z5174 u20 20)⟩,⟨Z811,Z2030,Z3322,(R (R Z5473 u27 27) u109 109)⟩,⟨(R Z1101 u54 54),Z2242,Z3756,(R (R Z5777 u60 60) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5840 u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u7 Z1146 7),Z2313,Z3828⟩,⟨⟨(R u7 Z317 7),Z7049,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1553,(R u115 Z2660 115),(R Z5019 u60 60)⟩,⟨(R u28 (R u12 Z563 12) 28),Z1920,(R u57 Z2939 57),Z5258⟩,⟨(R (R Z914 u90 90) u114 114),(R u57 Z2089 57),Z3491,(R (R Z5602 u32 32) u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6740,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1205 u20 20),(R u63 Z2407 63),Z3879⟩,⟨⟨(R u7 Z343 7),Z7198,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u65 Z1694 65),Z2735,(R (R Z5060 u20 20) u32 32)⟩,⟨Z689,Z1969,(R u121 Z2963 121),(R Z5288 u109 109)⟩,⟨Z1002,Z2183,Z3568,(R (R Z5629 u32 32) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6804,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1231,Z2495,(R Z4246 u60 60)⟩,⟨⟨(R u65 Z424 65),Z7557,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1762 u100 100) u114 114),(R u126 Z2813 126),(R (R (R Z5121 u20 20) u32 32) u114 114)⟩,⟨Z758,(R u7 Z1996 7),(R (R Z3123 u92 92) u128 128),(R (R (R Z5441 u27 27) u32 32) u60 60)⟩,⟨(R u93 Z1051 93),Z2225,Z3696,(R Z5736 u60 60)⟩⟩,⟨⟨⟨Z267,Z6888,Z267,Z267⟩,(R Z1388 u92 92),(R (R Z2585 u54 54) u58 58),(R Z4722 u60 60)⟩,⟨(R u12 Z500 12),(R u36 Z1830 36),Z2884,(R (R Z5190 u20 20) u60 60)⟩,⟨(R u65 Z840 65),(R u36 Z2047 36),Z3382,(R Z5478 u27 27)⟩,⟨Z1108,(R u36 Z2247 36),Z3776,(R (R Z5790 u109 109) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5857 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1161 71),(R (R Z2320 u46 46) u61 61),Z3833⟩,⟨⟨(R u71 Z322 71),Z7137,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u93 Z1590 93),(R u115 Z2664 115),(R Z5033 u109 109)⟩,⟨Z599,Z1925,(R u57 Z2946 57),(R Z5262 u114 114)⟩,⟨(R (R Z940 u20 20) u51 51),(R u121 Z2119 121),Z3503,(R (R Z5611 u32 32) u114 114)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6745,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1215,(R (R (R Z2450 u79 79) u109 109) u127 127),Z3883⟩,⟨⟨(R u71 Z363 71),Z7267,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u65 Z1703 65),(R (R Z2744 u54 54) u61 61),(R (R Z5071 u20 20) u60 60)⟩,⟨(R Z703 u94 94),Z1974,(R u63 (R u57 Z3030 57) 63),Z5294⟩,⟨Z1009,Z2189,Z3611,(R (R Z5636 u32 32) u60 60)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z6861,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u121 (R u93 Z1274 93) 121),(R Z2504 u128 128),(R (R Z4362 u27 27) u60 60)⟩,⟨⟨Z440,Z7801,Z440,Z440⟩,(R u115 Z1805 115),(R u63 Z2827 63),(R (R Z5146 u20 20) u60 60)⟩,⟨Z798,(R u71 Z2012 71),(R u126 Z3207 126),(R (R Z5458 u27 27) u114 114)⟩,⟨(R u93 Z1064 93),Z2233,Z3712,(R Z5753 u109 109)⟩⟩,⟨⟨⟨Z290,Z6893,Z290,Z290⟩,(R Z1392 u92 92),(R u115 Z2644 115),(R Z4935 u60 60)⟩,⟨(R (R Z541 u76 76) u79 79),(R u36 Z1834 36),(R (R Z2899 u54 54) u64 64),(R Z5215 u27 27)⟩,⟨(R u65 Z849 65),Z2064,Z3425,(R (R Z5484 u27 27) u109 109)⟩,⟨(R Z1124 u94 94),(R u12 Z2255 12),Z3783,(R Z5803 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6114,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u71 Z1169 71),(R u126 Z2391 126),Z3866⟩,⟨⟨(R u71 Z332 71),Z7148,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z2688 u20 20) u51 51) u60 60),(R Z5040 u60 60)⟩,⟨(R (R Z647 u79 79) u109 109),(R (R Z1945 u46 46) u54 54),(R u121 Z2951 121),(R Z5269 u109 109)⟩,⟨(R u115 Z950 115),(R (R Z2157 u46 46) u58 58),Z3527,(R (R Z5617 u32 32) u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6757,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1221,Z2454,(R (R Z4130 u20 20) u27 27)⟩,⟨⟨(R u71 Z368 71),Z7287,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u36 Z1723 36),(R Z2767 u125 125),(R (R Z5095 u20 20) u27 27)⟩,⟨(R u7 Z713 7),(R u7 Z1981 7),(R u121 (R u115 Z3058 115) 121),(R (R Z5301 u60 60) u114 114)⟩,⟨(R Z1018 u92 92),Z2215,Z3649,(R Z5647 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6875,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u121 (R u93 Z1280 93) 121),(R u121 (R u115 Z2544 115) 121),(R (R Z4462 u32 32) u60 60)⟩,⟨⟨Z473,Z7825,Z473,Z473⟩,(R u36 Z1820 36),Z2854,(R (R Z5163 u20 20) u60 60)⟩,⟨(R (R Z805 u76 76) u79 79),(R u71 Z2019 71),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5467 u27 27) u114 114)⟩,⟨Z1078,Z2238,Z3735,(R (R Z5766 u60 60) u109 109)⟩⟩,⟨⟨⟨Z296,Z6897,Z296,Z296⟩,(R u93 Z1487 93),(R u115 Z2649 115),(R Z4987 u32 32)⟩,⟨(R u12 Z551 12),(R u36 Z1844 36),Z2916,(R Z5237 u32 32)⟩,⟨(R u65 Z856 65),Z2076,Z3446,(R Z5490 u27 27)⟩,⟨Z1129,Z2271,Z3805,(R Z5814 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17111 ok17111)
