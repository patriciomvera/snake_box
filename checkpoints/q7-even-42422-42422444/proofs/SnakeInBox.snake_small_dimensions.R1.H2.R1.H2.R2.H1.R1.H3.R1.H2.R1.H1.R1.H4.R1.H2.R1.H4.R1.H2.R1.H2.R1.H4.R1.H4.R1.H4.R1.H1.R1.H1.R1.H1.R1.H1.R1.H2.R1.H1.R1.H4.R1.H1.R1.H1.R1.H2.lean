import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s26897 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918844285347495960) (lf 57349) (lf 57349)) (node (lf 15235063971) (lf 1117012568046501978) (lf 15235063971) (lf 15235063971)) (node (lf 990904631520952460) (lf 882806691161735176) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3260687) (lf 8560226107782356140102) (lf 3260687) (lf 3260687))) (node (node (lf 110511187435657) (lf 1008892084881096732) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819243183) (lf 136354877866086) (lf 12819243183) (lf 12819243183)) (node (lf 6510157849) (lf 828744804740546580) (lf 6510157849) (lf 6510157849)) (lf 3211591)) (node (node (lf 1204243) (lf 1117002670294368328) (lf 1204243) (lf 1204243)) (node (lf 12685107373) (lf 138001058578458) (lf 12685107373) (lf 12685107373)) (node (lf 128108608643271) (lf 130853696094230) (lf 128108608643271) (lf 128108608643271)) (lf 1008889888475185176)) (node (node (lf 50031738707987) (lf 981886981804605498) (lf 50031738707987) (lf 50031738707987)) (node (lf 98531217821732469624815622) (lf 1130514569895690302) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2023543) (lf 855780697230000164) (lf 2023543) (lf 2023543)) (lf 126452897726548))) (node (node (node (lf 1335429) (lf 1035911484024717336) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 119855223881812) (lf 1368103) (lf 1368103)) (node (lf 14966972615) (lf 8560226073697495678984) (lf 14966972615) (lf 14966972615)) (lf 3244315)) (node (node (lf 9887580933094851559428) (lf 9150593952646429409308) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1466419) (lf 1103490769484300296) (lf 1466419) (lf 1466419)) (node (lf 15101305051) (lf 999880487445200916) (lf 15101305051) (lf 15101305051)) (lf 3178841)) (node (node (lf 29139004497941) (lf 125359359361120) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819325087) (lf 138002265882656) (lf 12819325087) (lf 12819325087)) (node (lf 9076843046387410583718) (lf 738675003700281370) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 11543863336)) (node (node (lf 18143888236557) (lf 1008911876090413120) (lf 18143888236557) (lf 18143888236557)) (node (lf 7047028807) (lf 1130525565817438282) (lf 7047028807) (lf 7047028807)) (node (lf 1153058410315284664) (lf 999900283486847014) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1867911))) (node (node (node (lf 4630585349) (lf 123155503644696) (lf 4630585349) (lf 4630585349)) (node (lf 10920940888539839889416) (lf 15033172054) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1008921229322190992) (lf 1071938084570038284) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3326247)) (node (node (lf 385055) (lf 5772050472) (lf 385055) (lf 385055)) (node (lf 16577405095) (lf 1130507969470382092) (lf 16577405095) (lf 16577405095)) (node (lf 123160269275294) (lf 7674737328758622568468) (lf 123160269275294) (lf 123160269275294)) (lf 3482023)) (node (node (lf 10256777027746147745798) (lf 1117002666804314164) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4765294659) (lf 134702523793446) (lf 4765294659) (lf 4765294659)) (node (lf 136355080093924) (lf 7674737332057157451802) (lf 136355080093924) (lf 136355080093924)) (lf 1409159)) (node (node (lf 2214846491) (lf 109956934828104) (lf 2214846491) (lf 2214846491)) (node (lf 128107132035271) (lf 792714907404632072) (lf 128107132035271) (lf 128107132035271)) (node (lf 17249018081) (lf 936853187909517374) (lf 17249018081) (lf 17249018081)) (lf 85772107743256))) (node (node (node (lf 1105927) (lf 1008900885000749084) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 1035953273251348570) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167561) (lf 792723703766220812) (lf 5839167561) (lf 5839167561)) (lf 3440955)) (node (node (lf 1695903) (lf 125359358738472) (lf 1695903) (lf 1695903)) (node (lf 136902151184537) (lf 137998775877654) (lf 136902151184537) (lf 136902151184537)) (node (lf 15504023779) (lf 891795194289324054) (lf 15504023779) (lf 15504023779)) (lf 3539327)) (node (node (lf 2214797321) (lf 109963645616186) (lf 2214797321) (lf 2214797321)) (node (lf 11953868501719538221060) (lf 138004682588202) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2056437) (lf 891817184522125344) (lf 2056437) (lf 2056437)) (lf 105562445086784)) (node (node (lf 999903581552459926) (lf 123158724870216) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 927853687049044106) (lf 891787497707929608) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3383707) (lf 130855172767814) (lf 3383707) (lf 3383707)) (lf 1008889885857579032)))) (node (node (node (node (lf 548869) (lf 109961363914776) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 15302492286) (lf 12013887651) (lf 12013887651)) (node (lf 5436465223) (lf 999900281473581064) (lf 5436465223) (lf 5436465223)) (lf 3195157)) (node (node (lf 900803497552822404) (lf 1116978477548601372) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16040452267) (lf 1130480481410842632) (lf 16040452267) (lf 16040452267)) (node (lf 12691900401952093700120) (lf 6125012668180596998164) (lf 12691900401952093700120) (lf 12691900401952093700120)) (lf 3342663)) (node (node (lf 5570224147) (lf 123156845822036) (lf 5570224147) (lf 5570224147)) (node (lf 12684992669) (lf 1130517866014703642) (lf 12684992669) (lf 12684992669)) (node (lf 131407277777063) (lf 1044936278686892054) (lf 131407277777063) (lf 131407277777063)) (lf 1116976279532273688)) (node (node (lf 85232590957989897410068490) (lf 15302344762) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 927851487757353094) (lf 1103490773510832196) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 8523800679) (lf 1044936279626416164) (lf 8523800679) (lf 8523800679)) (lf 123154362794070))) (node (node (node (lf 1335431) (lf 981868287690981400) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 1867860) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712209) (lf 6051198665889813790732) (lf 1712209) (lf 1712209)) (lf 3391773)) (node (node (lf 112710479126669) (lf 10470015004) (lf 112710479126669) (lf 112710479126669)) (node (lf 1466515) (lf 1130525561388253192) (lf 1466515) (lf 1466515)) (node (lf 15101304989) (lf 792724803814735892) (lf 15101304989) (lf 15101304989)) (lf 3342681)) (node (node (lf 83418980732527781374738436) (lf 15436447846) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 175926223028256) (lf 1130494776941264932) (lf 175926223028256) (lf 175926223028256)) (node (lf 8121032807) (lf 891797393312579610) (lf 8121032807) (lf 8121032807)) (lf 9060384808)) (node (node (lf 1279038238836817932) (lf 8265123235300205346880) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 57729796874309) (lf 138004682899536) (lf 57729796874309) (lf 57729796874309)) (node (lf 2056379) (lf 130854233129002) (lf 2056379) (lf 2056379)) (lf 1117019160754192486))) (node (node (node (lf 4630683653) (lf 15302066200) (lf 4630683653) (lf 4630683653)) (node (lf 1342097980609806346) (lf 1867862) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 5839167571) (lf 7674521151578461880332) (lf 5839167571) (lf 5839167571)) (lf 3195179)) (node (node (lf 1187979) (lf 126450682986536) (lf 1187979) (lf 1187979)) (node (lf 12819161239) (lf 138004682342412) (lf 12819161239) (lf 12819161239)) (node (lf 6510338081) (lf 8191291198819703324692) (lf 6510338081) (lf 6510338081)) (lf 3408249)) (node (node (lf 10671562903) (lf 688180) (lf 10671562903) (lf 10671562903)) (node (lf 13624713411) (lf 1130512369261789222) (lf 13624713411) (lf 13624713411)) (node (lf 16040902862) (lf 891802890870751264) (lf 16040902862) (lf 16040902862)) (lf 9328820276)) (node (node (lf 2080595991) (lf 13422461000) (lf 2080595991) (lf 2080595991)) (node (lf 114912455598217) (lf 675614713043927048) (lf 114912455598217) (lf 114912455598217)) (node (lf 3162371) (lf 999907980739330118) (lf 3162371) (lf 3162371)) (lf 10200875032))) (node (node (node (lf 581639) (lf 10469408796) (lf 581639) (lf 581639)) (node (lf 103915460010125) (lf 136354072559706) (lf 103915460010125) (lf 103915460010125)) (node (lf 8120967255) (lf 891813890684928012) (lf 8120967255) (lf 8120967255)) (lf 3350935)) (node (node (lf 1140957193) (lf 16643981352) (lf 1140957193) (lf 1140957193)) (node (lf 1414164371814629402) (lf 1130507970141470742) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15504007331) (lf 828753600967917590) (lf 15504007331) (lf 15504007331)) (lf 94568201642008)) (node (node (lf 101715094446217) (lf 1008908577555513402) (lf 101715094446217) (lf 101715094446217)) (node (lf 125907840311491) (lf 138002266718282) (lf 125907840311491) (lf 125907840311491)) (node (lf 2023651) (lf 936856480001851424) (lf 2023651) (lf 2023651)) (lf 1035933476472012864)) (node (node (lf 53330676293661) (lf 136352864600136) (lf 53330676293661) (lf 53330676293661)) (node (lf 114912724082885) (lf 828752500516749320) (lf 114912724082885) (lf 114912724082885)) (node (lf 3260681) (lf 1044957171689521246) (lf 3260681) (lf 3260681)) (lf 837753099212242968)))) (node (node (node (node (lf 548875) (lf 1008918476918358040) (lf 548875) (lf 548875)) (node (lf 29139809902627) (lf 126450683002964) (lf 29139809902627) (lf 29139809902627)) (node (lf 6375989319) (lf 7674728314962298044424) (lf 6375989319) (lf 6375989319)) (lf 3162391)) (node (node (lf 221195) (lf 10469687324) (lf 221195) (lf 221195)) (node (lf 106114751783085) (lf 137997836353544) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232909840411) (lf 738671705165398036) (lf 52232909840411) (lf 52232909840411)) (lf 3342667)) (node (node (lf 14161191059) (lf 11543756884) (lf 14161191059) (lf 14161191059)) (node (lf 69823216705583) (lf 137999715434528) (lf 69823216705583) (lf 69823216705583)) (node (lf 131407143526567) (lf 7674737329858134196246) (lf 131407143526567) (lf 131407143526567)) (lf 85771235524636)) (node (node (lf 120409073868947) (lf 900825484228100160) (lf 120409073868947) (lf 120409073868947)) (node (lf 1035941177349128326) (lf 1130514570432561222) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2040055) (lf 101166882275366) (lf 2040055) (lf 2040055)) (lf 136348502523990))) (node (node (node (lf 1597579) (lf 1116976278525362200) (lf 1597579) (lf 1597579)) (node (lf 15503515811) (lf 1032276) (lf 15503515811) (lf 15503515811)) (node (lf 123709085573321) (lf 828743704692031500) (lf 123709085573321) (lf 123709085573321)) (lf 3211553)) (node (node (lf 112711552966797) (lf 12482723880) (lf 112711552966797) (lf 112711552966797)) (node (lf 169328347856932) (lf 1130484879725854732) (lf 169328347856932) (lf 169328347856932)) (node (lf 69825498701915) (lf 1044931880506163220) (lf 69825498701915) (lf 69825498701915)) (lf 3211615)) (node (node (lf 702645114753925252) (lf 981886979388424244) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 106115557171377) (lf 1130507971080994852) (lf 106115557171377) (lf 106115557171377)) (node (lf 8121032745) (lf 7305649328194964455450) (lf 8121032745) (lf 8121032745)) (lf 15301926952)) (node (node (lf 121506572181645) (lf 1026943873228472384) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729259970569) (lf 5682227753418909384712) (lf 57729259970569) (lf 57729259970569)) (node (lf 2105565) (lf 7674755355251759988778) (lf 2105565) (lf 2105565)) (lf 774704908015468568))) (node (node (node (lf 11074084997) (lf 10201579544) (lf 11074084997) (lf 11074084997)) (node (lf 102815948431523) (lf 126452293746774) (lf 102815948431523) (lf 102815948431523)) (node (lf 119860928987282) (lf 7305604284502109274124) (lf 119860928987282) (lf 119860928987282)) (lf 3375413)) (node (node (lf 1695889) (lf 119852807929896) (lf 1695889) (lf 1695889)) (node (lf 1107989974287270054) (lf 1130493676355878932) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 141302345490641) (lf 792718206879088662) (lf 141302345490641) (lf 141302345490641)) (lf 3539321)) (node (node (lf 13745439023113) (lf 1035947767908483124) (lf 13745439023113) (lf 13745439023113)) (node (lf 14161600707) (lf 138004682555430) (lf 14161600707) (lf 14161600707)) (node (lf 131407076245678) (lf 891806189405683744) (lf 131407076245678) (lf 131407076245678)) (lf 136348502523956)) (node (node (lf 6375596055) (lf 1008916274136924232) (lf 6375596055) (lf 6375596055)) (node (lf 936859236700815496) (lf 7305586267904576503816) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 3227907) (lf 1044946176036372554) (lf 3227907) (lf 3227907)) (lf 1008900884732313624))) (node (node (node (lf 1630343) (lf 8043645193033766928412) (lf 1630343) (lf 1630343)) (node (lf 846771849111306380) (lf 125359358984288) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8120885273) (lf 7674737324360576057356) (lf 8120885273) (lf 8120885273)) (lf 3522881)) (node (node (lf 5435957257) (lf 125356809224250) (lf 5435957257) (lf 5435957257)) (node (lf 105015911211163) (lf 1130517865746268182) (lf 105015911211163) (lf 105015911211163)) (node (lf 1099005867797004484) (lf 101166882144278) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 837753102903230488)) (node (node (lf 828746454143238280) (lf 1035930175722405946) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 125907840311429) (lf 16846274736) (lf 125907840311429) (lf 125907840311429)) (node (lf 2056403) (lf 1044943972181000224) (lf 2056403) (lf 2056403)) (lf 13422878792)) (node (node (lf 87046201075363972919787536) (lf 126457528238164) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 112713566560397) (lf 101166882029576) (lf 112713566560397) (lf 112713566560397)) (node (lf 3195149) (lf 8191291221909447508030) (lf 3195149) (lf 3195149)) (lf 102264782405656)))) (node (node (node (node (lf 77978150488493595035746308) (lf 83568655761432) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355869642914) (lf 125358956036180) (lf 125355869642914) (lf 125355869642914)) (node (lf 16040730831) (lf 8191246156226359771144) (lf 16040730831) (lf 16040730831)) (lf 3293463)) (node (node (lf 1269899) (lf 119857237147676) (lf 1269899) (lf 1269899)) (node (lf 97318457409680) (lf 138000521560072) (lf 97318457409680) (lf 97318457409680)) (node (lf 120410684874907) (lf 101165002129428) (lf 120410684874907) (lf 120410684874907)) (lf 3342673)) (node (node (lf 12013756563) (lf 1008926174841929818) (lf 12013756563) (lf 12013756563)) (node (lf 12953575611) (lf 138001460477984) (lf 12953575611) (lf 12953575611)) (node (lf 131407143297191) (lf 8191264178321450680342) (lf 131407143297191) (lf 131407143297191)) (lf 85771235786780)) (node (node (lf 8043618171440365453450) (lf 105558888316992) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 40136939708425) (lf 1103509465343000646) (lf 40136939708425) (lf 40136939708425)) (node (lf 141303956300009) (lf 882806693175001126) (lf 141303956300009) (lf 141303956300009)) (lf 125359359058016))) (node (node (node (lf 7158066364012550996100) (lf 9150566928849641881624) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 1117012562409111638) (lf 57727112241189) (lf 57727112241189)) (node (lf 123709085524113) (lf 7453151215494289850380) (lf 123709085524113) (lf 123709085524113)) (lf 3162407)) (node (node (lf 385041) (lf 109956800512040) (lf 385041) (lf 385041)) (node (lf 12416606359) (lf 1130494775330652172) (lf 12416606359) (lf 12416606359)) (node (lf 123160269373646) (lf 130854232948756) (lf 123160269373646) (lf 123160269373646)) (lf 3228003)) (node (node (lf 85772108734596) (lf 12885426228) (lf 85772108734596) (lf 85772108734596)) (node (lf 1153027620231151792) (lf 1130525563267301412) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 136904835916005) (lf 8560054946807259938842) (lf 136904835916005) (lf 136904835916005)) (lf 136348770959400)) (node (node (lf 990895282651873420) (lf 112163608494152) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 7047028745) (lf 5682263782215928414216) (lf 7047028745) (lf 7047028745)) (node (lf 1153058959936684220) (lf 122058140155998) (lf 1153058959936684220) (lf 1153058959936684220)) (lf 8043483061248158040088))) (node (node (node (lf 13221601413) (lf 125354794876956) (lf 13221601413) (lf 13221601413)) (node (lf 837765199679471754) (lf 8486511200076538052698) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6376054807) (lf 96766418747404) (lf 6376054807) (lf 6376054807)) (lf 3506485)) (node (node (lf 1302663) (lf 704552) (lf 1302663) (lf 1302663)) (node (lf 1107989973884518550) (lf 1130517865612050452) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1153045214564942032) (lf 7674539171474529533974) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3359103)) (node (node (lf 1677910025) (lf 1032244) (lf 1677910025) (lf 1677910025)) (node (lf 8338874188302428700867) (lf 1130512369530224682) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 974899) (lf 15973351456) (lf 974899) (lf 974899)) (lf 12483387450)) (node (node (lf 14966579355) (lf 8265123239698251857992) (lf 14966579355) (lf 14966579355)) (node (lf 1663051) (lf 792718205939564552) (lf 1663051) (lf 1663051)) (node (lf 3318163) (lf 1044942878038360132) (lf 3318163) (lf 3318163)) (lf 900803493190074392))) (node (node (node (lf 79791760605864921497911300) (lf 900805693018800156) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228243499) (lf 1117015861346893920) (lf 4228243499) (lf 4228243499)) (node (lf 8120868937) (lf 7674755338759085572108) (lf 8120868937) (lf 8120868937)) (lf 3227973)) (node (node (lf 14026940557) (lf 12886310976) (lf 14026940557) (lf 14026940557)) (node (lf 9224227824150619963546) (lf 1130493676758532122) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1099005867796758692) (lf 909823891819020310) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 83571944095768)) (node (node (lf 50029725442067) (lf 1026940574290886714) (lf 50029725442067) (lf 50029725442067)) (node (lf 1026932878649892996) (lf 138002669437008) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1728691) (lf 792724804888477732) (lf 1728691) (lf 1728691)) (lf 9060401236)) (node (node (lf 2886000675) (lf 126457528238166) (lf 2886000675) (lf 2886000675)) (node (lf 121509793800333) (lf 909823890879496200) (lf 121509793800333) (lf 121509793800333)) (node (lf 3326221) (lf 8560226106682844512324) (lf 3326221) (lf 3326221)) (lf 864774697110732824))))) (node (node (node (node (node (lf 90117) (lf 900803493995544600) (lf 90117) (lf 90117)) (node (lf 11476983971) (lf 125359359623264) (lf 11476983971) (lf 11476983971)) (node (lf 990906280989720716) (lf 891813890416492552) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 3293455) (lf 1071971073811677254) (lf 3293455) (lf 3293455))) (node (node (lf 684626317392527492) (lf 125354795237404) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16040468655) (lf 15436071014) (lf 16040468655) (lf 16040468655)) (node (lf 8120967193) (lf 7305586274501646270484) (lf 8120967193) (lf 8120967193)) (lf 3227975)) (node (node (lf 1543675923) (lf 13691617364) (lf 1543675923) (lf 1543675923)) (node (lf 12685107357) (lf 1130507970409906202) (lf 12685107357) (lf 12685107357)) (node (lf 128108608643239) (lf 891813891356016662) (lf 128108608643239) (lf 128108608643239)) (lf 1008889888743620632)) (node (node (lf 85231410240267290920763402) (lf 1026943872825819194) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 98531217821735768226848774) (lf 1130517868430622782) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8523817079) (lf 891809494249029668) (lf 8523817079) (lf 8523817079)) (lf 136348502523988))) (node (node (node (lf 1597573) (lf 10201235480) (lf 1597573) (lf 1597573)) (node (lf 56627600613411) (lf 15033172052) (lf 56627600613411) (lf 56627600613411)) (node (lf 16040714439) (lf 5534689831825006821388) (lf 16040714439) (lf 16040714439)) (lf 3277083)) (node (node (lf 9887580933094851559428) (lf 15302098972) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3959857203) (lf 1130512367248523272) (lf 3959857203) (lf 3959857203)) (node (lf 14832853197) (lf 1044916484389994516) (lf 14832853197) (lf 14832853197)) (lf 3211609)) (node (node (lf 46731190542357) (lf 1117015864433901664) (lf 46731190542357) (lf 46731190542357)) (node (lf 864796144299262110) (lf 138002668584992) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9076870068535266164902) (lf 765696601867157530) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 105562176487464)) (node (node (lf 15944730714125) (lf 125357211172928) (lf 15944730714125) (lf 15944730714125)) (node (lf 4899528713) (lf 138004682850378) (lf 4899528713) (lf 4899528713)) (node (lf 1121531563521933496) (lf 1044936279760633894) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 1867915))) (node (node (node (lf 1409392645) (lf 9150593950447406153752) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 1117015860944044118) (lf 1400875) (lf 1400875)) (node (lf 1008921229322158224) (lf 792716007184711692) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3375401)) (node (node (lf 647199) (lf 119852807913512) (lf 647199) (lf 647199)) (node (lf 16577405079) (lf 1103490769752735756) (lf 16577405079) (lf 16577405079)) (node (lf 122610177917086) (lf 8560181044298291658772) (lf 122610177917086) (lf 122610177917086)) (lf 3539315)) (node (node (lf 10256777031044749778950) (lf 5772050484) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 5033730115) (lf 138001058676774) (lf 5033730115) (lf 5033730115)) (node (lf 128108541542600) (lf 8560181047596826542106) (lf 128108541542600) (lf 128108541542600)) (lf 102263909990452)) (node (node (lf 2214846487) (lf 981894675970031688) (lf 2214846487) (lf 2214846487)) (node (lf 114912455614601) (lf 828743704423596040) (lf 114912455614601) (lf 114912455614601)) (node (lf 17249018049) (lf 891820490170613828) (lf 17249018049) (lf 17249018049)) (lf 9150287705672744402968))) (node (node (node (lf 73735) (lf 125355869569052) (lf 73735) (lf 73735)) (node (lf 103915460059277) (lf 15302606938) (lf 103915460059277) (lf 103915460059277)) (node (lf 8120885333) (lf 828753600296828940) (lf 8120885333) (lf 8120885333)) (lf 3522875)) (node (node (lf 1695919) (lf 1117015860944044072) (lf 1695919) (lf 1695919)) (node (lf 136352328261784) (lf 1130493676490096662) (lf 136352328261784) (lf 136352328261784)) (node (lf 15369789635) (lf 936831191234117654) (lf 15369789635) (lf 15369789635)) (lf 702645113813434392)) (node (node (lf 84122774184073) (lf 13691732026) (lf 84122774184073) (lf 84122774184073)) (node (lf 1459212463588810756) (lf 138001461411902) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 2007267) (lf 936853181466918944) (lf 2007267) (lf 2007267)) (lf 105562176667712)) (node (node (lf 18143888220177) (lf 9150593976835685220424) (lf 18143888220177) (lf 18143888220177)) (node (lf 981897982156300426) (lf 936823494652723208) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 3178761) (lf 999913478834339920) (lf 3178761) (lf 3178761)) (lf 1035911484024455192)))) (node (node (node (node (lf 155655) (lf 900803496814116888) (lf 155655) (lf 155655)) (node (lf 15235113123) (lf 16644669560) (lf 15235113123) (lf 15235113123)) (node (lf 6376005711) (lf 1044936277747367944) (lf 6376005711) (lf 6376005711)) (lf 3227925)) (node (node (lf 900803498022609030) (lf 981870486714236956) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12819226791) (lf 1103463281693196296) (lf 12819226791) (lf 12819226791)) (node (lf 12691900407449786056728) (lf 6272586620770541846548) (lf 12691900407449786056728) (lf 12691900407449786056728)) (lf 3162443)) (node (node (lf 10134659219) (lf 15302230100) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 1130525562596212762) (lf 1564735) (lf 1564735)) (node (lf 135805324288199) (lf 7305766419586253045782) (lf 135805324288199) (lf 135805324288199)) (lf 83571944439832)) (node (node (lf 102815008792731) (lf 136351925076026) (lf 102815008792731) (lf 102815008792731)) (node (lf 8486430125394151096454) (lf 1130512371275055172) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523800663) (lf 130854233079844) (lf 8523800663) (lf 8523800663)) (lf 123154631229526))) (node (node (node (lf 1597575) (lf 1008889885857857560) (lf 1597575) (lf 1597575)) (node (lf 10847144904496058220550) (lf 15301853268) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6510223433) (lf 6124985642184786214924) (lf 6510223433) (lf 6510223433)) (lf 3440925)) (node (node (lf 112711552868493) (lf 426024) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550824099) (lf 1130531058946473992) (lf 12550824099) (lf 12550824099)) (node (lf 14832738461) (lf 828753600833699860) (lf 14832738461) (lf 14832738461)) (lf 3359067)) (node (node (lf 86321931657363) (lf 16644407416) (lf 86321931657363) (lf 86321931657363)) (node (lf 21475368992) (lf 1130496975964553252) (lf 21475368992) (lf 21475368992)) (node (lf 7047274537) (lf 936833390257373210) (lf 7047274537) (lf 7047274537)) (lf 9328820264)) (node (node (lf 86322065875085) (lf 1026940574693539904) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535120437257) (lf 138004683014238) (lf 44535120437257) (lf 44535120437257)) (node (lf 2105595) (lf 1071961176327831594) (lf 2105595) (lf 2105595)) (lf 16644137080))) (node (node (node (lf 4630814725) (lf 125354527146008) (lf 4630814725) (lf 4630814725)) (node (lf 1342104577880973322) (lf 136354743648342) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 6107619411) (lf 6051225687487578062860) (lf 6107619411) (lf 6107619411)) (lf 3244331)) (node (node (lf 1187975) (lf 688168) (lf 1187975) (lf 1187975)) (node (lf 16577454231) (lf 1130485979774369812) (lf 16577454231) (lf 16577454231)) (node (lf 53332689952801) (lf 8560226080294565445652) (lf 53332689952801) (lf 53332689952801)) (lf 3424633)) (node (node (lf 711652314142883974) (lf 119852807929908) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 14161584323) (lf 1130514568285077542) (lf 14161584323) (lf 14161584323)) (node (lf 16040902830) (lf 96768163627040) (lf 16040902830) (lf 16040902830)) (lf 9060401204)) (node (node (lf 4228112411) (lf 1117002666804412488) (lf 4228112411) (lf 4228112411)) (node (lf 128106595131529) (lf 792716006916276232) (lf 128106595131529) (lf 128106595131529)) (node (lf 3187075) (lf 1044943977013116998) (lf 3187075) (lf 3187075)) (lf 864785696656195608))) (node (node (node (lf 1122439) (lf 8043618171436002656284) (lf 1122439) (lf 1122439)) (node (lf 846773498580123812) (lf 14630764634) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6510272537) (lf 1044936278015803404) (lf 6510272537) (lf 6510272537)) (lf 3375425)) (node (node (lf 2214731789) (lf 1032232) (lf 2214731789) (lf 2214731789)) (node (lf 1414162721943142426) (lf 1103490770423824406) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 128108474425509) (lf 792727002972241942) (lf 128108474425509) (lf 128108474425509)) (lf 83571943833624)) (node (node (lf 828746454143238280) (lf 1116994970223018042) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 125907840344261) (lf 138002669371472) (lf 125907840344261) (lf 125907840344261)) (node (lf 2023635) (lf 999906875724562464) (lf 2023635) (lf 2023635)) (lf 1116998269764829248)) (node (node (lf 53330676293657) (lf 13422805064) (lf 53330676293657) (lf 53330676293657)) (node (lf 121510062301387) (lf 792724803009429512) (lf 121510062301387) (lf 121510062301387)) (node (lf 3293449) (lf 130856783380574) (lf 3293449) (lf 3293449)) (lf 837753099346460696)))) (node (node (node (node (lf 286739) (lf 125358017019928) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 704596) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027448523) (lf 8191237149027105013768) (lf 14027448523) (lf 14027448523)) (lf 3211543)) (node (node (lf 352267) (lf 1116978477548617756) (lf 352267) (lf 352267)) (node (lf 106114751766673) (lf 1130493675550572552) (lf 106114751766673) (lf 106114751766673)) (node (lf 1558297154224275482) (lf 747678904554356756) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3178833)) (node (node (lf 10403111059) (lf 119858310889558) (lf 10403111059) (lf 10403111059)) (node (lf 69823216705567) (lf 138000118136864) (lf 69823216705567) (lf 69823216705567)) (node (lf 127008828350631) (lf 8191246163922941165590) (lf 127008828350631) (lf 127008828350631)) (lf 837755301926486044)) (node (node (lf 6862900449933387776138) (lf 900825484362317888) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1646665) (lf 1103496271203270726) (lf 1646665) (lf 1646665)) (node (lf 2023655) (lf 891809494383247398) (lf 2023655) (lf 2023655)) (lf 136348770959446))) (node (node (node (lf 1335443) (lf 83571340132376) (lf 1335443) (lf 1335443)) (node (lf 15503581351) (lf 136347898544212) (lf 15503581351) (lf 15503581351)) (node (lf 123709085556937) (lf 7010429357724455305228) (lf 123709085556937) (lf 123709085556937)) (lf 3244321)) (node (node (lf 6346382602072256233604) (lf 105558753935400) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 169328347856916) (lf 1130485979237498892) (lf 169328347856916) (lf 169328347856916)) (node (lf 69825498701911) (lf 130853696077844) (lf 69825498701911) (lf 69825498701911)) (lf 3277151)) (node (node (lf 85772108734610) (lf 12482723892) (lf 85772108734610) (lf 85772108734610)) (node (lf 141300197695665) (lf 1130511269615927332) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047028777) (lf 828753601236353050) (lf 7047028777) (lf 7047028777)) (lf 126452897726504)) (node (node (lf 846763051944411276) (lf 123158187999296) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 7047094345) (lf 630578716770140168) (lf 7047094345) (lf 7047094345)) (node (lf 2105533) (lf 107764488994884) (lf 2105533) (lf 2105533)) (lf 7379400274593406222360))) (node (node (node (lf 13221568645) (lf 112160655343644) (lf 13221568645) (lf 13221568645)) (node (lf 783720904639398026) (lf 16643981398) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5704818709) (lf 7674539165976971395084) (lf 5704818709) (lf 5704818709)) (lf 3391797)) (node (node (lf 1302667) (lf 123151745466408) (lf 1302667) (lf 1302667)) (node (lf 1107989974287270038) (lf 1103473178103300116) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1153045214564942032) (lf 828747003898052630) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3187075)) (node (node (lf 1677910037) (lf 1117012562409111604) (lf 1677910037) (lf 1677910037)) (node (lf 15235342531) (lf 138000521838634) (lf 15235342531) (lf 15235342531)) (node (lf 131407076245678) (lf 108863462883360) (lf 131407076245678) (lf 131407076245678)) (lf 864793392365174842)) (node (node (lf 6375858207) (lf 13422477384) (lf 6375858207) (lf 6375858207)) (node (lf 1044945627757707400) (lf 7674521149379438624776) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 3252619) (lf 1044949474571255888) (lf 3252619) (lf 3252619)) (lf 125355869536280))) (node (node (node (lf 1122313) (lf 1026926278626246684) (lf 1122313) (lf 1122313)) (node (lf 846773498580074636) (lf 9150621011627589025888) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6510256201) (lf 8191246158425383026700) (lf 6510256201) (lf 6510256201)) (lf 3547567)) (node (node (lf 5436088337) (lf 12483657786) (lf 5436088337) (lf 5436088337)) (node (lf 102816351084699) (lf 1130525562327777302) (lf 102816351084699) (lf 102816351084699)) (node (lf 1099005867797004452) (lf 855780696290476054) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 864774700667502616)) (node (node (lf 101165338640520) (lf 12482953274) (lf 101165338640520) (lf 101165338640520)) (node (lf 1026932878649893058) (lf 138001461477438) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 2056371) (lf 130855171833888) (lf 2056371) (lf 2056371)) (lf 13691314260)) (node (node (lf 1335331) (lf 1671252) (lf 1335331) (lf 1335331)) (node (lf 121510062301381) (lf 855780695350951944) (lf 121510062301381) (lf 121510062301381)) (node (lf 3244301) (lf 7674737355146901635140) (lf 3244301) (lf 3244301)) (lf 9150422813661565763608)))) (node (node (node (node (lf 1106053) (lf 981868287690965016) (lf 1106053) (lf 1106053)) (node (lf 1026915284114751620) (lf 1035947767908483156) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893198023) (lf 8560181037701221892104) (lf 13893198023) (lf 13893198023)) (lf 3326231)) (node (node (lf 1400971) (lf 9150566931048665137180) (lf 1400971) (lf 1400971)) (node (lf 864788446912544912) (lf 138001058430984) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9224371956933029675210) (lf 891794094777696276) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3424597)) (node (node (lf 14161240211) (lf 125358956707930) (lf 14161240211) (lf 14161240211)) (node (lf 12953575599) (lf 138001863180320) (lf 12953575599) (lf 12953575599)) (node (lf 9076870068535266394310) (lf 8191291199919214952470) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 85771235803164)) (node (node (lf 8043618172539877081226) (lf 12885590080) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5436416071) (lf 1130531063107223622) (lf 5436416071) (lf 5436416071)) (node (lf 141303956185273) (lf 891813892429758502) (lf 141303956185273) (lf 141303956185273)) (lf 15033491552))) (node (node (node (lf 872488965) (lf 981868290106933272) (lf 872488965) (lf 872488965)) (node (lf 57727112241161) (lf 119855223881814) (lf 57727112241161) (lf 57727112241161)) (node (lf 1008921229322191048) (lf 7674512144379207122956) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3227943)) (node (node (lf 647185) (lf 109956934729768) (lf 647185) (lf 647185)) (node (lf 12819308711) (lf 1130496974353940492) (lf 12819308711) (lf 12819308711)) (node (lf 1008928926708908190) (lf 1071961174851436564) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3309929)) (node (node (lf 1237015) (lf 112163608395828) (lf 1237015) (lf 1237015)) (node (lf 1153027620231119024) (lf 138004682539044) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 128108608659657) (lf 891809493577941018) (lf 128108608659657) (lf 128108608659657)) (lf 9060728872)) (node (node (lf 8117414155484147122316) (lf 981896882375311432) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 114912455614661) (lf 666607513789169672) (lf 114912455614661) (lf 114912455614661)) (node (lf 210015244697694) (lf 127555698294888) (lf 210015244697694) (lf 210015244697694)) (lf 8264843990133075312664))) (node (node (node (lf 11074183301) (lf 1035913683047612444) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 123159932829786) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839052823) (lf 891789696731185164) (lf 5839052823) (lf 5839052823)) (lf 3522869)) (node (node (lf 1433735) (lf 136347495612456) (lf 1433735) (lf 1433735)) (node (lf 12953526425) (lf 1130525562193559572) (lf 12953526425) (lf 12953526425)) (node (lf 140752589668560) (lf 96767089836054) (lf 140752589668560) (lf 140752589668560)) (lf 3383707)) (node (node (lf 18143619751945) (lf 8043645209526441345082) (lf 18143619751945) (lf 18143619751945)) (node (lf 1613893) (lf 1130514568553513002) (lf 1613893) (lf 1613893)) (node (lf 679987) (lf 108863999754272) (lf 679987) (lf 679987)) (lf 1116994971229945914)) (node (node (lf 12819095703) (lf 9150566955237920948296) (lf 12819095703) (lf 12819095703)) (node (lf 12175256455500754599946) (lf 828747002958528520) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 3350935) (lf 130855038550084) (lf 3350935) (lf 3350935)) (lf 112160387006488))) (node (node (node (lf 79791760605869319544422404) (lf 109961632350236) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4228243495) (lf 1117019166726881382) (lf 4228243495) (lf 4228243495)) (node (lf 5704851481) (lf 675621310113693716) (lf 5704851481) (lf 5704851481)) (lf 3260741)) (node (node (lf 11879456905) (lf 109962706190408) (lf 11879456905) (lf 11879456905)) (node (lf 9224218816401005428890) (lf 1130494776270176282) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1892455) (lf 936845489583292438) (lf 1892455) (lf 1892455)) (lf 83572212531224)) (node (node (lf 50031738724379) (lf 8486484160886587736122) (lf 50031738724379) (lf 50031738724379)) (node (lf 1630279) (lf 138003608961118) (lf 1630279) (lf 1630279)) (node (lf 9224480056518695862450) (lf 828753601907441700) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 123154362794068)) (node (node (lf 11208532131) (lf 1671254) (lf 11208532131) (lf 11208532131)) (node (lf 990906280989769924) (lf 936845488643768328) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 3162383) (lf 1071971073677459524) (lf 3162383) (lf 3162383)) (lf 1026926278357811224))))) (node (node (node (node (node (lf 155653) (lf 900803494129762328) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 1867980) (lf 12013854883) (lf 12013854883)) (node (lf 1695823) (lf 909828288926007304) (lf 1695823) (lf 1695823)) (node (lf 3326223) (lf 1071984267951407174) (lf 3326223) (lf 3326223))) (node (node (lf 7379382255801213173892) (lf 1035913683047972892) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745452199) (lf 1117019159881777254) (lf 11745452199) (lf 11745452199)) (node (lf 8120770585) (lf 7674521155976508391444) (lf 8120770585) (lf 8120770585)) (lf 3260743)) (node (node (lf 1812111379) (lf 1671340) (lf 1812111379) (lf 1812111379)) (node (lf 12953559213) (lf 1130512368456482842) (lf 12953559213) (lf 12953559213)) (node (lf 135805726957799) (lf 909828289865531414) (lf 135805726957799) (lf 135805726957799)) (lf 125354527219736)) (node (node (lf 85232590831888008332066826) (lf 123157785346106) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 98531217821735768159698950) (lf 1130525565012131902) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121147495) (lf 909823892758544420) (lf 8121147495) (lf 8121147495)) (lf 136348770959444))) (node (node (node (lf 1138823) (lf 1116976278525345816) (lf 1138823) (lf 1138823)) (node (lf 56628003282983) (lf 1117015860944044116) (lf 56628003282983) (lf 56628003282983)) (node (lf 16040845519) (lf 5682263784414951669772) (lf 16040845519) (lf 16040845519)) (lf 3326235)) (node (node (lf 1206973497100812292) (lf 125354795581468) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1532083) (lf 1130514566271811592) (lf 1532083) (lf 1532083)) (node (lf 14832853149) (lf 130851816079380) (lf 14832853149) (lf 14832853149)) (lf 3227993)) (node (node (lf 46732801155093) (lf 1867948) (lf 46732801155093) (lf 46732801155093)) (node (lf 1581121) (lf 138003608223776) (lf 1581121) (lf 1581121)) (node (lf 9076870067985174806694) (lf 96767358271514) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 109960223064104)) (node (node (lf 18143888187405) (lf 1035933474257289280) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729259986953) (lf 1130525566220091472) (lf 57729259986953) (lf 57729259986953)) (node (lf 1153058410180968632) (lf 130854233096230) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 136354743771256))) (node (node (node (lf 2483134469) (lf 1008889887871205400) (lf 2483134469) (lf 2483134469)) (node (lf 32438747488291) (lf 123153758814294) (lf 32438747488291) (lf 32438747488291)) (node (lf 1008921229187940496) (lf 828744804203675660) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3457321)) (node (node (lf 647215) (lf 123151745450024) (lf 647215) (lf 647215)) (node (lf 12819259543) (lf 1130512367516958732) (lf 12819259543) (lf 12819259543)) (node (lf 1843297) (lf 1071965572898013204) (lf 1843297) (lf 1843297)) (lf 3252619)) (node (node (lf 10256777031044682629126) (lf 119852807913524) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 5033746499) (lf 1130507971215212582) (lf 5033746499) (lf 5033746499)) (node (lf 136355080093896) (lf 7674755346455666966554) (lf 136355080093896) (lf 136355080093896)) (lf 105562444922932)) (node (node (lf 4228128799) (lf 1008916274136907848) (lf 4228128799) (lf 4228128799)) (node (lf 128106595147913) (lf 7231790284410349322248) (lf 128106595147913) (lf 128106595147913)) (node (lf 17248821441) (lf 130855038484548) (lf 17248821441) (lf 17248821441)) (lf 83568521183256))) (node (node (node (lf 188423) (lf 981870486713958428) (lf 188423) (lf 188423)) (node (lf 103915728511141) (lf 1117018066544164954) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839167513) (lf 891809492638416908) (lf 5839167513) (lf 5839167513)) (lf 3277119)) (node (node (lf 7600842271574581133446) (lf 126459138850856) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1531963) (lf 1130496975025029142) (lf 1531963) (lf 1531963)) (node (lf 15369789603) (lf 999881586956828694) (lf 15369789603) (lf 15369789603)) (lf 702645114081869848)) (node (node (lf 101715094462613) (lf 102260353433658) (lf 101715094462613) (lf 101715094462613)) (node (lf 112713432342723) (lf 138001864065092) (lf 112713432342723) (lf 112713432342723)) (node (lf 2007219) (lf 999903577189629984) (lf 2007219) (lf 2007219)) (lf 105562445103168)) (node (node (lf 35736342732825) (lf 1008916276150272072) (lf 35736342732825) (lf 35736342732825)) (node (lf 981896882577490058) (lf 999873890375434248) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 3211529) (lf 1044949475108126800) (lf 3211529) (lf 3211529)) (lf 10200973336)))) (node (node (node (node (lf 155659) (lf 112160387268632) (lf 155659) (lf 155659)) (node (lf 8338730055520019054755) (lf 119852807929940) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5302214727) (lf 130854232850440) (lf 5302214727) (lf 5302214727)) (lf 3277077)) (node (node (lf 1138699) (lf 1008892084881113116) (lf 1138699) (lf 1138699)) (node (lf 16040452263) (lf 1130485978969063432) (lf 16040452263) (lf 16040452263)) (node (lf 12691900407449651839000) (lf 7305604288900155785236) (lf 12691900407449651839000) (lf 12691900407449651839000)) (lf 3195211)) (node (node (lf 10403094675) (lf 126455380754516) (lf 10403094675) (lf 10403094675)) (node (lf 69823350956091) (lf 1130531060154433562) (lf 69823350956091) (lf 69823350956091)) (node (lf 128108608413863) (lf 7674701301061115166742) (lf 128108608413863) (lf 128108608413863)) (lf 94568470110236)) (node (node (lf 120409073885339) (lf 12483280954) (lf 120409073885339) (lf 120409073885339)) (node (lf 1035937878814244998) (lf 1130517868833275972) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986798679) (lf 7674737337554715590692) (lf 7986798679) (lf 7986798679)) (lf 15301926998))) (node (node (node (lf 1204363) (lf 1035911484024733720) (lf 1204363) (lf 1204363)) (node (lf 10847144907794660253702) (lf 1117019159478976596) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12396644407632502259728) (lf 6272559594774731063308) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3490077)) (node (node (lf 112710479093893) (lf 102260219002920) (lf 112710479093893) (lf 112710479093893)) (node (lf 12550824083) (lf 138004682309640) (lf 12550824083) (lf 12550824083)) (node (lf 1826911) (lf 855780696156258324) (lf 1826911) (lf 1826911)) (lf 3391835)) (node (node (lf 86321931657349) (lf 1409150) (lf 86321931657349) (lf 86321931657349)) (node (lf 106115691421881) (lf 138000521789476) (lf 106115691421881) (lf 106115691421881)) (node (lf 66527500754985) (lf 999883785980084250) (lf 66527500754985) (lf 66527500754985)) (lf 9060401192)) (node (node (lf 103914386186389) (lf 119859653066816) (lf 103914386186389) (lf 103914386186389)) (node (lf 7047028805) (lf 138004683096168) (lf 7047028805) (lf 7047028805)) (node (lf 2056413) (lf 7674737340853250474026) (lf 2056413) (lf 2056413)) (lf 1106046))) (node (node (node (lf 9463472261) (lf 1035911485635477528) (lf 9463472261) (lf 9463472261)) (node (lf 10994520702000933650442) (lf 15301853270) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698569923) (lf 6125012663782550487052) (lf 14698569923) (lf 14698569923)) (lf 3260715)) (node (node (lf 1302673) (lf 136347495596072) (lf 1302673) (lf 1302673)) (node (lf 16577257623) (lf 1130488178797658132) (lf 16577257623) (lf 16577257623)) (node (lf 6510223393) (lf 1071971070456234004) (lf 6510223393) (lf 6510223393)) (lf 3449251)) (node (node (lf 1253401) (lf 126450683002932) (lf 1253401) (lf 1253401)) (node (lf 15235326147) (lf 1130517866820010022) (lf 15235326147) (lf 15235326147)) (node (lf 131407076245678) (lf 101166210138144) (lf 131407076245678) (lf 131407076245678)) (lf 126452897726516)) (node (node (lf 6375596059) (lf 109959619182664) (lf 6375596059) (lf 6375596059)) (node (lf 128107132035209) (lf 828744803935240200) (lf 128107132035209) (lf 128107132035209)) (node (lf 3195139) (lf 130855172702278) (lf 3195139) (lf 3195139)) (lf 112161730002968))) (node (node (node (lf 1237127) (lf 1026922980091314204) (lf 1237127) (lf 1237127)) (node (lf 792728653582860428) (lf 1117012562812010586) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8120885321) (lf 7674701295563557027852) (lf 8120885321) (lf 8120885321)) (lf 3408193)) (node (node (lf 5435957261) (lf 109962706092084) (lf 5435957261) (lf 5435957261)) (node (lf 105016045559979) (lf 1130512368188047382) (lf 105016045559979) (lf 105016045559979)) (node (lf 125909316706469) (lf 7305676347593705472022) (lf 125909316706469) (lf 125909316706469)) (lf 83572212269080)) (node (node (lf 84122707067016) (lf 981886979388653626) (lf 84122707067016) (lf 84122707067016)) (node (lf 112713432342661) (lf 138003608895582) (lf 112713432342661) (lf 112713432342661)) (node (lf 2023603) (lf 909835981346619424) (lf 2023603) (lf 2023603)) (lf 109960223178824)) (node (node (lf 87045020344130017658339344) (lf 119860458373204) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 114912724082829) (lf 828753600028393480) (lf 114912724082829) (lf 114912724082829)) (node (lf 3326217) (lf 8560181067388035842110) (lf 3326217) (lf 3326217)) (lf 8264979098121896673304)))) (node (node (node (node (lf 548883) (lf 1035940074682630168) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 136347495612500) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027448519) (lf 8560172030501967134728) (lf 14027448519) (lf 14027448519)) (lf 3227927)) (node (node (lf 614411) (lf 8265123215508996046876) (lf 614411) (lf 614411)) (node (lf 864788446912544912) (lf 1130494775062216712) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610379350219) (lf 765693303332274196) (lf 122610379350219) (lf 122610379350219)) (lf 3244369)) (node (node (lf 12013723795) (lf 15302230102) (lf 12013723795) (lf 12013723795)) (node (lf 11732417495893935505438) (lf 16845766688) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 135805726941383) (lf 1071965573032230934) (lf 135805726941383) (lf 135805726941383)) (lf 864776899690758172)) (node (node (lf 8043492070650799079562) (lf 109964048269376) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 44535120453701) (lf 1130517868967493702) (lf 44535120453701) (lf 44535120453701)) (node (lf 2039929) (lf 1044931881714122790) (lf 2039929) (lf 2039929)) (lf 9060728918))) (node (node (node (lf 1597587) (lf 8265123213309972791320) (lf 1597587) (lf 1597587)) (node (lf 1035923583015338118) (lf 125358956036182) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724066449) (lf 7231790286609372577804) (lf 114912724066449) (lf 114912724066449)) (lf 3277089)) (node (node (lf 7526974222789667537028) (lf 105558888153128) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 169328347742228) (lf 1130488178260787212) (lf 169328347742228) (lf 169328347742228)) (node (lf 69825364451415) (lf 936849887495585812) (lf 69825364451415) (lf 69825364451415)) (lf 3318163)) (node (node (lf 83572884127876) (lf 900825483422728244) (lf 83572884127876) (lf 83572884127876)) (node (lf 869299194305118384) (lf 1130512369127571492) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 66527500509225) (lf 7305658335394219212826) (lf 66527500509225) (lf 66527500509225)) (lf 126453166161960)) (node (node (lf 990878240020267148) (lf 136352327729216) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5436416009) (lf 792710509358055432) (lf 5436416009) (lf 5436416009)) (node (lf 2007229) (lf 108864000622662) (lf 2007229) (lf 2007229)) (lf 702645110390882328))) (node (node (node (lf 10000375941) (lf 85767678656540) (lf 10000375941) (lf 10000375941)) (node (lf 837765199746654346) (lf 1032278) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1531270608053633044) (lf 738667307118886924) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3424565)) (node (node (lf 1433739) (lf 15301525544) (lf 1433739) (lf 1433739)) (node (lf 1107986675349635222) (lf 1130496974890811412) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 123709958095056) (lf 7010456384819777716246) (lf 123709958095056) (lf 123709958095056)) (lf 3219847)) (node (node (lf 18143619768329) (lf 15033172020) (lf 18143619768329) (lf 18143619768329)) (node (lf 14161633475) (lf 1130507971483648042) (lf 14161633475) (lf 14161633475)) (node (lf 860241) (lf 114361021104160) (lf 860241) (lf 860241)) (lf 981886982408585274)) (node (node (lf 10671579287) (lf 1117002666804428872) (lf 10671579287) (lf 10671579287)) (node (lf 1044949476249747592) (lf 8191029983444245594120) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 3260675) (lf 130855843790928) (lf 3260675) (lf 3260675)) (lf 1035922482496585752))) (node (node (node (lf 79790579942186610048679940) (lf 105563585773596) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1433647) (lf 136354475212896) (lf 1433647) (lf 1433647)) (node (lf 8120967253) (lf 8560181039900245147660) (lf 8120967253) (lf 8120967253)) (lf 3178821)) (node (node (lf 9731940489) (lf 1008911881190768704) (lf 9731940489) (lf 9731940489)) (node (lf 9224227824150620029098) (lf 138004682424342) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9003056068993060733092) (lf 882802294054748182) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 900803497418096664)) (node (node (lf 101165338624136) (lf 102263037804602) (lf 101165338624136) (lf 101165338624136)) (node (lf 918844288368394372) (lf 138001998348358) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859795) (lf 936859778536783904) (lf 1859795) (lf 1859795)) (lf 126457528541286)) (node (node (lf 2617548835) (lf 136353133035604) (lf 2617548835) (lf 2617548835)) (node (lf 114912724033677) (lf 882802293115224072) (lf 114912724033677) (lf 114912724033677)) (node (lf 3260685) (lf 8191246189211708604484) (lf 3260685) (lf 3260685)) (lf 7379562404179991855128)))) (node (node (node (node (lf 1138821) (lf 1008889885857841176) (lf 1138821) (lf 1138821)) (node (lf 125355399856260) (lf 14630469716) (lf 125355399856260) (lf 125355399856260)) (node (lf 14966972619) (lf 1071965572092706824) (lf 14966972619) (lf 14966972619)) (lf 3162395)) (node (node (lf 1663115) (lf 981870489130188828) (lf 1663115) (lf 1663115)) (node (lf 105564995960976) (lf 1130507969201946632) (lf 105564995960976) (lf 105564995960976)) (node (lf 9224371956933029609626) (lf 909808493555613716) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3490133)) (node (node (lf 7748434236364146507923) (lf 14631141466) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953575583) (lf 134703462531104) (lf 12953575583) (lf 12953575583)) (node (lf 9076870068535266394278) (lf 1071971070590451734) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 1008892087766876188)) (node (node (lf 1286173) (lf 1116998268757901376) (lf 1286173) (lf 1286173)) (node (lf 57729796874311) (lf 138004682817606) (lf 57729796874311) (lf 57729796874311)) (node (lf 1153058410315284712) (lf 909828290939273254) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 1117015861950873696))) (node (node (node (lf 1409359877) (lf 1026943870544117784) (lf 1409359877) (lf 1409359877)) (node (lf 57727112224777) (lf 125359358738518) (lf 57727112224777) (lf 57727112224777)) (node (lf 8265082710607389065360) (lf 8191020978444014092300) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3260711)) (node (node (lf 385035) (lf 1008916274136809512) (lf 385035) (lf 385035)) (node (lf 12819308695) (lf 138000521592844) (lf 12819308695) (lf 12819308695)) (node (lf 123160269373598) (lf 7305793440084505690132) (lf 123160269373598) (lf 123160269373598)) (lf 3285391)) (node (node (lf 10256524826167014998022) (lf 981894675969933364) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1153027620096901296) (lf 1130496976098770982) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 136904835915977) (lf 7305793443383040573466) (lf 136904835915977) (lf 136904835915977)) (lf 11543830614)) (node (node (lf 990895282651824268) (lf 1035940077903855688) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 128106595147973) (lf 6051198663690790535176) (lf 128106595147973) (lf 128106595147973)) (node (lf 210015244697662) (lf 15973417136) (lf 210015244697662) (lf 210015244697662)) (lf 1026906487148216344))) (node (node (node (lf 13221666949) (lf 864785696924631068) (lf 13221666949) (lf 13221666949)) (node (lf 103915728511147) (lf 9150593986731289870426) (lf 103915728511147) (lf 103915728511147)) (node (lf 52232641372183) (lf 936825693675978764) (lf 52232641372183) (lf 52232641372183)) (lf 3359035)) (node (node (lf 1695879) (lf 14630469672) (lf 1695879) (lf 1695879)) (node (lf 16711688377) (lf 138004682407956) (lf 16711688377) (lf 16711688377)) (node (lf 140752589652176) (lf 101165136347158) (lf 140752589652176) (lf 140752589652176)) (lf 3408255)) (node (node (lf 2214797333) (lf 105565599039546) (lf 2214797333) (lf 2214797333)) (node (lf 11953868501719538221060) (lf 1130517867088445482) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1666396739890462770) (lf 122058139484192) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 900825487650652224)) (node (node (lf 14966579351) (lf 981894678385999944) (lf 14966579351) (lf 14966579351)) (node (lf 120410282221763) (lf 96766150311944) (lf 120410282221763) (lf 120410282221763)) (node (lf 3449251) (lf 936857586492899398) (lf 3449251) (lf 3449251)) (lf 83568521281560))) (node (node (node (lf 79791760605869320014209030) (lf 85767679016988) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11879702699) (lf 16644866168) (lf 11879702699) (lf 11879702699)) (node (lf 8120868889) (lf 6051207677487115059220) (lf 8120868889) (lf 8120868889)) (lf 3342661)) (node (node (lf 14026940553) (lf 1008916279237279816) (lf 14026940553) (lf 14026940553)) (node (lf 9224227823600260169882) (lf 1130496975293464602) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 57731273252903) (lf 999895884366594070) (lf 57731273252903) (lf 57731273252903)) (lf 83571944112152)) (node (node (lf 50029859659795) (lf 119859250413626) (lf 50029859659795) (lf 50029859659795)) (node (lf 98530627489893313900199942) (lf 16846274744) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2040053) (lf 792727003911766052) (lf 2040053) (lf 2040053)) (lf 123154631229524)) (node (node (lf 11476967587) (lf 1008926176989413466) (lf 11476967587) (lf 11476967587)) (node (lf 936861435992506508) (lf 999895883427069960) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3211535) (lf 8560199086184591867974) (lf 3211535) (lf 3211535)) (lf 8486367048604578218008))))) (node (node (node (node (node (lf 286725) (lf 8265042148516679974936) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 136354744336504) (lf 15235080355) (lf 15235080355)) (node (lf 5436465227) (lf 936849886690279432) (lf 5436465227) (lf 5436465227)) (node (lf 3178773) (lf 8560226109981379395658) (lf 3178773) (lf 3178773))) (node (node (lf 900799099506311300) (lf 10469670940) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819226795) (lf 16644030584) (lf 12819226795) (lf 12819226795)) (node (lf 12691792315561036808216) (lf 6051225691885624573972) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 3293511)) (node (node (lf 1812127763) (lf 119858310889556) (lf 1812127763) (lf 1812127763)) (node (lf 12953559197) (lf 1130514567479771162) (lf 12953559197) (lf 12953559197)) (node (lf 131407277777095) (lf 999900282413105174) (lf 131407277777095) (lf 131407277777095)) (lf 10200743947)) (node (node (lf 85232590957989897477251082) (lf 9150593969139103825978) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 113812943986883) (lf 138004682752062) (lf 113812943986883) (lf 113812943986883)) (node (lf 8121147479) (lf 1044931881579905060) (lf 8121147479) (lf 8121147479)) (lf 9060728916))) (node (node (node (lf 1204359) (lf 83571340115992) (lf 1204359) (lf 1204359)) (node (lf 10846892702916925472774) (lf 126459138850900) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8781650092566125297862) (lf 666609712812425228) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3375389)) (node (node (lf 1206980094371930122) (lf 136349911810076) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1466531) (lf 1130517864806744072) (lf 1466531) (lf 1466531)) (node (lf 15101305037) (lf 792723704303091732) (lf 15101305037) (lf 15101305037)) (lf 3277145)) (node (node (lf 46732801187861) (lf 15302230142) (lf 46732801187861) (lf 46732801187861)) (node (lf 21475369022) (lf 16846274592) (lf 21475369022) (lf 21475369022)) (node (lf 1908841) (lf 855768595756744730) (lf 1908841) (lf 1908841)) (lf 13691314216)) (node (node (lf 1279039888305635348) (lf 12885606464) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5436416069) (lf 1130531063778312272) (lf 5436416069) (lf 5436416069)) (node (lf 2056411) (lf 7674737338654227218470) (lf 2056411) (lf 2056411)) (lf 1117019160485757030))) (node (node (node (lf 4630618117) (lf 1035953268822163480) (lf 4630618117) (lf 4630618117)) (node (lf 10994520702000933650442) (lf 126459138850902) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1728595) (lf 7305586270103599759372) (lf 1728595) (lf 1728595)) (lf 3162411)) (node (node (lf 81605370723245044590002182) (lf 15301509160) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12013854871) (lf 1130517865075179532) (lf 12013854871) (lf 12013854871)) (node (lf 6510338129) (lf 7674755343157132083220) (lf 6510338129) (lf 6510338129)) (lf 3375481)) (node (node (lf 10268893331) (lf 126450682986548) (lf 10268893331) (lf 10268893331)) (node (lf 13356277955) (lf 1130511269750145062) (lf 13356277955) (lf 13356277955)) (node (lf 136355080077512) (lf 96768029392928) (lf 136355080077512) (lf 136355080077512)) (lf 9060384820)) (node (node (lf 6375612447) (lf 1035937872303784008) (lf 6375612447) (lf 6375612447)) (node (lf 128107132035269) (lf 7305577260705321746440) (lf 128107132035269) (lf 128107132035269)) (node (lf 141303889002688) (lf 936857585956028486) (lf 141303889002688) (lf 141303889002688)) (lf 83568655400984))) (node (node (node (lf 319495) (lf 1035913683047710748) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 125358956331098) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510272585) (lf 936845488912203788) (lf 6510272585) (lf 6510272585)) (lf 3309887)) (node (node (lf 1187857) (lf 136354743648296) (lf 1187857) (lf 1187857)) (node (lf 34638576050203) (lf 138000521674774) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007363) (lf 792723704437309462) (lf 15504007363) (lf 15504007363)) (lf 83572212170776)) (node (node (lf 101715094462601) (lf 981886979388637242) (lf 101715094462601) (lf 101715094462601)) (node (lf 125907571876035) (lf 138001998282822) (lf 125907571876035) (lf 125907571876035)) (node (lf 2056439) (lf 891820483057057824) (lf 2056439) (lf 2056439)) (lf 125357211574336)) (node (node (lf 53328528777241) (lf 15302459464) (lf 53328528777241) (lf 53328528777241)) (node (lf 981897982089117834) (lf 792723703497785352) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3227913) (lf 130855843856464) (lf 3227913) (lf 3227913)) (lf 1116976278525083672)))) (node (node (node (node (lf 286731) (lf 981896879154085912) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 123151745466452) (lf 1351717) (lf 1351717)) (node (lf 6375989323) (lf 7305793433487435923464) (lf 6375989323) (lf 6375989323)) (lf 3326229)) (node (node (lf 106507) (lf 1035913683047989276) (lf 106507) (lf 106507)) (node (lf 16040583343) (lf 1130488177992351752) (lf 16040583343) (lf 16040583343)) (node (lf 1794139) (lf 7674539170375017906196) (lf 1794139) (lf 1794139)) (lf 3244363)) (node (node (lf 12013707411) (lf 136350985551956) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956079) (lf 138004682457114) (lf 69823350956079) (lf 69823350956079)) (node (lf 131407143526599) (lf 7305793441184017317910) (lf 131407143526599) (lf 131407143526599)) (lf 85770967089180)) (node (node (lf 120409073901723) (lf 918844288031850560) (lf 120409073901723) (lf 120409073901723)) (node (lf 1035941177416278150) (lf 138004682801220) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16712130791) (lf 828755801064947750) (lf 16712130791) (lf 16712130791)) (lf 126452897726550))) (node (node (node (lf 1335435) (lf 10201251864) (lf 1335435) (lf 1335435)) (node (lf 10847144907794593103878) (lf 16643981396) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 123709085573325) (lf 792714907673067532) (lf 123709085573325) (lf 123709085573325)) (lf 3178785)) (node (node (lf 112711552835717) (lf 102260353220648) (lf 112711552835717) (lf 112711552835717)) (node (lf 29140480991253) (lf 1103463281961631756) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332690034775) (lf 891809493175287828) (lf 53332690034775) (lf 53332690034775)) (lf 3162463)) (node (node (lf 702645114753925252) (lf 900822184887795764) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 106115691389105) (lf 138001058660388) (lf 106115691389105) (lf 106115691389105)) (node (lf 8121032777) (lf 792723704705744922) (lf 8121032777) (lf 8121032777)) (lf 9328836648)) (node (node (lf 103914386137229) (lf 9150566950839874437184) (lf 103914386137229) (lf 103914386137229)) (node (lf 4899512329) (lf 5460866824533992112136) (lf 4899512329) (lf 4899512329)) (node (lf 2056381) (lf 8560181056392919564330) (lf 2056381) (lf 2056381)) (lf 136348502573176))) (node (node (node (lf 10000343173) (lf 136349643374616) (lf 10000343173) (lf 10000343173)) (node (lf 102816082665643) (lf 1117019159478976598) (lf 102816082665643) (lf 102816082665643)) (node (lf 14698569875) (lf 6272586616372495335436) (lf 14698569875) (lf 14698569875)) (lf 3309867)) (node (node (lf 1433745) (lf 8456405032) (lf 1433745) (lf 1433745)) (node (lf 855785096216887446) (lf 137998641659924) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 123710025212113) (lf 693636808134836246) (lf 123710025212113) (lf 123710025212113)) (lf 3473785)) (node (node (lf 18143619768341) (lf 704564) (lf 18143619768341) (lf 18143619768341)) (node (lf 13624729795) (lf 1130525563401519142) (lf 13624729795) (lf 13624729795)) (node (lf 16040706222) (lf 891803990382395424) (lf 16040706222) (lf 16040706222)) (lf 1138740)) (node (node (lf 4228112407) (lf 981894675970048072) (lf 4228112407) (lf 4228112407)) (node (lf 1044949476249747652) (lf 7231799291609604079624) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 3219847) (lf 936859784979284042) (lf 3219847) (lf 3219847)) (lf 94568201224216))) (node (node (node (lf 1368199) (lf 102265050841116) (lf 1368199) (lf 1368199)) (node (lf 846773498580123788) (lf 1035953273654001760) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5839069209) (lf 7453376395475658784780) (lf 5839069209) (lf 5839069209)) (lf 3440961)) (node (node (lf 2214731785) (lf 102266124795962) (lf 2214731785) (lf 2214731785)) (node (lf 105016045559963) (lf 1130514567211335702) (lf 105016045559963) (lf 105016045559963)) (node (lf 128108474179749) (lf 7674611229068567592982) (lf 128108474179749) (lf 128108474179749)) (lf 837753102634795032)) (node (node (lf 101165338640532) (lf 1008908577555529786) (lf 101165338640532) (lf 101165338640532)) (node (lf 125907571875973) (lf 138004279984232) (lf 125907571875973) (lf 125907571875973)) (node (lf 2056419) (lf 936857579513495584) (lf 2056419) (lf 2056419)) (lf 1008916276754251848)) (node (node (lf 87046200935750735069642768) (lf 15302492244) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 121509793849541) (lf 1071947979906400264) (lf 121509793849541) (lf 121509793849541)) (node (lf 3178765) (lf 7674755366246876266558) (lf 3178765) (lf 3178765)) (lf 1026922979822878744)))) (node (node (node (node (lf 548899) (lf 13691453464) (lf 548899) (lf 548899)) (node (lf 94569074278532) (lf 8456421460) (lf 94569074278532) (lf 94569074278532)) (node (lf 14966989007) (lf 7674737322161552801800) (lf 14966989007) (lf 14966989007)) (lf 3277079)) (node (node (lf 1155211) (lf 1026940572277620764) (lf 1155211) (lf 1155211)) (node (lf 105564995961004) (lf 1130496974085505032) (lf 105564995961004) (lf 105564995961004)) (node (lf 122610245001371) (lf 96766955618324) (lf 122610245001371) (lf 122610245001371)) (lf 3260753)) (node (node (lf 14161207443) (lf 126455380754518) (lf 14161207443) (lf 14161207443)) (node (lf 11732696719070832476190) (lf 16845832224) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 135805726941351) (lf 7674755344256643710998) (lf 135805726941351) (lf 135805726941351)) (lf 85770967351324)) (node (node (lf 8043618172539944263818) (lf 112163071623232) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4899528773) (lf 1130525565549002822) (lf 4899528773) (lf 4899528773)) (node (lf 206716307161192) (lf 855785095410728998) (lf 206716307161192) (lf 206716307161192)) (lf 1008926172627337306))) (node (node (node (lf 1597603) (lf 119856968712216) (lf 1597603) (lf 1597603)) (node (lf 22542605918217) (lf 14630469718) (lf 22542605918217) (lf 22542605918217)) (node (lf 123709085556881) (lf 7305577262904345001996) (lf 123709085556881) (lf 123709085556881)) (lf 3326241)) (node (node (lf 7527046280383705464964) (lf 12885426216) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416606375) (lf 137998104789004) (lf 12416606375) (lf 12416606375)) (node (lf 105784551419033653416149022) (lf 1044936278552674324) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3514795)) (node (node (lf 85771907383428) (lf 981890277923356724) (lf 85771907383428) (lf 85771907383428)) (node (lf 1153027620231151800) (lf 1130514568150859812) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13282196222757367775272) (lf 7305676349792728727578) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 136348502523944)) (node (node (lf 990895282651873428) (lf 12885934144) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 57729796874249) (lf 5534689829625983565832) (lf 57729796874249) (lf 57729796874249)) (node (lf 1810621) (lf 114361558761552) (lf 1810621) (lf 1810621)) (lf 702645110525100056))) (node (node (node (lf 11074117765) (lf 981870486713860124) (lf 11074117765) (lf 11074117765)) (node (lf 837764100167843978) (lf 1026943874973302874) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6376054855) (lf 765688905285763084) (lf 6376054855) (lf 6376054855)) (lf 3473717)) (node (node (lf 1695883) (lf 126450683002920) (lf 1695883) (lf 1695883)) (node (lf 1107989974287171734) (lf 138000521658388) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 140752589668572) (lf 7305604289999667413014) (lf 140752589668572) (lf 140752589668572)) (lf 3416479)) (node (node (lf 2214797335) (lf 16643981364) (lf 2214797335) (lf 2214797335)) (node (lf 15235375299) (lf 1130511270018580522) (lf 15235375299) (lf 15235375299)) (node (lf 24696914000) (lf 127555160834080) (lf 24696914000) (lf 24696914000)) (lf 981886982677020730)) (node (node (lf 12819095707) (lf 109959619199048) (lf 12819095707) (lf 12819095707)) (node (lf 1044949476249731208) (lf 693629111553441800) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 3285391) (lf 936856486981271620) (lf 3285391) (lf 3285391)) (lf 94568201568280))) (node (node (node (lf 79791760533807327459983364) (lf 918844285615931420) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154468903) (lf 15033417824) (lf 3154468903) (lf 3154468903)) (node (lf 6510256153) (lf 1071965572361142284) (lf 6510256153) (lf 6510256153)) (lf 3195205)) (node (node (lf 11879456909) (lf 125357211877440) (lf 11879456909) (lf 11879456909)) (node (lf 9224227824150620029082) (lf 137999044313114) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1099004218327990436) (lf 891809493309505558) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 112160387686424)) (node (node (lf 1269787) (lf 8265123232001670463546) (lf 1269787) (lf 1269787)) (node (lf 1026930679425286276) (lf 138002266783818) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859763) (lf 130855843004448) (lf 1859763) (lf 1859763)) (lf 136353133158520)) (node (node (lf 2885984291) (lf 119860458373206) (lf 2885984291) (lf 2885984291)) (node (lf 121510062301325) (lf 891809492369981448) (lf 121510062301325) (lf 121510062301325)) (node (lf 3293453) (lf 8191291225207982391364) (lf 3293453) (lf 3293453)) (lf 864774696976515096)))) (node (node (node (node (lf 1204357) (lf 125354526801944) (lf 1204357) (lf 1204357)) (node (lf 125355869642884) (lf 1117012562409111636) (lf 125355869642884) (lf 125355869642884)) (node (lf 16040714443) (lf 8191291192222633558024) (lf 16040714443) (lf 16040714443)) (lf 3195163)) (node (node (lf 1155085) (lf 1026943870812553244) (lf 1155085) (lf 1155085)) (node (lf 105564995944592) (lf 1103489669972656136) (lf 105564995944592) (lf 105564995944592)) (node (lf 9224362949183415074970) (lf 936830091722489876) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3539285)) (node (node (lf 1220629) (lf 1117012565899018330) (lf 1220629) (lf 1220629)) (node (lf 12819325103) (lf 138001997414432) (lf 12819325103) (lf 12819325103)) (node (lf 8781695141208057757862) (lf 1071984264730181654) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 1116978478555529244)) (node (node (lf 18143888236565) (lf 981890277923536960) (lf 18143888236565) (lf 18143888236565)) (node (lf 44535120453641) (lf 1130517869235929162) (lf 44535120453641) (lf 44535120453641)) (node (lf 9445854497302812360888) (lf 936849888703545382) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 1117015862219309152))) (node (node (node (lf 2483101701) (lf 8486511163792654336024) (lf 2483101701) (lf 2483101701)) (node (lf 1333122667058085924) (lf 1035951066443415638) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 941365585509941392) (lf 8559955859918876213260) (lf 941365585509941392) (lf 941365585509941392)) (lf 3309863)) (node (node (lf 385031) (lf 125357747929128) (lf 385031) (lf 385031)) (node (lf 12416508055) (lf 138001058463756) (lf 12416508055) (lf 12416508055)) (node (lf 1008928926708908190) (lf 7453376399873705295892) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3457393)) (node (node (lf 84023517438318590189256710) (lf 13422362676) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1597507) (lf 138000521805862) (lf 1597507) (lf 1597507)) (node (lf 136904835899593) (lf 7453376403172240179226) (lf 136904835899593) (lf 136904835899593)) (lf 126455381057638)) (node (node (lf 1302559) (lf 13691846728) (lf 1302559) (lf 1302559)) (node (lf 110514274869385) (lf 6124985639985762959368) (lf 110514274869385) (lf 110514274869385)) (node (lf 1720444884563509310) (lf 891817191635730494) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 8486204919017992585240))) (node (node (node (lf 13221798021) (lf 94568469659676) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292621) (lf 1008926171754922074) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510272597) (lf 999876089398689804) (lf 6510272597) (lf 6510272597)) (lf 3391803)) (node (node (lf 1433759) (lf 1117012562409111592) (lf 1433759) (lf 1433759)) (node (lf 16711622809) (lf 1130488178931875862) (lf 16711622809) (lf 16711622809)) (node (lf 1594330349826490402) (lf 855766396733489174) (lf 1594330349826490402) (lf 1594330349826490402)) (lf 3441023)) (node (node (lf 1677893641) (lf 8265042167208377647162) (lf 1677893641) (lf 1677893641)) (node (lf 1459205866317692932) (lf 1130525563669954602) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 2023669) (lf 127555697704992) (lf 2023669) (lf 2023669)) (lf 105562176651328)) (node (node (lf 14966841503) (lf 8486511190180933402696) (lf 14966841503) (lf 14966841503)) (node (lf 8043708269824413548682) (lf 101164196823048) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3482023) (lf 1044943977549987910) (lf 3482023) (lf 3482023)) (lf 83568655499288))) (node (node (node (lf 110511187370117) (lf 981870486714220572) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879702695) (lf 1867902) (lf 11879702695) (lf 11879702695)) (node (lf 8120967241) (lf 792716007721582612) (lf 8120967241) (lf 8120967241)) (lf 3162439)) (node (node (lf 14027202705) (lf 13423181896) (lf 14027202705) (lf 14027202705)) (node (lf 12953559227) (lf 138000521707546) (lf 12953559227) (lf 12953559227)) (node (lf 131407277777123) (lf 1044931880640380950) (lf 131407277777123) (lf 131407277777123)) (lf 83572212547608)) (node (node (lf 50031738740763) (lf 9150566947541339553850) (lf 50031738740763) (lf 50031738740763)) (node (lf 98531217785703672605851654) (lf 1130512370872401982) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007269) (lf 101166882258980) (lf 2007269) (lf 2007269)) (lf 15301926996)) (node (node (lf 12013838499) (lf 125358956970074) (lf 12013838499) (lf 12013838499)) (node (lf 990906280989769868) (lf 1044931879700856840) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 3244303) (lf 8191291226307494019142) (lf 3244303) (lf 3244303)) (lf 105563317338136))))))
set_option maxRecDepth 524288 in
private def p26897 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c561478f138832153a304c6090daa179270cce19151d3c46212854e9e1f041c7764f0d88320392785c34500313c2607a8edc9e0f0a3c2a74f05821a3a6255bc1fb042d2ad655b8f051562067c55a4f05834a06845664ab7959e2bdc0d18ab69e0316a47804f0380d6020c068854e9e030b6c1914eff81c2153a103c2a3040d3bae7758adf03822b8277ec13d020e040c56646478da6191a77dc0f501053be60ef84c29def169c5ad8e4b16b13bd6362863a9de7059c0414ef18c66179e36285e69ddf019409e4eed80ca031c75e8144840f0ac410382e89dd7070c0e48af69dd31b542f84ee780ae02ca772c6d50c913aee75d863a9d9b019c7664ee388423b2a770c1c10342031c0518edf8bf61b4c2f74edd812e01340594edb80da16bc2d68ed9010a058c0db4ed98b5e16b4026804f03753a262098e888bb71a2406385db0c09174e2e98ed78bfe031a76ac0c706fe17fc769c6c50d053b46033806916913b3e15e8b7a9d9b07e41144e89812e169c7444385868a11741c24ecb8b4e130a10fc099043d3b267258b969d8f185409e4ec580ea001409e4e2d80a238b2761c04f01053b0604e841301c93ae675c80c69d7f1b1430a4ebd8c2a3aee36285fe9d73180471f813c9d5b07240e68af29d2302440498afc9d0f1b4c3084e8380ca00fc07781551cf301d4739c0c71cf2178a311c6bd0c45395e2d785ab0b5203347394b3396662a4c1cc8b3496fb16a410182588b97395c2e54add83ee024c1fa83ed171e2e8c02583430031175e753862e8b973a4459d85cb1d5a2d442eb823704722ab45be8bad00d60134041808707960f140b38169079a2c9c5c78b9d15ea2b745d48e2308b613342298a0e8baf3a0c7488b3b16a207d403385cb012e3ab474385a916e20a0412f8b61012609dc2eb8eb906460cbc113863b0d8a3a6c2ff80e5080a031a75cce870b96097c5b082770126019c0ef8bab1cea3ad606385ff0ba618ec73e45d796a23a1c2e58b7104be2d8413b8e910ade15cc1068b27167607d404b8ead01de03cc5568ba9009a3ad40ed81d715ea2c3c083806b00ce089c31e80830bae053430b813c9d6b01ac14085a90ae615c42b78567064603941978413082a387c04182d506b2051c1004e918b963a1c1338b708c733a4431c4eb3839204f2745c53b04393a0636986388b9f01ac04145cb8b96034c74545cb95923a1c7598b2701d6023c2d785ad1d6a09c474581df03b6075c5d58af5161e06e40d085cb029a05540a78eb88b97041c0328e81027a184430985cb0b9e18bc30f81ef030a12c44544e8b9d0e3acc14085a91d153ae656e8aad00b6393a745ce8b06453ade36a861e9d6b2b247438eb3164e03ac7408281011e16a42d3825b04b22cec0198037008a3a6458781a1014217bc2e5861d1d6a0c8c07081df03b60f9c5d58af51746041c24881849d6b3a1c7458eb38b5e16a4137827301360a1c7574eb184e63abe0fe82589d5b3a1c2d480cd019e0c8c1498b709d57169c72583f107da2e745c78ba906820e547528bab1d5310742614ea78da619fa752c40900d2073406385fb0bfe172c2e986930d0610b4257837c9d47187c36a85fc9d0f3a1c5be4ea18c5e07ba74fc5a90b4e3a7604c81969cef39dc0d0809715913a6e2b9856700da01bc16a4e878b523a1c5b8832f0646033414a4e9983ae39a274bc6170d7a18f274ac13d00ea3a4e3088e918da6178a747c6311d1b1b543044e8b865e2df2744c3ed07c538ee04e8e3a8bb3176431f4e8785022dc2742c04d010539ee31f80c70bb2180a10fc5a90b4e39ea10cc2190042087a741cb271d0306fc2d485a70382070c5878af51cff026473d4e7d83f2089a73dc113033539e636985fa9cef06740cf81a115ba2b2402a80b29ceb169c208840f0d7f2e747258ba2811301ac04445df8bbe1afa739c33d064539c62b7856100a2014c27b4e6f80e20d1c1c64e6d806e085a735c0531c3d39a62d485a71ccf02640cd4e0b8b06382a72bc2bb16f9081e72b865c840b0814103857a815302a42014e658b0616fa731c6c91cc31b5c32945dd8d96177472fc66f064d39762c8857d0b860b742d04e5b83fe00e22f0c5e10cd5396632a83290bba19ba72bc6db0ca11a6e366869a8d571b6c3554e558d9a1952222c28504a510ee21d80d10889394e00f803506e9394617b8e47013607f414382529c9f01ac726c0fb0105392e04e841b069e0f9a2d2c5c10b49392660d8c210742305a17dc5a906020bea723c5a905f5391618285b898370ecc1cd8c1a9c8701c41c440018012001400084090736116c1be813f1c831a1471fc6bd0c2d14061c585010a1615ea100c0d701ba00e20ffc1ff040215ea71ec07108360e2271dc41d07cd38e6038859d0b1e0e4271bc42501c938d62e185a49c67163c2d14e31806a04da357c6d30d5d38be25384029c5b01ac1e680869c5715f42d24e2980d603ec0434e2780d60f2c0434e2585061542711c5ab0b5a1372710c4d1099e16e270ccaa509222aa225ec09d0692386225cc4bd01c212e270ac4151c29387e03580fd0792021a70ec06b082a0f0c1c54e1b80d603f41e480849c330fa420983de9c2f10541e183889c2b0f0c2214e1389560c242dc4e11895616e2707c4a70b7110e6218843901c938362c185210a4e382e2cb85bd1c131b1c36cc6db0db1) (q (ReplayFast.packedGroup 6 0xcaa108cf1902d9081e3e4831300e604240b585a9131a256416f8a87043e15cc2b3820705b2088415187ad013215842b782110562195c3608645047e149c29a852d13d62a0c53f823109e613c402f8367007204340b642118f920c4c039810902d616a44c682db136e2564108821f0ae6159c10382d9054616bc10788f90aba1b6c32e82eb0bc3090c135827101ee21a22aec65109bf0acc124c11f02d9084615185e0840f0c2c15d81d7040e3c0411b8281167d05ae10f85730ace05ac78282d282130c4c108810901c2037c12483118a9e2c9a124c0df02aa3c9a084c313042207640eb81bf0ffe1b1c16e8325043e169c42888370fca213c124810915e612c44208f2b15e9042607788510b0616a43f882a3062602643e485a70622040400a80130212040c0cc8f23033a196c0f686730c661b4436186c511d6157435c852d09bd0c4607785a7106e16a442880630626026409e86110da618bc45b81f1033a12c40cc810d1e7a2b6a124c5a7106e214459284b110823cac59342118ffe1b1c16e832500c60c4c10f80990f92169c2b985670b52065c734819d0202043442488510fe21c1c3f2884f054621bc45b8acf159604f430b83110d7a02e43268b15065e237416c8b1104fe08445be824916252b2e0e881cf1cca0ba44c2c6dd0cbf1b5c32f4311807a0a8c03186110c2e1b4c35e85e30c9a01dc29a88eb0d921b5c329865f05620ba417582110622092245bc06301de070c0f6813d11573afc319486f8ffe1b1c18988490fca1c1c2d487f110a2087c57080ef15ce0c4c10f8ae10132169c2d48197033a0c943e485730ace0cbc46e82d911562b8c13f81c5062208445be81ed15ca21bc31a48499cd2043410f88488d8f1ffc189821f0b5e15cc2b385ab067a0b4c78281d711ba1b1c424cf171596056c57046c78ae6159c189821f05a63a6c14082d50f923a6401982350b52158418585ab10a21fc43f282a305d2197436d86c7116e213c2cf8539109122de475823d165d1ffe18989851dce1ffc19385a90fe2214433686710dae19cc32f86e105d2156445b85be930b087c4c24acd819a0a724c2c0731e610c4e1898afe91d3117c420431386262b342b98567130a01ac02780fb010e020c0b4816315ee2b7c1698e4d063a23a45858af98b5a169c2d584b9098610c426e48e98b5a16ac4744985951e261478f898506261f242b985670b522be456f82d305b60b7457b815510a21fc442787e505460acc32d86730da23d0257cc98506262b34036810b1e5a2be406f814a95f326141898acd1e5a042c3e485af0b5a3cbc57d823715f2016c09781b91e7303dc79c4f2f857e2c0277ec6690bf13b9e2d48f42930b39344c2438980e210541a383889c9b16b42d585a905022bdc19181db03be2b7c58584d71e5d26161898acd0f9215cc2b38b03130a21a41688afb1e4208dc085816515f226ce02d8134930b16b42d585a901fe2c2457b84dd099a261453b830d136522a657c887581ee099c14a486984fe0a72189cb0115ee0c4c0e28eeb057a2c0a189caff0b5e16b408f81b716020c4c16d8869156a228c57c8097029a21d458188a9057e09fc56f8b7d00ca3bf457e8e910c2e09e40fb886f8d7a21ba454c31316021f2457d8f21046e059c547487595fe16bc2d6811f036e2c0418982db10d22ad44518af901ee053415d82bd05022bec56f829500ce07d477e825f0c2e2bf474886bd04ee21be326824890d316a44348875115221bc465c2a3061a1782451c09701ee099c77343139602228c57c8313023e16a44658a8f00d639340288efb01062ad406780cd10ea22a44378323061a2c0a76cc8b10cdd232e76c83130b5224cc4ac89390fca0c340a888cb16053b667a28ed9151d3d16451831302be16a442887f10ffe0c3410348a386261f242d488a316023b64547823715f60aec15f8b0315be05447a1c8510fe20c343ff4ed9823e3cf4726c06b0b5e16b40dd8ed91df50c4e18988a38fca057457b431386262a3c08f8e4d02422bfc03585af0b5a03ec0db80831ce2228a726c313151e01ac4248aff1ce2393279fc203050a0962189cb0105ba047c3e485a91e7e21443f887070fca213c18986d70d923d0629888ea86270a8c03187c90ca6197c15882e905d6084411b83110626092457d864b057e1b1456f86151df93cfe0ad8af69e7b3cf40908125110d3cf641181270f813cee26284b89e4f087c7934f3984ce0a6279bc6c10c893cd600f804d1e6706f40cc4f319e622b840b08a8c9e6305640ab8a909e5f11642648a409d87033406c8ec29e5b16bc2d58165066d3cae2d785ad0b560ce426c8f2985063c4a793c0e11e4b153c57a48eb8b06165a46ec0990b4e16a40cd81970b5e16b4019801f021a237410b48e98992116425684d71481237613381bc91b31b74356c6d70d59232e15e8ade916f169c4288837096a20ba458c6cd0d95180e30180c691572c0c10f8ae88f9316a445888eb0b5e16ac455830b061a22dc19b82dd05b623a43e4847d119522ae2d488b10b4e237447588d90b1612d42df86dd0dae197c4554f2385460aca47cc5a911e624b418688f89e4315cc2b382d89e3f0cbc58045e185d20c9c2f0865c9e3b162c25985be9e370a8c158421f83aa087a78cc0990b4e16a408681ab03313c5e0aa8151159d22ae17482a31155) (ReplayFast.packedGroup 6 0x39344db831492eb169c2d4898112ea124422e8aee9cdb2b845874e4d84f22d825cdc87506f602843618ae1037e10442048b47161e2d842e58bab17523a245c381dd15920b9c5938af5034221be0aa886e971b0f9c5ad4b8b8bce1a52103c0e101be081a126c27905ce005c1264b7d9c962e825b7c155020e1b1476348b782aa22da5abc1550c892d1e5ce840d17452cce2fd80c696633a245c04b2d857e2dca050c0e101be153c0504ad796de141c5b3463d85ce25da050c0a103b618f455fcb5104f62e1a31ec93f0142076c31e8ae1037e037c06980630b522d445878b87175639d404880c70bfe1b1431d8abf16c209640f981fd167608dc1134abf95c22c3c04881bf00c639d406385fd0daa192417381f9048d29fe7648ba0927f03bc59348a99cf608a2050c0a114fd18f62b9856703be077416c40a1965a028406680df162e214458a461186160b62050c0a1165a184407080df15ad1846570861115fe2c0419788a88c2306fc0aa80ef00c6041c32288b70c22185c0ce81a10da61af445485e30c7a2cbc49f832f157d2cbe0318237007e01d255fcabf11462cba596c13b1e412ca6173831490eb038406f854e90df041c04881830fff169c30f86d50c623cec0f740a1864a05540778ae1037e018c43a88a915f6024432286110c2e1b4c35e85ef0c021ffc0638b2d165200fc59f8b4310de028455c4b2d95c22bec04880ef167e228c55c803b01411ffe3ff8b3e91532b8406680df11520a7457f48a9837e22a40aa80ef00c6191430886170da61af42f1863d032e2af449f803b046e01d2050c1a101412cae5b08257167522a60aa81bf019a037c03188a90c8a184430b86d30d7a178c31e8b47046e0a7449fc0e101be24e40fc8277045e13ec2a98b7090eb0c9457085af0b5a06e459688a9012216bc2d68ae10372018c0aa81bf1152191430886d30bc6185c35e863d168e08dc30a86c50c42041c0ce80df166606140c1849110ea24e45b6824303be1b1a43ac0df109221d459c8b2b03be24fc5984b4782aa03bc0df80e101be018c31f807504ee001c01f89390456212427d855316c122a60aa80ef15c206fc06f88a90c7e09dc57f884915f922a657080df046e22a2599c19d02aa03bc57081bf00c6169c59986bd0c2e18d4322814303de2c1c2628e4b09722c1422e8b0a9667055407785e9168e2cca454c8a915fd2d1e30085af0b5a2b840dc80ef037e038406f80d300c6169c2d48041168e392c1f18e8907e202c45c58b8d04aa10245ab8277018d2d1e01f80df168d2cce2d785ad15c206e40db80df00c601cc03a8077046e2ccc5a3cb3710ea2da2599c05501c2034c2d38e4b07c60f9c1f88b33016239b2596c5af0b5a2b840dc819d02aa03bc09d81bf01c2034c03185a715f6024408386450c22185436986c50bc618840c28b2d1696392c1f18e8907e22d245a68b47073e010403b4b2d8ae6159c2488b4f03be0b62588c27916c50c4607080df01de0c42570c17702112b7e07080df081a2e5c5d58adb8a32154a56bc54f16a12b460318041076201da565c519131a2cd411e8b9a950713ec11a4a7f81c2037c79249b7864a0a724c6c0e101be14242a9495d81de2c5231fc06312ba1ad431f82270026001c74a495d80c617ac30c8ec492b33aec116493f820e072404982e70306191475f86208c9f1ad432749398b522cb45a9809b1d5d24ce08588f284af07f412b48f984fa153a479c06d03ba052a33cc6c50cf123760fe826e919719a4344486f84ea03dc4248b3d04f22d14428c32f0539212604b85a904be09523ffc40516a21fc6141854e8f933b7c063470780ae098436dc1fd042d1b362fe80c68d970b9c0638ea303051b1e5a982e716c51b0e04d85e084af16a404d825b04ad1b0617381828caf018c07486568cbb00ec01e8ad11562228c56b4657814201dc32ac5e70be51916083813c8abb0b9c1234535889612bc24942af8b52075c108c2810645081e2a78b70832f037c566416b8126091a084c5730ace1f24189821f032e042416c81d711ba084411d8b3e82131f2415782070626065c32b855d00e604240b582db0c8a195410e85610ade13c410f80990b520884037865d0a6a05b4086803906ce25844ca88cb127d1976475823f847e3cdc36746458a4e084618982070aba087c2b9856704220b641858e0a84231f2415782070aba23ac36786c10c8a088411f41978626087c0cb809900e616bc2b98567021205ac32e82d90bc20844138465d8b5e075c7808287050209aa0cbc2af062601cc32e810902d60b6c0cb81d71e020a045964197843e15cc2b382d9165a02642d785ad0b4e16a413f8295019a03dc0cb86b99cd204340de465d8626195410b8657843e15cc2b3803303f63a6416c4655813216bc2d685a70b52007c02d80571e650abe103855d0f9208f418980730b5223ac36586cd0cde0424157816b05b624cc49c8653861a0c9a326c27d04b115761898073021215740b582df12ad15761038109062601cc0b582df05b616a44da88cb13150abe3e4823d041e0424189807302d60b6c103821f013216bc2b985670b5223ac32686cb05460abc366895d11e619bc193830b05b217842ae82711e322b52326c7c9047a0c4c0398109040e23ac36486d70ca6087c26f45e18b523cfa2aec5af0bc10bae32a86cd0cde))) (q (q (ReplayFast.packedGroup 6 0x10b2103c025040e192e2e58b86840f081c325827d004a2dc2325c02516c1081e2e48025040e1b043254207813a02842d480e701d203c41038259005203942098b6b10922b1a325c02506162afc2e48e75039a024403180c70bf61b4c2f7864a90a700ec052464b813a024405085a70b522d8412c803703fa0f9459d8eab007e029456445f192b2031a2e4c02509222e8a122c0d1053905e65bb832f16d100960128179048a2cc2125c5e70c9505e601282451e2600940bc824585062db20bcc1790a9d05f62038063068a05f20bfc06302fb0e7c1bf4179804a2e845d280d708462e5c1a2839f02fe2e140bc8b5f02fa3b3c756417d873e00945d08345080e018c1228ba1080e03c404880630d061a1436286bd0bfe185c0638277169e0b245928b57049505e62d48ba501e2024403185e104b22d3c0f981fd167208dc01f80790bc61b4c2e4801902fa05e42f8417f804a108c5cb839f068a035c20380f10122018c0e5817f16be09e42e9c0c70bfe1b14341824586fe060627d854a82ff018c2d485e104b22d3c0fe827b10de2ce2012c17f004a0a0c13a80e301aa12440e680910b4e060472583e31d120fa41f3833f10a6152427d8b6700c610442e9824490a703a455e424580c61a0c1bf839916c906061418b6882ff0094141827501c6035424885a716d2392c1f3833f16d62b045b340259e26153c012817f092216b42d585a90846107c5c88aed049625d422e84b109b225ba0bfcf13166205fc13c8491039a00940488063173e03c420580c70bfa17fc36a86c50c921a0c2a78b9f08160374122417f8922073404885a702fe060404e841f00560f9a122c42317220e7c1228246862305340a5424580c607cc00b81f906fe2a0c5a5418189220734048817f15ca2aec77b417f8b522e7c5ad840b0136178412c896303e607f4571402582fe05ec0c08245004a214c14783111709214e57980a10b520c445c28323064a22dc5924025804a214c141828f16c52b8601580e490a72cc40128491048a06040bd80a10b52092c5c0828f06460c9445b8b20804b12442d385a905ce2b8401480250056036c06e8259171909160c0817f048a0c447678b848be32e9404884070be22d7c13b8eb48be30f640bb85af0b5a2db442483ff0372214a188c0910b520b9c5af809b0bc20a245728259169e2e840f981fd04f62ce411b803f06223c4c5d2431180c603c420388a9018e13ec2fe85530daa108c2e68f0b172d09160368ae1048a3abc1478b34848b01b45708491030205ec0bf809100c6169c2088aef166e10a420c8f1506222e04074803b013a0f9c19f80a30be617c436286d50ba217f400c8245018d2cde248806d15c216b42d38aed013a107c1f183e7067e0d24201809f166a09d41478ac106212cd62488aed1663107c2a74aef95de106456e8f0716a92bbe03680a10b5a169c576809d083e0f8c57283e716aa0d2414782bd0806039407b8e5695db2e0415e8b7695c312440bf80910b520b9c5708b9b01361784144825903e607f45728b9115c610542a74ae58b52026c1448259006e169c20f83e695c7018c5c88b9f16962cdc21180f1081609ec11b855309f622a2570c2e702fe2aee208809100c62aec214841915ba2c4c10380ef00763b8413a854e95bb1064565c2890a9d2aee2088491012202842d685a70b52258c04e841f07c60f9c01b833f0692100c04f8abb1582081c144825895830244078839f1d492aee2d4827501ca096407b8b5292c7018c2d48b2116b62e7c077809b0bc20a2412c839f169607f413d8b3710df031c11b803f0bfe179c03c47ff9756117457a461595923a245d44311970a2e0c56084911661081e5af8abb16ba12447448b5a81430c440508ae101c2037c5728207160a2b6c736420790ea18540ee81df040e2b8405086c31d2206fc03187ff15ea2e1c08382e7031218845b78b268fff21d405086c18d862d8230ac0a10d8221d406f80e115ca172c30a46c190ea02845728b7d040e2b843618e91037e018c06385cb0bfa1b54324861f1d2206fc5b08b8705ce062400982468c0b1814063424b95e61244577420795ca02840df80e101be3b140ef81dd040e1b041258adb170e0b9c57a886f164d092e0ee81df15ca2b8405086c31d2206fc58f8aed049605543ff46c18d862d6456d8b608c2b185413c8b7f15b62e1a30ac6c316aa2d6456d8e4c84972bb45ac8b7f020e1b02103c61510ea2c9c05086c315ca2d841038ae11d22033403181a1018a05e40bd85a90d7e39dc564840704ce2ea44b1824b16762b7432586c50ba1185676281dd03be02843618acb0c2a2ace7268b868c2b3b140ef81dd15962b8405086c31d2206fc03180c70bfa17fc36a86c50c921854593817b033a07741038ae101421b0c74881bf00c606845ab8ab311462b8a565c19d15ca081c57080a10d863a440df80e101be154c56d8b1f15da2d645bf81a104f22b144518acb1d062cd25bec0e101be169c2a78e75172e2b7c5be4ec595ca21d475dcbab09221afe2d386be9d5f169c5bf8b851c9612445c04b9b9dee12445af4ae590ea172c5cd8875170d2b56589819f15a92b8e5728ae303ee091a751c06302aa04fa74ac10b026d2e6e05086c310ea2d8443a8e6d05ce2b8405086c31d222e6c0df80631c9a031c30086bd0cca081c06680df0d86) (ReplayFast.packedGroup 6 0x1afc25f8adb16562e4231ec16514d6258c31e816504fe1b0c037802501422a0c2a7864b16c2169c2d4875695072bd420c84231729258e4b18ac512c60594164863d004a172c2d38419157e2bc422e8a3692c7059413f8a830a9e192c048806302ca1b0c13f863d1506153c55980c700de009405085a70b52258c3abc2e70eae039407f8ba8957f109420c8ba4950718f40b286c3004a2a0c5598ad50c952a0e2d385a908322e0c5418b5c8c7b059431e8a6b83962d5a4c0c4c316991e5e26587968c7b18f40b2827f0616260455f463d930218f453580a10b4e130c5d5463d82ca1b0c048806315da2acc063864b095a18f2576c98114d72bb40b248ab915607c24c0cb170b962c5c0b282bb084a2dec21284290b5616b426c80250b4e29ac52d84b3146d25b62d385a9130225dc259896c962f059458b81cb03922cb45744b17962e192c0b286c3162e2acc56a4b1782ca1b0c01285a70b5210942118b4d162e2dfc5418b58969b072c0e68b84969310a42d685ab099613645a44b17883e10940b286c30122018c5a68b17018e2c6413c8b12969b10a40b286c3004a024403185ad0b56136458b80c71692132c5c2827916bd2d262d38a5a962f059413f824d830217fc36286830bfa1b5430f817d02fe2df45c0416582ca09342028ac4849b09340b28ac585020c2c55fc54f0c9529fe05082810b520c8c1978b16849b09342e58164849b02840b282810b520c8c197841916f2059421185a905020284191832f049a2dd230ac2771cf909360b2841f0b520a040508323065e06045bb834502fa0094048861482cb093453f8165049a2e0c20c864a849b02842d3824d080a130c55f8e7517552afe20287f0849b072c0488063049a1fc455f8ac495c303fc344424d849a2afc5704af5973a10545d44ae183962b560488063158b031c01285a70b52258c541c2e712f9093607181cb02ca0244031841f0832108c5cf8b4d172a0d1413d80c70bfe1b14341818107460dfa0b2c24d02ca02842d38a8309852ae6340868d8daa1a32126c24d080a102420387f10d7d09360b280a10b4e09342614689813609f407243e3813a0f8a126c165084a2afc126839f15c1093621280dd0122072c03180c70bfa1b5430f85fb0da6178c01280a1049a0b9c0c48101000a041c03b831115e9093604881cb00c6258c063416582ca09343ff868914ff1fc432547ff8b4e102c2038a7e8d1309343f88abf0122072c031863d018d09360b2824d16fe108c325424d880a0594012809100c6072c1268abf018e1a242fe86d50d1a1014012809107b61afa344c5fd0daa187c0e5802501221a22126c1cb080a024420f842317222d2413d80c70bf617f436986d50bde192434683db001209345ac8207014a2b120b2c1650fe2192c0b287f1157e102404880630396031c3f8863d885216ac2d684d9004a169c2d48bab164e258c265863c82cb059432580e308120094048841f17020d1430a865d830205f230ac6810daa1a341ed4165873e102404880630396185455f80c70bf617f436986d50bc6187c55c87ff01ba00940bb80a100c616bc2d685730ace2b540a582d1029a059403b81b7007e197255cc5ff0d8a1a0c2fe86d50c3e072c1cf8409004a0244031837d0d1300540c482e712c518560e584090122018c30a8b87018e09ec22b8b4e8c2b107c0e5839f081202440318b8d018e09e413d8615167a0d14103837d15721a2477e8852971b018c2fe85ff0daa1b1430f868316fa0df25c3c41f01c610242fe85ff0daa1b1430f868316fa06040bf4ad58396038c06b80910b5200cc080810b04b206240c282e715a92df60e58025012200541a2818905ce18525b7cf070c9517860638ebd027d009601285a7014217842614b65818e17ec2ff86d30d8a178c341807700120df25abc17703823bac1648b18969703dc59d4b398b4e0f9e04e83e68bc317840128a83884a192a2f0c5e101de2c545418b38967701bc13f80e496731fc45934b37958e081c5ae4a838bc203c45418024966b0eac2164b2b813a169c1f3834900560f8c13f895901ca03dc71745e1804a02842d385e1080a130a56dc28d15b52bbe77881f08bc3178401280a10b4e2b842614aed84fe153a56bc06309f622a411d8ad695c7072c0488f0e95c310842128b9c95bb038c14c4ac1884a2aee146854e92eb10943f845e18bc209e404881cb00c6031c2fd86d30d2600944ba80a10b4e130c541c417084a2ea24bac5a7073e3cec21645e1804a17842d380a11d5117860128317014217847718b468bc32d8404d85e106162afc0e5809100c6031c5b889638bfe1b1431d8b61013617845a8830b157e018c595823703ea089a424c84917222d642038add17292126206840916b62b745cf46c184f62cfa18bc5a701420c5a30acb5b15ba258a2e4c5a7062f1094261420784fa2122012c025175600942e482070d82192c04e85a701c60f9c1a4833f04ea392c73a81cd0122018c17383170c2a031a18bc275039a180435e86650bfe1b143418e7500c62e745c78317073212d41be46c1804a1b043254959813a169c4ac46c1804a172410381cd01220b9c360861581d203c430a46c184f239d403180c70bf6180436986bd0d2619945b885a71c962e7404e8e7501420c5c3608ba912b3104c07f886f95c20f9a360c39f0962)) (q (ReplayFast.packedGroup 6 0x7ec10d45fd880e2ea22e4c0cd01a2130a213c045051a091c2d585af06721b0c0378abb01ae038421285c90bf9091e12380450c7a03ec13f8426848f091c022827f1e2118ee0128a970c762a9c5518aab04f2101c0348345073a3b52123c24717022e14248864b170a2c647948b491705091e022827f048e1acc31e4247808a09fc3618f29048e1ace07d8427884e0a72332c42315b5109e2d785ab066e109c07d827f0d8601bc14c827105b63a12213c05105b6393a123c025152e0b9c2134045848e011457f4247808a091c5b1465d80a6386a324c2890aa517fe0358051010d095604d85af0b523ac412a4247808a2dc40228b69008a091c1448eff0b5e026c14485a904aa09640fe8273005200942ff842501ca03d454c45ff8b5616bc19c85c9804a16b42d385ab0b522a6458a8b6d01ea1244072841909b22dac26589a912ee0c3452f424790ea01145b482470832169c26185c8818f180406345c9808a06042fe804d00d615cc2b385c905b2059c77d45fd8b5e16b40dc8b5305ce169c2d48b15157a2db40d0849110d5091e1238045167d17262b9856705a1091e02286c100ce072c0488b5305ce07e4123851d96d6101c06380f3162906060128a98808b01140c08875161d06062b9856705b201142e481810c7a038406680d9029215bc2b380830116008c1e2851d0721172643a8044884f16ac2d684d9004a169c2d48e1915522a9c54884cb12ed060602280e10fe2192c022818101c21fc45d141818ace15cc16c804501c21fc406f80d901a615cc2b385a903ba18f42fe8b610302096212bc3c5010d090e07f841501c901162b98567008a0b620c0c0fb0301059607f8109882e0392022c0450b52042404d827d04b218f407d8426808b16a4084809b04fa096401285730ace23e40688045151e109c16c4045821223e4211842501a216b41038f2907fe16a404d827d04b200942d38045153a2e045c28b7f084e1244574845d13ed011604881651e52042404d827d0b520964103825704863b443f8884901a2011479084278ae6159c0c0c2d1005200847794045804a2a545538a93151209ec02280ed0f920292084c10902ca1974587416583022c0c4ba8164830325d45a641098ae6159c16c85c903022c3c08486490c7a192c58782e71dc60dec07d85a70b522c9c75d842707863b6c2ff886b03422b22213cbab0b5a16ac21346498c7a192c5d1806d0b4e130c2fec5670ade149407d85ad0b562e745d584910d661994213c4d90d7e2ea2084c1811d2201b42e4863d084e3b8c20b81090c962ea41738ed1080a2d4459381f901e6031c123c5fd0daa19241234427884e0dec20a8ba30b5616b426c8bab09222a0c32586bf8b4e16a4173897709962c9a213c0d10ade159c2928427085219945d18bab0ace15bc29284911506192c359c5a70b520b9c4bd8b5109fa2eb2332c3cd0a8639c4043463d804a2ab20c0cf29021218f45848af701e606043f8463d8fe23ca42e48109084a060431e86b30cca2c940798abe8d672e7c0798b208ccb0b9c2d585ad09b212444b6463d970603cc58c463b804a2a440798aa68b9317245b0460d82c6020a2ffc04d01f601b404345c99e522d741418025152e03ec57e8b5b00da04242d685a70b562c4c07981810b92039426c8b5f09221e5a084c10904f209dc5a2410982122d520c0c4231da210942028f291d22031c2ff86010d8a1af431d86650c1a060431e468389222dea31ec0d10c3f0a0c14e4181864a108c768861f1652060457d461f88463b445a28181850607e40c0822e8c1b180435e86b3080a2d6c57e8b5916ba2d7c58984910996115c25b45fb8d7a1832157c2af065e0b52269c41f15750c5e5888b528623087c790410984f62cf2012c0250211093675385e282cb073c0e98af3043e2c2a050c063012a176c0be402582ca03bc58a802502ca03bc53f4025804a24fc0b24025804a10643f880a082f33adc34040a192ba0592012c16501e203a407380250142169c2d48b6b17062b1c59b828305ce025c3aa80e5084a2afc01285ad0b56134c4b6416582ca2dc4126830b02f205945b5841916dd09360b28b7102f205945b58419004a169c2d48acb0d8e25f20bcc1790812101c3ff83170d7d05e60b28b7102f209340b28b6708463c1a126c17902ca02445b18b670396108c5658adb16a62cfc36081f915ae15220bcc16516e205e47838179157602842d38981073e0934048806302ca2c4406385fd0daa187c2fd86d30bc6090c01280a10b4e16a4363875503120404002810700ee0c44573424d82ca2d8c5a98ae5051209320bcc16516e205e4212863d169a0b24756463d884a05e40b280250b4e18f41648a370cff2db422e8ae68c7b107c07181650122018c3ab81790d8618f232ec1cb0c9505e60b28b7102ca10940bc81cd16d905e6212816516da059433f817904ee2cfa0bcc0a101c616a44ac8323083e05e40488063018e17fc36286830cb919fe20f839f01c605940318b3f16d224e41a2803f046e01e42f186d30cfe115c1be4959883e038c0b28b63049b059404880630d8209323abcb11049b0934063463d96a60596050816504fe18f420287570a9e39d40508bab1dc62e723abc757080a09fc1bd840d0822258c4ac87f1168d258e2d38ba5173e2cac25f4757880a169c20484070ffe) (ReplayFast.packedGroup 6 0x102c33f4ab380da076c0724aad89de151a555c3310b712aa603b865501452a9e07d8963809e258a552c167062d060e17381cb03052a8e197828105392a7614081df02c92a6e0ef8a8e953313342164a9786820df21acc1db00da0d6254ac1ef1527028c7748630952310841234a8f851e38da546c421071d2a2630585f295070d1c53fc4211c851b5e2f3860b1d7e1b5c03b4a6b882a390a522c66d064d27de26681ee9343141c123489989de22620d8c0f903620fdc05a4981868e390a4bdc45d028925de33f8ea092eb0a3c2a8496d88a604a24b1c1690b9d25761a3824692b300a410b493f884624e61a3838a91f3178c7408226916f0d041bf48a9882a091a44ec42301c922661a383bd06ed215e349842c90a713bc1bb4849864a22da3ffc107038217cc75f8eee8fe303e41fa80b68f930d1c1bb46d78252118409f434d8ce20ca21a5c34d069615ea36ac0751d2618ea369c04f0b9d1b16761814a8d87042c0a542d782aa18ea167c2cf0ada0b5a35ec0231c611aee03388a88be3019c2f8450180e21402050c40d01411576049855c8d6f03c459a46b584f62b8a1c2c40f0709195e04786568d5315f471c46a78a4e3922352c5a91ca104f60e1813c84af01c412b424380e2090a34ec1c31d4505fe204817e8d33023c429469180b6085a345c3b5183501e6031807880eb018c03a407b80c601ea03bc06300ed01f6031807c830702440c1422780ce089a052c08f014906160488184831302440c4438180d20e021bfc06906fd0df6034837c870701a41c141878122061a115c067045508be033822e8453019c114422d80ce08b20a2c065028904fe032813e828301940a0414380ca050a1edc09507b5028e04780a2814f023c053431180da0c42314c6d70c51174636285d08d071b14352460b8d8a182a33fc6d3166519ce369868a8ce319cc33846638ce6198a32dc6730cb519f635b869c8c5b1adc31646698cd21aa233bc6690d31199e334867c8c9b1ad435d46458d7a1a9a31ac6bd0c69173636a85cc8bab1b5433b40198baa00622e8c5d1003117362e680188c2b019c30a463b820e019475941b5838206d230ec0f5009a173a222c09b088916962be85a48c2f15f4719460d8afa38d2300c0711c2d17f607e8e1487bf02741ef40b7812e02da279c57f09e50f8604e83e087cb02741f2423580de08d212cc09b04b1094e04d825285ef16a417b459d8afa167224ec5a70939127e2d3849e8937169c24d438b80e20e2a042c06b0109022e035808a816b025c05a40b3812e02ca0a5c06d029513c62bf84f089f315fc27c44f58afe13d227bc57f09ed021e03580868b3f15f42cf45a38afa168a2d0c57d0b410bf62d482fc85f316a417c42f58b520bd20cac0990329064e04c8192833302640cc438d80e20e321c7c071071d066e1ec819a8ba70d3c71e457180a238a22b0c0fd1c590e460128aa4870f00945514365804a2a321acc28f1e190cee0b081ee836b0244082819f030506ce0da85b703650cd62e283051c1d0c4e0e580670c890abe02a812e848f01c41c8421f8d6a199a103c33b0b660cd20cdc0450ae6159c0cd821f055d066e022830b0b5e16b42b085730ace16ac0cd8e9b05aa076c12380fb0626026c103864d037200841888087156a168457c83590d062c021acc5a7113a215c44d85311c150c4e12380450ace15cc0cd82d506b2174c18985af0b5a06e407d8e9b0b4e0c4455a868311310d6607d85670ae60b5474d85af0b5a0d6476e8311036d0d6602281db050203ec04b80e5009a16bc2d685730ade15c413383111df6021c10681b7028e00e405a838706ca0d622e9c9750b9514763348690862f01447274311809e1832123c6c7033701142d48281065e2b3419140838da61872022c045010615cc2b3821f05a5020e31d8b630c762da431d83110d860c5c03785ab0b5e0ce402281810ba61f24041814d0a3a01940e7819b019a076404383930c0217f45678b250206116412345fd8b5616b426b85fc8c03103c56f45fd8b522db422c84c9134225bc1868a448337011431d85af0d860c5c0c08083029a14740e780650ba601bc04c85ad0b4e16a474f819b037a040407a8087072617f433f87f1048f04fc30b86bd0c021a141238e1f07862c6c58f834306f91fc622c8af9164917f6037840501ca0a342fe83c3168d19fe31d81810a3a073c02285af0b5a3a7c0de80f50b4e16a404c819b0202025431d86c3062e087c5b8806f051a19940728b670832109433f8b6b01e63bb228ec63b008a087c5734247812a1472041c5d300d616bc2d680831df6033412347c9821a05a47618e68827b040c0a7813c8c770c44022863b16e6009454e85d30f2f01bc07d808304fe1d5a31dc045043e15cc2b382d3062209fc03780450c7603ec2e980830eaf0b6c14e463b862201140128aa50c762ab23aac09903b2059231dc0251522071404a827f0d8601bc04c85a70b52199479484270c7613ec2a9823501c200cc0cd464d8b521932363c02515350c4618880448ba7013c04c85af0b5a169c2d48f34848f06f474f4045848e2bfc1238b07008a1b0c5878665160a0d14206828d16062bf413c8e911e52109c5848b0d073a2bdc03481c501e6174a360c27f0531109e13f85090a95091e1238b63048e2da4123842716e11afe0fd821c8d67)))) (q (q (ReplayFast.packedGroup 6 0xe845fb46b58726304c1fa83e91a36320c5fe84d1099e0364038806f00da01ac3a08b7d183e3884196833102722fcc5fb8beb17ba2f2c5fc8bb517b2116c20680eb0d69307e0358391030130660ab81c303e11d0664183931826346c5fe83e918323884013801b026e0c243a04c1981b603642d483230089304e015801b0afe0dda5fec39301b601c40358c1907360e5c60f8c131c66135c2e28abf17f938ce015801b07e60dd2718c0db01960a621c8c0dd00de01ac0158b390337066c1c84d1b9a36170c3ce84790ef538a61da83b91c01320e03580711c522f1c0368c8302da056437e8e2d88c21be2627c393189d38a61d18b8500d601b45db8bbb1c4f055c22d86fc9c3f1a147698e3f1dae003409f4d1b898a346a70dc4e109e53866013801b095604da2a3c5470a8a385e27084f69a5309ec31f452389de2c1a28fc5230ad2147a68dc5c31a35214e015801b10a52a260d28a8898a3314469481a318b531460d2819f18a1378e7438eee82a301c40368ce102a2326a68dc47f08ce1e4264cc0b108052f5e1868e6497730d141ed4bb383422ee25d8cbb11766068c5eb4bb1834a067c5d84a8981462a240944be59cb23c8a580c017000e2c025bbc35f0baa1792582c06d00d632623bfcb0501450b762c882dd16ed170e2e187990efe2f523ccc06d00d60b7c0b9477f885201c403583d50a7e1e643bf845f0f192bd61a08af48edf01c40378d928edb1db43b784610f111db622f84730ed9170e70b85c297ab2f545f2878909021db25f2c46b08de1dba5eac7010dea119c37e45c380da2f5468d85c300da036c55f8cfc8b870b742e14bd597ca2f542e181591bc60b84380845f0df1378e0388be508b637fc03880db1b932afc6e44bd580e201b40358bd508b630625f2c5c30f12386416e87631bc601ac0f58be49c33170c16e87890b861d8c70c8de300da07ac6724e198b860b7c0ac86fc9bc70b7c37e45c39c2e170a6dcc45b0ed9170e6f1859101b616842e18abf1b71385e06e80d9098132666408c99178601b40358e15829e2f3264cc06d190201ac5ef4c81993205540ad8c80993332640a88cdc9c2308bc74b81449c1f009c00d81349c170c9c6b5c6710dc12c5e1848b169a47036c065829c970708ec6a5470f8e1e2e0a64ac07100da01ac6818c0302aa356a645c2371afd315e038806f18a713842904c4f81ba032c2214c1b8bd21a141cf837d001201da106c5750af208325d6c25904a62eae1528ba986020bda5d2c4a503792e8e1a0839706f92e8602680f501091a3e20383db06ba19e43474b9f84020e2a5cec42307152e6e2868b54972f0fc45cac34907bd2e461818e10971f12440c44b8d80ca0744301435786ae15ea5c3c277045d06b607a8086827306b409c4b8580da01ac0b64b838dc61be409386ea8e1f2e0438781250e2d2e0609181210e8d2dfe0378235005e03925bec5a905fe16e2454c5c51c890f5e1e988a907ad136625484d896f7172c147854a96eb13845ba47a9861202c4137436f86ce0dbc01c439997da36641cc8d9a8e731ea4295873896ef170c2cf46398c7201e25bac53b09e12dce21984dc96e312ac1ff4b6f812e026c1374b5d860e2d725b6cc91034230a25b5c6c91cc23c6a5b3c09b16ce2dac0d081a319292dae5b38097013630b40cf8c5696d314c42cb474996d21d2437681270df51d2609181210e912da63728711024a1c6227fc4ff0af52d9e04b809b0132313c69181a519152d8e13780d501920a72581c40d16052d8622183fe96bf00ec03b86558caa1a625aec097013212a40dc4b5b834a067c6294b59850a080c11a4b5795a23a4c777420b84fe2d52104c209041615ea5aac1fb04692af61a38abc96a70254207867e96a309ec0e98ed6969f13242668c1e969b131c2668d6a969303dc12f80b6968f075c1788192968b16242de4b3f88460e3a59ec27d05312bce579837c966f056461148d991b2124a59ac49107b525b6024896c850f026c14380e4966712f461c4b2d88a6121a304c3af08a6182403b4b2b8206041c61246098c1204a2594c1191ccd178603285e08497092c0b54b2789de0872592c05f00712c862738b1f8b2615ea58dc0e301a208d40108086853f03dc05b4297853e033c14b466f9caa19ba58cc2a505e92c5e25580b103790cf619e8a9d09b90de62e185b8827304340c941338272007c099437386e6008c1bc4b1586920dd2330c6611caa3c8a589c4e500712c4627284e300712c3e18085b88353049c0d44b0d80ce1a1c76985d91dae003c1144b0b803e085a584c05901692c1e02d821c960b3ba43404b03868a0e94580c37f049a01e257fc06508ba0e14720814495fb010c03280eb15f604f474385ee95f706940514af98afe087257bc4a903792bd6020839906fe2bce126807695db0e8c1d78dc295d312842538195003e02d2573c04d01692b9614184190a992b8e0ea81130325136e26d85b109a92b7e07d8adb80a6389a56bc1cf1ddd02960768047014919a60e1810308b604fc24486690c352b5607f8298959f123c25d4acd882e130228ac035021e0444123850f8a1e14542bd435386a60d442bd46cb812609e436546398c7208a2564c281065e2afa563c30905292b1602688a304ce02dc25581b7060e0a7a47cc1f511f22cba55fc0ff05392af61de838a956b) (q (ReplayFast.packedGroup 6 0x117c37e402580c200941d1806d00d60d941c9839b072e2f4c5e782ef17950e4625581bc870f010c35a432d892e065218ac5c109b90096012806102a6116c08f806d00d60e42177cc1301ba036c0658abf087e110c14c83f3115109a61f4843e84c70744125c45d027d087e1f4837482a309943a040618d220094038806f00c2356c6a78d5302a238c410f82671a9208dc393421f80e22c74035838706660fdc1fc824a82a301c401e8c5b01d2087c0a885f3014505460388c5b01d201b4670810300de353c08f8151007a0e4c2f38ebf00ea2cbc56b823b1a9235846b888531592092e6b383ab1add087e0388c5b01d201b4670810300de353c08f815101b603640658027033a31440c982e504c635840e7827b15ae18fc30c8237043e352418a8325052a096c1254263804e03640c982e500e22d1c125cd5100de01c46a781f904ee03a40b5864f0bee1a62030c07100da0184125826904c6070c67b426380e2371c348802502b603bc01e839307560edc21581ef0c66179c03a826300e2370c4298dca84d31a441da824b00c21a44012807100da344408188491a45092e0308691004a056c07780d9019601c40378027003606740d2819f04d2369c6388d410166064c17282ef1146097c6c68dad165e07d413b824a85df01c46e34269876a1a42030c0db01b201c40368061038607040e28d0319ae342c134832d05de0c8a134c061038601b403881c71a262bac03583871c42313a030c39301ba032c030844284c701c43b782371b05018634880250a8e098c030815b00d6047c1c980dd019601b40b686e3087e036c0658071162e0fd414c8aec84c71a44012815b023e01b4035826915ee098c0b686e284d31a4401280ef007a18c47748269014616d23a0c01b12b116d62db85b500e201ac1c380db18d21354632426981b603640658071004e06740d28c5103260bfc1344547898a1a44012815b01de036c06c80cb00e2009c0f781f1033a0694192806118a2064c131826986020a546324263804a1a4403081a502b6047c0368071188e2b0c03583871c42151c6394061833a056c038806b070e047c065806d003602d41fa83ed00c20ebc5c48d0f1c42151c6fa40618196067400d80b3033e056c077803d01b201c4037806d00c2009c13182690602064c69f8d311a6e34f469a8cd706862cbc08188f90bc91a4601286910e811db60d2876c91f3024c0fc85cc8edb03ac051474180d601c40368bd102a6047c1c8473d8c16188235ac1a515291a46012806b00e201b45e88be1029e047c0b68e2c8a47010c0758a8889ab0cc455f443d89c213c2199cd2306630ccc555429b86060652012c331072600ac00d8025094e12a41ba8027003604dc038806b05362f1c1d78cbc85370e8c1cb8bc4804b0e4c036806b004a05b45ea402586620e4c01280dd0196386421e4025804a12b426d84d505360e4c038806d0eda0ed468884590ef1135625684db07261db422b87788663009419885230d221cf4256806b0736115c26a86b50f111cf6038806b095a01b460b8bd1098e116426a87888d2301c41d18bb48a471a441d1833100e201b467b802506621a4462784ad072603740658071195e2bb447c83b908b2372c291843e8d23313c012869106621d04038806b17ee032c1c980dd087e12b447c806b08ae0e5c5fa85238052148c1fa82730e7923e62d984d68d230cc40358bc08a8f11641c8c16d0df90cc601283910d220cc42a346b589922f8a198c3311a451a462d984ad0726037406584d708850e46012807100da01ac1c8869100e201b403583a31a0611640ac81730df9151e03886b507460ed46ee4391804a0e441998d22872312b41c980dd019601c41c88c130a8e135c22183a317260eac5c44391872216e214dc4ad00e201b40358be1169e2f4422c8788804b0a6c1d1802489a307e435d40259a360a6c268839300e200941d783b5153e37ca09cc2771d99009668d829b09a2037406d807100da01ac0128173192a1bf423687090b42163c2a88de0804b0a6c1dc8d1b19062f3426784d1027201c45cc802501b6032c013801b1b9623e42dc8331158e04ba47cc0db01961d5a32ac23711f104e614d83af1a362f3426784d1004a036c038813917122bb45558abe8273032c1c980dd087e346c641829b179a133c26880291826148c1fa80250b720364038806f00da009c00d865516fa0c1c1988139025e364c67b8d5318ca360c69d814d01de00ec11b86d48cab01c4037806d1a46364c67b8d5318ca360c0ac80ef0caa2cba5e6c4d1072601c41d783b51bea37fc71984d689a3036c03885c507462f342688dc8979b01c46918bb5876a371a550c8eb0b0638242dd429b9a360e4c038806b05362a8460b83a7181e2a7c2e28d2317ed2a86035839307360e5c6088a9f0b8a348c5fd4a9f89ba00ac00d84a706e91ad6038806b18060e6c603429b80e201b4035829b0d23300c5e68bdf02e6389a14dc39301ba032c21f8d1b19062ff435a829b0a8f01c40358aa1072e2a7a14dc69109a2133c5da80db00e201ac14d8e2117ee0cc455f429b872601ac1cb83a1182a16e403580db0196151c5ec8309060e0a6c5fa4bd980d6036c0658027003604bc170829d17e91a465da8027003600a43488af91c420c2409b474180e201ac3a04bb581ba0364765474197fe) (ReplayFast.packedGroup 6 0x14c0444e57812e0274200492f861a24ba728c15b029e2f2a727c5770ad20b4a70aceb70bc9320628b857a97bf0c1c57b45218b261482405c4e5042613ca308c611193116362c6880a978732045ef8e15178539361518e4c9c8f026404d8e469c7b027471e4e4d861a0ba235cc5b90d7206e2724c1d502952bb60238aec9c8b075c7334b0b80662c2a0decc1f037206f404c8e37021a3c1402e80451c7b0d2401c43e587ca138c1a484f69c73040c09f4e37806e00cc2d38e671d320384681cb39008928e66818a390966297271ace59056138ce14582349c630c341944e2d87ba0fea714c14903c126762c9890f0af525ae4ce830d12d5389e16a81170af5382648782d0924723f423a88fa921f0a9c704432380de036c19147f180b21fc2480c901124611cc4874e1983ba05ca0b6c14702d9382615480389bff00943924795851a08d23c3c78708be1e525b8c0b116e120662bc82d0900b201440c4c8b9b22322c5f84a9f80d22a7a6fbc05d026937d60ee82ce96d716445b54be189522fd2087c10f022215ea5b5c2a905a129466c8823b17e1273625584009377129424d499385be0b42419cb6b11d5209e1868b44864701b406c8323059d202e2c28a508ff310ac4dd47f78fee202c23d846110651fde50b882708de27323fac7f70fea11ec23087f88fef26644c8846f0fed1fd63fa84651325202e4eb846510152366256843309b521be5f089c908da284a348c41f10dd16f66b585bc8b77163c2e0853d0b39112e2c584b5089623642dd44378b822dca217c437085e0392273c4e70d21156e16d83368927156c2494df388fa118c4154df18b16112c25a88d90b7d02b6056839090df02744374dc98dba16ea6e1c6cd0d1a193a6d6c2df0b41363633782b2913b01c444e49c186a6091a40cc819138211ac40148079b1a274423288069b4f104c1f14d939d1a1a026c6c46108f620aa40cc46709022062170c2e10c1935a62598bd09acf0dbc2784d6585be168a6b1c2bb05e9127e2b5849e9ac315246de4d4f883a0f825b0c4e109e92c7e010803706e928962bf84e1163d27562558023015a0dc460946f5812e027406480d716c11a9e01286f486af0d5c4ea86a71a9d278e15582f486af28941ab89e2944b283c512846d13893546721851e93c7278c2308a429a9f285423389ca9a930bdc17c809b05550ab61568df1099a3592156c4c9098e358a155c2ab055a00e2609cc130801350607c84429a7f04a474781ee9a7b0d241f04b6596ca124a69dc5390b4534de70585bc9a6b108c7214d318afe2e4268dc34907c9344e78e8a369a1f079c0d344e98b2613a42bd4d03896a12c452145258aea15ac118852499930a9418f82f4997b11a45094ca18afa16a415285910af532662ee8596992b0a9417e40a9895602a25c8c5a917212c4e27c84f306e22c4a1abc46308f227421aac35506ad320e231847514790bfe17f82a506320bda639c46910f931a622f8a4898b72d9422a4c4f8b520a945904c47869e106c1f0434d869a1b82446c4631119306e1aa811b04020f9a587c5a9161d22c606780d11161305e0f481e51079304e1f3841308052e3e5c7887286f30c141bc475d804a1d723b8c0250ee1303e13e825897fb037c07088b097f703f40434bf9806a008c09a4bf58afa17042dc41bb823e05dc0dd4bf39e46398c4754be3883e0a24458c259006e0f9a36fc52917a222c436f4be188c611e44e94bd988c629025eac36b16e92f4e0ea811303292f3e29c84e1179d10f629c843c97a316242dd4bcf8b1e146a402c47710091a9e234847f13811a2e353868a979b008c10e4bc58abe16e21bcc57d06f12ed62398b9d88be274a5ccc371042a13da458c8b111d52e4e23a845f0f212e3e0f387fa971307a40d3428584060a1412c4b87821a04da4eac47308ea117c4ea480588e6117c4024b8388d220625b2c55b05652d465a884c7099a2d342298ca096a32d446fb84c91ad12d462298cc90992327a199cc1f06652a560758a948cd3057433446cb83961b2a562c0f715890fde20883f6870f03ac1c34b4f81e2306a347c3430d1d2cbe5c18d56963b019c5a8433b81de0cea57fc1d115fd14562118514814303c4050476f812e1dba47cc06711f12c060e68b8e95db03b40514ae989522ba22aec2790ab90e16034838495d700ec32b4ae78b4a12e210dc05f0435193e203864e897f076425f4ad783b20cb23b6c0430ed92b1e2558c98827b019409e425781f6095a561c5a70b52066401a8e9d01c20f9c0eb80448bef140c2fb41ad809a06b20d8c05503612ade07183e09557109414480e4953f2d94001801115e508ae580822a951f05546944a898af20b52542c5e300ed25660288ab690a70d041c0484983f22e1a2c6c58d0b0e162c542477b8b26138428d46a78ef61a9a3c4c0fb05391a96723825b0d491a2e3bd868b18411dee1d18e288edf01ac07a8a8e8e8301341e681ac8e0307d413d82268d6b03d45734699809e042c0b181308437096c27781fd04351a4627480388c9f0d0c1ed454b8a0e2e72222c20308890ea602583a906bd12fe20e8497097d15262a480e30a9517de2b485630ade15d410285b584fe08d22a3c46508d611c451243f7812201a422b81cd0bb62e8a1b2c05307960212177c2ef0ef611a43bc42ef88ea118c3c440618e02))) (q (q (ReplayFast.packedGroup 6 0x2fa22edcd7b047a2fb2092c7bf110a0494433459f965e2f7224acd87092a1c345f3454d8f661ed423087b6892b361c11e823917d50fbe07d82b380a6021a14ac3ef092a3b3a046c08d0a621cac231872e811b023414a8784811b023406b80310566091a177c2791c3d0ace29382dd0b1e149c6b282ef052a1534159874f05461d622a6c7650de611943b042b3812e026400e802d026a06cc3a4874f05661964730862d0cda167c2a687030efa11943c5459f8dca1c6c23287188a9b07a45b38b8906520b9c3ac42ef811a149c60e80d7006216cc3544295811a035c01887ab1c8616ec123426585463632046c54d01aa03243d5873904ca023414e8b6e811b1acc39c80c901aa0a5411e8063013a025c046801d013600bc04c82170e7e35fc6c28d2f1b0631846be8235057e0aec2068345074a03a427d8ce71b020dfc0e482790bb50996359823d0b221ce406a80c9003a026c01780990a4e16cc2cf82df0dce099414a82170e7e34bc6be82bb05ce3602132c5910a4e16cc2cf82df0476025c016801d01320c2409786f104ca0bbc37d86ed0e22079464b8c590346349237dc5270dfe0074016812f0a4e1bec38ac1e50242325a177c01d005a04bc04b80990e8a1c5437981211926325c15f82ee8de30074016812f047a025c04c86f10e8a1c5437981210e3b2db464346f1803a00b4097823d012e026437886ed0e220794389cc551a42068c64846f18a4e08f437886ff9d4a1c7438d845f0e311bc600e802d025e149c37886fb9d4a1c0c37f845f0df51bc60f2812119211b9e11e802d003a1b9c17d83090ea61d0c378812f0e2607940908c9704ca3242373c09b01321cfc15d8c950eb11ace39c859101ae03540648097003a026c01785270dce167c2d98721053a153c11a8e9d04de2f3c35946e785be1b9c39784650e551cfe06a80c9003a00bc14a82170e191c8629380d50192025c04d85b3053a09bc75187208e73149c16e470d847608f46bc454d97622efc3d185270e72164475285270f26035c06a854d005e08d404b802d003a026c3ba86f51dc612ac09b870d0e7d1dd601780d5046a1dd45e38bee8deb1bd41b58e56983b0a947234bc789fa30725dfcbb1177d0bee04d8099054a0bea5dfc0d50192149c14e82dd0e712ec63d185271a921dea386c09701322ec427e870d178d2ec604b8099177e1c365d8870c97672ecc5dd479f98a232223c9c591019200746b285ce8f0b1e4c3cf845f0f090e160d081ee85f3026c04c830105f105e61c281791601352606b80d50a9d278e1808d4904a2278a6a4c03903223522789c0f7016916f618685bd1c613c3e08181409e173a9c350424d849a39f2783c67506c13c1626284409e033a9c33a4eff87ea2c223bfc0ed0efe39f277ec0f107551de602487789df7043456b4ef7821e00e26c3cbff1b2a08dc6c34ce5839207040e68ce49de710246e64eeb83f62c1a69fc103038634fa773c4a109520652771c5b704dd340e6818349008931360d2819f18993b8613d822c903315ac40c4d398126024469c4edf88b61a725bbc04106862ddc0748078993710541c74c89991230da649ca7b185532365358023010d322664d81a1191929ee64481a1192523964728a7b11cd2396298852911c929ee2958a7a9dbb00fc03b4edb82c2055c5e54ed5820e04fa768c30703713b3e20e8b949d9b055c765c45b0f6d33560e28cd49d930eec1c44ec7868a10341bf4ec5807601da761c0cd01c210fa69ec4131a7939461778e511781081e16482bf040d22ae0e188ab1ddd3af60fa82289d77199c2fc4eb980a213c410e49f781e627da75ac4e10a7213ca434c0fb10d139260898e489d67106c1a78246961b0f0c0434017961a0dfc00880170d75382e7058b449d630a0c1228e248bef17dc10584f695330e6c54c4eaf8692353a756c4b7030a3adc3584eab85b6081a754c05f1c793a962e0859c9d4701cc750ca511b753a7e2488d3280330d0c02580189d3b026c04b826d0e41385601e8105033e03bc0c28e1500ed3a6e15b82c113813a660e884591c713a5e2088ba29d23102422d8ba2821303f403581df021139f6206834506f939de1dd8a82972704140e08184960b0ebc554497b8992071c19d479d82262b5a304c03d0c111e660e4813e8f0f07444bd477986820e5c57942ef82b6055463f41718812387a030c79b00da01ac3cc806102e20bbc3bc846b0e12170e73e85c28ef301b40358171160a1bf2177c06d00d605c423484830df90186177879b0f0e0184259845f0b861e0a030c79b0f221de423b82df00c11e663cc87878f0e1e6a3ccc79b0f3212cc2e1879c8f33009c00d81350f361de45c984750f3239da744c06d00d605ca5c9c79b0b862e4a742cd6b1c6114d60bd85349d070a8c1744e7d8e1612cc37e4e778f5e12cc3c84e7580de01b42bb856905a91486038806f00da164c290857705b11e76177878308be1e72144c28904122eb2738c5190f291a760a7869c939b02c44e64437894e10da3b7c1df0edd38de2d48e369b5b16442e08dac8daf054c36b4e1f80ca3ae25a7c0651c3d2bce22983608d3b070c71c43ab8756010403b42eb82aa2d3c1cf8e3f0d3a00540028af285270bac791429185260a440724e539ca637da736c1271e45399602e83749b1b36347184e6384e609c414882589cb3) (ReplayFast.packedGroup 6 0x30d403e80410bca17ac2ea864d188230bc29b8ae48e572cbc16b8c2b00ce06fc73c8091184a0754395453789f60eec61a8393188e10cc5ea853719060d8a104c20904b108b616b8c2b0476038406680bb0ea630f42078c39045a0e4c1d8872e845b02ec3a98c3d082230dc11685e3165e01f23a9c2d7185606fc0ee81df18461e2c619422d9d02031416b8c2b0ea613ec116475381760b5c61581bf0eb230cc3a98c3d03ba308c3c5ca8f184d1d660ef8c3d0ea7103c1c0ceb31871092e0df81db03ae077c6118b2b049630f21a9c1db03ae309c5b38c2285af1d1462082d706a60e041fbcc2306cb055c6134353819a00841b283530b9d0d966138baf184605541b2435381c22ac4557816f056e0b041fb875906a622cc3c543f782de05346118c2705ae30dc22d86f30c36232c1fb8c3d082213243a984db11a50fde15b82bb05ae037c0ec83f704062eb21fbc1d9184a30cc61682fd05ce22ba16bc76507ee2ebc59782d68dff186c465838287ef0fdc37f823102761e2e1e78c2e87ef033406f82350042173c6188c2f05b621a216bc0df175e0b5c5aa8c290f26308c61882bb07ed0b5e16b8c3f0dff142462046bb853230ba1fbc6ff184d0b5e61882bf0576308c16b8c268703037c11a8509187e39c461b84fb037e0e841fb81491846116c0a1861b1c7e232c2f4838110a60e0c0048c35081201ec61d8e6b175d0fde7388c3701be08d42848c3f074213ec06683f70d7630f40ee8c23184e0b5c22d86f30b9e186c02988cb10a630d235dce71186e115c3e343f783b6077c6118c3d08b21f1a1b2cbaf037e07ec614803f06ca0fdc61981db03ae077c6138c23165630f4077845900ea3a4c09f43f7984e080c616827906162ebc0fd8365012630a401f8063037e03bc73c83f7131a30f461f81dd05ae308a1fbc4110cca30da1b2cc29047a263461f41e3984e055c6118c310f162cbc5d78c2702ae308c0ea8c25012206cc0a680cd0b9e01446148053037e09ec0fa8365187e08e41fb86bb03c621645b0885a87ef2cbc5d7814d019a173c613815718460754612827b06ca30fc01180e109f613f41238c3686cb05845d7814d06ca30d404583c5079a30dc61d80f307ed2cbe0b08c26953f11741c146ff85ae30fc4c68c4085af2ebc0778c33037e03640698ab1155e310461786ff047a30a461881fb04162cbc16082b709f6144461b857b074a2a7c61e81d9184a2cac16b8b570c3638fc61a88cb0bd21df403b844f001205fc1bf8c3b081a2cca37fcbaf01de06fc5b68c29007e1b5403a8c250bc607647438c3d08b21bfa5b6cc41175e03bc6198b2f186e0e9454f807d187a178c0ec8e8716cf0b5c6124b2f81be14645aa4a9f81de06fc06680df074a11742088a9f04f230bc616879784b60a623abc743186508ae1d2823b09fa08aa1e7c0fb04fe08d41e785cf0f2e05ba1e7cc2301f609fc0298c31165e1d5c07d808b079e2d7e28c8c40965f014c61a84fb184e03ec61f83ad02ae2c9404583c3186e116c3798e4110a52c9607d875695c307ec5934ad1868a0dfa397c72f087d003e0e78065001e3b5c7768ef5002608ba007c00d001e38424dbc2371d7923ce15e8c30919f1a1471f814291670f142868b1b071522b600e809d0192023461c8c3f010e0f3461d83c50d2e30da3d1c06b01f6039238dcc2d0597096c14b4193833a064a162c09304f23b5a03fc07f1159042613b8c2f15c230b203fcab1155e01fc61d871b18660b1416587a3186e04241478c408f470d4c300407f82ce01b42048407186e30e4620809d069e3acc2e987a30b26146403f8e08915b10145588aaf175e05d415f82c305720af46158c33115a1c6c11d8c3b187e102461b8c410a0e2702456cbaf029a02ec2028ab1155e05d416182b9057a30cc38d8c3b08120ed461b807d1382178c27d88ac8e371c6c433c0ff185d1c6e0a4806d029a02ec2028ab1155e1c6c5d78175057e0b0c15c8c2b10ce30dc4e0835309f629ac1dd83c1186a30fc568823b0bc622b67408ee090cf10142068c391882027407287c3850630ba3dfc34f0c011e8e202809d0812102c61b8c3d18820d3c721808115351e4e11b8c310f170afc615477d86962c923b2c74918611a5e1cd8c2f00d603ec3b28c3d0d2e07140e08c33184a026454d8c408d2f1df40a680fb01e601a42038095099a2a6434986970cfe18d413a8785936e07c23bec765187a2b7c61a80fb01e6101c2e7801f15321a547698e9111e6308a3b2c0f3080e132c21686951da61d923bac37f09fa30fa3b2c4571cf909b610181fb04da0c141384761865e30c2136c20303f621a41364759806e08c412341098822042461e4753974639ac61a474f879a022a3a4c2bf18451d1615f8c308e870aec618473f877e0aca268c09309a11ce61f48d3c821310342048c3918760274084472f87d230d231cc003001e18e2395cc23166e18fa1c8c30307211c865ac8c2c8e37059c61846618cc23a0a282c2670fe113fe28284fe8e330ef42a547118f6a1eec23a87c28e1b231445982ad119e0c34456470382b2057c0b08c7a8dff05540a146fb8afe1afa379c1c308b6050a177c09305dd1bc60748b5e8ddb015409b46e780ba04da372cb59041609c2359c3ed188d1aa62f08b4f0c5b00541be45db8bb636246d182371815176e2ed823b0472)) (q (ReplayFast.packedGroup 6 0x46c1c983b70a0230fa129cc410a3208d2033c067045b1f0c6204189845a2eba033c067022b23cc61940678226309408a810100660c2c62080670c460624212841f05da30f20c4c0670c4631041448113184a0c2c3a28c2b022e0454016803315622abc19a84fb0a1e13fc61b8c3f0702094c0e580bd020200d417384d10312103424783e718710e06007823b185e1e8c5d742ed98722c04173825280cf31041448113184a072c3a28c2b00ce024408b8115017a2ac455780c705da10242038c371872143c75942ed9882044c61281cb012202f43a28c2b00ce0a24063802d004e003c20280e505da30f461d8165185d0bb620581788513009c016800f01ce089407284191875094e616820384b22ea4129417990ce30ea05ec0bd188105161018144817b04040bc84190846109420f8c3b186e30f461c839b017a308c22e87870407390473e40bd817a2ac45578113022e0b341648c330512080a155caff184505e605e8275006605e412c8c2d04f21d5a0bcc02d04ea009c05e8035003e00cc5588aaf055605e411a81f58a2232020bcc03505ca02f413a8101001e045c227811b18460f9c6128c390aa613ec28c8c3702f2130c61e41099752111417e40bd84ea31042a78c2b04ee30b413a803304b2310420f8c39084630dc1a28425187a009c0848c3b04ee30b4617827b1866031405f80bd020200d400f802d05ca0aac17882ed184a124458086210c4a3b4c28e864f186a1a9461481f50ba200fc5d78adf07361dd2084cc41001e1064084435383a60af46194313878229aa153c2a70a4a13a2101c279185905fe0e785e700ca08941628c2d0bc63a9c09d800d002a19fc13d8c2b185e080c5d78b5909f614640bf8c368407080c5ac8509079d0b5e0e78065044a055412582d70bc6179c7538e871dde00546208665186e10240bf82c509f61c8216bc22515622abc1d58c35069601dc1c9839f076e30dc61f850d0719092e0e78009000a00fc7778c290c36082c46584fb02fe2d7c61b41f99866071461341938bca2b241e083c7186630dc61a827b0682092c61681f911f204040c98257850631020c9c24b185a2b2461985e90c6a178c323800f157e0c94613816b0aba05840e282e5184a064c0f6424b84fa092a11cc423001e0a0c3d1801d011a095c61f41fd984e03fc007806b115a31040f1c2831e19076e077816100ed005e5a7837c801f076c5d7800f0726005c61d80cd05660e9c61a41db801e005c1da8c3a837f0eac61a400f802e30ec007840b187a07746118c2703b22cac11284cd02ae0d4c455400f802e30ec11281bf184e003c61981db03ae077c6118b2b187a132c0ab8459047204fa007c017187608940fe800f184e0b5c6158067037e09ec06386350626308c0ee8c3d09960d4c0f181f086a7033406f8325053a30ba0f1c1dd03c630f2189c2d71856019c00b8c3b044a003c0df827b1dae3bd4117801302ae387a007c0171876089416b8c2b012202f461281d503ae07646118c33187a1164007422581e6309a0fec4fb062630dc00b8c3b044a2ebc6138353078a0efc61f8c35099a0e041898c371d66005c61d82d71856019c0df80df18720d0c21686950d2619e433f83a904ee30a46168c2f03fa096c1294353862630dc070838e844b17ac16b8c2b04f60894619864d0e5e0d4a2f5c4fb062630dc16b8c2b01c22cbc3208c35157a30fc11d85eb00061caa320cb2f002e30ec16b8c2b00ce06fc1d585e31d0e19fc048800d184a3bbc0ea8c22870302541c043138c820c4a379c395152d0c4e00b8c3b0626308c61381dd187a132c26d839b08ae2742320c017187610241898c2303aa309404881bf05ae30ac0338c2701e6076c619827b1dae3b4c0ee8c3d01c2037c1c984570706185627d83358aa23102189cc27002e30ec1cd840901e6133429b82398c36034e33b842c802f0b5c61580cd002e2ebc6138335187e30bc0698239186230a42ff8aa507860c4c6118c3704531a1471f853681a7005c5d78c270c2a186c1148c230a6e30dc1e180d28a6f055c3794229985e005c5d78c310c820cd461f82d7185603340ed8aa502ce30cc61485cf04f607d401185370451190632086159196034c189c335187e005c5d782d718560e4c1e183c9186e30d427e885308ae116c1898c3c8a97116c611453789f613f470e8c3681a7005c5d780cd010e008c00f85ff066a30fc7358c3501b2034c7618b13075a22fa19ac017175e2ac45578c2f079a038406680df05322afc22183351d850c4e0ee8c22802f005c6198c31159230ba00bc017187e0b5c61581bf01be09ec1898c2303aa07746128c3d184e02440778b2f185e18542a5862f0a6d152e16b8c2b00ce06fc5a9867f187210446208c3707820d3c2a54615864a2afa29bc4c903e10c4e59782d7185606fc29b8313028630940ec8459187914de16b8c2b01c2037c30c85d90a6e08dc6148c2f15aa096c616884909f63894620453785ae30ac06f87010c2a30a46168c2f0497096c56a4017802e08b60778c26802f08b416b8c2b047606fc29b8c3709fa0e9400b827b18661934125872f9d2601f229bcb2f0a6d19360ed8b368a6f14dc61c8095045a17ae16b8c2b04761d4c61e83b900fa178c2f38e87163a30cc0ed81d71846309422c8b2b0f3114de16b8c2b0476174c1c983bb165e) (ReplayFast.packedGroup 6 0xeac03b822f186a0e7c27d8abd186d028600380ff187601e461180e7037e2ebc049800d185a3bbc10d8e3f186a17a41d5407f87ee01e66178115000e01e461b8003001e052c03f814d01a2033c3a28c2b0c2a001c07381bf175e09ec32a8c29184e071407f8c3b073e018c57a82ed186a30fc10d8193185901e600381790006003c0a5807f000e039c06881bf175e2ac455783b5188230bc613817502ca0af416182b9185630cc4e0827b038a13ec28382ed187d019e1c985d2802f104c0334007837e2ebc6178079187e001c00b8c2b04fe14340c84017814230ec617800700e2003c09c8017080e310461c8283013a039200bc151002e30b413b8093037e2ebc0508c3b044a0624031828882a330c46178aa303f104e6617822d000d005e0df8baf027208dc00b4139985e001c038800f027208b434441399862028461d8225185e001c038818900f230fc0df8baf00c6003c616809304ee04e42ec825702a2039420284210c0630f41a98b8d1845054639a85071881028611e8c2e800f01e40f18006806300c4454844280cf0f1c1344007800e30dc0c4800f187607f461c8151185a026c3448b3b185609b40368c23037e2ebc0be80a104f6019a0bec1c3184d054661b8189037e2ebc61d81fd187205f434385d902a221246154151800e01e461f800f02a231020fecc3b046207f2136c00f1a461a22118c007001e027459d8c2b186e06246208231159630b2118c409037e2ebc112806318620cbc61981f903270b1477a8848800f30dc071826d053a10140c48079037e2ebc0c98c2b184e03bc6208425083e001c61e8c391da6025458e80678ec230ca003c1bf175e019c20f80071875064e56e85b700f206242028c3f0dca05c461d8c27037e2ebc07785b70006003c118819315ea30d41e383f308763b9c17f837309de398a0b8c1bf175e05c4613426d95622abc620861f066230c211ec07903c507f630f8c4083c7019c620418989f615246204079837e2ebc04681fd09f608f41368c2b03c6082c0c48c29007e0aac61b83a5188201e420f84250bc630e461e8ea71cfa30c422e8748855709fc0df8191175d09b60fe808d001e13f46208c3704570a0c44e41fd837e2ebc0fe806f185608ec3998c3103fa08ac06d88508457149c29041fd83fa3102102c205046906260df818883fb02340df8baf001e007c1418c3b01ca08942028423083e30dc61c817d0d0e1764115823d160600fc614820b03fa30aa11ec1bf175e08ec11e8c2b041630a2115c00f011a007c61d81bf175e107c61c8423186e05f446585ed0d0e17642128c3d080a0edc11281fd1856145c1158745166e01da115c1bf175e000c5588aaf000a010401f8c35185207ec3be82c7055507f60df822b175d06fe0df84fb06660b5a0dfc333037e30dc0fe8c3f04da30ac27e82d7985e06fc61b8c4103fa30fc0468c2700d6003c00f828305ae30ec0728c39044a10241ce8425068a30f41bf84cb1da60cd634a842c84db31041468795066609b435d433381f630ba175c0510db5005e6178c2904fa1e5a008c4090386055c1cd845b002e004435441fd83fa30ba00bc1570736005a11cc3c50a1a2c6c1c741fd984e22b462081fd1876309c007823905ae30dc34b8c3883fb07f461742d7883e0a0c3d140178386116c00b425388120e5445b4191832208b62118c40832306440078b7e844f003c2108c2f04fe06445bf41e3801e064459d419382aa1d920c8cc2701fe30ec0b8cc3102cb0afc15d82c1056e308c16b8c3280cf019c6174151851a14245bf40bd868e1c62033cc3f08322ac455780ff05062b94033803109aa30c2033c509185607f45d784fb07260f1c61a804118622b246138c3301de076c13d85e303263a044db8c28806310fc2538442805b071c5a9401f81fe078a00ecc27175e055400e8c2f00e230dc2068c39017603140378c2b1862032c2028ab1155e19546148151066638841f58440803b00740078c2f0506059200ec003005e0074018809d011a30e461f840d186e141c1e08b9e800700d40018c3702e2309400f84050822103461e8c39092e0f9a00fc191187a08b4113825302e230940018c3700ce308c05e8101003e009c016800f185e1d5461d8c2703860bac5d787a301f610742e78c39029a02542f042899cf62122129c003186e019c2a54227804e00b400780e7044a039420b8c3a832331046178067184607440018c3708ba02f4080828305123bb40b88c25006a00cc0498095185a30e420f825903220f9a0b8cc2f1882019c61181c90122000c61b80bd0202009c016800f05060a2411380e50f4603fc5d78c27187605540b842279882019c61181c90122000c61b8065017a101420f84250832181461c8c3d1876232c1a2845d07360df2003c17d1871000e0338c23017a040400184050842106c20a8c3d187230ec0e88095044a11647764003806a390c0018c2b185e00cc13f8252800706fc5d783351c7e17a430c85d9000e30bc05d8002837f30bc11c8c40800f0e4c03380bd000e08ec61f83c1077a2cdc0df8c3a800f01e40038226866b0cd40618003185d0cd60338c2302020d9477742ed847618e42f8400384ae019c61180bd020200d4013802d001e2ac455780e504861e8c0738c3b175e309c0aa81c31dde387c71f8091000617a461280770232))))) (q (q (q (ReplayFast.packedGroup 6 0x29c6658edf0c36232c73e8e07174e04ec028806b02220c5c6e9411183f638f415486fb043a05bc276836b058215ec2278d1a814f39ac35586db014e055c1d5811102d23792088cba702220aa40fd80510b9e033c36a8b548757029c08681010d561b6c0e183bf072607ec0288eef1d7e18cc1d58d43099a27dc1c2819d18ea03d40fe86e586d608721d5c10103863bbc30d88cb01e604340fd8409075613ec37943ab96b234e41d540a780d607ec75486db0d560efc735839300a21b9435480d516aa13ec0538e011c0e103438040a7814e258c36d86ab077e00446ef40a781aa2d5427d8097013201442e7814d0db61aac1df8393018a029c380c2290de7116c1c140a7817231d46a181a10ffe029a35dc6bb1b951b9602881fb00d61b9236dc05103f601ac36d831102161b9606486a88db733fc5538d088daf044436aca2504391b160b1810b0d891aee0088dd28d571aac0b48d5e8d570c5c6ab46a986de0872341c6830d0d1a96028821c8d2f116c0a2468780a21afa341c77b077e2dd2332c3011631193655f80e30c290fe61fc8b0885fb015c10e41cb839607240e181cf1a4d072e17e81c10396337a17eccd5199d06260c482fc8c8f01bc01c8235089e2892320c41f0f2a2e5422781f48c7f14ec3bd463981362aaa257c4b1095e275a315c47908ea23f2313c06b009e3bda312ce41079d186614b8db68c2b03fc22146098a2e2ae473e434d869a2d12302c41f1729161623b84730f6514b62c2852d0b2d180e381815d02ae2eda2f8c3291db223aa2f5c80b1acd17462e886328bb3017c44c45d19d7e0f3a0d3c1a70c56189c72a86ab16c9163607e874e8b072f5c4c28e4c8abb07a471842058aee08122adc5770552359a2a9c30d1c15152e2ce82e28a8f29cc5e88a7884f309ec13c8d8e8a4b067c718451d8ada15942b9857904110e160e0838484bb070412e4231808208c228cc411153d00460798010837b16a40de4517881a2ee2165c0ff05950cce2e28332837f0b7c0df450f88121bca280c097169513fe0748ec489d3107c56544d582a63a62268c4571d2d124e0cf8b9287ff16541ff448383aa39fa07cc0f91dfd10e608186d688470aa471341bd8b5e06f220cc4a31c590ffe2c1858c87ef129c5b943f38932306a1f5c9cf13ba12cc4ec43898ba60e241ff43dd80b6396a1c2c0eb07090f3e0e48ed4875708d413a8e1e8753129c1fd438b9aa20e2a134c41304d10e96036809903aa10e2143c1d7050d0e7624b8e3a870315ac5444377894e10cc1b583fa86e70f341e58ac685db25244a782ed08be25521b2c6331d7e04f21a9c3070ab50cf62708c531582146a19cc58b061a194c6b585be85db0bb44ab8949129e36b423287e4814317142548307067a0282084c2d105a62f4c08443338952135a198c57f0b710bb64a48463129d0bae29e861685d314e416e42d789460f741b484008597106422142c5900a201c4e2881d08de283a145c66d0ca5081616982d505160812161cd4d19d205545f642bd9b1e0b9c6cb42b9808e0d7475d80a285570774260429b861a3c72149c1c303dd0a260ae89f684db05744b6425d82b6385212bc36b09f1092e32f86ad09260ba2092c033006e2c7c5898376824704941258123024e1f8a125c8210242251a11fc5c516f9030e12d82ea8177121c35086831d4e18cc1be80c3017607ba11ec4110992115c1be8f0b090d08ee20784c9096d08c61d7822f92f63bc40ed422d82ba27dc747896c844f04143044225881e2cd210dc10d032907f602a80b483f328e453c41e39a8e2f7411b8d4a8113014404441df8a6208fc5b441bf8b22168a0c9c1e502420a4a0c8c309036d062614d82f482ff00d4011812e82fb151c0b2847d0906283a0bcc41307da0f8a0b2c54702ca290a0b8c4331c5d05962a38477142904e609c8843104a117c4184151854a2ca209cc1391be6207209cc475170502862e28307066d01fe72482d280f3077c260403f87e2346a00eccd303423112009c3070671002620580ed0922061431286230a3a17d41ed80090145003e0798ab4800f03dc12f8b3c800730bc0018c2b0eae001c07f8c3b000630ac00e8079184606fc5d78c2702aa004c06280c101ce092c62080750bc605fc6f14003986201e461181bf175e309c0aa800701ce01fc614803f002609ec6198c2f065e09dc616801d0006003c14b825d0daa30941788b47174a399a03fc01304f630cc617832f04ee1c6a00ec013037e2ebc09c8c2b04f609dc11b8c2f186630b46148c31065e0b2a009c013003a30dc06180791846001c07380d1019e03240df8baf00fe30ac0a88407188230e41a78c2702aa18fc1c089a1187d01fe0038179003a30dc0df8baf081630f46208519044d007603c8c23037e10242088c3b1882007461e401380fe30ac3a1801280ff01fc05080791846001c07381bf175e309c0e1863e814301e4611800701ce034406780c9037e2ebc0318381046e30bc61f8c2901fe30ec61381550386028433f85e302ca001470f40a180f2308c61381c3037e2ebc0aa80a082cb001c07381bf175e0ed403b4013802630ac09cc13902a305e4003413982e230ba08ac1fb0ef9004e03c8c231866073c00380e701a206fc5d7806300fe34a432a823b185230fc61780ff1876028433f8ed71c3e178c77a80050026) (q (ReplayFast.packedGroup 6 0x1ac08a8141821e04ae270821c822301ac02881fb0796029c046808101ea173c0678b550b26034437d830b1a060454088810f09c23baa088c06b00a207ec37d83cb077e029c04680810b9e033c0688b550b2603d41858d03069604440a081150202187418b83930256060c08d8bac828b0bbc22d81570289060e27d86fb03ea060c101823315fa32ca119c1cf08b608040a2c1451939080e0e780030403054c177418398ca354c57e8cae8283111410183f30412278c1f3412b8796014404085cf019e2d5416081cf0c3a0efc204811909a635cc63b8afd198904662038409197e31bc6b681a506ca0a22088c08100a2173c18580cf16aa164c1e580a7011a01ac0fd80f5062e187409d82d312b209bc2d983050a9503d615486a8818707ec7198b5900a2199410b408183f601ac1e580a7011a02040df8e6b0f2a16d4472836f02020144719823501c6080413a8111077e0e4c06181cb01ea371c6e7869719f503d61df8682818704342ad408182220f2c053808d077e0e4c0fd805100d608cc35d868706ce0dac1b78141042e030c13382610d6a04ac04080f5051a156a07ac12b033a040402886bb046613ec0a680f503963c442a784050232060c31989f705de336a0c1ced31d7e3b1c1c18eef08ae346208cc1cb1aa627dc319862f1d7e3bbc6858ced19ae020c0c1408183f601ac1e580a7011a1a1c1b7836b01861ad40958111010203d615d816e810307ec03583cb014e0234343836f00a20d9c1b580c30d6a04ac088811901ea067473583bf0d76085c13081010466050427d814d0726072c77786130c363adc46585551d8e35bc0408cc08aab35146f781831b61030e0fd806b0796029c046868706de040402883bf0d7608cc1b3836b0282144427d8111029a39ac1c986fb0aaa189c0b482bb027a03d40e580c30da9189e2aa81fb0796029c046868700a20efc35d83670a22164c0888e6b0df62de4313816e8dab3304663840d05dd15561e58555014d04f609e85ad037a2b0a177c2ef1ddd1b2e231847511a51b063608cd081eb044473580f519091b0667e8c7f19b6310c67c819f00111aee0fd877b04391aae032806919ed1a0e6ac8d010c8300446e641118796029c04681fb00a201ac10e814706dd03d607a8e6b19f503d61e580a7011a0efc735839303f6014403580fb062e082c13f80f509f608743bd836706d60dbc0a081471a2e3444624840d15a21a04774876d19c5030e040806b00a207ec1df81190dca39ac1c98103018609fc10e877b06ce05040e58d6f0d2e35d2061ce6b1aa90206035805103f60efc08c82c10dca39ac0e5808101861904081839303f609fc10e83670ef62bf40a08c710d2e31e2061ce6b02322d6c1df805100d633ec66c8af11a22312468680c3020a01a4075811119de1b2c2068d16810339ac160808101ea33ec160808101ea19060818e6b0232072c1df83930d06371c6ea84d3028a373a160c119014e02341df8e6b062e18740d982c1022e33ec320814f16b61edc341c45b1b8d19066958d6f18ba068c0a98eca822f01442e780d10b261bec0fd806b05920b1c6818115022e1b52160c61d036639ac6478c9f000606841608c85057e32d2160cecd19810466735811905822b6402886fb03f601ac10e84ed02790b060fd879519990466053808d1cd6014437d81fb00d61a0c10e84ed06ce0dbc08d81190b9e2c8c067899d16a904660fd806b014e0234028821d06de046408d84ed0d06190473586fb164605bc160857a8d07256432080a7011a0efc02886fb03f601ac341830b0ab6173c06780d116aa340c3558511027a0872355c77b0d0d156e37d81fb043a05bc276836b0ab60dbc160811b0af6169c68d80448d0719047358683057605bc18b861d19f62bf463346839a1a370457e826718d90a361468051057605bc7814641814e02340fd805100d6044c35440f584ce1b02053c05103f6087432080a701ae2aea053c3670c8207ec3ca8511014e0eac07a80510df601ac1b78cff0592045c022899c8c83029c07a805103f601ac341823501aa033c2e7821d06de051c67f43ab89a60eaa100c34904010eae1a481fb00a21a0c11a80e3043a08061b583e082830eac20f8b38814f029c105868300a207ec18b821d06ce09fc3c482db02de051c100854e81eb029c1df8e6b0726014437d81fb00d603d46658e01174e054c22d8f0f043a186c1b3836b119639f4703809d1c7a156c320877b156e08d207ac3bf072607ec028806b01ea16d411a80d5019e038c2e7814d043a0d9c1b5836f07c204046e581410c36232c22d8e7d1ba103d61c984fb0d5603d430d88cb0d7503d607a80a71946040c0a9814188b60502355c0f5077e35c21d5c09d083e0f7c2ad8646827b0d9c04c836f0236267207ac0a7077e0e4c0e183ab01ea2d6427d86ab027a186c75f88cb0c661b6c144819d034a31d41308f088db713ec35d46ab9986102438042ef88b61bfa07ac13b014e1aac07a8317164a05ba07ac95907260efc1d586ab16aa1a0c2c984fb01e6070c09d80a700a201ac343836706d603d42e7814d02de0aec6588103027a186c46582ef0222107c2d383de85df1aec6d78ded1bfa101c17746bb88121bca07ac0f5010209bc2d983050b3a0b8c6358afd196d1aae73583bf04ea09fc35d43ab9cd60e4c1df8e0108b6) (ReplayFast.packedGroup 6 0x1ac0a3415781860b7c3a8878300da01ac150857709e61e44107844905621964278867d06b6051e1248454828301bc036814106160b641508577028a13cc10782b10cb61b44296812b0f02118c3c741458e8e118c3a54141812604ac0a0874d0bba14b20a0c093064e19b4730809301b6032c037806b0a620a745ff8d95023a08dc158412b8ee2164c095853b18ad04ae061812b05be024c3d287310a6232642c3878c82570c2c3b885210a761e8208ec06f00da0a842ac8610822f0c24058827281eb0c245f040c59d260f3a053c0dd01b601c40368551014d030e06280c31d121be2061c0c501863a2423186fc8187030c062806d00d605cc38440c580da01ac013801b029a04d45e140c380de01b41c08e7519420c8a053cd0108b63732049c061014e024c3b540c188ae116468a40a78ec6118c3af40938ec61d7406e80db0b761da42a880930a561c8a049c07100da024c702845b1a3d024e29f87668103013c043401d8e3a1c4c0d2819f1895002602881fb0012021c06780d116aa007411c8981014d00760288009010e00740688aba803b01440048087019e2d5427d8089029a03f407380d1019a15c40d686bb01822b84049801d018a020467a80c318850206204839b0022116c04083831da61a5421684c50982317c0618b4c818b35dc27d8d1d08b614dc30d88cb1bf60e5c08e401d80a2002404380fd003a15c46e3401d801206b42b88c6500a2002404380cf16aa022435d80930ae20314670801d099a053467b8163070e32ba00ec0c500a200240fd8571010e033c5aa86bb043a14e400e81c519ee0b246df401d80a2002404380cf16aa01ac06481fb0d76140c2c980fd01a2033437d8ce1058e0072062c0090ae2354c004808915fa33140b48de08187011c1ca834104a63c041af40c1801215c40608dcc803b045c00e40c180a2002404380cf16aa02240fd86bb09f603f406180c50182053422d81430c36232c1c18ba307362c9c6fd40c3801215c468082bf1b79024e0288009010e033c5aa850303f6164c07e80d1019a032437d806b058e087408b8539003b130c26d8356801301440fd8009003a09d47458b548103074422e88cf0a31007600483cd018600740b481fb00a2024c04087951bcd024e07a80090472024c02881fb01021e540a240f5801201440fd8e8b04150026061801d02d2024c09d800903f603d47198140823b380c4298dfa81ab0c0417a40c383f604ac3ca8051046a033c2e7814d1c6616d404980090726030c1e682391b9a116c08e80d51b8904767878143039e32ea06ac3410c26186c2ea88cb027a3a4466640c3828e07ec095879500a208d406785cf043a053407180d51c6616d4049813b00120e4c37d806b0186050415b8eb90aea15bc5888e9b023a05dc6598d591b8a3734229834108b62594334823d1286285c2c18998828f07ec0958051046a033c2e78e330b6a3aaa09cc17d027105163208d58825707ec0288e8b01e9024e00481fb003a024c09580a703f601440358235028e087406a8b111d7104ae09581fb0b6a1e5468041419c9e3ae2095c09301e90466229823c812707ec08c823501c6024c06f812b0b6a0f3426284c119fa131c67d412b812607ec08c823501c6037c06a8e3316b216d400e83cd0012014437d820f044201ac0b182cd058e081c0a3821d162214fc08b84c303120ab42628b510e1a04ac4b58a32812707ec08c823501c6037c06a8e3316b216d400e83cd0a4e014437d820f044201cc035821d0a7e13ac04982cd058e081c0a381170312130c26d81410e1a234c23188e28283090432186d9025607e42a3412b87fe077a049c11903f604ac11a82750f2a38cc5ac85b504720f340048393028233ec3558cf719e631fc6758cf51de603cc0e2804901260d04229867f1e0d050608c81fb0b6a336a09ec45300920d82095c1fb023216d400e816302d233c208cc0510101045e2d3857b0223113c088411589520642088c44d007103d600481fb014f014410e84e11d7102060fd8e8a803b01442e780cf16aa00240fd801d0a12144475c401d810208e400e408180a2173c0678b5503f618fc10e401d80a2173c0678b55001207ec2898eb88013014437d81fb00d60f2c1df80a7011a02042e780cf16aa164c07a8183022a0504088808100a2173c0678b550b260f2c053808d0df601ac0fd80f5077e060c08a810106961874160811702321afc276877b027a191c26985c919ba334c6828c451a0e00740e0800882330f2c053808d00a202042e780cf16aa045c16081110b261bec03581fb01ea0efc18b8183022a0344066861d0256046435d81f5089e130a095c3cb0755046615d81010df61aec0fa811b03961b02088c08100a2173c0678b5503f604ac1e580510102173c0678b55077e029c03581fb011a03d42c9818302ae0b0437d81150202187428d857b09a6046c22781110b9206cc08c8144836704ec0e18ce503a234b20a2ce6b00a2173c2e484db0796185c30e81b309f60efc1c9814502fa1c420a2c1450f3d04461c983cb014e020418b861d00a2173c067806b03f6023407a8b550b261bec1df8183022a04440ab851b09a615ec08d82c10276040427d82bb03960464101414584020512101cdbf040232b20c1c5cf019e15bc781851a82af01442e780cf16aa164c04686fb03f6))) (q (q (ReplayFast.packedGroup 6 0x2b7c13942fd86d2106217cc1e711e90bbe1388c0f04e50b3656380d916e10b1e1638c17171e26c2017c0e9059900860178020859303cc16440a783ea029a16ac4a9062906f62d681bc83eb138c0fa42cd808e2c1211dc1cd1d59049601e8438804300840924227838e08ea0afc15f044d003e0e3800e8593102454c4019812a0062160c2c11201045617c8114858f21cc3de81eb113d0b06491862b08fe2422120c24108ea31ca15fc2bf08c611f43f542bf8fd211c44b242b1804602bc02e8c12855b12a45ef810d1da10aa62d9826a853f099c14f42a18b8a137214ec5c507ed0a3623a8cbc8493311c39c83d283ff0c2419841f586d213c20b6c9bb15c50446088849a82a714c40a985291192118c46b415382a605b446084710f8905b6231847d0519054e04681ff03ea2dd41b382a100be030c29384e1050e0aa440581530b26092402f816d0dae16ac2d6829d1c450aa60ff81f517aa2412150c1f50a4e386a14ec4d707760cf20ffc52f03fd0a4606780e308810a3629887c6850f14c410bc6cb042d05260a48321059d095e16d831d02920b3a129c96508d225a2124c3bf0012314a120c88d110108e625085b8846b05bc0b9804f17f508ce0b78173025a021a110c19b0301059e168816705b1085e46084691189081e16882d5063e2aca101c3471a69080613582fd04dd07fe45d8463117107e6337865281430b6c05041f58a6223542988463118d078e72482d883bf02bc20141cf821a04c20e5c14f1a7d06ce25384dc83230fac25884b513a106261848183816212ac0dc40138b8a004a050cb5d01420cca0bec26f03fe0bf20b4cbd305b105667338ed080530c2401441579c9206da001c0030c710446001811082ab000c1ee4153800617aa0a3c003050d028600180a0824b000c09241458006139a097c0031d810476001877c803f000c00f41158006278a072c003133903760018b1081b7000c14840d9800638f2065c003085d030e001890e814f000c589409380061a22038c003153501be0018a9c80db000c0724039800600e2035c1e9065501860f2812117c900ae76184d8805302c413840278922273a012c593048d007607f8b3a8007000c72e80248037171419b4003822a01840128003003a0b6c036802b0dd2009400e800305b601b401580290036085c06d80cb0532009c09a806f00d6024c0f1406d89521b8c38f847d0e2d00ae012801d05b6171460f807100de01b4035802b115215942af85630afe383c16c830b065e078c24a854101261c24706870a812701b40358e50805700941828c1f003600a457c85b8803b00942e28c1f003a00ac18285b91d12000c25480a70dc500ae06d80cb00de01ac00d80290532085c645401d80de01b42b2855f05a9000e049802b004a0b6c061801d0e0a00ac049802505b6030c00d8027033a04bc036806b1702000c63e8bbd02aa3242001c01b004a0b6c013819d025e307c037806b000622a4545823715a5000e0ce80d9019601bc035802700363b9c25380b501ba000a00ec01b004e06740978025183e0364065806f00d615fc454870f1dce129c05a801d0005037664982371765030e00d8093004a0b6c0158c1f00522be445484a70dee1ddc23e877281270094037806d1d12024c10782cf0632030c38486ef0e1614c441986ea81873a240ce80a7803601b40358027025e2f0a049c19d00d601bc2ed85271d120094036802700360b3c18c812f17861c2437786eb0e161c3c5f9402b833a009c00d8137170a1c3c015401d976629ec11b801c8057036c065829900de01ac013801b0052085c0978ca9178208dc6534025804a0474053802b018601b403580290126051430180dc8127348c053809300de01b40358edb03c50516583853f05c50096691802500e201b40358145179636e45fb4145814e05640b0806d19b50476037806b0126036c065829d014e00ac036859f1c1e3942053c11d005605140a38ea500561a9c08e86fd0a7a029a0a3c591023905162e1879a828310241be412b891e061208ec02b05c6030a049c0930e610376036806b0e062f240a98bba8127024c01280dd0e4a14fc39b40dd81261cdc6ff807100d60f4c1b583d50196037422080c18b223a92049c0c30b2a0b8c015c02b0e6200a400d80c30056087409582df01b6032c037806b053a150424a402b823a036c09580dd0aa201c4036802b0e661cec39680c10dbd00ae08e802b01b604ac06e855101960a742c0809300e201b42988b690d9e177c3d68c99061e1a0c2ab411d81860b7c3c8812b014f036c065829d014d00ae09580c305be024c037806d00561e9c08e86511cc21b64336832706160b64152875b104e1eba08ec02b023a04ac06182df0f4e024c037806d05420b641858e0b0f5d047606182df00561d44036806b09bd00ae01585270256024c036806b02821d3408e81450d92398426f41458b2e161c3c74141828a024c0a0852d0d923984015852700da01ac08e84de8283030c16f81158e6e1ca4231872c805700ac3b8807100d60f4c1b587268057050408a820f0055045606182df0ee2095c3bb402b8ee204ac035802b003600a410b811509da0f5a08ac14102ae030c16f857f183e15ec278835b088e1e0c3a8802b004e11440a3869f0cb63c6c15a875b023e049c38f8061031a04520a3c78300da) (ReplayFast.packedGroup 6 0x2bbc0ed40a781ca353406d8bed0076029c06b80a91b3e13340ed85e50bda3ba433b80d70152367c07380cd0eda028c2168cab080e033a070cd9d091e101c1ee864e81bb0684247821b1a65029e0548d9f1b42131c6d080e118c6353406e80a91b3e102c06b80e7066a01cc06b80cd0bce029a07bc1a11a65039663180e181ee364206ecbed01b703ec6c840d78152367c0688393074e0e6c6cc89811b35033e0568d9c81930ebc1dc83a31b32368c05e8d9a815b06740d08d33021a0cb2053c4ff029a0b0c0ad80a6815303fc6c840a78d8632aa01fc591132500c62b78b99005200c40fa84f309e20dac01f88a3035a060201fc5af007e021c1f780cf008b0954137403f8b4e00fc1f3841f0c7900fe022822105761b1a018c5ad006200fc12d84ef04c202b4201403f8b5200c414285af0b4e15bc27b836b061e00fc139819b17c618f201fc25f030100c62b785af0b4e00c413884f704d600fc56f804503360c2c213864a806316bc2d684ef006200a4451856f1732029c05580a9019216b427783fb01ae06042b9856702ce173a06bc4d3001218f2064c5ad09de0fec2e585a7051e1a42054c8a30159029e2b78b990052029c45180a9015b15840c040a989de228c07080cd01be16b472b8ac3036602a40568ab30302033471485ce815b2b0c45180a903c206040d68bd516f502a62d384b8814f13bc2d785ad006309bc2018f290ac218f2014c57f061202c40188b17030604340148b911c2604442008e451c6e037c070833d04b21112014cb170612060c0868099006202c405380290f5208541098495059a065c16b8abf1992399a053c0a70b562c5c1848183021a0264058857f015212541b482d7139a0d541798bfd165102a658b83090306043404c8031022e02a44ea80dd09ee0da401c8251015902a608b827d0612060c05385ab006215fc0c6829f0411029e2d58b170612060c08680990afe15ac2b48b990152029c27b859906d60da40728544815b065c73340a981522c5c1848183021a0264058849506d20b5c4e680ad17fa399a056cb170612060c0868099092a07d42cc80b105ae02a4018818b095e171a054c569173215b458b83090306043404c8031016200a43d48213092a065c16682d7157e11247334031815a0c2458b8183021a26cc05680c90612060c06b84ef158e15844e68413095600c429f837903720602018c0b1015a032458b83090306043424a82d7042a084c06b84ef139a2b1c209857f00622f5405481450bee095c06d41458612060c3d481471d5500c64e6830903060fcc58b810d158e104c2a281b90f5206f40188145116106f62d48bfd1cd106e606d861503ae17141a940ad81ae0324255857f01620c24014811704fa0f9458b8183021a06e405680dd09ee0dac1b481bd00720de42a284ab06da0a9a0dccb170612060c08680b1095606e41f5842f031a0bba06bc4310193027406480d716ba12c2218c1f5061210c458b810d030512c65b889cd06d6110a08fcb17023e3c8c7308a44849712c40bd824a83f307e479141bb861a02c4329866d1cc2197c79181bb1d05139e47088d508be231a272c0ef12ed137e22b839709a21a14322848a89b3119422f87e089af061424784b883cf124411d41a783ce12c40d344b58b1e34ea257c24f04a2275406582cc85373a1414d41e3854a0eac0f1432b8ce2196c331832a894b24bc49a4495842a084c01c43838b220b8a19cc4b306710906120838288ff03bc03e447d84e209cc13e878888e316cc14b8197012609c20a2c5a9183a051222acc05181212445ed44518a0e2cfa227c4070d6d11367438ea708ba10443168262848b038c12243158b1a0c52224c28101a90f5630e83d501150dbe2c8836e888f366c2088da0888b2afc3d444398a9218f221ac3090162100217acb591c660bd2218c80b0072085405342dd8a7e0b72217c4e5042613da20cc5a709460de2202c53f037d01fe152807f05ed100625586b887fb229c0938a2e873f117c23988ba82af1b0c0ab40ad860e02b21b6c5d3071210020a2c2a5028903f607e840282e317f41fe40af815e0db40b841b981620c242558b17080a06e2146c28d073d02a621a80a8880b04346fb43eb97f237dc60943e590ea007c5988b70825b159c5e240ad825a02b21f1c037179900ae0ec802a87bb19cc42b43318b5616b42d384b909ba10cc6d3804508623be2088c3090661036606c811083c70a940f182f680f3130403c8df487af27cc23189fa840b15d42b78204855b0f94022415989520ab40ac43d581f609ca0b4c16917510eae5ac8d628473171411c429f957e12645b8405780ae0a7a1cfcbd914450e565298a7508be28ba10bc21711c6236c22f88cc87072284444845f11250e065278a2d08be29ca1b2c36510010dde52a8463146107ae0f5837684a7094c231847512dd0dde0f2886086df17042d042398b4e08e219ec5ad0b4e0114681833c86cf0d9c1dc83ad076630421b3c367075e0e9c6104367982a0ed46fc43658856204213dc27b17d90d866d284fd1bc10d2e011838c84f7366c1cf8d9e84ef09dc13d8daa867b100c1f1419183220fac25789e4866f31a451443318b4e1294198414596420514072432b9c9a149479143238136025c5b1431d835a2fb218bcbd506d60ddc21981711d663c241e8430f835a)) (q (ReplayFast.packedGroup 6 0x1ee010839318c60394378405b814a3664053805b06222fb40208021072601ec02d80a51b3236741a185e30ce603140ee81d51b42089469940c58262318c02d8139018a029c000805b0622029401083d3082a2fb46cc819d1a9a08c42608da08273042c3764131818a368c04680a700b60c44052802107a62fb46cc800101ca00bc6a681a11a6636446d281d50506090a062c0a700b60c445f680a51b3236741a1800100420e4c07283c11b3610340628c6309fe05142f184570ce636841ed841703ba2b3a062cd9d004200041e08d9b081a02946cc80a700b60c445f6804100c602541c98097018a06740d58d4d1a6603bc0ed82310382178c6d0867f082e077407bc27500d9031602a8e9500b736740528d99000200841c98ce900b60f041e68d9b17da116c0208e7d119617b403dc1db1a99016e6ce80a51b3200841c9807b00aa013c02d8c6317da176c5bb407b99d20004010807b08b2116c6d08d9b082e0f0c062817302fe04e430b8246818b2fb40528d99000203940ce802f18c606c40d5817302722b9c24f85a280f733a46ce807b00420e4c00083c31b3639f43428e3f0a6e353203dcce9014a3664010839301ca2fb402080c500f6178c74383cf037901ee5f680e500f613fc75085db1146318a062c0a51b320104010839301ca06740178c630356353469980c503b502960008021072603941e483bb17da366c0528ce908b603dc6ce81451cfa318c34280f91c7e06ac0a340f797da366c674845b0372060a052c001014e02941f48166814b00840008d4d0776366c1e48bed072603946ce80f703aa04c40ce81ab014a318c6d084ff082e178c25d8673091e145a098c1d501ca03e4631814508ae2b346d040f7804200041e38d4d0216017469980f701f204c463181a1037e090207bc021000235341dd8d9b1b3a0f245f68393033a02946d084170555029622b815d12f500066cf818b014a36646cf8021072603940538d4d01e600041df83111b3633a422d84090022070c13a80ad0c5e306419280e38f123642056cea71d0e0df400a813e8003367c6a680f3000236840528d9900ba00841c980e517da038c0548c6301ee13fc0a181730bda077433b80ad032b3674203842c815303cc07280a703fa0fc46ce8407085a1a542f38edd0151038e5f68d9f1a9a00841c9819d0286038c631414381e6039401d8aa881c706745f680011b42367c010839301ca06ac69981c113ee18cc31885e71d6e076c00284d68003367c0108393014e131c2058143033a0004674831117da03c46a6897b01a618da000c143033a367c0528d9900420e4c07281d108b2038c5f680011d0e04fc6a68005045d038e0a1819d1b3e02946cc8021072603941df8d9b01c635320a1c1431a99000622c839301ca00040ca8d9b077a368a0cac0f1098e178c350819500f9000607881d10002113454241439b3e131c0528d99004203940a18ce908b220ac6748459098e0e4c0728173077e0f2c6cd8da3089a234c35081958a62122a07bc0e5039e03dc3dd41439b3e03cc20584c700420e4c053831117da10b407980e50d2a179c27f8edd18c602a66bd88a31b2102966cf80210726039405380a51b42131c2058d4d015233a41888bed01c33bf42f686770d6d02a60e380f30816131c22c80e5085a1a5475f8142814b35341ad8021014e029467481dd06220f4421084c0814b367c26680f300420e4c0fa80a51a6604340ec8ad701c20652052c0e5014a367c266838518c602a45f6813b1b4a1dbc16740a59b3e07d45a08b430c6618c47698ee91d22366c6d280a518c6145437641f58386367c072819d13ee18cc3188ebf1dd22bb463181ab0c7634ca054c1c31b3e03cc0108393014e010405483251b4a187c6c841d78c4a143a071c0f309961134317829281033ce42ed402186ae00846cc80a701c60b140eb8d9f010212e424780e517da3bf42f186730c9e367420e8e190981038e0718da0832302045f640e38b2a35340108d9901ca132426f8d9b0ba636741a1840f01c62fb402083af01de01dc0c885e3091e078633983da81c70b140108d9902c617f46748d9f08b20e9c4e94021814e01740108d9b03c2368422b80e283c30b140108d9b03ae367c1cd89d308b633a40ee84c1084a36920ebcacd03ba08d20decb871a6506e607283f507d2318c0a78d9c82bb175c73e410f8a923692071c9d307460572010c05d16822d0c3e480210dce39bc270810f0b1e0d5a010c05d068e0dd43e484ab0dea01743e4834706ea00a40108b0b00ba1f2407184e1127e3692071c05d0f920d1c5a08b43021e13cc285838c804301743e4834706ea00e401481b91b220084053829901c62af425a82c083730d1c05385d91b460acc5f683b903723a8445c839f117906e614c80e305060e2a09ac05d021a06e411981348373017409882b302e506ce22c8a7f1b41066e05383a7076a36645f6805d010d063622d818d02c633a20c6c45708b636844998ce8831713346a64183814e059e209844082c33c2c244415d810e2fb20adc1630cb9053e1d18144828f0f3c6994145849a13fa08bc45b13a503960728d4c81cf3b246cd40e5829a029c0b08bed01ca33a40a786d319550396072815d195503960b08bed014e0c4206dc1a11a99035e0278136819f041c67440cd84ba34ca054c4cd02c2) (ReplayFast.packedGroup 6 0x1a6402e8bed1b3a03a42068af509f6043a013c0111b320e5c00280e5014e07f463180271b3a01f4674869917da00bc27f814f0bc6115c3398da10a2e35340ee80dc80fb009c6ce840d014e00140fe8c63002236641cb80e508b62a5c0a286090d0a2fb42478e3f0da60f3c699810d043605240cc4027814e00140fe8c6306f6000426280e500ba33a422d8027088e353403e8efb1a6501f62e8838480bb00446cc8397000a039434c8bed09fe178c75384d11b421e740624027802236641cb8001098a039422d8a970d0a19141eb848a804300446cc839700021314053840901da00842168bed0d2a0c447698e9119d1004600080110942009c6cd807d00ba367425e829509b501f60138d9b07360e8c0a18d9e80bb029c206834500ba2fb41888ce908b63534114837c80bb103400280a700220fe4631800101ca13fc0a785ed08ae19dc6d08081099e367a01dc11719d100460088d9f004e366c7358bed074600446cf8e6b17da001407c8c63004e366c02e80e509fe178c7438137021604346748d3308b60f3a008c0271b36001407280a708120e6c00886950d26179c01d8d9d00fa318c27f8bed062233a46a6845b038602b203ec3f103f900460138d9b0736102400084c5002201f45f64011804e366c2148001014e0c4467482a11a9a004413a80e2810b0b246a640818002131403ec0f1085900ee1cd8005000213140728ed30bce39f40c68bed09fe35340548c62804f01740538347004e2fb41df808502c633a40d9803b1b3e066c4e9403b804e2fb41a38600804f009c7648d9e804f00ec631802700ab03941da84ff0bda19dc2f4863501d2001400084c5085a102c2038da11b3a2b5c0528d328077001407280f91b3e01545f680f1076a00ec34a85e71dba01f46bd88a31d4202f46de405580ba029c1df8086804f0d1c0028001098a03940538101021604346748d3300ca02440e4802718c607f407c8d9f009606cc09f861b0cee00ec1598bec8077001407c8d9f014e07f400084c501e20ed401d404b87e2367420380e507260efc1de8bed1b4603c401d86950d26179c33f807d04ea02045284027821a34cc1a38027077e0ef41dd8bed1b46367c06d8130804f042c674810d1a6607240808001098a03940d9813f1d7e18cc05240218002131407280e0800b00040028c63009603940108d99004e367c6a681ab1a660704262819d01e607bc31985e71dfa2fb431b86771da60e9c02a8d9b031a143a02ac42d080e311c6ce404b81ca00846cc80271b3e00146318d4d035634cc0e08001098a067407981ef0c66179c77e8bed0c6e19dc3188eb709b60ea41648d9b1b4a1dbc2748d971b1e0b9c0c3848f1c95009e0108d99000a318c6a681ab1a660704000819d098a03940138bed008203bc0f786330bce0ebc03b4027800a318c0d58d33035e01540ce8001014e009c20a83c3010a058c674843f020e13145a08b4307da36747108da109221164207823a804f00846cc800518c606ac69981af000212a45a08b431b360e5c02583ed086636747108da1093a115c013404b804236641a08069000a318c0d58d33012206bc02a8001014e2d045a180b71b22099c5a48e211af6363c6d0804b03ee134434085cd0622033a010c00518c635340d58d330382067400080211d9204d40a1ce6b17d904d66cd84c501ca03bc0f786330bce04d46bd83a31db904d62828d90804300146318d4d035634cc0e0819d000213140728d9f01e607bc31986370bce19dc010813517da09ec76e803b1af6015c6c841359b3e00846cd84091a9a000426280e5033a03cc053839b0269008605380210e7e2fb2010c00518c635340d58d330382000426280e5033a367c07981ef0c6e19dc31985e7035e12a45a18073004211fc76e8d7b17ea00ec02b8ea1077a2ab201dc3f1032900861da8d9e800b0004254819d013e00846cc800517da353401d8d9f02860e4c13d83470712399201dc03b1a6635340028bed00423664000809901d2067426280e51d92366c1d184ff0bd218d40f7897b038a36846cb806f80de364201dcd4d000a2fb401d80e90002067426280e515260e12098c03b01ca0edc32b40059a9a00146cf80010042366409880a7033a131407284db008e366c1cd8409026b01ec1888ce880f7070c149845b015a18ba023c3bf1505001600080211b3204c4053819d098a03941e4815b19d2353414986331d7e00146cd8347026a06cc0a34005804236640ad8ce9033a039400084c50262353414986331d7e070c22d813f000a2a52010c131014e0084674804700f603166998001098a03941d784ff0bd218d4052c3851a9901ee1888bec808f353404c8047033a000426280e5014e028c2fa863503de071c0e28da11b2e016e0388da48043011c0ce80210bea028a010c19d00021314072863505263532000c0e5014e00841c98001014a366402d807b033a03141f68c63008e195c5f683c30622366c674845b02ba028c2f985ef1d7e11341e78da1097e34ca0aec001018a016c1f68c63026303ac6a640c58002060c02d407b80b60004053807b07da07f203dc07b17da029c6a6802100020f0c6cd831119d2116c1e68da300b6104c0528441018a0a1c098852b14962f541c0413185d618342d1856909e2268c2958a3f03d2223a062c855042e234c30681e91169)))) (q (q (ReplayFast.packedGroup 6 0x366c33c86950591003602e8d9f0086318c1ec80011956039426380251a9a071c03a80f303de18cc75f84d519d207540068d9907e201541f0400d81e6131c07281c703de18cc305862f013a0f640008cab014e09b4005800d00aa03dc00740258086318c1ec805d1b3e005c02684c7081602740008cab014e067435a83f11b32012422983a7010210b434a8ed31d7e19e426884d506ba366c674833f08362b8c01280c3040d020602e8d9f01e6353200bcbed01e2005a02ec04318c6029c20983ed00ba067405a802307c101760218c6300ba36841f684131a9a0f8403ac4c9000232ac072833f06920d3c6cc8d9b08a60e5c22b80ba80bb125c0bc4043800232ac053809f0086353407581a500ba00546d080751a66125c0ec84bd025e3664229808119d2072c26284be8103125c3ce80ad09060c0c57b829080eb353402e8da1000232ac0d28015020a070403e81dd014a182c13680811b3218c425e8eb7025501761ec8075000232ac07280eb038e0694264801503de023c3198d991da6134402e407597da03a400bcd9d000232ac5f6803d01ca005c6cf83b5098e102c03b80d30bd901566ce841f1b4901060008cab03aa03346a6401797da029c209801708820004655803d01ca0fb41f48c631b320ebc32b81a51a99005e0008cab17da039400b843307d23664010c3af08a605d44014017898a00046558bed007a039400b80750bc617a47538e870d5e191426a8ce9008236641d7845309a212346cd834f06260082020c4c5097a123c256809d014e09a41dd8d9b088e115c25b8da503a60d646cb401797da029c051801704d23a842ed83bb00ae366c6318055008234ca051c4c5000232ac01e80e51b320ebc22980770bc617a4753864509a212346cd834f062614c46d14085800232ac01e80e5082610546ce8d9b0746115c029c24d00ed00566cf80ed000232ac02180a30be63b4c0678da3016e03140298085020a34cc04c801501ca029c0438393077e35346cd84cd152a10241bf81c5038e0d846cb80711b41033e06280b7014e2b6a062cbed1b3e03941da8aea810b367c0008cab008603940628067010a195c5f64085816e029c39f8d9f1b3603b40008cab0086028c2fc86770109019e1cd80671b35031605b8d9f01da0004655804301ca029c05185f30c1604a40628bed019e0e4c15940cf816e03940008cab0086367c6ce80c517da03b405185f90cee101c053842d08be1dfc39f8d9a818b0ed432b40b79b3e36641d38d9f1b3203940008cab15da17cc30580ed08a625b400a82b8815b2f4c1c8848281530004655869d0c263ba43b64081800232ac0cf810501ca02044b68bed011e3662052c0a7025e104c0008cab0c4206d46c8809305020af2048c2831b21023e1a480530792087a040c001195607041448d9f01de25ec0af8da11b3239dc25e8d9b091e0e8c12e407d83820004655810519d201f45f680ef024a057c3108d99030a123c25e407d800205bc6748cab020a039432e8d9912da181c7438edf00bb1efc6cd4055898a3534047841100d2000465580e5014e071c07581a512ee07bc13a8633025e3afc0ea8ce908ba38e2020c001195613140d1803b800232ac082841101ca115c11d848f097a3664017c4d11b2625b2002c0a7000a1cfc0028347005e390c21084da805f367c5f680f1000232ac01e80e507260ef403b8da30bd218d4017808d014e36441158da4805f131426d802d800232ac07281dd03b233a46a68d33033e0a4a010c1531b45004677e8b8b089d00160008cab1b3201246cf8453074e001467481031a9a136c0e18421045a067c69981d9002100166cc8d9f074e000465584530092136c21081dd000a12a426e85b3036e0046261848f092e1a3c6ce400589b635346cc8d9f074e00046558453000a05d40088879078a368c2d28153111100460ee80011956029c0d2819f18c634cc02680b515d21e741fd4005800232ac0728e490f6a067c6994001800a00bc674810b0002367c34c8bed00aa00ea000c001005e33a408580111b32001434c8bed075e0172000c0211b3610540008e43000a1af2000c5e50baa00846cd80111b320e4c1e18bed0082000419f835e800300846cd83c11b46023400085a508660f0c0178ce9021600445a08b43005a15e42b6857702aa176c27a83d711cd00b60108d9b07862fb40538005000210cc0fe8c6301d20f046d1808d00c617a431a85e3082a00bc67484c501ca35341c28d3317a62b8c1d282750102368403e802d09323672040ca910b26081a03ec02f19d2000408581d51dce00145e980211b360f041e184330492126a017c02f0042366c5a08b430a2a3692017c0111b32029c0178393075e0642017c13b000a00bc699807d01ae2fb203ecd4d002236640028001098a0394039802702e617a431a8385055e318a02ec00501ca13fc01dc6ed18c500be017813b0042366c0028001014e136c01d8173026500ee0278b0c805f026409d80650042366c0088d99000a029c21081d915ae086c0368d9d091e09d404a81331a9a05cc0e1804f010e0f0c6cf840701e6370a013c04103b50086002802118c6009c09c8ce8804f009c0028001094e00446cc839701ca116c4e984331b3e0fec0eb8d33021a2b5c26d4021804e00446cc8397000200846cf8433007600446cc800501ca) (q (ReplayFast.packedGroup 6 0xe4c00f8486805f000465580051b3a000c0058d99003234cc04a840f038e00340128bed0686005401682270d621a341ed402d83aa12b40028b411686115c6cd841514d60e3c1a88b21189e05b40a84027800a36740058d990006103c1a181e0803304140cf849104da1cf4249400d8006029c006801917da007c0108c8d1b35008622b8002803f0f0c0104019801a09d40018027003e0064010c4571b3500661c980011956029c20a83c11b4613540468ce9003201b200fc00b00e6007a00cc0051b3a075474f8040801b02e40008cab0016366402480051b3a03940068bed003200846cd839900a5008620a838f13a60ec46d185071b49007e5f68d99000232ac072802080330004655800b1b32012400180e5072601dc2f4864509922cb2006c0051b3a002c6cc83430006000465580e5001a0e4c1e181191b3500360068ce91b2209d40058d99000232ac00c81051a6602640ea82431b360e5c4e94019801a33a46c885711af602fc05c800b1b32000c0e380051b3a000465580e5014e007c6c7827903ee365c6d2801906b20b2c31a8099012e131462681ee803f00346748d91013636940028d9d0006103c0008cab003e0b2c0ea84c51a66067c0f3400d801636640008cab00061a740138bed0152318c0d680011956040c0028d9d081e03941c983c3001a366a013ce3f0bd23afc31980b904ea0004655800b1b32012400181c701ca029c039807707320e4c20a8443098a00b40f8400b8006071c0008cab01ca002c01d8ce9007a1a7475f8633004e09d405c802e804f000c01d8ce9007a00046558103004e0e4c0028d9d081e071c04a80e50bc203bc6c883ef17d900f622e80e68077002c7358bed007634cc04c81d501de018c0028d9d0006103c0e3809501ca029c264808501ee139201dcbed01de00046558063001600146ce8003081e071c04a80e50922124c3118083018e18bc13a802f83da00b61928abf1b21009e0058003038e000465584c90286005e01e81db1de20cea005c001195606740d280f918c5000e0028d9d1b42000c20684071b36367c0058e771b31002e6d080051b3a000c2068d9b1b4a002c0008cab002e2fb401e81db0bca1754229834306b9005e6d080051b3a000c2068d9b080e367c6d2800b000232ac1e18a831b32114c54684510c2e368c0a989ca802b0004655845301ca33a40b781031742148c631400b87262a0c6cc83ad0015000e6d08003002e00546cf40179b4a000c0648bed002e39ac6cc40179b4a000c1c98397075a366c005c4511b45000e6d280171b2e07146d080051b3a02540008cab014e002c5f6803d01de076c01d85e50bd209e477486351b22000c021802d03b2318c2668d3304be367c0cf815f0fe23662005cda5002e365c6d080051b3a000465580a7009a002c0138279000607640ee8d3302de04140cf802f0cba36641a1826d027a199c307402f800232ac6d08da5014e005c6cb804d0016009c13c800303b234cc0cf810503ba33a40e280e51b3e1334116807b1b32011c6cd400b9b4200046558065001601a46748d9b008e3664229802e809b36840008cab01ca03cc0758d9f18c6364404b801f0e8207640ee8ac502de39ac27c8d9908a6207a013cda11b4a109400b8d97038a00146ce8095000232ac05386cd1dd2010c6318097004e067c69981d9012201b2013c1c5000a367404a867f0c5e3b5c33c80e512ee27dc2628d911b3e0b2c1e480271b31010e000876d195500ee0318e7303b500be0028d9d06860004655804901ca0d7433a867b0ce617ec1ed8129091e06740cf8bd31a65009e0028d9d0686000409e8caa804b018c1d780ef1ce6009a00bc0051b3a000465580171b3201242298343004a2fb41d780270bca17541ae4025800232ac00b8d9908a6368407280a71b4a1dbc0388c630132148c0828d32802f005c0a18017004a0e8c073402581de0004655803d1b42005c0ed85e51dd2009457d8c62804b025c03740179b42029c0078c63012e016a00ac393074e0e6c6cc8a831b35003e0008cab034a0052006c26308ba186c4658a96800b010c6318017009a00bc0028d9907e20efc58a4005800a0674017834f08360034699800f1b4207340008cab020a010c63180e512da181c0418185091e0f7c1f68d9f045a3532002c02f0086318c00b804d001e36840068d33000232ac07280a7016a0fb41f88d9f1b320e9c2638453007612342ca8005004a090201dc0011956041407286a31d1a00944b6402f8086318c00b804d001e36840008cab014e366c22b802f016a0fb41f88d9f1b32143c7808778805f003c6d08d9b08ae111c00b80011956003469981050086318c072819d005e36641f8808f1b3e019c26389d304760f2c2478da30c0a0d8428f84db147d005e0078da1001a34cc0218c6307b2029c5f680171b3e104c1f686b31b360e8c02a819d1e0a00ea02ac457000232ac07280f907ae3664229816109a1003e007804318c6000465583f11b32114c02483ed1b3e0e9c0068d33020a039402a896d0c1e199c1b14055800232ac012c19f1a99003e00780231a9d003e7578d990086318c05380b5033a35340008cab001a34cc08280e512da182c0e0822d1b3e02940ee807c801b010c631800d1b42353424b841d172e366402e8d9f073a0e9c0008cab08a6012419f834f06ba) (ReplayFast.packedGroup 6 0x295c176807d000a00544d4889500ce0c3402b806114b2013441a859314ba0b7c69d4005809a020444a80051136164404182df0f7211dc43f4083854a0422002c0810616019c03e8871000a222a040c08100fa26b2040ca5b009a019c531891d01020c2c534803f054a03541288ba917a60bec18085a90b22008416980431d6a289421e811b023902060f483290cd61b64689402d807e00b203ece5d00e701345344071824e287a024c3a7001d01061cb800e807f01342be857f14f9003e024800f0b1e00fc2e0859d001e012429c89e6807b12a4039400f801e271c01f80491b5a00f4404403f93ce00fc0248539037e0b1201fc00f13be2e744e3400f8092397403889eb11fe13ec02482ed10f6265402b89610b520c0415289bf001e2784705806b061619b45d580d50c5205dc5ac8041007d01c647f8071137d01ce2d4807280e300a44f3403f807e202202bc82706561b82024c04d13d1004e01885c502220124009805700e101ee18481ba80ef27e44a68a47142201dc03d8a3e80ef01dc2e0807480ef291c48b8029111e284403b89a50afe01f451f84a7161e25c40c9882d07ee274c23c8dad150101f6523807b88ee11d4239882d150210144e940779cba01d60268a8080e70c0c5fa4031894e00c400b407180620ab2005c3150b6e002a037ca37143a119441b406d88ea259a034ca610b76295a033ca6700d229b42c8806713ba101429f883b1d4a288423b8a5e80d328842318a3a80cf28842308a3a80cb019407d8dba80cb01946f48087009e022c0d6814d196e31ac6af81c709920e1a032c0870046019453f8dde80cb17fc1598dd9072e13e44f3405b80b61a92031ca0d00ca288c50c840500c501962c88ea50a7e2862031c46b103500ae25485c51da200ac0ac405f81622f7a019c483050a096428e80331c8a0b62008c0111e46012a02ec17d04d5016e46e827280a3017c02883d080b329f450580291255009e2538437004d014e3458e6f06cd01360298463009a28a2029ca49009b0f5c1468153009a118c23689c908660ddc55084ad09b501360268a13051a054c23c89d308660a741b58bd5062e38bc1ff809f0b2e1b2436886291cc219c41768891134e0c9c0d48e6d061605dc5d58972809b21bc14683d7086600a45ea84db125212b436f892c807700ec3d887cb03d21f4201dc1eb05f2217201cc337007200ec235845f080a208a01dc45f08d228ba01cc4670966162c6e48039009a0c342348e610d5a14d40298e6d0075014e35685350072013423482e5094a250449e841911d9013678e86e10ce21b74125846908be119c2ae803b9322270c4e5841911f500e6026803b00710136029846713cd00e602c819d00720134233898e809b0ba4026403980b2117c02d8f1d0dc219c423580390aba265a02dc30d05ba265a02cc46908be27d2029c46908be27d422f846b13de1014406403993de00e4406404d809a119c4de8d690dba398449d8e6d13710136233887680971fac02580530029012e0258e5d009a1fbc02580558b8214fc2ce83831c550136026880880a7117c3f4404d8fd611843f4404b857e1fca024c4a903fd011e2b485630409010e15b83aa80830484687403d88ca274a018c5ab006100ee0f4829a807314fc170402f88ca288a013cba10116396407e401584a6261c00a8a23130610143f6846512dd0056511895f08c225ba008c7db004e1f7400884370029009e01387e6805b129c58740278fbe118c3ee40259072287c23d89da80430a940b4401f89c613da00cc2371b15005e2bf88a8802b1f7c23087d880231f7426c87de801f129c5fa400d851a0e52005c08907a900162c58d3680070ef473740019a9a002c0078c63001a0004031831c8003000c0058d9f099603cc0028d9d081e071c04a80011956039400a8ed70d9a25dc75f8ee5033a067c699801900223664001800119560d1c00b84d519d1005e053800b001e318c0088d9900b202cc04b811317a62b8c01c811505ca0bc40f9816b1b1d00560088d99001a005467480170032080c6d240198016367c6cd839b000a36741a28ed30016367c0108140802f002c0078c630022366402c80970006367c26580f3038e12b4002800119560394053863303de06740cf80b307f234cc6c8825f04ce044c5e980d9041a126a00ac2750016000c6cf84cb01e6071c07280a71b22369400a8ebf0c661e1200ac0011956040c0088d99001a000c07282630406366a008c00d0016003c63180031b3e132c0028d9d01ca004418e400d8006002c6cf84cb01e600146ce840f000232ac1c9800d1b3201241a1842d0d2a19e4579400d802a366c1c9800b001e318c0018d9f0996071c0028d9d012a000465580a7077e2fb403180170096003200ac393000a36741a280030016367c26580f3081e10b434a80211da60502006c19d1611002e00680051b3a002c6cc8003081e071c04a8001195600945f680191a66009c00a802d13a60e5c6cd85fd001636640028d9d000232ac00180191a66009c04a840f038e00340128bed002a00b400f848f17a6120c4e983ad1b460c0c3a08af6804f00146ce809500163664001840f038e00340128bed000232ac229834301ca0e4c1e1823d1b35007e0028d9d012a002c6cc8003081e071c006802517da000465584530992039401386a1005e))) (q (q (ReplayFast.packedGroup 6 0x39ac159802101a2260404084cd0056031c51e4003804a033c01080030019033e64d85491bc201746064025814e02542d880cf004a035a067cdb500ba2fc2036c0fb0ae206b406740038066003c001806c806701240198c00818f0acc1f780c701a224e406a802081af00840198bf081ab003c6da4081801e356a015c0810056288a069c053012d01ee019800f180501c60218884807b01c403d4005807a0012005c00b0009009e0138004807701c401d40cf80e211c2066c0710705032e0388244819301c40cb40c7896a0012062c0710c9903060388322817f01c416340bd81ea001205dc071042102e60388868816f01c475840b596d60012059c0710fe902be0388abe815b185c00240ab8b360012054c5c10009029e2c78004814b01c44cd40a380e21fea050c0710ff9027e29c8004813b14f4002409b80e20a5a04cc53f0009025e2d18004812b1684002409180e223da047c0710f95023616f800481130304002408795b603444c0405b80b6010c443405b80b6288c16a8004810b010c43e40838086220a035c0430f69016e002802105be01ac021805b0f6901ae00282df00b6203440f80290f9d016e2358a1280ab01c44d34021800a0084175805480a716440024021800a01c4029858f096a16842d9805b035a008423e806a8043008410c405b800a014c30b8c0700ba377402d8dd7017a379a029c053010a020c6034085810a03ec6db408580a60d2c04340539bba014c02e8c07008237946eb8adf1b6d020e02d8e6f1bad00560268015144501fe1b7800480d701c430c404380e20014509899b008636b416f8a2300d619ac36c802b080a0bac5158d69144d010e5098043005e208a021c823142600c40028043086e27ba03ec5890b1601da03dce0b136100be235802e80eb08040fd82a8804b009421d40719cba001202fc05f1bba01b60198c0280bf003c02e8c06801f0e6c007405d8746003a02dc3af001d01661d9800e80a70e84007404d88f6003a01cc42b001d00ce1da800e806311bc007402b88ce003a00fc48f1ccd006e255807a8027078c03f400d80a6003a002c033001a0014009806d0036007c02d80850056171c251803900c20c34018401f8056016c00680050942017400f8031054a021401c830b175603540c7824f01960bf408a837103bd00e602f801300da006c0468e550d360bb40448c5b056a0d6c1078e171c1601d200fc2ed0036004c036830d00e2016c02f832b0dc200e42c584610b7e2364007400d801a00cc03e803100be016c04282ed094e123c02e8059010601345d5831f0642032c0468e550d360ad462d820f06b6007c1fd8e3b09b502360098e5f00d901360bb804c81070c04152830b05ee05dc01c844b003501f603e80710036004c036830d00b6047c176407d80be006c009806d061a05ec03e82ec809b0134041408b809a137a044c04d07f902160268a7c80e30134453406d809a26d202fc04d145d017602687aa807301345294031809a262a00dc04d150d004e0268033002600c453a4013809a006c0198013001900c6026805b006229f200dc8a70036262c01c8a8680b70134505401b809a0bb42d4805b000a00cc54382ff02ee006c427805f114e01b453a805d141501b609081a680bf013400d884f0066004c0b2401b863200cc18282db0036003202dc033060a01c40064059809a00a41fe40398072294a019c04d125500ae0268058803f0da400f4021835a15c402d401789360012009c4a90b8a0284010801700520444036805f00562e8404284a90042005c2b784f70052017c050806d0b8a04440158ba100260c1c09686c7065e09ac18d80331ca606da042c2670301020e5438df114a5017e02f83310665017e254805e8043397401083d7140d0206230800e80fb049c330405d894e017a01fc03f00b901ce01f843480e300fc11c406f807e2e42036c03f047d01a601f8e1280cf00fc2114063807e2702030c03f161d017e01f88a8804b0db420a8d40804300fc25485c5060a00b402f8e130162062411c82b11c6e087417740158902003a002c00500e636b4037400594c60084002802913fa00540078481002a003c002802908761fe4039802505be203a012c073004a14e402ac5491bcd00966f2853311861184468401580e61014012801510350096039847700c5008648c890708be244a00ac45f1051001603980151b5a001200ac837009a00540108025001e0014060853f1235010e29f80c0804300540078005004a053403e8055112e01f40028015001e16ec0338061126e25440f28589069a16f41858931060216441b780430041018603e8005029a005400780550b82019c26280691356015c4bc802d13fd0096532891f000a0054033807d135e226c0f28a01001e2f54540834d061610cc1b58e2f12a60484132897f054a053418080af085e02ac06a88df05c6173c17a870704be322a00ac14d002a0e4c2428024802b0054237888a802b005400285c100fa11ec4cd819312ce27b40168906802b11ec4a2400580ce0054030807d000a256c4388039133d018600a800500c22194498894b0072019a030c005002a018443580670672222a030c06703d20184038806d12fd01c61868265010217c4038408182a629a2030c1e912fa0a6c151830d00ae099471a8127041e28d475a8a1a802b) (ReplayFast.packedGroup 5 0x218c048809b02661c543e94005803200144938911003e1f5a002c017005600bc00280210032382c186804d009634c43e64005805e00ac00c8e0b061a1f4c4788477000a2482017c0910056006400f808e805700ac48188ef002e34c4485402b8aa6029200bc017001d00962a1800e8047027400740218132003a00fc00f01320132007c0190112003c41188e9105d003e044801f001e1194520401f801e0224511400f898a003a00ec0a90059004e1808012800303340004019811a000200bc0ab00010046021885e801f00bc23b8a12801b01340188084801300ec64b40078086001c00480a9009a0fdc5024009801a026a003c0070012003640980a9094e018402580111cc20a2c42540098266079464b400780861f4c2328914800702942328054800300ac04d8003001a152400080cb1b79000600b80191bd6014c01080c90012007c00380af05020b3c05a814b029a025c00183c1003200741e3800f1bb609d407f8093001a01f40008de108ae1344045805500ee1a0426482231dca16f40b58da8804300646de401f8032005c0018053012e0f3400f80208033000c00680b70031007e0018053012e003404a85ab00fe002400f804700ce37ac1e58099098e288c6ed84531972280c0278373026d007e0018053012e0f2c03f86c5004a288c65c84531bb5005e03f800900f1001e00380170033014c04b80030132003404a85b30b5600244ba8649103200fa00bcdbd000f008402980970006026400680950b6616c42d58009000201fc06480b709820064759895d048e018c1fd8037006a008c1a883e3054a005c17780bb003e001c78982cf1b16115413b815701e2053432a401980fe014c04a80c90982000c00680b70042025c04c85b301820024000800f003a00cc6f58c0d098e00641f1805101860b44185803c8067014c04b80030132003403f807714de117c513401d80a6025c001809900fe139a001c053012a01fc00e8002804b13342638d5c803b032c0628039004200cc4c0807a8013002400e80c90196140200ec009003a014c04a85b3012e01fc0128074803b014c04b807f16b2001c04e80028013014c03f8095012e16cc060800916b2027428680030192032c05c801d00bd0026060827104de002406480cb04fe00741058b9b0042027403d4039819601b2007c0d300fe00e404c800e807301fc53b802b018a00e4010402b9ac2029c056809d012a02a400140258132000a007ca71149a117c515400d813a02b2001c003001a10ec0108059001e019401280871b690096006843b004201246d9400d800606b4006802b004a36d2015c5d302e100960208db2801b)) (q (ReplayFast.packedGroup 4 0x40058009000d002e0028a26801300042328076800f006442340058042000e00c80050006003c04f82ed0002001c050884d0012205400e80290096048c0fc400980021f52003c003001e027c000804d121a000c007809f000201c401489f0800b000c007809f000200640028a23009a20fa002c0191009000e00282ed0006249418480091412001c00580b101be03240224009940a002400d89888017005c0394009802e01ba003c01700d100160028083009a00643de4005810601345da801901060bb40938003000e20f2000c0050002000e00c80030145001600c8001004202ca000c019001600040048005001a229427d8e0b06160c34009886c801b13ec00780250a92281400b806906e618f2005c009000a0084006800b002a00a41b2843b00b62ed40088844802b01ac2c287ba80170084007800b0a9a13ec00f400d800a008400784fb002a002c006801f887202f2006c0210019004600b8e0b061a012c03087c10956205a004c2ed000a006400480210fee005c0218021176a01344208057009600b440b400980320674099804305da049c27d8007017e325c05b8ca4800b007c010800500120064008804d0f61002600f8021000a004404d82ed09f6049c00c81330012013465987cd167e009c657805d1781007e00c800505da) (ReplayFast.packedGroup 0 0x18023000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26897 : (runProg 6 (evenMask 217) (s26897,get4 s26897 0) p26897).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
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
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h24 h28 h30 h44 h46 h54 h55 h56 h64 h80 h84 h90 h91 h106 h107 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u108 := (R u44 Z2242 44)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s26897 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4838 u38 38),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z847 65),(R Z5730 u38 38),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1975 u118 118),(R Z6840 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3386,Z7825,Z3386,Z3386⟩⟩,⟨⟨Z185,(R Z5014 u106 106),Z185,Z185⟩,⟨(R u71 Z1163 71),(R (R Z5864 u53 53) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u44 Z2260 44),(R Z7043 u28 28),(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3644⟩,⟨⟨Z387,(R Z5256 u22 22),Z387,Z387⟩,⟨(R u126 Z1535 126),(R Z6256 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2642,(R (R Z7247 u24 24) u55 55),Z2642,Z2642⟩,Z4022⟩,⟨⟨Z618,(R Z5565 u127 127),Z618,Z618⟩,⟨Z1789,Z6580,Z1789,Z1789⟩,⟨Z3018,(R Z7513 u24 24),Z3018,Z3018⟩,(R Z4570 u106 106)⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4863 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,(R (R Z5767 u106 106) u127 127),Z917,Z917⟩,⟨(R u71 Z2021 71),Z6876,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3445⟩,⟨⟨(R Z268 u22 22),Z5040,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1235,Z6002,Z1235,Z1235⟩,⟨(R u126 Z2377 126),(R Z7079 u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3725⟩,⟨⟨Z452,(R (R Z5292 u22 22) u50 50),Z452,Z452⟩,⟨(R u91 Z1591 91),(R Z6328 u80 80),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2663,(R Z7293 u80 80),Z2663,Z2663⟩,(R (R Z4124 u22 22) u84 84)⟩,⟨⟨Z654,(R Z5618 u107 107),Z654,Z654⟩,⟨(R u44 Z1826 44),Z6664,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z3120 u108 108),(R Z7594 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R (R (R Z4678 u50 50) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4885 u53 53) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z993 u24 24),(R (R (R Z5798 u53 53) u107 107) u117 117),(R Z993 u24 24),(R Z993 u24 24)⟩,⟨(R Z2080 u120 120),(R Z6900 u55 55),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3506⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5148 u84 84) u106 106) u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u91 Z1376 91),Z6068,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7153,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3830⟩,⟨⟨(R Z517 u27 27),(R Z5361 u90 90),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u1 Z1663 1),(R Z6410 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7378,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R (R (R Z4238 u22 22) u53 53) u117 117)⟩,⟨⟨(R u7 Z707 7),(R (R Z5663 u106 106) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1850,(R Z6737 u24 24),Z1850,Z1850⟩,⟨(R u126 Z3302 126),(R Z7700 u24 24),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R (R Z4747 u53 53) u117 117)⟩⟩,⟨⟨⟨Z88,(R Z4930 u22 22),Z88,Z88⟩,⟨Z1108,(R Z5823 u50 50),Z1108,Z1108⟩,⟨(R u44 Z2244 44),(R Z6948 u24 24),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3593⟩,⟨⟨(R u71 Z331 71),(R (R Z5172 u50 50) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1439,(R Z6176 u80 80),Z1439,Z1439⟩,⟨(R u121 Z2535 121),(R Z7195 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3886⟩,⟨⟨(R u44 Z564 44),(R (R Z5528 u53 53) u117 117),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R Z1736 u50 50),(R Z6492 u55 55),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u121 Z2950 121),(R Z7454 u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4432 u106 106)⟩,⟨⟨(R Z754 u80 80),(R (R Z5689 u53 53) u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1920 u117 117),(R Z6786 u80 80),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3341,(R (R Z7753 u28 28) u55 55),Z3341,Z3341⟩,(R Z4792 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4845 u53 53) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5742 u38 38) u50 50) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1984 7),(R Z6845 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3413⟩,⟨⟨(R Z191 u84 84),(R Z5019 u106 106),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u71 Z1171 71),Z5956,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u44 Z2266 44),Z7055,(R u44 Z2266 44),(R u44 Z2266 44)⟩,Z3651⟩,⟨⟨(R u1 Z402 1),(R (R Z5270 u22 22) u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u126 Z1546 126),Z6276,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2646,(R Z7255 u28 28),Z2646,Z2646⟩,Z4042⟩,⟨⟨Z625,(R (R (R Z5573 u50 50) u53 53) u117 117),Z625,Z625⟩,⟨(R Z1813 u107 107),Z6602,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z3029 57),(R Z7529 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4868 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z940,(R (R (R (R Z5775 u50 50) u53 53) u106 106) u117 117),Z940,Z940⟩,⟨Z2030,Z6887,Z2030,Z2030⟩,Z3452⟩,⟨⟨Z288,(R (R (R Z5053 u53 53) u117 117) u127 127),Z288,Z288⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6020,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u126 Z2390 126),(R Z7096 u24 24),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3732⟩,⟨⟨Z462,(R (R (R Z5303 u22 22) u53 53) u117 117),Z462,Z462⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6352,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2671 56),(R Z7300 u80 80),(R u56 Z2671 56),(R u56 Z2671 56)⟩,(R (R Z4150 u84 84) u106 106)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5625,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1830,(R Z6688 u55 55),Z1830,Z1830⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7651 u28 28) u55 55),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4704⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4890 u50 50) u53 53) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R (R (R Z5803 u50 50) u53 53) u107 107) u117 117),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u57 Z2086 57),Z6912,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3519⟩,⟨⟨(R u71 Z318 71),(R (R Z5152 u84 84) u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u91 Z1384 91),(R Z6100 u55 55),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2461 44),Z7164,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3859⟩,⟨⟨(R u91 Z525 91),(R (R (R (R Z5378 u53 53) u90 90) u106 106) u117 117),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u65 Z1692 65),Z6424,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7404 u80 80),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R (R Z4276 u90 90) u106 106)⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5668 u53 53) u106 106) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1857,(R Z6749 u80 80),Z1857,Z1857⟩,⟨Z3317,(R Z7715 u24 24),Z3317,Z3317⟩,(R (R (R Z4764 u53 53) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4948 u53 53) u90 90) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1119,(R (R Z5833 u53 53) u117 117),Z1119,Z1119⟩,⟨(R u44 Z2248 44),(R Z6994 u28 28),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3613⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5188 u53 53) u84 84) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6200,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),(R Z7217 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z3982 u22 22)⟩,⟨⟨Z586,(R Z5544 u106 106),Z586,Z586⟩,⟨Z1744,(R Z6512 u24 24),Z1744,Z1744⟩,⟨(R u121 Z2955 121),(R Z7463 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4450⟩,⟨⟨Z774,(R (R Z5703 u53 53) u117 117),Z774,Z774⟩,⟨Z1951,(R Z6796 u28 28),Z1951,Z1951⟩,⟨Z3355,(R Z7766 u28 28),Z3355,Z3355⟩,(R Z4816 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4852 u38 38),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z866,(R (R Z5756 u106 106) u107 107),Z866,Z866⟩,⟨(R u7 Z1995 7),Z6858,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3422⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5025 u53 53) u107 107) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1210,(R Z5972 u80 80),Z1210,Z1210⟩,⟨Z2310,(R Z7068 u80 80),Z2310,Z2310⟩,Z3670⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5276 u22 22) u106 106) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1568,(R Z6296 u80 80),Z1568,Z1568⟩,⟨Z2652,Z7273,Z2652,Z2652⟩,(R Z4060 u90 90)⟩,⟨⟨Z644,(R Z5588 u106 106),Z644,Z644⟩,⟨(R Z1817 u107 107),Z6632,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R (R Z7578 u24 24) u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4874 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z958 91),(R (R (R (R Z5785 u53 53) u106 106) u117 117) u127 127),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2061,(R Z6891 u28 28),Z2061,Z2061⟩,Z3470⟩,⟨⟨Z293,(R (R (R Z5111 u53 53) u84 84) u117 117),Z293,Z293⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6032,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2404,(R Z7126 u24 24),Z2404,Z2404⟩,Z3752⟩,⟨⟨(R Z488 u106 106),(R Z5332 u90 90),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1643,Z6368,Z1643,Z1643⟩,⟨(R u56 Z2684 56),Z7313,(R u56 Z2684 56),(R u56 Z2684 56)⟩,(R (R Z4166 u50 50) u84 84)⟩,⟨⟨Z696,(R Z5632 u50 50),Z696,Z696⟩,⟨Z1834,Z6715,Z1834,Z1834⟩,⟨(R u126 Z3202 126),Z7673,(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R Z4734 u22 22)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4900 u53 53) u117 117) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1054,(R (R Z5810 u107 107) u127 127),Z1054,Z1054⟩,⟨(R (R Z2131 u106 106) u107 107),Z6925,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3563⟩,⟨⟨(R u71 Z322 71),(R (R Z5157 u84 84) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1389 91),Z6116,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2488,(R Z7177 u24 24),Z2488,Z2488⟩,Z3864⟩,⟨⟨Z548,(R Z5392 u90 90),Z548,Z548⟩,⟨(R u65 Z1700 65),(R Z6448 u55 55),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7427 u80 80),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4306 u90 90)⟩,⟨⟨(R u7 Z723 7),(R Z5673 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1866 u108 108),Z6757,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z3321,(R Z7721 u24 24),Z3321,Z3321⟩,(R Z4777 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4983,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1127 u118 118),(R (R Z5842 u50 50) u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u44 Z2252 44),Z7017,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3619⟩,⟨⟨(R u7 Z341 7),(R (R Z5229 u22 22) u50 50),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1487,Z6216,Z1487,Z1487⟩,⟨(R Z2607 u118 118),(R (R Z7238 u24 24) u28 28),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3996⟩,⟨⟨(R Z596 u108 108),(R Z5554 u107 107),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1757,(R (R Z6532 u24 24) u55 55),Z1757,Z1757⟩,⟨(R u121 Z2959 121),(R Z7472 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4498 u53 53) u117 117)⟩,⟨⟨Z783,(R (R Z5712 u38 38) u106 106),Z783,Z783⟩,⟨Z1957,(R (R Z6829 u24 24) u28 28),Z1957,Z1957⟩,⟨Z3373,Z7788,Z3373,Z3373⟩,(R (R Z4822 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4859 u106 106) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5762 u50 50) u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2013 71),Z6866,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3428⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5032 u53 53) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5988 u24 24),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2339,(R (R Z7072 u28 28) u80 80),Z2339,Z2339⟩,Z3696⟩,⟨⟨(R u65 Z430 65),(R Z5285 u22 22),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1580 91),(R Z6316 u80 80),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2658,Z7280,Z2658,Z2658⟩,(R Z4084 u106 106)⟩,⟨⟨Z650,(R (R Z5608 u106 106) u107 107),Z650,Z650⟩,⟨Z1822,Z6646,Z1822,Z1822⟩,⟨Z3102,(R Z7589 u28 28),Z3102,Z3102⟩,(R Z4650 u50 50)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4881,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z974,(R Z5794 u107 107),Z974,Z974⟩,⟨Z2074,Z6895,Z2074,Z2074⟩,Z3498⟩,⟨⟨(R u7 Z305 7),(R (R Z5128 u84 84) u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u91 Z1370 91),Z6052,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R Z7136 u28 28) u55 55),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3769⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R (R (R Z5348 u53 53) u90 90) u117 117),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R Z1656 u80 80),Z6392,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2694,Z7341,Z2694,Z2694⟩,(R Z4184 u84 84)⟩,⟨⟨(R Z702 u80 80),(R (R Z5653 u38 38) u106 106),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u44 Z1838 44),Z6732,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R (R Z7694 u24 24) u28 28),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩,Z4743⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4915 u50 50) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1075 u117 117),Z5818,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u44 Z2196 44),(R (R Z6935 u24 24) u80 80),(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3569⟩,⟨⟨(R u71 Z327 71),(R (R (R (R Z5161 u53 53) u84 84) u107 107) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u91 Z1393 91),Z6152,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2504 u80 80),Z7183,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3880⟩,⟨⟨(R u44 Z555 44),(R (R (R (R Z5414 u53 53) u90 90) u117 117) u127 127),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1706,Z6468,Z1706,Z1706⟩,⟨(R u57 Z2941 57),(R (R (R Z7443 u24 24) u55 55) u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4408 u53 53) u117 117)⟩,⟨⟨(R u71 Z746 71),Z5680,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1871,(R Z6768 u24 24),Z1871,Z1871⟩,⟨Z3326,(R Z7746 u28 28),Z3326,Z3326⟩,(R Z4787 u90 90)⟩⟩,⟨⟨⟨Z164,(R Z4992 u106 106),Z164,Z164⟩,⟨(R u7 Z1143 7),(R Z5852 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u44 Z2256 44),Z7022,(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3635⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5243 u22 22) u53 53) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1497,Z6240,Z1497,Z1497⟩,⟨(R Z2612 u118 118),(R Z7242 u24 24),(R Z2612 u118 118),(R Z2612 u118 118)⟩,(R Z4010 u106 106)⟩,⟨⟨Z606,(R Z5560 u50 50),Z606,Z606⟩,⟨(R Z1764 u106 106),(R Z6552 u28 28),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 Z2963 121),(R Z7490 u24 24),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4554 u106 106) u107 107)⟩,⟨⟨(R u1 Z823 1),(R (R Z5720 u38 38) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1968,(R Z6833 u24 24),Z1968,Z1968⟩,⟨Z3380,Z7810,Z3380,Z3380⟩,(R Z4829 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4839 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R (R Z5732 u38 38) u50 50),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1976 u118 118),(R Z6841 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3388,(R Z7826 u55 55),Z3388,Z3388⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z5015 u50 50) u106 106),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u71 Z1165 71),(R (R (R Z5865 u53 53) u117 117) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u44 Z2261 44),Z7046,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3645⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5258 u22 22) u38 38) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1536 126),Z6260,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2643,(R Z7250 u28 28),Z2643,Z2643⟩,Z4024⟩,⟨⟨Z620,(R Z5566 u50 50),Z620,Z620⟩,⟨Z1790,Z6584,Z1790,Z1790⟩,⟨(R u57 Z3019 57),(R Z7515 u24 24),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4582 u106 106)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z4864 u53 53) u106 106) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z921,(R (R (R Z5770 u53 53) u106 106) u117 117),Z921,Z921⟩,⟨(R u71 Z2022 71),Z6884,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3446⟩,⟨⟨(R Z269 u38 38),(R (R (R Z5043 u50 50) u53 53) u117 117),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u57 Z1242 57),Z6004,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2382 126),(R Z7080 u80 80),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3726⟩,⟨⟨Z453,(R Z5296 u22 22),Z453,Z453⟩,⟨(R Z1603 u127 127),(R Z6332 u80 80),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2664,(R Z7295 u80 80),Z2664,Z2664⟩,(R Z4138 u84 84)⟩,⟨⟨Z657,(R (R Z5619 u50 50) u107 107),Z657,Z657⟩,⟨(R u44 Z1827 44),(R Z6672 u55 55),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z3121 u108 108),(R Z7595 u28 28),(R Z3121 u108 108),(R Z3121 u108 108)⟩,(R (R (R Z4680 u50 50) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4887,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,(R Z5800 u107 107),Z1023,Z1023⟩,⟨(R Z2081 u120 120),(R Z6906 u24 24),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3508⟩,⟨⟨(R u7 Z315 7),(R (R Z5149 u84 84) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u91 Z1377 91),Z6074,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7156,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3841⟩,⟨⟨(R Z518 u27 27),(R (R (R Z5373 u90 90) u106 106) u107 107),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u1 Z1666 1),(R Z6412 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7381,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R Z4260 u90 90)⟩,⟨⟨(R u7 Z710 7),(R Z5664 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1851,(R Z6738 u28 28),Z1851,Z1851⟩,⟨(R u126 Z3303 126),(R Z7705 u24 24),(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z4749⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4931 u22 22) u50 50),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1110,(R (R (R Z5824 u50 50) u53 53) u117 117),Z1110,Z1110⟩,⟨(R u44 Z2245 44),(R Z6961 u28 28),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3596⟩,⟨⟨(R u71 Z332 71),(R Z5176 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1446 u84 84) u90 90),Z6180,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u121 Z2541 121),(R Z7197 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3974⟩,⟨⟨Z574,(R (R (R Z5538 u38 38) u53 53) u117 117),Z574,Z574⟩,⟨(R (R Z1738 u38 38) u50 50),(R Z6500 u24 24),(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,⟨(R u121 Z2951 121),(R Z7456 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4434 u107 107)⟩,⟨⟨Z769,Z5691,Z769,Z769⟩,⟨(R Z1921 u117 117),(R Z6788 u80 80),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3351,(R Z7760 u28 28),Z3351,Z3351⟩,(R Z4794 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4848 u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5748 u38 38) u53 53) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1986 7),(R Z6846 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3415⟩,⟨⟨(R Z192 u84 84),(R Z5021 u107 107),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u71 Z1172 71),Z5958,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 Z2267 44),Z7056,(R u44 Z2267 44),(R u44 Z2267 44)⟩,Z3661⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5271 u22 22) u50 50) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1553,Z6284,Z1553,Z1553⟩,⟨Z2647,Z7258,Z2647,Z2647⟩,(R Z4046 u127 127)⟩,⟨⟨Z628,(R (R Z5582 u53 53) u117 117),Z628,Z628⟩,⟨Z1814,Z6604,Z1814,Z1814⟩,⟨(R u57 Z3030 57),(R (R Z7530 u28 28) u55 55),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4596 u107 107)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4869 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z941 u27 27),(R (R (R Z5778 u50 50) u106 106) u127 127),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u56 Z2047 56),Z6888,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3454⟩,⟨⟨Z289,(R (R (R (R Z5084 u53 53) u84 84) u90 90) u117 117),Z289,Z289⟩,⟨(R u121 Z1279 121),Z6024,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2394 126),(R Z7097 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3733⟩,⟨⟨Z467,(R (R (R Z5308 u22 22) u53 53) u117 117),Z467,Z467⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z6356,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2673 56),(R Z7302 u80 80),(R u56 Z2673 56),(R u56 Z2673 56)⟩,(R (R Z4152 u84 84) u106 106)⟩,⟨⟨Z683,(R Z5626 u50 50),Z683,Z683⟩,⟨Z1831,(R Z6708 u55 55),Z1831,Z1831⟩,⟨(R u126 Z3195 126),(R Z7659 u55 55),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R Z4716 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4893 u50 50) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1047 u22 22) u53 53),(R (R Z5805 u50 50) u107 107),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R u57 Z2095 57),Z6918,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3521⟩,⟨⟨(R u71 Z319 71),(R (R (R (R Z5153 u53 53) u84 84) u106 106) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u91 Z1386 91),Z6104,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2463,Z7165,Z2463,Z2463⟩,Z3860⟩,⟨⟨(R Z541 u107 107),(R (R Z5382 u90 90) u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u65 Z1694 65),Z6428,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z7412 u24 24) u80 80),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨(R u7 Z719 7),(R Z5670 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1860,(R Z6753 u24 24),Z1860,Z1860⟩,⟨Z3318,(R Z7716 u24 24),Z3318,Z3318⟩,(R Z4771 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4971,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1124 u118 118),(R (R (R Z5834 u53 53) u117 117) u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u44 Z2249 44),(R Z6999 u28 28),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3614⟩,⟨⟨(R u7 Z336 7),(R (R (R (R Z5189 u53 53) u84 84) u117 117) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6206,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2590,(R Z7227 u24 24),Z2590,Z2590⟩,(R Z3986 u90 90)⟩,⟨⟨(R Z593 u80 80),(R Z5549 u106 106),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1750,(R Z6516 u24 24),Z1750,Z1750⟩,⟨(R u121 Z2956 121),(R Z7465 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4462⟩,⟨⟨Z777,(R (R (R Z5704 u53 53) u117 117) u127 127),Z777,Z777⟩,⟨Z1952,(R Z6807 u24 24),Z1952,Z1952⟩,⟨Z3357,(R (R Z7767 u28 28) u55 55),Z3357,Z3357⟩,(R Z4817 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4853 u38 38) u50 50),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,(R (R (R (R Z5757 u53 53) u106 106) u107 107) u117 117),Z897,Z897⟩,⟨(R u71 Z2007 71),Z6860,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3424⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5027 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1222,Z5976,Z1222,Z1222⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7069 u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3689⟩,⟨⟨(R u65 Z424 65),(R (R Z5277 u22 22) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1569,(R Z6304 u80 80),Z1569,Z1569⟩,⟨Z2655,Z7275,Z2655,Z2655⟩,Z4068⟩,⟨⟨Z646,(R Z5589 u107 107),Z646,Z646⟩,⟨Z1818,Z6634,Z1818,Z1818⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7581 u24 24),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,(R Z4616 u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4875 u107 107) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z961 91),(R (R Z5788 u106 106) u127 127),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2067,Z6892,Z2067,Z2067⟩,Z3471⟩,⟨⟨Z294,(R (R Z5117 u84 84) u106 106),Z294,Z294⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6036,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2407,(R (R Z7127 u24 24) u55 55),Z2407,Z2407⟩,Z3754⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R (R (R Z5336 u53 53) u90 90) u117 117),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨Z1650,Z6372,Z1650,Z1650⟩,⟨(R u56 Z2685 56),(R Z7322 u28 28),(R u56 Z2685 56),(R u56 Z2685 56)⟩,(R Z4170 u84 84)⟩,⟨⟨(R Z699 u80 80),(R (R Z5634 u53 53) u117 117),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u44 Z1835 44),(R Z6716 u80 80),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u126 Z3203 126),(R (R Z7689 u24 24) u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩,Z4739⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4910 u38 38) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1072 u117 117),(R (R (R Z5812 u53 53) u107 107) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u44 Z2151 44),Z6927,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3564⟩,⟨⟨(R u71 Z324 71),(R (R Z5158 u84 84) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u91 Z1390 91),Z6118,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2501 u108 108),(R Z7178 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3866⟩,⟨⟨(R u44 Z550 44),(R Z5395 u90 90),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u65 Z1701 65),(R Z6452 u24 24),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z7437 u24 24) u80 80),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4372⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5676 u53 53) u107 107) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1868 u108 108),Z6759,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z3322,(R Z7725 u24 24),Z3322,Z3322⟩,(R (R Z4778 u22 22) u50 50)⟩⟩,⟨⟨⟨Z141,(R Z4985 u50 50),Z141,Z141⟩,⟨(R Z1128 u118 118),Z5845,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u44 Z2253 44),Z7019,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3620⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5231 u22 22) u53 53) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1490,Z6224,Z1490,Z1490⟩,⟨(R Z2608 u118 118),(R Z7239 u24 24),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z4000⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R (R Z5555 u53 53) u107 107) u117 117),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R Z1759 u106 106),(R Z6536 u28 28),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u121 Z2960 121),(R (R Z7473 u55 55) u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4514 u38 38) u106 106)⟩,⟨⟨Z811,(R (R (R (R Z5713 u38 38) u53 53) u106 106) u117 117),Z811,Z811⟩,⟨Z1961,(R Z6830 u24 24),Z1961,Z1961⟩,⟨Z3375,Z7798,Z3375,Z3375⟩,Z4824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4860 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z913 u84 84),(R Z5763 u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2016 71),Z6867,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3430⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5034,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1232 u120 120),(R Z5992 u28 28),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2342,(R Z7075 u80 80),Z2342,Z2342⟩,Z3710⟩,⟨⟨(R u65 Z431 65),(R (R Z5286 u22 22) u50 50),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1584 91),(R Z6320 u80 80),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2660,Z7284,Z2660,Z2660⟩,(R Z4088 u107 107)⟩,⟨⟨Z651,(R (R (R Z5613 u53 53) u106 106) u117 117),Z651,Z651⟩,⟨(R u44 Z1823 44),Z6648,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z3115,(R Z7590 u28 28),Z3115,Z3115⟩,(R (R Z4658 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4882 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z980,(R (R Z5795 u107 107) u127 127),Z980,Z980⟩,⟨(R Z2077 u120 120),Z6896,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3501⟩,⟨⟨(R u7 Z306 7),(R (R Z5129 u84 84) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u91 Z1372 91),Z6056,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2449 u107 107),(R Z7144 u55 55),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3799⟩,⟨⟨Z493,(R (R Z5352 u38 38) u90 90),Z493,Z493⟩,⟨(R Z1657 u80 80),(R Z6400 u55 55),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2695,(R Z7346 u24 24),Z2695,Z2695⟩,(R (R Z4186 u84 84) u127 127)⟩,⟨⟨Z703,(R Z5655 u38 38),Z703,Z703⟩,⟨Z1845,(R Z6733 u80 80),Z1845,Z1845⟩,⟨(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R Z7695 u24 24) u28 28),(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R (R Z3232 u55 55) u61 61) u64 64)⟩,Z4744⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4916 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1103,(R (R Z5819 u53 53) u117 117),Z1103,Z1103⟩,⟨(R u44 Z2198 44),(R Z6939 u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3570⟩,⟨⟨(R u71 Z328 71),(R (R Z5163 u84 84) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u91 Z1426 91),Z6160,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2505 u80 80) u108 108),(R (R Z7191 u24 24) u80 80),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,Z3881⟩,⟨⟨Z557,Z5513,Z557,Z557⟩,⟨Z1712,Z6472,Z1712,Z1712⟩,⟨(R u57 Z2947 57),(R (R Z7446 u28 28) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4414⟩,⟨⟨(R u71 Z748 71),Z5685,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1893 u38 38),(R Z6769 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3328,(R (R Z7747 u28 28) u55 55),Z3328,Z3328⟩,(R (R Z4788 u38 38) u90 90)⟩⟩,⟨⟨⟨Z165,(R (R Z4998 u53 53) u117 117),Z165,Z165⟩,⟨(R u7 Z1146 7),(R Z5855 u50 50),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 Z2257 44),(R Z7038 u80 80),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3637⟩,⟨⟨(R u71 Z366 71),(R (R Z5248 u22 22) u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1498,Z6244,Z1498,Z1498⟩,⟨Z2613,(R Z7243 u24 24),Z2613,Z2613⟩,(R Z4012 u106 106)⟩,⟨⟨Z609,Z5561,Z609,Z609⟩,⟨Z1765,(R Z6560 u28 28),Z1765,Z1765⟩,⟨(R u121 Z2964 121),(R Z7491 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4562 u106 106)⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z5721 u38 38) u53 53) u107 107) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1971 u118 118),(R Z6834 u24 24),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3382,(R Z7811 u55 55),Z3382,Z3382⟩,(R Z4832 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4840 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1977,(R Z6842 u28 28),Z1977,Z1977⟩,⟨Z3390,(R Z7832 u55 55),Z3390,Z3390⟩⟩,⟨⟨Z189,(R Z5016 u106 106),Z189,Z189⟩,⟨(R u71 Z1167 71),(R Z5868 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u44 Z2262 44),Z7048,(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3647⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1541 126),Z6268,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2644,(R Z7251 u28 28),Z2644,Z2644⟩,(R Z4026 u50 50)⟩,⟨⟨Z621,(R (R Z5568 u53 53) u117 117),Z621,Z621⟩,⟨Z1791,Z6592,Z1791,Z1791⟩,⟨(R u57 Z3020 57),(R Z7516 u24 24),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4584 u106 106)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4866 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z924,(R Z5772 u106 106),Z924,Z924⟩,⟨(R u71 Z2023 71),Z6885,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3449⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5046 u50 50) u127 127),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6008,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u126 Z2384 126),(R (R Z7081 u55 55) u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3727⟩,⟨⟨Z456,(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),Z456,Z456⟩,⟨Z1606,(R Z6340 u80 80),Z1606,Z1606⟩,⟨Z2665,(R (R Z7296 u24 24) u80 80),Z2665,Z2665⟩,(R Z4142 u84 84)⟩,⟨⟨Z663,(R Z5620 u107 107),Z663,Z663⟩,⟨Z1828,Z6680,Z1828,Z1828⟩,⟨(R Z3123 u108 108),(R (R Z7596 u28 28) u55 55),(R Z3123 u108 108),(R Z3123 u108 108)⟩,(R Z4686 u50 50)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4888 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1034,(R (R Z5801 u107 107) u127 127),Z1034,Z1034⟩,⟨(R Z2082 u120 120),(R Z6907 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3512⟩,⟨⟨(R u7 Z316 7),(R (R Z5150 u84 84) u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u91 Z1379 91),Z6076,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2454,(R Z7157 u55 55),Z2454,Z2454⟩,Z3854⟩,⟨⟨(R Z519 u27 27),(R (R Z5374 u90 90) u106 106),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u1 Z1672 1),Z6416,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7383,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z4264 u90 90)⟩,⟨⟨(R u7 Z713 7),(R Z5665 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1854,Z6740,Z1854,Z1854⟩,⟨(R u126 Z3306 126),(R (R Z7711 u24 24) u55 55),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R (R Z4758 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4944 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1113,(R Z5826 u50 50),Z1113,Z1113⟩,⟨(R u44 Z2246 44),(R Z6985 u24 24),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3610⟩,⟨⟨(R u71 Z333 71),(R (R Z5178 u50 50) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1447,Z6188,Z1447,Z1447⟩,⟨(R u121 Z2542 121),(R Z7199 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3976⟩,⟨⟨Z575,(R (R Z5542 u106 106) u107 107),Z575,Z575⟩,⟨Z1739,(R Z6504 u24 24),Z1739,Z1739⟩,⟨(R u121 Z2953 121),(R Z7458 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4436 u107 107)⟩,⟨⟨Z770,(R Z5692 u127 127),Z770,Z770⟩,⟨(R Z1922 u117 117),(R Z6790 u80 80),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3352,(R Z7761 u28 28),Z3352,Z3352⟩,(R (R (R Z4795 u53 53) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4849 u38 38) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z859,(R (R Z5753 u106 106) u107 107),Z859,Z859⟩,⟨(R u7 Z1990 7),(R (R Z6847 u28 28) u55 55),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3417⟩,⟨⟨Z194,(R Z5022 u107 107),Z194,Z194⟩,⟨(R u71 Z1174 71),Z5964,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u44 Z2268 44),Z7061,(R u44 Z2268 44),(R u44 Z2268 44)⟩,Z3663⟩,⟨⟨(R u65 Z418 65),(R (R Z5272 u22 22) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1557,Z6288,Z1557,Z1557⟩,⟨Z2649,Z7260,Z2649,Z2649⟩,(R Z4056 u22 22)⟩,⟨⟨Z635,(R (R (R Z5583 u53 53) u117 117) u127 127),Z635,Z635⟩,⟨(R Z1815 u107 107),Z6612,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u57 Z3032 57),Z7547,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4598 u50 50) u107 107)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4871 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z942 u27 27),(R Z5781 u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z2052 u38 38),Z6889,(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3456⟩,⟨⟨Z291,(R (R Z5105 u84 84) u106 106),Z291,Z291⟩,⟨(R u121 Z1280 121),(R Z6028 u55 55),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2401,(R Z7119 u24 24),Z2401,Z2401⟩,Z3735⟩,⟨⟨Z477,(R (R (R (R Z5309 u22 22) u53 53) u117 117) u127 127),Z477,Z477⟩,⟨Z1633,(R Z6360 u24 24),Z1633,Z1633⟩,⟨Z2675,(R Z7304 u80 80),Z2675,Z2675⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨Z684,(R (R Z5628 u53 53) u117 117),Z684,Z684⟩,⟨(R u44 Z1832 44),(R Z6712 u55 55),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u126 Z3198 126),Z7668,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R (R Z4718 u53 53) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4897 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1049 u53 53),(R (R (R Z5806 u50 50) u107 107) u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u121 Z2126 121),Z6919,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3522⟩,⟨⟨(R u71 Z320 71),(R (R Z5155 u84 84) u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 Z1387 91),Z6108,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2472 44),(R Z7166 u55 55),(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3861⟩,⟨⟨Z546,(R (R Z5385 u90 90) u107 107),Z546,Z546⟩,⟨(R u65 Z1695 65),Z6432,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R Z7413 u28 28) u80 80),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R Z4294 u90 90)⟩,⟨⟨(R u7 Z720 7),(R (R Z5671 u106 106) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1863,(R Z6754 u28 28),Z1863,Z1863⟩,⟨Z3319,(R (R Z7717 u24 24) u55 55),Z3319,Z3319⟩,(R (R Z4773 u22 22) u38 38)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4973 u50 50),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1125 u118 118),(R Z5837 u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u44 Z2250 44),Z7004,(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3615⟩,⟨⟨(R u7 Z338 7),(R (R Z5196 u22 22) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1475,Z6208,Z1475,Z1475⟩,⟨Z2596,Z7231,Z2596,Z2596⟩,(R Z3988 u90 90)⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z5551 u107 107),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1751,(R Z6524 u24 24),Z1751,Z1751⟩,⟨(R u121 Z2957 121),(R Z7468 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4478 u107 107)⟩,⟨⟨Z779,(R (R Z5709 u38 38) u106 106),Z779,Z779⟩,⟨Z1954,(R Z6808 u28 28),Z1954,Z1954⟩,⟨Z3359,Z7780,Z3359,Z3359⟩,Z4819⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4854 u38 38),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,(R (R Z5759 u106 106) u107 107),Z909,Z909⟩,⟨(R u71 Z2010 71),Z6861,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3425⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5029,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1229 u84 84),Z5980,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2323,(R Z7070 u80 80),Z2323,Z2323⟩,Z3691⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5279 u22 22) u50 50) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1574 u27 27),(R (R Z6308 u24 24) u80 80),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2656,(R Z7277 u55 55),Z2656,Z2656⟩,Z4072⟩,⟨⟨Z647,(R (R Z5594 u53 53) u117 117),Z647,Z647⟩,⟨Z1819,Z6636,Z1819,Z1819⟩,⟨Z3071,(R Z7586 u24 24),Z3071,Z3071⟩,(R (R Z4618 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4876,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z966 u84 84),(R (R Z5790 u50 50) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2069,Z6893,Z2069,Z2069⟩,Z3472⟩,⟨⟨Z295,(R (R Z5118 u84 84) u107 107),Z295,Z295⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6040,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2413,(R Z7132 u28 28),Z2413,Z2413⟩,Z3756⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z5340 u90 90),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1653 u80 80),Z6376,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2686,Z7325,Z2686,Z2686⟩,(R Z4172 u84 84)⟩,⟨⟨(R Z700 u80 80),(R (R Z5648 u53 53) u117 117),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u44 Z1836 44),(R Z6720 u24 24),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u126 Z3206 126),(R (R Z7690 u24 24) u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4741 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4912 u84 84) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1073 u117 117),(R (R (R (R Z5813 u53 53) u107 107) u117 117) u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6932 u80 80),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3566⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5159 u50 50) u84 84) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u91 Z1391 91),Z6124,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2502 u80 80) u108 108),Z7179,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,Z3868⟩,⟨⟨Z551,(R (R (R Z5399 u53 53) u90 90) u117 117),Z551,Z551⟩,⟨(R u65 Z1703 65),Z6460,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 (R u54 Z2890 54) 56),(R (R Z7439 u24 24) u80 80),(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩,Z4390⟩,⟨⟨(R u71 Z742 71),(R Z5678 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1869 u108 108),Z6761,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z3323,(R (R Z7726 u24 24) u55 55),Z3323,Z3323⟩,(R Z4779 u22 22)⟩⟩,⟨⟨⟨Z162,(R (R Z4987 u53 53) u117 117),Z162,Z162⟩,⟨Z1129,(R (R Z5848 u53 53) u117 117),Z1129,Z1129⟩,⟨(R u44 Z2254 44),Z7020,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3632⟩,⟨⟨(R u71 Z361 71),(R Z5240 u22 22),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1495,(R Z6232 u55 55),Z1495,Z1495⟩,⟨Z2610,(R Z7240 u24 24),Z2610,Z2610⟩,Z4002⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z5558 u107 107) u127 127),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R Z1760 u106 106),(R Z6544 u28 28),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 Z2961 121),(R Z7474 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4536 u38 38)⟩,⟨⟨(R u1 Z814 1),(R (R Z5715 u38 38) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1963,(R Z6831 u24 24),Z1963,Z1963⟩,⟨Z3376,Z7800,Z3376,Z3376⟩,Z4826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4861 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5764 u53 53) u106 106) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),(R Z6868 u55 55),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3441⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5035 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5996,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2345,(R Z7076 u80 80),Z2345,Z2345⟩,Z3713⟩,⟨⟨Z436,(R (R (R Z5288 u22 22) u53 53) u117 117),Z436,Z436⟩,⟨(R u91 Z1585 91),(R Z6322 u80 80),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2661,(R Z7286 u55 55),Z2661,Z2661⟩,Z4096⟩,⟨⟨Z652,(R Z5615 u106 106),Z652,Z652⟩,⟨Z1824,(R Z6652 u55 55),Z1824,Z1824⟩,⟨(R Z3118 u108 108),(R Z7591 u28 28),(R Z3118 u108 108),(R Z3118 u108 108)⟩,Z4666⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4883 u50 50),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z986,(R (R Z5796 u50 50) u107 107),Z986,Z986⟩,⟨Z2078,Z6898,Z2078,Z2078⟩,Z3503⟩,⟨⟨(R u7 Z309 7),(R Z5131 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u91 Z1373 91),(R Z6060 u24 24),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2450 u107 107) u127 127),Z7145,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3823⟩,⟨⟨(R Z514 u27 27),(R Z5355 u90 90),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1658 u80 80),Z6404,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2700,Z7370,Z2700,Z2700⟩,(R (R Z4218 u22 22) u107 107)⟩,⟨⟨(R Z704 u80 80),(R Z5658 u38 38),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1847,Z6734,Z1847,Z1847⟩,⟨(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R (R Z7696 u24 24) u28 28) u55 55),(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R (R Z3233 u55 55) u61 61) u64 64)⟩,(R Z4745 u50 50)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4924 u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1104,Z5821,Z1104,Z1104⟩,⟨Z2207,(R Z6941 u80 80),Z2207,Z2207⟩,Z3589⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5168 u53 53) u84 84) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 Z1427 91),(R Z6168 u55 55),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2506 u80 80) u108 108),(R (R Z7192 u28 28) u80 80),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,Z3882⟩,⟨⟨(R u44 Z559 44),(R (R Z5517 u53 53) u117 117),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R Z1734 u38 38),Z6476,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7450 u28 28) u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4422⟩,⟨⟨(R u71 Z749 71),(R Z5686 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1902,(R (R Z6782 u24 24) u80 80),Z1902,Z1902⟩,⟨Z3333,(R Z7749 u28 28),Z3333,Z3333⟩,(R (R Z4789 u90 90) u106 106)⟩⟩,⟨⟨⟨Z166,(R (R Z5012 u106 106) u107 107),Z166,Z166⟩,⟨(R u71 Z1158 71),(R (R (R Z5858 u50 50) u53 53) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z2258 44),Z7039,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3641⟩,⟨⟨(R u71 Z367 71),(R Z5251 u22 22),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1499,Z6248,Z1499,Z1499⟩,⟨Z2623,(R Z7245 u24 24),Z2623,Z2623⟩,(R Z4014 u107 107)⟩,⟨⟨Z612,(R (R Z5562 u53 53) u117 117),Z612,Z612⟩,⟨Z1787,(R (R Z6568 u28 28) u55 55),Z1787,Z1787⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7501 u24 24),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4564 u106 106)⟩,⟨⟨(R u65 Z843 65),(R Z5725 u38 38),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1973 u118 118),(R Z6836 u24 24),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3384,Z7821,Z3384,Z3384⟩,Z4833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4842,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R (R Z5741 u38 38) u50 50),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1981 7),(R Z6843 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3412,Z7835,Z3412,Z3412⟩⟩,⟨⟨(R Z190 u84 84),(R (R (R Z5017 u53 53) u106 106) u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1169 71),(R (R (R Z5871 u53 53) u117 117) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u44 Z2264 44),Z7054,(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z3649⟩,⟨⟨(R u1 Z398 1),(R (R Z5269 u22 22) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1542 126),Z6272,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2645,(R Z7254 u28 28),Z2645,Z2645⟩,(R (R Z4035 u53 53) u117 117)⟩,⟨⟨Z623,Z5570,Z623,Z623⟩,⟨Z1792,(R Z6600 u55 55),Z1792,Z1792⟩,⟨(R u57 Z3021 57),(R Z7520 u24 24),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4586 u106 106) u127 127)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4867 u106 106) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z938 u27 27),(R (R Z5774 u50 50) u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2024,(R Z6886 u80 80),Z2024,Z2024⟩,Z3451⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z5052 u53 53) u117 117),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6012,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u126 Z2388 126),(R Z7084 u24 24),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3729⟩,⟨⟨Z459,(R (R (R Z5302 u22 22) u50 50) u127 127),Z459,Z459⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R Z6348 u55 55) u80 80),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2666,(R Z7298 u80 80),Z2666,Z2666⟩,(R (R Z4146 u38 38) u84 84)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5621 u53 53) u107 107) u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u44 Z1829 44),Z6684,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7613,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4702⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4889 u50 50),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1044 u22 22),(R (R Z5802 u50 50) u107 107),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2083,Z6910,Z2083,Z2083⟩,Z3517⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5151 u50 50) u84 84) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 Z1381 91),Z6084,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2459 44),Z7158,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3858⟩,⟨⟨(R u91 Z522 91),(R (R Z5377 u90 90) u106 106),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u65 Z1689 65),Z6420,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z7400 u24 24) u80 80),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R (R Z4274 u90 90) u106 106)⟩,⟨⟨(R u7 Z714 7),(R Z5667 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1856,Z6741,Z1856,Z1856⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7713 u24 24),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,(R (R Z4759 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4947 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,(R (R Z5827 u50 50) u127 127),Z1114,Z1114⟩,⟨(R u44 Z2247 44),(R Z6987 u24 24),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3611⟩,⟨⟨Z334,(R (R Z5181 u50 50) u84 84),Z334,Z334⟩,⟨Z1461,(R Z6192 u24 24),Z1461,Z1461⟩,⟨(R u121 Z2547 121),(R Z7204 u24 24),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z3980 u84 84)⟩,⟨⟨Z580,(R Z5543 u106 106),Z580,Z580⟩,⟨Z1741,(R Z6508 u24 24),Z1741,Z1741⟩,⟨(R u121 Z2954 121),(R Z7461 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4446 u50 50)⟩,⟨⟨Z771,(R (R (R Z5694 u50 50) u53 53) u117 117),Z771,Z771⟩,⟨(R Z1923 u117 117),(R Z6795 u24 24),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3353,(R (R Z7762 u28 28) u55 55),Z3353,Z3353⟩,(R Z4797 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4851 u38 38),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,(R (R Z5754 u106 106) u107 107),Z864,Z864⟩,⟨(R u7 Z1992 7),Z6856,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3420⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5024 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1175 71),Z5968,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2295,Z7063,Z2295,Z2295⟩,Z3665⟩,⟨⟨(R u65 Z421 65),(R (R Z5275 u22 22) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1562,(R Z6292 u55 55),Z1562,Z1562⟩,⟨Z2651,Z7265,Z2651,Z2651⟩,(R Z4058 u90 90)⟩,⟨⟨Z641,(R Z5587 u38 38),Z641,Z641⟩,⟨(R Z1816 u107 107),(R Z6628 u55 55),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z3046 121),(R Z7568 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4872 u53 53) u107 107) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z943 u27 27),(R (R (R Z5784 u53 53) u106 106) u117 117),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2058,(R Z6890 u24 24),Z2058,Z2058⟩,Z3469⟩,⟨⟨Z292,(R (R Z5106 u84 84) u107 107),Z292,Z292⟩,⟨Z1296,Z6030,Z1296,Z1296⟩,⟨Z2402,(R Z7121 u24 24),Z2402,Z2402⟩,Z3750⟩,⟨⟨(R Z487 u90 90),(R Z5328 u90 90),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1637,(R Z6364 u28 28),Z1637,Z1637⟩,⟨(R u56 Z2683 56),(R Z7309 u24 24),(R u56 Z2683 56),(R u56 Z2683 56)⟩,(R (R Z4156 u84 84) u107 107)⟩,⟨⟨Z695,Z5630,Z695,Z695⟩,⟨(R u44 Z1833 44),Z6713,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u126 Z3199 126),Z7671,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4730 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4899 u53 53) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1051,(R Z5809 u107 107),Z1051,Z1051⟩,⟨(R u121 Z2128 121),Z6920,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3524⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5156 u84 84) u106 106) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 Z1388 91),(R Z6112 u80 80),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2482,(R Z7173 u80 80),Z2482,Z2482⟩,Z3862⟩,⟨⟨Z547,(R (R (R (R Z5386 u53 53) u90 90) u107 107) u117 117),Z547,Z547⟩,⟨(R u65 Z1698 65),Z6440,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7416 u80 80),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R (R (R Z4300 u53 53) u90 90) u117 117)⟩,⟨⟨(R u7 Z722 7),(R Z5672 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1865 u108 108),Z6756,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z3320,(R Z7718 u24 24),Z3320,Z3320⟩,(R (R Z4774 u22 22) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4975 u53 53) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1126 u118 118),(R Z5838 u50 50),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u44 Z2251 44),Z7016,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3616⟩,⟨⟨(R u7 Z339 7),(R (R Z5225 u22 22) u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1476,Z6212,Z1476,Z1476⟩,⟨Z2602,Z7233,Z2602,Z2602⟩,Z3994⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z5552 u107 107),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1754,(R Z6528 u24 24),Z1754,Z1754⟩,⟨(R u121 Z2958 121),(R Z7469 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4486⟩,⟨⟨Z780,(R (R (R Z5711 u38 38) u50 50) u106 106),Z780,Z780⟩,⟨Z1955,(R Z6817 u55 55),Z1955,Z1955⟩,⟨Z3372,Z7782,Z3372,Z3372⟩,(R Z4820 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4855 u38 38) u53 53) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5760 u106 106) u107 107) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2012 71),Z6864,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3427⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5030 u50 50),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5984,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2336,(R (R Z7071 u24 24) u80 80),Z2336,Z2336⟩,Z3692⟩,⟨⟨(R u65 Z428 65),(R (R Z5280 u22 22) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1579 u27 27),(R (R Z6312 u28 28) u80 80),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2657,Z7278,Z2657,Z2657⟩,(R Z4082 u106 106)⟩,⟨⟨Z649,(R (R Z5598 u38 38) u106 106),Z649,Z649⟩,⟨(R u44 Z1820 44),Z6644,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7588 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,Z4624⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4879 u53 53) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z973,(R (R (R Z5792 u53 53) u107 107) u117 117),Z973,Z973⟩,⟨Z2071,Z6894,Z2071,Z2071⟩,Z3475⟩,⟨⟨Z296,(R (R (R Z5123 u53 53) u84 84) u117 117),Z296,Z296⟩,⟨(R u91 Z1369 91),(R Z6044 u80 80),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2423,(R Z7135 u28 28),Z2423,Z2423⟩,Z3763⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z5344 u90 90),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1655 u80 80),Z6380,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2690 u50 50),Z7336,(R Z2690 u50 50),(R Z2690 u50 50)⟩,(R Z4182 u84 84)⟩,⟨⟨(R Z701 u80 80),(R (R (R Z5649 u53 53) u117 117) u127 127),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1837,Z6731,Z1837,Z1837⟩,⟨(R u126 Z3209 126),(R (R Z7692 u24 24) u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4742 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4913 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1074 u117 117),(R Z5817 u50 50),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u44 Z2194 44),(R Z6934 u80 80),(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3568⟩,⟨⟨(R u71 Z326 71),(R (R Z5160 u84 84) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1392 91),(R Z6128 u24 24),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2503 u80 80) u108 108),Z7181,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3875⟩,⟨⟨(R u44 Z553 44),(R (R (R Z5413 u53 53) u90 90) u117 117),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u65 Z1704 65),Z6464,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R u56 (R (R Z2903 u24 24) u55 55) 56) u64 64),(R (R Z7442 u24 24) u80 80),(R (R u56 (R (R Z2903 u24 24) u55 55) 56) u64 64),(R (R u56 (R (R Z2903 u24 24) u55 55) 56) u64 64)⟩,Z4392⟩,⟨⟨(R u71 Z745 71),(R (R Z5679 u107 107) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1870 u108 108),(R Z6764 u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z3324,(R Z7743 u28 28),Z3324,Z3324⟩,(R (R Z4783 u22 22) u127 127)⟩⟩,⟨⟨⟨Z163,(R Z4991 u38 38),Z163,Z163⟩,⟨(R u7 Z1141 7),(R (R (R Z5849 u53 53) u117 117) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u44 Z2255 44),(R Z7021 u55 55),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3633⟩,⟨⟨(R u71 Z363 71),(R (R Z5241 u22 22) u50 50),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1496,(R Z6236 u80 80),Z1496,Z1496⟩,⟨(R Z2611 u118 118),(R Z7241 u24 24),(R Z2611 u118 118),(R Z2611 u118 118)⟩,(R Z4006 u38 38)⟩,⟨⟨Z599,Z5559,Z599,Z599⟩,⟨(R Z1762 u106 106),(R Z6548 u28 28),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 Z2962 121),(R (R Z7482 u55 55) u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4546 u38 38)⟩,⟨⟨(R u1 Z817 1),(R (R Z5717 u38 38) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1965,(R Z6832 u24 24),Z1965,Z1965⟩,⟨Z3378,Z7809,Z3378,Z3378⟩,(R Z4828 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4862 u50 50) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5766 u106 106),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2019 71),Z6875,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3443⟩,⟨⟨Z247,(R Z5036 u50 50),Z247,Z247⟩,⟨(R (R Z1234 u84 84) u120 120),Z5998,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2346,(R Z7077 u80 80),Z2346,Z2346⟩,Z3715⟩,⟨⟨Z440,(R Z5290 u22 22),Z440,Z440⟩,⟨(R u91 Z1590 91),(R Z6324 u80 80),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2662,(R Z7292 u55 55),Z2662,Z2662⟩,Z4114⟩,⟨⟨Z653,(R Z5617 u107 107),Z653,Z653⟩,⟨Z1825,Z6656,Z1825,Z1825⟩,⟨Z3119,(R Z7592 u28 28),Z3119,Z3119⟩,Z4668⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4884,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z992 u24 24) u28 28),(R Z5797 u107 107),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨(R Z2079 u120 120),Z6899,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3505⟩,⟨⟨(R u7 Z312 7),(R (R Z5132 u50 50) u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u91 Z1375 91),(R Z6064 u28 28),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2451 u127 127),Z7152,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3829⟩,⟨⟨Z515,(R (R (R Z5359 u53 53) u90 90) u117 117),Z515,Z515⟩,⟨Z1659,(R Z6408 u24 24),Z1659,Z1659⟩,⟨Z2706,Z7377,Z2706,Z2706⟩,(R Z4236 u22 22)⟩,⟨⟨Z705,(R (R (R Z5659 u38 38) u53 53) u117 117),Z705,Z705⟩,⟨Z1848,Z6735,Z1848,Z1848⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7698 u24 24),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z4746⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4927 u22 22) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1105,(R Z5822 u127 127),Z1105,Z1105⟩,⟨(R u44 Z2243 44),(R Z6943 u80 80),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3591⟩,⟨⟨(R u71 Z330 71),(R Z5170 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1430 91),Z6172,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2530 u50 50) u53 53),(R Z7193 u80 80),(R (R Z2530 u50 50) u53 53),(R (R Z2530 u50 50) u53 53)⟩,Z3883⟩,⟨⟨(R u44 Z561 44),Z5525,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R (R Z1735 u38 38) u50 50),Z6484,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R u121 Z2949 121),(R (R Z7451 u28 28) u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4430 u106 106)⟩,⟨⟨(R u71 Z751 71),Z5688,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1919,(R (R Z6783 u28 28) u80 80),Z1919,Z1919⟩,⟨Z3335,(R Z7752 u28 28),Z3335,Z3335⟩,(R (R Z4790 u90 90) u107 107)⟩⟩,⟨⟨⟨Z182,(R Z5013 u106 106),Z182,Z182⟩,⟨(R u71 Z1161 71),(R (R (R (R Z5859 u50 50) u53 53) u117 117) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 Z2259 44),(R Z7042 u24 24),(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3642⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5254 u22 22) u53 53) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 Z1530 126),(R Z6252 u24 24),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2640,(R Z7246 u24 24),Z2640,Z2640⟩,(R Z4016 u107 107)⟩,⟨⟨Z615,Z5564,Z615,Z615⟩,⟨Z1788,Z6576,Z1788,Z1788⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7512 u24 24) u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4566 u50 50) u106 106)⟩,⟨⟨(R u65 Z845 65),(R (R Z5726 u38 38) u50 50),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1974 u118 118),(R Z6837 u24 24),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3385,Z7824,Z3385,Z3385⟩,(R (R Z4834 u53 53) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26897 ok26897)
