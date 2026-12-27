import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s38267 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457357) (lf 7010438362724686807048) (lf 57349)) (node (lf 15100780689) (lf 136347495612427) (lf 130854233129002) (lf 15100780689)) (node (lf 98531217785703672605851654) (lf 123152416636968) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526567) (lf 119853881704532) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7379382255801213173892) (lf 3506557) (lf 7231790286609372577804) (lf 7379382255801213173892)) (node (lf 90068884532267569981440010) (lf 774702704563159064) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388872717) (lf 9150611975841031946284) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407076245678) (lf 1130511267736879112) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14026940553) (lf 125353386082344) (lf 1071950179734994964) (lf 14026940553)) (node (lf 1466531) (lf 8265123213309972791320) (lf 1466531) (lf 1466531)) (node (lf 6107603027) (lf 900822185827434554) (lf 6107603027) (lf 6107603027)) (node (lf 2056429) (lf 1130494776270176282) (lf 2056429) (lf 2056429))) (node (node (lf 32437673631771) (lf 102261695397899) (lf 1071947981114359834) (lf 32437673631771)) (node (lf 12953575583) (lf 1008892085552283676) (lf 12953575583) (lf 12953575583)) (node (lf 6510338135) (lf 1116998268758081600) (lf 6510338135) (lf 6510338135)) (node (lf 3195163) (lf 138004279984232) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1204363) (lf 3539291) (lf 7010501413119470108680) (lf 1204363)) (node (lf 11208532131) (lf 123154631311456) (lf 936857585956028486) (lf 11208532131)) (node (lf 5436416071) (lf 1035922479140732972) (lf 5436416071) (lf 5436416071)) (node (lf 8121032807) (lf 1026943867054456918) (lf 8121032807) (lf 8121032807))) (node (node (lf 81000833945388945089052676) (lf 864774695634010123) (lf 1071941383104970764) (lf 81000833945388945089052676)) (node (lf 1351139264859242508) (lf 7379535382582227583000) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 130306155323533) (lf 105560230330420) (lf 130306155323533) (lf 130306155323533)) (node (lf 13651122103079349665842) (lf 134701986709516) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14161207443) (lf 918828887084204043) (lf 1071964473386369044) (lf 14161207443)) (node (lf 12819259559) (lf 1026906483658653724) (lf 12819259559) (lf 12819259559)) (node (lf 8120885333) (lf 1035930175722405946) (lf 8120885333) (lf 8120885333)) (node (lf 25636552766) (lf 134702523777060) (lf 25636552766) (lf 25636552766))) (node (node (lf 8043492070650799079562) (lf 1035933476472012864) (lf 7305658340891777351716) (lf 8043492070650799079562)) (node (lf 12953559217) (lf 1035922479140667432) (lf 12953559217) (lf 12953559217)) (node (lf 141302345490641) (lf 1026930672914841672) (lf 141302345490641) (lf 141302345490641)) (node (lf 3424553) (lf 1130517868430622782) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630814725) (lf 3408231) (lf 936845488643768328) (lf 4630814725)) (node (lf 55528894341157) (lf 136347495776267) (lf 130855172767814) (lf 55528894341157)) (node (lf 110514274869385) (lf 900814489111822380) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835899593) (lf 9150612001129799385178) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 139271) (lf 918820090991050763) (lf 855780695619387404) (lf 139271)) (node (lf 8707709976289488486564) (lf 8486367048604578218008) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448523) (lf 119852807913524) (lf 14027448523) (lf 14027448523)) (node (lf 9224480056518695862450) (lf 1130494775867523092) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 702645114753925252) (lf 109960491499572) (lf 7674593214670058078230) (lf 702645114753925252)) (node (lf 34638576050203) (lf 8412553052910864777244) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120967193) (lf 8412616123096857378880) (lf 8120967193) (lf 8120967193)) (node (lf 3449251) (lf 138001058676774) (lf 3449251) (lf 3449251))) (node (node (lf 10537312397) (lf 981896874993221643) (lf 130854233079844) (lf 10537312397)) (node (lf 13624729795) (lf 1116994970222805032) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 112155958083660) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506485) (lf 1130517869235929162) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1122439) (lf 3359091) (lf 8560172030501967134728) (lf 1122439)) (node (lf 15503515811) (lf 837753097467265048) (lf 1071967775276744774) (lf 15503515811)) (node (lf 58829979623499) (lf 94565114216492) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742765) (lf 16846274677) (lf 7315742765) (lf 7315742765))) (node (node (lf 1433735) (lf 3489988619) (lf 792716007721582612) (lf 1433735)) (node (lf 12819226791) (lf 8486421091800106762264) (lf 12819226791) (lf 12819226791)) (node (lf 101553310987325458780586000) (lf 1117012562409111604) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040055) (lf 1130493676490096662) (lf 2040055) (lf 2040055))) (node (node (lf 13745439023113) (lf 136347495333899) (lf 8560199059796312801302) (lf 13745439023113)) (node (lf 12685107373) (lf 1008892084881096732) (lf 12685107373) (lf 12685107373)) (node (lf 122610245001371) (lf 981890277923536960) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 16443179184) (lf 3244303) (lf 3244303))) (node (node (lf 10671579287) (lf 126450682986507) (lf 909828290939273254) (lf 10671579287)) (node (lf 112713432342723) (lf 119852807913512) (lf 112713432342723) (lf 112713432342723)) (node (lf 9003056068993060733092) (lf 8412724216084984234060) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522881) (lf 7453115184498247565320) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548883) (lf 3244369) (lf 7674521149379438624776) (lf 548883)) (node (lf 15101075609) (lf 1035947767908483083) (lf 108864000622662) (lf 15101075609)) (node (lf 127007083520195) (lf 1117018059967332392) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407143297191) (lf 123152416637012) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1138699) (lf 3408255) (lf 6272568601973985820684) (lf 1138699)) (node (lf 6862972516324592599178) (lf 8486276976612030644248) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124496039062568972) (lf 900822184887795764) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 24696946768) (lf 1103496267042521096) (lf 24696946768) (lf 24696946768))) (node (node (lf 1204243) (lf 9060565032) (lf 909823891684802580) (lf 1204243)) (node (lf 1387172460461703204) (lf 8486511163792654336024) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14698569923) (lf 9150485882748046737466) (lf 14698569923) (lf 14698569923)) (node (lf 2105581) (lf 138001058578458) (lf 2105581) (lf 2105581))) (node (node (lf 50031738707987) (lf 1116994971498381370) (lf 101166882177050) (lf 50031738707987)) (node (lf 1581121) (lf 1035913683316555804) (lf 1581121) (lf 1581121)) (node (lf 123710025195727) (lf 8486421118188385828936) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391773) (lf 138001461477438) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597587) (lf 3277151) (lf 828753600028393480) (lf 1597587)) (node (lf 11476983971) (lf 1035953267949748324) (lf 1044946176036372554) (lf 11476983971)) (node (lf 57729259986953) (lf 8043618180232095678508) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273269289) (lf 1035953265466703958) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 112710479126669) (lf 83571944095768) (lf 828753600296828940) (lf 112710479126669)) (node (lf 95119232770189) (lf 8264979098121896673304) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117504253868195217548) (lf 109956934729780) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007251) (lf 1130512367516958732) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 1026915279751708683) (lf 7674755343157132083220) (lf 1220629)) (node (lf 855785096216887446) (lf 774704903452196892) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 6510272537) (lf 8412697184591615311930) (lf 6510272537) (lf 6510272537)) (node (lf 17249018049) (lf 1130512369127571492) (lf 17249018049) (lf 17249018049))) (node (node (lf 1286173) (lf 1116998269764829248) (lf 792727003911766052) (lf 1286173)) (node (lf 17248559281) (lf 5637570600) (lf 17248559281) (lf 17248559281)) (node (lf 17248821457) (lf 8265123239698251857992) (lf 17248821457) (lf 17248821457)) (node (lf 3195179) (lf 1103490773510832196) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221568645) (lf 3391851) (lf 882806691161735176) (lf 13221568645)) (node (lf 94569074278532) (lf 6862891440528599253016) (lf 1044949475108126800) (lf 94569074278532)) (node (lf 128107132035269) (lf 9150485875051465343020) (lf 128107132035269) (lf 128107132035269)) (node (lf 136355080093896) (lf 8486529217773582450784) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 647199) (lf 85767678558219) (lf 130853696012300) (lf 647199)) (node (lf 8707709976289488437388) (lf 900803493995544600) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893198023) (lf 7114227764) (lf 13893198023) (lf 13893198023)) (node (lf 958549) (lf 134702523645972) (lf 958549) (lf 958549))) (node (node (lf 85772108734596) (lf 119852807651339) (lf 936845489583292438) (lf 85772108734596)) (node (lf 1414162721943142426) (lf 8043645193033766928412) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12691900407449786056728) (lf 918839882737614912) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3211529) (lf 1130517866820010022) (lf 3211529) (lf 3211529))) (node (node (lf 14832345229) (lf 1035940073810214988) (lf 7674737337554715590692) (lf 14832345229)) (node (lf 15235375299) (lf 1026926274868150312) (lf 15235375299) (lf 15235375299)) (node (lf 107598678058756990325784612) (lf 1035940071327039564) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3440955) (lf 1130525566220091472) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1122313) (lf 3408249) (lf 8191246156226359771144) (lf 1122313)) (node (lf 57727112241189) (lf 83568521183256) (lf 8560289158177139441734) (lf 57727112241189)) (node (lf 120410282221763) (lf 1026915279752052780) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315693645) (lf 1130485978969063432) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695919) (lf 102263909990440) (lf 8559982885914686996500) (lf 1695919)) (node (lf 106114751766673) (lf 981868287690965016) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085556937) (lf 1117015860944044084) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303956299961) (lf 138000521674774) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10268893333) (lf 900822184887795723) (lf 1071978767171960854) (lf 10268893333)) (node (lf 12684992669) (lf 1116978477548601372) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029609626) (lf 105560230510656) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178773) (lf 138001864065092) (lf 3178773) (lf 3178773))) (node (node (lf 14966579351) (lf 136348770959444) (lf 130854233096230) (lf 14966579351)) (node (lf 112713432342661) (lf 7114227752) (lf 112713432342661) (lf 112713432342661)) (node (lf 57731273252903) (lf 9150611993433217990732) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227973) (lf 792714907404632072) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138821) (lf 3539285) (lf 828747002958528520) (lf 1138821)) (node (lf 1008911880251736216) (lf 1117012562409111563) (lf 127555698294888) (lf 1008911880251736216)) (node (lf 1035937878814244998) (lf 864785690750517292) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8781695141208057757862) (lf 1117018059967332436) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 614411) (lf 3539327) (lf 7674521151578461880332) (lf 614411)) (node (lf 837765199679471754) (lf 918817891967991832) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912724082829) (lf 102261695397940) (lf 114912724082829) (lf 114912724082829)) (node (lf 958563) (lf 1103509461182251016) (lf 958563) (lf 958563))) (node (node (lf 3422773267) (lf 136348770959400) (lf 891813891221798932) (lf 3422773267)) (node (lf 12819308723) (lf 1026904285038542872) (lf 12819308723) (lf 12819308723)) (node (lf 12544308434414017740820) (lf 981886979388637242) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007261) (lf 1130514567479771162) (lf 2007261) (lf 2007261))) (node (node (lf 85232590957989897410068490) (lf 105562176651328) (lf 7674701303260138422298) (lf 85232590957989897410068490)) (node (lf 2621505) (lf 837764092583575592) (lf 2621505) (lf 2621505)) (node (lf 123160269373598) (lf 981894675970031688) (lf 123160269373598) (lf 123160269373598)) (node (lf 3522845) (lf 134704134553680) (lf 3522845) (lf 3522845)))) (node (node (node (lf 872488965) (lf 3514795) (lf 792727002032717832) (lf 872488965)) (node (lf 15235113123) (lf 1117018060974129252) (lf 891820490707484740) (lf 15235113123)) (node (lf 4899512329) (lf 7379562415175108132908) (lf 4899512329) (lf 4899512329)) (node (lf 66527500738601) (lf 1117019159478976598) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 112711552835717) (lf 1026904286984699928) (lf 792727002301153292) (lf 112711552835717)) (node (lf 103915728511141) (lf 9150422813661565763608) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898083468) (lf 109958276907060) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023635) (lf 1130525561656688652) (lf 2023635) (lf 2023635))) (node (node (lf 46732801155093) (lf 94565113888779) (lf 1071978767037743124) (lf 46732801155093)) (node (lf 1107989974287171734) (lf 9150359765465805717532) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 6510256201) (lf 8412724206189379584058) (lf 6510256201) (lf 6510256201)) (node (lf 3187075) (lf 1130525563267301412) (lf 3187075) (lf 3187075))) (node (node (lf 1279038238836817932) (lf 109960491614280) (lf 882802294994272292) (lf 1279038238836817932)) (node (lf 5033730115) (lf 125351036878888) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 1008916274808094792) (lf 7181475939) (lf 7181475939)) (node (lf 3391789) (lf 1130514570432561222) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074183301) (lf 3539307) (lf 999900281473581064) (lf 11074183301)) (node (lf 1026915284114751620) (lf 702645110525100056) (lf 130857454469224) (lf 1026915284114751620)) (node (lf 1044949476249747652) (lf 8412634126500250615852) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1630362445917470794) (lf 9150621011627589025888) (lf 1630362445917470794) (lf 1630362445917470794))) (node (node (lf 1187975) (lf 1026906483658555403) (lf 999900281742016524) (lf 1187975)) (node (lf 4228243495) (lf 8412616101106624823320) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 125351037157428) (lf 16040714439) (lf 16040714439)) (node (lf 2023543) (lf 1130512368053829652) (lf 2023543) (lf 2023543))) (node (node (lf 84023517438318590189256710) (lf 125353386082356) (lf 891813891356016662) (lf 84023517438318590189256710)) (node (lf 105015911276699) (lf 900805693153017884) (lf 105015911276699) (lf 105015911276699)) (node (lf 50033349713947) (lf 8486421113790339317824) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326217) (lf 138000521838634) (lf 3326217) (lf 3326217))) (node (node (lf 6375596059) (lf 1117004867103031372) (lf 828755801064947750) (lf 6375596059)) (node (lf 55530505183301) (lf 109956934729768) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307497681061) (lf 1035940071327055948) (lf 130307497681061) (lf 130307497681061)) (node (lf 3277119) (lf 130856782831710) (lf 3277119) (lf 3277119)))) (node (node (node (lf 79790579942186610048679940) (lf 3539321) (lf 8191264170624869285896) (lf 79790579942186610048679940)) (node (lf 1400875) (lf 1026904284635398168) (lf 1071984268219842634) (lf 1400875)) (node (lf 981897982156300426) (lf 8265123224305089069100) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 15906676909) (lf 96766151008264) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957261) (lf 112159246352424) (lf 6272640663966070390804) (lf 5435957261)) (node (lf 864788446912544912) (lf 83569997938712) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229322191048) (lf 126450951569460) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 9445854497302812360888) (lf 1103489670912180246) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12416393367) (lf 102260219002891) (lf 7674584209669826576410) (lf 12416393367)) (node (lf 35738356244511) (lf 85769021210652) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832853197) (lf 8486484164185122619456) (lf 14832853197) (lf 14832853197)) (node (lf 3326229) (lf 138002266718282) (lf 3326229) (lf 3326229))) (node (node (lf 15100797085) (lf 123154631229526) (lf 101166882308138) (lf 15100797085)) (node (lf 918844288368394372) (lf 125351037157416) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108608643271) (lf 123151745466452) (lf 128108608643271) (lf 128108608643271)) (node (lf 3211591) (lf 7305577260705321746440) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 6125057697579801018376) (lf 1138823)) (node (lf 1335331) (lf 1035951066443415563) (lf 999903582692819006) (lf 1335331)) (node (lf 44535120453701) (lf 94563771777068) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 1008926169741606998) (lf 1908841) (lf 1908841))) (node (node (lf 1663115) (lf 774702701744422923) (lf 792718206208000012) (lf 1663115)) (node (lf 1351104630041640972) (lf 1026904284635496472) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130305886871693) (lf 105558888153140) (lf 130305886871693) (lf 130305886871693)) (node (lf 974899) (lf 1103472078054785036) (lf 974899) (lf 974899))) (node (node (lf 12013707411) (lf 837764098019508268) (lf 1071961174851436564) (lf 12013707411)) (node (lf 12819308695) (lf 774704900767809564) (lf 12819308695) (lf 12819308695)) (node (lf 52232641470535) (lf 1116994970223018042) (lf 52232641470535) (lf 52232641470535)) (node (lf 1810621) (lf 138004682457114) (lf 1810621) (lf 1810621))) (node (node (lf 120409073885339) (lf 105558888153099) (lf 1071967772323954714) (lf 120409073885339)) (node (lf 12953575601) (lf 94563771711528) (lf 12953575601) (lf 12953575601)) (node (lf 1843297) (lf 109958277005384) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 15973417077) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3457381) (lf 855780695350951944) (lf 1409392645)) (node (lf 55528894275619) (lf 1117019160485757030) (lf 130855038550084) (lf 55528894275619)) (node (lf 57729796874249) (lf 8043645201829859950636) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047028777) (lf 1008926170412744794) (lf 7047028777) (lf 7047028777))) (node (node (lf 7527046280383705464964) (lf 774704900767711243) (lf 7453250294686092181516) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 864774697110732824) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376005711) (lf 1008918473160097844) (lf 6376005711) (lf 6376005711)) (node (lf 2056371) (lf 1130488178797658132) (lf 2056371) (lf 2056371))) (node (node (lf 83418980840614172431630340) (lf 102258474123275) (lf 7674584207470803320854) (lf 83418980840614172431630340)) (node (lf 16711622809) (lf 1035913683047710748) (lf 16711622809) (lf 16711622809)) (node (lf 5704851481) (lf 7527172407557188288576) (lf 5704851481) (lf 5704851481)) (node (lf 3260675) (lf 134701986922534) (lf 3260675) (lf 3260675))) (node (node (lf 12684861595) (lf 109960223342664) (lf 999895885306118180) (lf 12684861595)) (node (lf 13356277955) (lf 102260219002920) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 9150611991234194735176) (lf 15369789603) (lf 15369789603)) (node (lf 3375413) (lf 1103509465343000646) (lf 3375413) (lf 3375413)))) (node (node (node (lf 73735) (lf 3441009) (lf 7305793433487435923464) (lf 73735)) (node (lf 88859811084653856798556166) (lf 702645111867277336) (lf 8560226106682844512324) (lf 88859811084653856798556166)) (node (lf 1044949476249747592) (lf 981879282807242796) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1941613) (lf 1117019159479009382) (lf 1941613) (lf 1941613))) (node (node (lf 1302667) (lf 1116978477548142603) (lf 8191264172823892541452) (lf 1302667)) (node (lf 16040468655) (lf 918817892505059352) (lf 16040468655) (lf 16040468655)) (node (lf 5436448841) (lf 1008926169741606964) (lf 5436448841) (lf 5436448841)) (node (lf 974951) (lf 1130525562193559572) (lf 974951) (lf 974951))) (node (node (lf 10268893331) (lf 126450682724363) (lf 7674728322658879438870) (lf 10268893331)) (node (lf 9224227824150619963546) (lf 918820093004709916) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1558295504352788506) (lf 1026926274868314176) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260685) (lf 1130514568553513002) (lf 3260685) (lf 3260685))) (node (node (lf 1302683) (lf 123154631229524) (lf 1044931881714122790) (lf 1302683)) (node (lf 97926681079912863791333380) (lf 112155823800360) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108474179749) (lf 8412697194487219961932) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408193) (lf 5534653800828964536328) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79791760605869320014209030) (lf 3391869) (lf 1071978766232436744) (lf 79791760605869320014209030)) (node (lf 58827831861283) (lf 7084324427007554584600) (lf 58827831861283) (lf 58827831861283)) (node (lf 44535388921925) (lf 8412724198492798189612) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040902830) (lf 138001058430984) (lf 16040902830) (lf 16040902830))) (node (node (lf 11879456909) (lf 9328820264) (lf 7453232284685629177876) (lf 11879456909)) (node (lf 3959857203) (lf 1026904284635775000) (lf 3959857203) (lf 3959857203)) (node (lf 1008921229322158224) (lf 864793388808405050) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056411) (lf 1130517865746268182) (lf 2056411) (lf 2056411))) (node (node (lf 101715094446217) (lf 1026922976333217799) (lf 7231871359099246788634) (lf 101715094446217)) (node (lf 11732417495893935505438) (lf 8486484144393913319452) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14832738461) (lf 1008911876761583680) (lf 14832738461) (lf 14832738461)) (node (lf 3277079) (lf 134705074012254) (lf 3277079) (lf 3277079))) (node (node (lf 10537345169) (lf 126450683002891) (lf 936845490925469738) (lf 10537345169)) (node (lf 1026932878649892996) (lf 119853881704488) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 135805324288199) (lf 136347495612500) (lf 135805324288199) (lf 135805324288199)) (node (lf 3162443) (lf 5682272789415183171592) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155653) (lf 3490125) (lf 7231799291609604079624) (lf 155653)) (node (lf 15101075613) (lf 136348770959446) (lf 1071961176327831594) (lf 15101075613)) (node (lf 98531217821732469624815622) (lf 1117015860944044072) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 127008828350631) (lf 1117012562409111636) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 900799099506311300) (lf 3539325) (lf 7453151215494289850380) (lf 900799099506311300)) (node (lf 102816082665643) (lf 8043555118842196099096) (lf 102816082665643) (lf 102816082665643)) (node (lf 59928551661581) (lf 1035922479409578028) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315726417) (lf 1103490769484300296) (lf 7315726417) (lf 7315726417))) (node (node (lf 1450129) (lf 125353654517800) (lf 101166882127892) (lf 1450129)) (node (lf 1466515) (lf 8412697165899917639704) (lf 1466515) (lf 1466515)) (node (lf 6107619411) (lf 8043681238323460374586) (lf 6107619411) (lf 6107619411)) (node (lf 2056413) (lf 1130496975293464602) (lf 2056413) (lf 2056413))) (node (node (lf 32437539397651) (lf 102263910383674) (lf 7453250302382673575962) (lf 32437539397651)) (node (lf 12819325103) (lf 9150593952646429409308) (lf 12819325103) (lf 12819325103)) (node (lf 6376087639) (lf 918844280784126024) (lf 6376087639) (lf 6376087639)) (node (lf 3244315) (lf 15973351541) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335435) (lf 3162463) (lf 7305649318299359805448) (lf 1335435)) (node (lf 11476967587) (lf 1117015861950873696) (lf 999907980739330118) (lf 11476967587)) (node (lf 44535120453641) (lf 94565113954348) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274569) (lf 1035951066443415638) (lf 7047274569) (lf 7047274569))) (node (node (lf 81000834017446539126980612) (lf 900803497418096664) (lf 792723703766220812) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 837753099212242968) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793800333) (lf 1116998268757737524) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023669) (lf 138000521592844) (lf 2023669) (lf 2023669))) (node (node (lf 12013756563) (lf 94563637493771) (lf 7674737328758622568468) (lf 12013756563)) (node (lf 12819259543) (lf 85769020833820) (lf 12819259543) (lf 12819259543)) (node (lf 5839167513) (lf 102261695627322) (lf 5839167513) (lf 5839167513)) (node (lf 210014640521278) (lf 138001058660388) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 8043618172539944263818) (lf 1035933474257109003) (lf 7453232293481722200100) (lf 8043618172539944263818)) (node (lf 12953526449) (lf 1116987273641295912) (lf 12953526449) (lf 12953526449)) (node (lf 15101321425) (lf 1035937872303800392) (lf 15101321425) (lf 15101321425)) (node (lf 3457321) (lf 1130525565012131902) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9463472261) (lf 3424615) (lf 999895883427069960) (lf 9463472261)) (node (lf 88255274378863047984037892) (lf 136348770959466) (lf 936859785516154954) (lf 88255274378863047984037892)) (node (lf 128107132035271) (lf 900814489246040108) (lf 128107132035271) (lf 128107132035271)) (node (lf 136355080093924) (lf 1035947768177016922) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 253969) (lf 85770967351324) (lf 891809492638416908) (lf 253969)) (node (lf 8707655931444491223180) (lf 864774698452910104) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027448519) (lf 123151745450036) (lf 14027448519) (lf 14027448519)) (node (lf 2007157) (lf 1130496974890811412) (lf 2007157) (lf 2007157))) (node (node (lf 85772108734610) (lf 9060384820) (lf 792727002972241942) (lf 85772108734610)) (node (lf 1414164371814629418) (lf 9150422815860589019164) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 8120770585) (lf 8486403099391829803072) (lf 8120770585) (lf 8120770585)) (node (lf 3482023) (lf 1130507971215212582) (lf 3482023) (lf 3482023))) (node (node (lf 12684861589) (lf 1008918473160097803) (lf 7231979450987862016036) (lf 12684861589)) (node (lf 14161600707) (lf 105558753935400) (lf 14161600707) (lf 14161600707)) (node (lf 59930162274341) (lf 981896874993287244) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522869) (lf 1130525565817438282) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1237127) (lf 3391859) (lf 1071964472581062664) (lf 1237127)) (node (lf 15503581351) (lf 864774695634141208) (lf 8191291226307494019142) (lf 15503581351)) (node (lf 58829979607107) (lf 1116987273641623596) (lf 58829979607107) (lf 58829979607107)) (node (lf 893029) (lf 1103463281693196296) (lf 893029) (lf 893029))) (node (node (lf 1695879) (lf 9328558120) (lf 828744804740546580) (lf 1695879)) (node (lf 16040452263) (lf 918817893981454360) (lf 16040452263) (lf 16040452263)) (node (lf 114912858317001) (lf 1026943867054456884) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023655) (lf 1130494776001740822) (lf 2023655) (lf 2023655))) (node (node (lf 1677910037) (lf 136348770959412) (lf 8191291199919214952470) (lf 1677910037)) (node (lf 12685107357) (lf 1026906483659014172) (lf 12685107357) (lf 12685107357)) (node (lf 120410684874907) (lf 1008911876090413120) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260687) (lf 16845832368) (lf 3260687) (lf 3260687))) (node (node (lf 12819095707) (lf 7114227723) (lf 936849888703545382) (lf 12819095707)) (node (lf 125907571876035) (lf 123151745450024) (lf 125907571876035) (lf 125907571876035)) (node (lf 9003074083391570215076) (lf 1008918473831350348) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3547567) (lf 7674476113383164837896) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548899) (lf 3342673) (lf 8191029983444245594120) (lf 548899)) (node (lf 15101075601) (lf 119853881704459) (lf 111063023878218) (lf 15101075601)) (node (lf 127007486189767) (lf 1117019159478976552) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805189808295) (lf 1117015860944044116) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 106507) (lf 3441023) (lf 792716007184711692) (lf 106507)) (node (lf 783720904639398026) (lf 774702705905336344) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912724082885) (lf 102260219002932) (lf 114912724082885) (lf 114912724082885)) (node (lf 24696914000) (lf 1130517864806744072) (lf 24696914000) (lf 24696914000))) (node (node (lf 1543675923) (lf 9329000488) (lf 936845489449074708) (lf 1543675923)) (node (lf 1387172460461703188) (lf 1008889886529028120) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14698569875) (lf 8043699252721969889338) (lf 14698569875) (lf 14698569875)) (node (lf 2105565) (lf 1130507970409906202) (lf 2105565) (lf 2105565))) (node (node (lf 85231410240267290920763402) (lf 900825487650652224) (lf 891809493577941018) (lf 85231410240267290920763402)) (node (lf 21475369022) (lf 9150620974244193681436) (lf 21475369022) (lf 21475369022)) (node (lf 123710025195679) (lf 918844282260521032) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440925) (lf 134703329247300) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597603) (lf 3318163) (lf 7010510420318724866056) (lf 1597603)) (node (lf 12013854883) (lf 125353386131556) (lf 1044949474571255888) (lf 12013854883)) (node (lf 5436416069) (lf 8412553061706957799468) (lf 5436416069) (lf 5436416069)) (node (lf 8121032805) (lf 125351439925334) (lf 8121032805) (lf 8121032805))) (node (node (lf 112711552868493) (lf 83572212531224) (lf 7010510422517748121612) (lf 112711552868493)) (node (lf 130303739125925) (lf 8412553050711841521688) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707800064226900869260) (lf 981894675969933364) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007219) (lf 1130514566540247052) (lf 2007219) (lf 2007219))) (node (node (lf 29139004465171) (lf 1026915282369413164) (lf 1071967771921301524) (lf 29139004465171)) (node (lf 1107989974287270054) (lf 8043555121041219354652) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 8120885321) (lf 8486484160886587736122) (lf 8120885321) (lf 8120885321)) (node (lf 17248821441) (lf 1130514568150859812) (lf 17248821441) (lf 17248821441))) (node (node (lf 15944730714125) (lf 1116998268757737483) (lf 7674611236765148987428) (lf 15944730714125)) (node (lf 9445602264933595545776) (lf 5771788328) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1153045214564942032) (lf 981894677043822664) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260715) (lf 1130512371275055172) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10000375941) (lf 3441003) (lf 891813890416492552) (lf 10000375941)) (node (lf 125355869642914) (lf 7084252369413516525592) (lf 130855843856464) (lf 125355869642914)) (node (lf 114912455598217) (lf 918828887621337132) (lf 114912455598217) (lf 114912455598217)) (node (lf 136355080077512) (lf 1026943867457142880) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 647215) (lf 981870486713761803) (lf 882806691430170636) (lf 647215)) (node (lf 1433647) (lf 900803494129762328) (lf 1433647) (lf 1433647)) (node (lf 14966972619) (lf 136347495596084) (lf 14966972619) (lf 14966972619)) (node (lf 958517) (lf 138001058529300) (lf 958517) (lf 958517))) (node (node (lf 1237015) (lf 119856096297012) (lf 999895884366594070) (lf 1237015)) (node (lf 105016045559963) (lf 9150449837458353291292) (lf 105016045559963) (lf 105016045559963)) (node (lf 12691900407449651839000) (lf 918839882871832640) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 3227913) (lf 1130525563401519142) (lf 3227913) (lf 3227913))) (node (node (lf 8117414155484147122316) (lf 112157300195339) (lf 8560181053094384680996) (lf 8117414155484147122316)) (node (lf 1613893) (lf 105560230330408) (lf 1613893) (lf 1613893)) (node (lf 107598678076771388835266596) (lf 112157300260940) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473723) (lf 1103509466014089296) (lf 3473723) (lf 3473723)))) (node (node (node (lf 22541666230281) (lf 3424633) (lf 8560181037701221892104) (lf 22541666230281)) (node (lf 57727112241161) (lf 83568655400984) (lf 1071984267951407174) (lf 57727112241161)) (node (lf 120410416439491) (lf 1035922479141011500) (lf 120410416439491) (lf 120410416439491)) (node (lf 7315693613) (lf 1130488177992351752) (lf 7315693613) (lf 7315693613))) (node (node (lf 7600842271574581133446) (lf 105562176487464) (lf 1071941383641841684) (lf 7600842271574581133446)) (node (lf 864788446912544912) (lf 1008889885857841176) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912724066449) (lf 1035953265466703924) (lf 114912724066449) (lf 114912724066449)) (node (lf 136905775456441) (lf 134702523662358) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 84122774184073) (lf 900822189384204346) (lf 1071984264730181654) (lf 84122774184073)) (node (lf 864795044787617948) (lf 981870486714236956) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 9224362949183415074970) (lf 1116998268757917760) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195157) (lf 134703463399494) (lf 3195157) (lf 3195157))) (node (node (lf 14966841503) (lf 119855827861590) (lf 7674728331454972461094) (lf 14966841503)) (node (lf 125907571875973) (lf 136347495596072) (lf 125907571875973) (lf 125907571875973)) (node (lf 56631493189671) (lf 9150621000632472748108) (lf 56631493189671) (lf 56631493189671)) (node (lf 3260741) (lf 828743704423596040) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204357) (lf 3178841) (lf 7305604282303086018568) (lf 1204357)) (node (lf 1008911880251736208) (lf 1117012563684425818) (lf 15973417136) (lf 1008911880251736208)) (node (lf 1035941177416278150) (lf 900814488306352172) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9076843046387410583718) (lf 126450951569492) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1155211) (lf 702645113813434392) (lf 8559964867118130970636) (lf 1155211)) (node (lf 1417261) (lf 83568521281560) (lf 1417261) (lf 1417261)) (node (lf 121509793849541) (lf 1116994970222805044) (lf 121509793849541) (lf 121509793849541)) (node (lf 958547) (lf 1130531058946473992) (lf 958547) (lf 958547))) (node (node (lf 5570256915) (lf 94561490010123) (lf 999900282278887444) (lf 5570256915)) (node (lf 12416606375) (lf 9150611964845915668504) (lf 12416606375) (lf 12416606375)) (node (lf 6376054855) (lf 1008908577555513402) (lf 6376054855) (lf 6376054855)) (node (lf 2007229) (lf 1130517866014703642) (lf 2007229) (lf 2007229))) (node (node (lf 102815008792731) (lf 105558753935371) (lf 7674737332057157451802) (lf 102815008792731)) (node (lf 12953575613) (lf 864785690750451752) (lf 12953575613) (lf 12953575613)) (node (lf 1008928926708908190) (lf 1008916274136907848) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178789) (lf 138003608961118) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409359877) (lf 3375461) (lf 7305676339897124077576) (lf 1409359877)) (node (lf 8338730055520019054755) (lf 1117018059967332363) (lf 909834889216999492) (lf 8338730055520019054755)) (node (lf 57729259970569) (lf 7527136367765052981292) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731139051561) (lf 136347495776342) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 112711552966797) (lf 1116976279532273688) (lf 828755799320117260) (lf 112711552966797)) (node (lf 97318390243469) (lf 7379562404179991855128) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 1117002666804314164) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 1103509461450686476) (lf 2023603) (lf 2023603))) (node (node (lf 46732801187861) (lf 1116987274648551468) (lf 1071984264595963924) (lf 46732801187861)) (node (lf 1107989973884518550) (lf 864776894657495068) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 8120967253) (lf 9150593969139103825978) (lf 8120967253) (lf 8120967253)) (node (lf 3195139) (lf 1103509463061299236) (lf 3195139) (lf 3195139))) (node (node (lf 156132597465100) (lf 1008916276754251848) (lf 891809494249029668) (lf 156132597465100)) (node (lf 5570601027) (lf 126450682724392) (lf 5570601027) (lf 5570601027)) (node (lf 7181492323) (lf 9150593976835685220424) (lf 7181492323) (lf 7181492323)) (node (lf 3440941) (lf 1130517868967493702) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 1044936277747367944) (lf 13221666949)) (node (lf 125355869642884) (lf 8043483061248158040088) (lf 8560181067388035842110) (lf 125355869642884)) (node (lf 936859236700815496) (lf 918828889097732140) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1630362445917470762) (lf 1117015860944126048) (lf 1630362445917470762) (lf 1630362445917470762))) (node (node (lf 1302673) (lf 1035913683047514123) (lf 1044936278015803404) (lf 1302673)) (node (lf 11879702699) (lf 8486403077401597247512) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 126450683002932) (lf 16040845519) (lf 16040845519)) (node (lf 991351) (lf 1130514567077117972) (lf 991351) (lf 991351))) (node (node (lf 10256777027746147745798) (lf 125351036878859) (lf 936849887629803542) (lf 10256777027746147745798)) (node (lf 105015911211163) (lf 900805694495195164) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558297154224275530) (lf 9150503900445091135552) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178765) (lf 138001058709546) (lf 3178765) (lf 3178765))) (node (node (lf 4228112407) (lf 9060401236) (lf 101166882275366) (lf 4228112407)) (node (lf 55531042054213) (lf 1008916274136809512) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909316706469) (lf 112157300277324) (lf 125909316706469) (lf 125909316706469)) (node (lf 3309887) (lf 138004683014238) (lf 3309887) (lf 3309887)))) (node (node (node (lf 79791760533807327459983364) (lf 3187075) (lf 8191291192222633558024) (lf 79791760533807327459983364)) (node (lf 58826892337187) (lf 83569997578264) (lf 58826892337187) (lf 58826892337187)) (node (lf 981896882577490058) (lf 8412697176895033917484) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 15906480301) (lf 134701986676744) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957257) (lf 112155286634507) (lf 792724803814735892) (lf 5435957257)) (node (lf 105564995960976) (lf 1116976278525345816) (lf 105564995960976) (lf 105564995960976)) (node (lf 8265082710607389065360) (lf 1117019159478976564) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1153058410315284664) (lf 1103490770423824406) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101715094462601) (lf 102260353220619) (lf 6272640667264605274138) (lf 101715094462601)) (node (lf 4362592315) (lf 1116978477548617756) (lf 4362592315) (lf 4362592315)) (node (lf 14832853149) (lf 981890278997311552) (lf 14832853149) (lf 14832853149)) (node (lf 3162391) (lf 114361021407312) (lf 3162391) (lf 3162391))) (node (node (lf 12953313433) (lf 125353386082390) (lf 855780697632653354) (lf 12953313433)) (node (lf 8412634141899923931268) (lf 126450683002920) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108608643239) (lf 125351037157460) (lf 128108608643239) (lf 128108608643239)) (node (lf 3227975) (lf 7674512142180183867400) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 6272631650169745866760) (lf 1204359)) (node (lf 2617548835) (lf 1035951068926492768) (lf 130854635831358) (lf 2617548835)) (node (lf 4899528773) (lf 981879282806980652) (lf 4899528773) (lf 4899528773)) (node (lf 7047274597) (lf 1026940568519524438) (lf 7047274597) (lf 7047274597))) (node (node (lf 1155085) (lf 83571943833624) (lf 828747003226963980) (lf 1155085)) (node (lf 1351139264859291684) (lf 1035911484024455192) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 121510062301381) (lf 981890277923356724) (lf 121510062301381) (lf 121510062301381)) (node (lf 811091) (lf 747674511809495052) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 864785690750451723) (lf 7305793440084505690132) (lf 14161191059)) (node (lf 12416508055) (lf 85765396955164) (lf 12416508055) (lf 12416508055)) (node (lf 52232641372183) (lf 981886979388653626) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445858999802391134396) (lf 1130496975964553252) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 120409073901723) (lf 1008911876090232843) (lf 6272640672762163413028) (lf 120409073901723)) (node (lf 17248559295) (lf 981879282806915112) (lf 17248559295) (lf 17248559295)) (node (lf 6510338129) (lf 1117002666804412488) (lf 6510338129) (lf 6510338129)) (node (lf 3227943) (lf 16846274744) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630618117) (lf 3506533) (lf 882802293115224072) (lf 4630618117)) (node (lf 29140078370853) (lf 1117019159478976523) (lf 936857586492899398) (lf 29140078370853)) (node (lf 7047028745) (lf 8412580083304722071596) (lf 7047028745) (lf 7047028745)) (node (lf 136904835916005) (lf 9150593986731289870426) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7527046286980976582794) (lf 85770967089180) (lf 8191120057635816423436) (lf 7527046286980976582794)) (node (lf 103915460010125) (lf 8043645190834743672856) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214727) (lf 112157300195380) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 1103472078591655956) (lf 1859795) (lf 1859795))) (node (node (lf 86321931657363) (lf 105557411659787) (lf 8560027923010472411158) (lf 86321931657363)) (node (lf 136902151184537) (lf 85769020932124) (lf 136902151184537) (lf 136902151184537)) (node (lf 8120868889) (lf 900825484228100160) (lf 8120868889) (lf 8120868889)) (node (lf 3293443) (lf 138000521805862) (lf 3293443) (lf 3293443))) (node (node (lf 14832345243) (lf 1117002667811340360) (lf 1044931881579905060) (lf 14832345243)) (node (lf 13624713411) (lf 981886979388424232) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 1035937872572366920) (lf 15504007363) (lf 15504007363)) (node (lf 3391797) (lf 1130531063107223622) (lf 3391797) (lf 3391797)))) (node (node (node (lf 188423) (lf 3457393) (lf 7453367386077380771848) (lf 188423)) (node (lf 10847144904496058220550) (lf 9150287705672744402968) (lf 1071971073677459524) (lf 10847144904496058220550)) (node (lf 1044949476249731208) (lf 1008900880974118956) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 893035) (lf 16845766773) (lf 893035) (lf 893035))) (node (node (lf 1433739) (lf 1116978478823964700) (lf 1071967771384430604) (lf 1433739)) (node (lf 11745452199) (lf 8043699234030272217112) (lf 11745452199) (lf 11745452199)) (node (lf 6510223437) (lf 1026940568519524404) (lf 6510223437) (lf 6510223437)) (node (lf 974935) (lf 1130531059751780372) (lf 974935) (lf 974935))) (node (node (lf 10671562903) (lf 126453166161972) (lf 7674737329858134196246) (lf 10671562903)) (node (lf 9224218816401005428890) (lf 9150503880653881835548) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12765570287405265141786) (lf 1035933474257272896) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326221) (lf 1130517867088445482) (lf 3326221) (lf 3326221))) (node (node (lf 1302679) (lf 125353386082388) (lf 855785095410728998) (lf 1302679)) (node (lf 97926681115941660810297348) (lf 981896874993221672) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130307497435301) (lf 8486484170782192386124) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440961) (lf 792710509358055432) (lf 3440961) (lf 3440961)))) (node (node (node (lf 110511187370117) (lf 3416479) (lf 1071984263790657544) (lf 110511187370117)) (node (lf 90067113590792198824411146) (lf 7379472332187444281368) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 1008900881645305900) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407076245678) (lf 1103486371437723656) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14026940557) (lf 9060401192) (lf 7674593213570546450452) (lf 14026940557)) (node (lf 3557187619) (lf 1035911484024733720) (lf 3557187619) (lf 3557187619)) (node (lf 1008921229187940496) (lf 8043645209526441345082) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056379) (lf 1130525562327777302) (lf 2056379) (lf 2056379))) (node (node (lf 12416393353) (lf 1026922978950807610) (lf 7305658335394219212826) (lf 12416393353)) (node (lf 12953575611) (lf 981870487788011548) (lf 12953575611) (lf 12953575611)) (node (lf 1826911) (lf 9150593972437638709312) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 138003608895582) (lf 3293463) (lf 3293463))) (node (node (lf 12953297049) (lf 9060565078) (lf 1044931881982558250) (lf 12953297049)) (node (lf 1630279) (lf 1117012562409111592) (lf 1630279) (lf 1630279)) (node (lf 135805324288167) (lf 1008926169741606996) (lf 135805324288167) (lf 135805324288167)) (node (lf 3195211) (lf 6124994647185017716744) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 548869) (lf 3178833) (lf 7305586267904576503816) (lf 548869)) (node (lf 12953264273) (lf 1008926172358901850) (lf 8560181056392919564330) (lf 12953264273)) (node (lf 98531217821735768226848774) (lf 1035953265466703912) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805726941383) (lf 1026943867054456916) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 900803497552822404) (lf 3359103) (lf 7674512144379207122956) (lf 900803497552822404)) (node (lf 102815948431523) (lf 8264916047727113371672) (lf 102815948431523) (lf 102815948431523)) (node (lf 12249124497688531386436) (lf 9150620983040286703660) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 202317388120144) (lf 1130512367248523272) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 1712273) (lf 126452897726504) (lf 855780696156258324) (lf 1712273)) (node (lf 12550824099) (lf 981868288764755992) (lf 12550824099) (lf 12550824099)) (node (lf 6107586627) (lf 8265042167208377647162) (lf 6107586627) (lf 6107586627)) (node (lf 2056381) (lf 138000521707546) (lf 2056381) (lf 2056381))) (node (node (lf 50031738724379) (lf 1116994971229945914) (lf 7674611231267590848538) (lf 50031738724379)) (node (lf 12819325087) (lf 1026906484061798428) (lf 12819325087) (lf 12819325087)) (node (lf 6376087631) (lf 918844280918343752) (lf 6376087631) (lf 6376087631)) (node (lf 3293467) (lf 16443621552) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597579) (lf 3211615) (lf 1071946880394756104) (lf 1597579)) (node (lf 12013838499) (lf 1117015860944044043) (lf 1044943977013116998) (lf 12013838499)) (node (lf 7047028807) (lf 1116987273641361452) (lf 7047028807) (lf 7047028807)) (node (lf 7047274537) (lf 123152416637014) (lf 7047274537) (lf 7047274537))) (node (node (lf 81000834017453136196747268) (lf 900803497686532120) (lf 6272640659568023879692) (lf 81000834017453136196747268)) (node (lf 97318390292621) (lf 837753099346460696) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886822541) (lf 918844280247222324) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056437) (lf 134702523580428) (lf 2056437) (lf 2056437))) (node (node (lf 14161240211) (lf 94567060389932) (lf 8191246162823429537812) (lf 14161240211)) (node (lf 12819161239) (lf 1116978477548240924) (lf 12819161239) (lf 12819161239)) (node (lf 6510272585) (lf 1116994970223034426) (lf 6510272585) (lf 6510272585)) (node (lf 25636356158) (lf 1103489671851704356) (lf 25636356158) (lf 25636356158))) (node (node (lf 8043618171440365453450) (lf 1035933476740448320) (lf 7674593222366639472676) (lf 8043618171440365453450)) (node (lf 141300197695665) (lf 102258474123304) (lf 141300197695665) (lf 141300197695665)) (node (lf 17248821471) (lf 109958277021768) (lf 17248821471) (lf 17248821471)) (node (lf 3522857) (lf 130854635348030) (lf 3522857) (lf 3522857)))) (node (node (node (lf 10000343173) (lf 3457383) (lf 1044931879700856840) (lf 10000343173)) (node (lf 125905692565667) (lf 702645107438092312) (lf 1044946176573243466) (lf 125905692565667)) (node (lf 114912455614601) (lf 8265042159511796252716) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108541542600) (lf 9150621008329054142554) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 385041) (lf 85767544340491) (lf 936845488912203788) (lf 385041)) (node (lf 8707709976289488486540) (lf 9150449835259330035736) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966989007) (lf 125351037141044) (lf 14966989007) (lf 14966989007)) (node (lf 991349) (lf 134701986775060) (lf 991349) (lf 991349))) (node (node (lf 83572884127876) (lf 5637570571) (lf 101166882144278) (lf 83572884127876)) (node (lf 1414164371814629402) (lf 864776895999770652) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12691792315561036808216) (lf 900825485704495168) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3383707) (lf 1130512369261789222) (lf 3383707) (lf 3383707))) (node (node (lf 14832345237) (lf 1026932871938015243) (lf 7674701308757696561188) (lf 14832345237)) (node (lf 15235342531) (lf 105558888153128) (lf 15235342531) (lf 15235342531)) (node (lf 107598678076773038304280644) (lf 1008918473160163404) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359035) (lf 1103509465611436106) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1368199) (lf 3252619) (lf 7453376393276635529224) (lf 1368199)) (node (lf 1035923583015338118) (lf 900803493189976088) (lf 8560226107782356140102) (lf 1035923583015338118)) (node (lf 99739700883462732043010058) (lf 981879282807259180) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 893005) (lf 1130484879457419272) (lf 893005) (lf 893005))) (node (node (lf 1433759) (lf 102258474024967) (lf 7010438369321756573716) (lf 1433759)) (node (lf 16040583343) (lf 9150503878454858579992) (lf 16040583343) (lf 16040583343)) (node (lf 123709085573325) (lf 1035951066443415604) (lf 123709085573325) (lf 123709085573325)) (node (lf 2039929) (lf 1130496975025029142) (lf 2039929) (lf 2039929))) (node (node (lf 1677910025) (lf 864793387331960843) (lf 8560226081394077073430) (lf 1677910025)) (node (lf 12953559213) (lf 1035913683047972892) (lf 12953559213) (lf 12953559213)) (node (lf 9224371956933029675210) (lf 1026926274868330560) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293455) (lf 138001461411902) (lf 3293455) (lf 3293455))) (node (node (lf 14966579355) (lf 136348502523988) (lf 999900283486847014) (lf 14966579355)) (node (lf 125907840311491) (lf 125351037141032) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041038983332) (lf 9150593979034708475980) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178821) (lf 5534689829625983565832) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 6051225685288554807304) (lf 77978150488493595035746308)) (node (lf 864778000343957648) (lf 119856096428122) (lf 114361558761552) (lf 864778000343957648)) (node (lf 927851487757353094) (lf 136347495776296) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9076870068535266394310) (lf 1035953265466703956) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 221195) (lf 3473791) (lf 7231799293808627335180) (lf 221195)) (node (lf 837765199746654346) (lf 9150359763266782461976) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 121510062301387) (lf 981886979388424244) (lf 121510062301387) (lf 121510062301387)) (node (lf 202317388120144) (lf 1103503963624030216) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 1812111379) (lf 136348502523944) (lf 1044931880506163220) (lf 1812111379)) (node (lf 11363716796102272647188) (lf 9150593950447406153752) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 119860928987282) (lf 9150503897146556252218) (lf 119860928987282) (lf 119860928987282)) (node (lf 2105533) (lf 1130512368456482842) (lf 2105533) (lf 2105533))) (node (node (lf 85232590831888008332066826) (lf 900825487919087680) (lf 936845489851727898) (lf 85232590831888008332066826)) (node (lf 21475369022) (lf 1116978477548781596) (lf 21475369022) (lf 21475369022)) (node (lf 123160269373646) (lf 9150503904843137646664) (lf 123160269373646) (lf 123160269373646)) (node (lf 3473693) (lf 134703463465030) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7158066364012550996100) (lf 3342687) (lf 7305658325498614562824) (lf 7158066364012550996100)) (node (lf 15235080355) (lf 125351439925259) (lf 1044957171152650334) (lf 15235080355)) (node (lf 44535120437257) (lf 837764095804915756) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258185) (lf 1117018059967332438) (lf 7047258185) (lf 7047258185))) (node (node (lf 95118293049477) (lf 83571944112152) (lf 7305658327697637818380) (lf 95118293049477)) (node (lf 103915460059277) (lf 8486340027006813945880) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854109071898132620) (lf 1008916274136809524) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056439) (lf 1103496267310956556) (lf 2056439) (lf 2056439))) (node (node (lf 29139004497941) (lf 1035922479140667403) (lf 8560226080294565445652) (lf 29139004497941)) (node (lf 1107989974287270038) (lf 8412490002516081475612) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 5839069209) (lf 981886980462428218) (lf 5839069209) (lf 5839069209)) (node (lf 141303889002688) (lf 1103496268921569316) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 156132597514260) (lf 1116998270033264704) (lf 101166882258980) (lf 156132597514260)) (node (lf 1597507) (lf 119852807651368) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 9150566955237920948296) (lf 1859683) (lf 1859683)) (node (lf 3309867) (lf 1103509465208782916) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074117765) (lf 3457387) (lf 909828288926007304) (lf 11074117765)) (node (lf 1026915284114751620) (lf 7379400274593406222360) (lf 1044957171689521246) (lf 1026915284114751620)) (node (lf 128106595131529) (lf 8043699245025388494892) (lf 128106595131529) (lf 128106595131529)) (node (lf 59930564976683) (lf 9150612004428334268512) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 81605370723245044590002182) (lf 1008892084880637963) (lf 909828289194442764) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 8043681219631762702360) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 119852807929908) (lf 16040714443) (lf 16040714443)) (node (lf 2040053) (lf 1130507970007253012) (lf 2040053) (lf 2040053))) (node (node (lf 17044108140563) (lf 123154362794036) (lf 1044931880640380950) (lf 17044108140563)) (node (lf 103916399583387) (lf 7527172387765978988572) (lf 103916399583387) (lf 103916399583387)) (node (lf 1794139) (lf 8043699256020504772672) (lf 1794139) (lf 1794139)) (node (lf 3260681) (lf 138004682555430) (lf 3260681) (lf 3260681))) (node (node (lf 2080595991) (lf 1117004866834595916) (lf 1071984265669705764) (lf 2080595991)) (node (lf 46734412128323) (lf 1116998268757737512) (lf 46734412128323) (lf 46734412128323)) (node (lf 107598678076773038304034852) (lf 1117004865827668044) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3522875) (lf 1130531063778312272) (lf 3522875) (lf 3522875)))) (node (node (node (lf 40134926016521) (lf 3449251) (lf 1071965572092706824) (lf 40134926016521)) (node (lf 57727112224777) (lf 981868287690604568) (lf 8560226109981379395658) (lf 57727112224777)) (node (lf 8043708269824413548682) (lf 94565114232876) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315497005) (lf 1103472077786349576) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187857) (lf 105562444922920) (lf 792723704303091732) (lf 1187857)) (node (lf 105564995961004) (lf 1026904284635758616) (lf 105564995961004) (lf 105564995961004)) (node (lf 123709085556881) (lf 125351439925300) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303956185273) (lf 138001058545686) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 101715094462613) (lf 918836583665713163) (lf 6125057707475405668378) (lf 101715094462613)) (node (lf 1564735) (lf 1026906483659030556) (lf 1564735) (lf 1564735)) (node (lf 9224371956382669815962) (lf 8265123235300205346880) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227925) (lf 138001998282822) (lf 3227925) (lf 3227925))) (node (node (lf 10671595673) (lf 123154362794070) (lf 7674737338654227218470) (lf 10671595673)) (node (lf 125907840311429) (lf 119852807929896) (lf 125907840311429) (lf 125907840311429)) (node (lf 13208400238713586335814) (lf 1117004865827848268) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3342661) (lf 7010429355525432049672) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 7674539163777948139528) (lf 1335429)) (node (lf 1008911880251703440) (lf 1026943869403299936) (lf 891817191635730494) (lf 1008911880251703440)) (node (lf 1035941177349128326) (lf 918828887084269612) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870068535266164902) (lf 1117019159478976596) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1269899) (lf 83571943735320) (lf 6125012663782550487052) (lf 1269899)) (node (lf 24741897609229) (lf 83568655499288) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 900825483422728244) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 138004682309640) (lf 974947) (lf 974947))) (node (node (lf 10134659219) (lf 837764092583575559) (lf 1044936278552674324) (lf 10134659219)) (node (lf 12416606359) (lf 9150620972045170425880) (lf 12416606359) (lf 12416606359)) (node (lf 6376054807) (lf 1026922976333430842) (lf 6376054807) (lf 6376054807)) (node (lf 1941725) (lf 1130525562596212762) (lf 1941725) (lf 1941725))) (node (node (lf 102814874558611) (lf 105558888153095) (lf 8560181047596826542106) (lf 102814874558611)) (node (lf 106115691389105) (lf 918828887084204072) (lf 106115691389105) (lf 106115691389105)) (node (lf 123160269275294) (lf 1026930672914825288) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195173) (lf 134705745166440) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483101701) (lf 3391845) (lf 1071950178929688584) (lf 2483101701)) (node (lf 1351717) (lf 1117018061242564708) (lf 936856486981271620) (lf 1351717)) (node (lf 7047094345) (lf 864785692092792876) (lf 7047094345) (lf 7047094345)) (node (lf 8121032777) (lf 8412724223781565628506) (lf 8121032777) (lf 8121032777))) (node (node (lf 6346382602072256233604) (lf 85764591550475) (lf 7010528436916257636364) (lf 6346382602072256233604)) (node (lf 130304007577765) (lf 7527136356769936703512) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465227) (lf 112155823800372) (lf 5436465227) (lf 5436465227)) (node (lf 2056419) (lf 138004682342412) (lf 2056419) (lf 2056419))) (node (node (lf 83417800140907063963435012) (lf 1116987273641295883) (lf 6125012669280108625942) (lf 83417800140907063963435012)) (node (lf 12953526425) (lf 981870486713958428) (lf 12953526425) (lf 12953526425)) (node (lf 6510256153) (lf 9150620990736868098106) (lf 6510256153) (lf 6510256153)) (node (lf 3227907) (lf 138004682539044) (lf 3227907) (lf 3227907))) (node (node (lf 10537361557) (lf 1026930675263766600) (lf 909823892758544420) (lf 10537361557)) (node (lf 5033746499) (lf 7113965608) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 8486529204579442917448) (lf 15504023779) (lf 15504023779)) (node (lf 3457325) (lf 1103503967784779846) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221798021) (lf 3375473) (lf 130854232850440) (lf 13221798021)) (node (lf 56627600613411) (lf 8412417942723020161048) (lf 7674737355146901635140) (lf 56627600613411)) (node (lf 8560226109437932765320) (lf 9150503889449974857772) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1630362445917274154) (lf 9150621013826612281444) (lf 1630362445917274154) (lf 1630362445917274154))) (node (node (lf 1433745) (lf 85769020735499) (lf 7453340366678639755276) (lf 1433745)) (node (lf 11879702695) (lf 900803495471939608) (lf 11879702695) (lf 11879702695)) (node (lf 8781650092566125297862) (lf 7114244148) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147495) (lf 1130517865612050452) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256777031044749778950) (lf 125353654517812) (lf 1044936278686892054) (lf 10256777031044749778950)) (node (lf 9224227824150620029098) (lf 9150485866255372320796) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1558297154224275482) (lf 105558888316992) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195149) (lf 1130507971483648042) (lf 3195149) (lf 3195149))) (node (node (lf 6375596055) (lf 9328836692) (lf 891809494383247398) (lf 6375596055)) (node (lf 55531042086981) (lf 1026930672914726952) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307766132933) (lf 1117004865827684428) (lf 130307766132933) (lf 130307766132933)) (node (lf 3350935) (lf 134706148212840) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760605864921497911300) (lf 3219847) (lf 8560226073697495678984) (lf 79791760605864921497911300)) (node (lf 58827831877675) (lf 1116976278524985368) (lf 58827831877675) (lf 58827831877675)) (node (lf 981897982089117834) (lf 981879283881033772) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 130307430383788) (lf 138000521560072) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 9731940489) (lf 9060384808) (lf 828753600833699860) (lf 9731940489)) (node (lf 105564995944592) (lf 981868287690981400) (lf 105564995944592) (lf 105564995944592)) (node (lf 941365585509941392) (lf 136347495776308) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1121531563521933496) (lf 1130512368188047382) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10268876937) (lf 981886982408585274) (lf 792724804217389082) (lf 10268876937)) (node (lf 4228341807) (lf 8265123215508996046876) (lf 4228341807) (lf 4228341807)) (node (lf 15101305037) (lf 9150566950839874437184) (lf 15101305037) (lf 15101305037)) (node (lf 3211543) (lf 134704134488144) (lf 3211543) (lf 3211543))) (node (node (lf 15100797081) (lf 125353654517846) (lf 891809494651682858) (lf 15100797081)) (node (lf 1026930679425286276) (lf 136347495612456) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407277777095) (lf 126450683002964) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260743) (lf 8191020976244990836744) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335431) (lf 3473755) (lf 792723703497785352) (lf 1335431)) (node (lf 2885984291) (lf 123154362876000) (lf 891820490170613828) (lf 2885984291)) (node (lf 57729259987013) (lf 1008900880973856812) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500755045) (lf 119853881704534) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 42334217805837) (lf 837753102634795032) (lf 7010456379322219577356) (lf 42334217805837)) (node (lf 1351139264859291660) (lf 83569997676568) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 130306155323589) (lf 1008911876090232884) (lf 130306155323589) (lf 130306155323589)) (node (lf 811059) (lf 1130494775330652172) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 864785695783780396) (lf 7453367392674450538516) (lf 10403111059)) (node (lf 16577405095) (lf 85767544438812) (lf 16577405095) (lf 16577405095)) (node (lf 6510272597) (lf 1008908577555529786) (lf 6510272597) (lf 6510272597)) (node (lf 7986733119) (lf 134701986906148) (lf 7986733119) (lf 7986733119))) (node (node (lf 120409073868947) (lf 1026926277217255488) (lf 792724804888477732) (lf 120409073868947)) (node (lf 106115557171377) (lf 1008900880973791272) (lf 106115557171377) (lf 106115557171377)) (node (lf 193520556818512) (lf 981894675970048072) (lf 193520556818512) (lf 193520556818512)) (node (lf 3309863) (lf 1130512370872401982) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 3539301) (lf 891809492369981448) (lf 2483200005)) (node (lf 55528357437477) (lf 1117019160754192486) (lf 999907981276201030) (lf 55528357437477)) (node (lf 114912455614661) (lf 864785693569187884) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108608659657) (lf 8486529214475047567450) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7527046286980775231620) (lf 837755296490422283) (lf 1071950179198124044) (lf 7527046286980775231620)) (node (lf 130303739076749) (lf 8265006119719660945432) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 1117004865827602484) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 1130493676355878932) (lf 1859763) (lf 1859763))) (node (node (lf 86321931657349) (lf 105562444922932) (lf 792724803948953622) (lf 86321931657349)) (node (lf 136352328261784) (lf 1116978477548339228) (lf 136352328261784) (lf 136352328261784)) (node (lf 8120967241) (lf 900825484362317888) (lf 8120967241) (lf 8120967241)) (node (lf 3318163) (lf 101166210785318) (lf 3318163) (lf 3318163))) (node (node (lf 86322065875085) (lf 112159246417996) (lf 130853696208932) (lf 86322065875085)) (node (lf 14161584323) (lf 1008908577555300392) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 9150620998433449492552) (lf 15504007331) (lf 15504007331)) (node (lf 3424565) (lf 138004682817606) (lf 3424565) (lf 3424565)))) (node (node (node (lf 319495) (lf 3482023) (lf 7674728314962298044424) (lf 319495)) (node (lf 10847144907794593103878) (lf 774702701744554008) (lf 7674755370644922777670) (lf 10847144907794593103878)) (node (lf 1663051) (lf 1026915279752036396) (lf 1663051) (lf 1663051)) (node (lf 7315742821) (lf 138001997799494) (lf 7315742821) (lf 7315742821))) (node (node (lf 1695883) (lf 94560953106443) (lf 6051207677487115059220) (lf 1695883)) (node (lf 12819226795) (lf 8265060162915189489688) (lf 12819226795) (lf 12819226795)) (node (lf 5436448785) (lf 1035947767908483124) (lf 5436448785) (lf 5436448785)) (node (lf 7986798679) (lf 138004682407956) (lf 7986798679) (lf 7986798679))) (node (node (lf 711652314142883974) (lf 7113965579) (lf 1071965573032230934) (lf 711652314142883974)) (node (lf 9224227823600260169882) (lf 85767679016988) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245066955) (lf 105560230494272) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162383) (lf 1130525563669954602) (lf 3162383) (lf 3162383))) (node (node (lf 1564831) (lf 125351037141003) (lf 882806693175001126) (lf 1564831)) (node (lf 97926681115943859833552900) (lf 1117004865827602472) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9003074085041039229124) (lf 981896876067078220) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3473729) (lf 7231754255613330292744) (lf 3473729) (lf 3473729)))) (node (node (node (lf 110511187435657) (lf 3441021) (lf 792714907673067532) (lf 110511187435657)) (node (lf 90068884478223274941366282) (lf 7527046284777389129752) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 9150593961442522431532) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040706222) (lf 1130507969201946632) (lf 16040706222) (lf 16040706222))) (node (node (lf 1187977) (lf 9328836648) (lf 1071947980711706644) (lf 1187977)) (node (lf 3557187603) (lf 83569997955096) (lf 3557187603) (lf 3557187603)) (node (lf 1728595) (lf 9150449853951027707962) (lf 1728595) (lf 1728595)) (node (lf 25502318700) (lf 138004682424342) (lf 25502318700) (lf 25502318700))) (node (node (lf 828746454143238280) (lf 1035930175722176523) (lf 7453232287984164061210) (lf 828746454143238280)) (node (lf 106115691405487) (lf 9150566931048665137180) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690034775) (lf 9150611986836148224064) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326231) (lf 127555160940648) (lf 3326231) (lf 3326231))) (node (node (lf 15100780697) (lf 7114244107) (lf 130853696258090) (lf 15100780697)) (node (lf 56630687899719) (lf 1026943867054456872) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108608413863) (lf 1026940568519524436) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244363) (lf 792716006916276232) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 286739) (lf 3211601) (lf 7453160220494521352200) (lf 286739)) (node (lf 15100747921) (lf 1008926169741606923) (lf 107764488994884) (lf 15100747921)) (node (lf 98531217821735768159698950) (lf 125351439925288) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941351) (lf 1035951066443415636) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 900803498022609030) (lf 3383707) (lf 1071938084570038284) (lf 900803498022609030)) (node (lf 102816082649251) (lf 8412490000317058220056) (lf 102816082649251) (lf 102816082649251)) (node (lf 12249124497688531386380) (lf 1116987273641803820) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 24696946792) (lf 1130514566271811592) (lf 24696946792) (lf 24696946792))) (node (node (lf 14027202705) (lf 126453166161960) (lf 891809493175287828) (lf 14027202705)) (node (lf 12550824083) (lf 9150566928849641881624) (lf 12550824083) (lf 12550824083)) (node (lf 6107586579) (lf 900822187169611834) (lf 6107586579) (lf 6107586579)) (node (lf 2105589) (lf 134702523695130) (lf 2105589) (lf 2105589))) (node (node (lf 50031738740763) (lf 1116994970222805003) (lf 1071950180137648154) (lf 50031738740763)) (node (lf 864796144299262110) (lf 9150611967044938924060) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 105784551419033653416149022) (lf 8043699260418551283784) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3375389) (lf 16846274736) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335443) (lf 3244383) (lf 792724803009429512) (lf 1335443)) (node (lf 15235063971) (lf 1117015862219309152) (lf 130855172702278) (lf 15235063971)) (node (lf 4899528713) (lf 837764094328520748) (lf 4899528713) (lf 4899528713)) (node (lf 66527500754985) (lf 1117015860944044118) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 95118293082253) (lf 918817895927611416) (lf 792724803277864972) (lf 95118293082253)) (node (lf 130304007577771) (lf 8043618169236979400728) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898132676) (lf 109956800512052) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007267) (lf 1130507969470382092) (lf 2007267) (lf 2007267))) (node (node (lf 7748434236364146507923) (lf 1008900883591462956) (lf 8560181044298291658772) (lf 7748434236364146507923)) (node (lf 16577454231) (lf 774704901304713244) (lf 16577454231) (lf 16577454231)) (node (lf 8120967255) (lf 8265123232001670463546) (lf 8120967255) (lf 8120967255)) (node (lf 17249018081) (lf 1103490771363348516) (lf 17249018081) (lf 17249018081))) (node (node (lf 8043618172539877081226) (lf 105560230330379) (lf 1071947981785448484) (lf 8043618172539877081226)) (node (lf 17248559289) (lf 105557411659816) (lf 17248559289) (lf 17248559289)) (node (lf 15101305041) (lf 1117002666804428872) (lf 15101305041) (lf 15101305041)) (node (lf 3162411) (lf 138004682752062) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074084997) (lf 3359083) (lf 130853695979528) (lf 11074084997)) (node (lf 125905692565637) (lf 6346382606463792283672) (lf 999913478834339920) (lf 125905692565637)) (node (lf 128106595147913) (lf 900814490588217388) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117020816129425608) (lf 1117012562409242714) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 647185) (lf 85770967367708) (lf 1044931879969292300) (lf 647185)) (node (lf 8707709974640019669132) (lf 7527172385566955733016) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040730831) (lf 126450682986548) (lf 16040730831) (lf 16040730831)) (node (lf 958565) (lf 138000521658388) (lf 958565) (lf 958565))) (node (node (lf 85771907383428) (lf 9060401204) (lf 891809493309505558) (lf 85771907383428)) (node (lf 1414164371814563866) (lf 864776896133988380) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 12691900401952093700120) (lf 9150485886046581620800) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3178761) (lf 1130514568285077542) (lf 3178761) (lf 3178761))) (node (node (lf 12684861581) (lf 1035940071326973963) (lf 7674728330355460833316) (lf 12684861581)) (node (lf 14161633475) (lf 981890277923356712) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280612) (lf 1026932871938080844) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391803) (lf 138004682850378) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1630343) (lf 3375481) (lf 7674737322161552801800) (lf 1630343)) (node (lf 22542605918217) (lf 918817891967893528) (lf 1071971073811677254) (lf 22542605918217)) (node (lf 120410416455883) (lf 1008900880974135340) (lf 120410416455883) (lf 120410416455883)) (node (lf 892973) (lf 1103464381204840456) (lf 892973) (lf 892973))) (node (node (lf 1695903) (lf 102258474024971) (lf 1071939184618553364) (lf 1695903)) (node (lf 106114751783085) (lf 83568655761432) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085573321) (lf 123152416636980) (lf 123709085573321) (lf 123709085573321)) (node (lf 1693419988264583272) (lf 134701986791446) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1677893641) (lf 900822189115768890) (lf 8560289131788860375062) (lf 1677893641)) (node (lf 12953559197) (lf 85769021194268) (lf 12953559197) (lf 12953559197)) (node (lf 9224371956933029675162) (lf 1035933474257289280) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326223) (lf 134703329181764) (lf 3326223) (lf 3326223))) (node (node (lf 12819095703) (lf 136347495596043) (lf 1044936279760633894) (lf 12819095703)) (node (lf 125907840344261) (lf 126450682986536) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 1026932872340865100) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 6124985639985762959368) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1106053) (lf 3490133) (lf 792718205939564552) (lf 1106053)) (node (lf 1008893188419813520) (lf 1117012562409111559) (lf 122058140155998) (lf 1008893188419813520)) (node (lf 8486430125394151096454) (lf 837764092583641132) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266394278) (lf 125351439925332) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 352267) (lf 3506559) (lf 7453160222693544607756) (lf 352267)) (node (lf 837764100167843978) (lf 900803493190074392) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130306155323595) (lf 1008908577555300404) (lf 130306155323595) (lf 130306155323595)) (node (lf 974965) (lf 1130525561388253192) (lf 974965) (lf 974965))) (node (node (lf 1812127763) (lf 136347495235595) (lf 130853696077844) (lf 1812127763)) (node (lf 1387172460461588500) (lf 8486529178191163850776) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 5704818709) (lf 102260353433658) (lf 5704818709) (lf 5704818709)) (node (lf 2007277) (lf 909811794976522266) (lf 2007277) (lf 2007277))) (node (node (lf 85232590957989897477251082) (lf 918839882200645643) (lf 1044936278955327514) (lf 85232590957989897477251082)) (node (lf 21475369022) (lf 94561490010152) (lf 21475369022) (lf 21475369022)) (node (lf 1008928926708908190) (lf 109956934828104) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3490077) (lf 138002266783818) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3408225) (lf 1071947979906400264) (lf 1089541)) (node (lf 12013887651) (lf 125353654567012) (lf 130857454403688) (lf 12013887651)) (node (lf 7047028805) (lf 9150422824656682041388) (lf 7047028805) (lf 7047028805)) (node (lf 7047258153) (lf 126450951569494) (lf 7047258153) (lf 7047258153))) (node (node (lf 112710479093893) (lf 1008889888475185176) (lf 7453232280287582666764) (lf 112710479093893)) (node (lf 130303739125901) (lf 837753100688637976) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854107422429315212) (lf 1035937872303685684) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023651) (lf 1130517865075179532) (lf 2023651) (lf 2023651))) (node (node (lf 46731190542357) (lf 1035922481624170540) (lf 1071971070456234004) (lf 46731190542357)) (node (lf 1107986675349635222) (lf 774704904928591900) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 8120885273) (lf 9150566947541339553850) (lf 8120885273) (lf 8120885273)) (node (lf 3162371) (lf 1103503965503078436) (lf 3162371) (lf 3162371))) (node (node (lf 156132597514252) (lf 109960223178824) (lf 855780697230000164) (lf 156132597514252)) (node (lf 4765294659) (lf 123151745187880) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 8486511190180933402696) (lf 6913040483) (lf 6913040483)) (node (lf 3375405) (lf 138004682801220) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221601413) (lf 3506539) (lf 936849886690279432) (lf 13221601413)) (node (lf 125355399856260) (lf 702645110390882328) (lf 130856783380574) (lf 125355399856260)) (node (lf 128107132035209) (lf 8265060173910305767468) (lf 128107132035209) (lf 128107132035209)) (node (lf 58830516477995) (lf 1035951066711900256) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1187979) (lf 1026906486007955484) (lf 936849886958714892) (lf 1187979)) (node (lf 4228243499) (lf 8265042148516679974936) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 123151745466420) (lf 14966972615) (lf 14966972615)) (node (lf 2007269) (lf 1103490770289606676) (lf 2007269) (lf 2007269))) (node (node (lf 10256524826167014998022) (lf 123154631229492) (lf 130853696094230) (lf 10256524826167014998022)) (node (lf 105015911276715) (lf 900805693018800156) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909840411) (lf 8412634137495366893632) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293449) (lf 134701986955306) (lf 3293449) (lf 3293449))) (node (node (lf 4228112411) (lf 1117004865827602443) (lf 792727004045983782) (lf 4228112411)) (node (lf 46734412161093) (lf 109956800512040) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108474425541) (lf 1008918473160179788) (lf 128108474425541) (lf 128108474425541)) (node (lf 3244351) (lf 138004682899536) (lf 3244351) (lf 3244351)))) (node (node (node (lf 40134926082057) (lf 3473785) (lf 7674755336560062316552) (lf 40134926082057)) (node (lf 1333122667058069512) (lf 1008889885857480728) (lf 8560289160376162697290) (lf 1333122667058069512)) (node (lf 927853687049044106) (lf 1116987273641639980) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906676941) (lf 1130496974085505032) (lf 15906676941) (lf 15906676941))) (node (node (lf 1140957193) (lf 109960223064104) (lf 828752501322055700) (lf 1140957193)) (node (lf 97318457409680) (lf 1035911484024717336) (lf 97318457409680) (lf 97318457409680)) (node (lf 123709085524113) (lf 1117018059967332404) (lf 123709085524113) (lf 123709085524113)) (node (lf 1153058410315284712) (lf 1130507970141470742) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10268893321) (lf 102263641767994) (lf 792723704705744922) (lf 10268893321)) (node (lf 35738356244527) (lf 1035913683047989276) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305051) (lf 8412697187890150195264) (lf 15101305051) (lf 15101305051)) (node (lf 3277077) (lf 134703731834954) (lf 3277077) (lf 3277077))) (node (node (lf 12953313437) (lf 123151745466379) (lf 1071984265803923494) (lf 12953313437)) (node (lf 1026932878649893058) (lf 123151745466408) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 13208400238713586335782) (lf 119852807929940) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3162439) (lf 7231790284410349322248) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3342681) (lf 1071941382836535304) (lf 1597573)) (node (lf 1008911880117485712) (lf 1035951068658057312) (lf 936853187909517374) (lf 1008911880117485712)) (node (lf 1646665) (lf 94563637559340) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 136347495776340) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1400971) (lf 83572212170776) (lf 6272586616372495335436) (lf 1400971)) (node (lf 59926403964965) (lf 1008889885857579032) (lf 59926403964965) (lf 59926403964965)) (node (lf 121509793849485) (lf 105558753935412) (lf 121509793849485) (lf 121509793849485)) (node (lf 974931) (lf 693631316280950796) (lf 974931) (lf 974931))) (node (node (lf 10403094675) (lf 837764092583575563) (lf 130854232948756) (lf 10403094675)) (node (lf 12819308711) (lf 1116976278525526040) (lf 12819308711) (lf 12819308711)) (node (lf 5839052823) (lf 1035930175722389562) (lf 5839052823) (lf 5839052823)) (node (lf 1941693) (lf 130852219428890) (lf 1941693) (lf 1941693))) (node (node (lf 120407060603027) (lf 105562176667712) (lf 7674755346455666966554) (lf 120407060603027)) (node (lf 12953575609) (lf 94563637493800) (lf 12953575609) (lf 12953575609)) (node (lf 122610177917086) (lf 1035937872303784008) (lf 122610177917086) (lf 122610177917086)) (node (lf 3309861) (lf 138004280049768) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630585349) (lf 3424613) (lf 101166882029576) (lf 4630585349)) (node (lf 29139809902627) (lf 126450951569419) (lf 1044942878038360132) (lf 29139809902627)) (node (lf 5436416009) (lf 864785692227010604) (lf 5436416009) (lf 5436416009)) (node (lf 8121032745) (lf 8486511200076538052698) (lf 8121032745) (lf 8121032745))) (node (node (lf 7526974222789667537028) (lf 774704906874748956) (lf 7305676342096147333132) (lf 7526974222789667537028)) (node (lf 103915728511117) (lf 864774696976515096) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465223) (lf 981896874993221684) (lf 5436465223) (lf 5436465223)) (node (lf 2056403) (lf 1103464382010146836) (lf 2056403) (lf 2056403))) (node (node (lf 83418980732527781374738436) (lf 1116987274916986924) (lf 792723704437309462) (lf 83418980732527781374738436)) (node (lf 16711688377) (lf 1026906483658752028) (lf 16711688377) (lf 16711688377)) (node (lf 8120868937) (lf 1116994970223198266) (lf 8120868937) (lf 8120868937)) (node (lf 3252619) (lf 1130496976098770982) (lf 3252619) (lf 3252619))) (node (node (lf 10537361549) (lf 1035937874518523976) (lf 936845490522816548) (lf 10537361549)) (node (lf 6644359235) (lf 136347495333928) (lf 6644359235) (lf 6644359235)) (node (lf 15369789635) (lf 1026930673317609544) (lf 15369789635) (lf 15369789635)) (node (lf 3522861) (lf 1130525565549002822) (lf 3522861) (lf 3522861)))) (node (node (node (lf 7231862348606289805445) (lf 3408241) (lf 7305766411889671651336) (lf 7231862348606289805445)) (node (lf 10846892702916925472774) (lf 8486204919017992585240) (lf 8191246189211708604484) (lf 10846892702916925472774)) (node (lf 1044945627757707400) (lf 94563772039212) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13355929156955920744490) (lf 1117018059967381604) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1695889) (lf 1116978478555529244) (lf 8560181039900245147660) (lf 1695889)) (node (lf 12819243183) (lf 9150485864056349065240) (lf 12819243183) (lf 12819243183)) (node (lf 1712209) (lf 136347495612468) (lf 1712209) (lf 1712209)) (node (lf 8121147479) (lf 1103503964429336596) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256777031044682629126) (lf 126452897726516) (lf 7453367393773962166294) (lf 10256777031044682629126)) (node (lf 9224227824150620029082) (lf 8043699236229295472668) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1558297154224209946) (lf 1008911876090396736) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244301) (lf 1130512369530224682) (lf 3244301) (lf 3244301))) (node (node (lf 6375858207) (lf 123154362794068) (lf 936845490657034278) (lf 6375858207)) (node (lf 97926090784102505085681668) (lf 1117002666804314152) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307766132901) (lf 8265123241897275113548) (lf 130307766132901) (lf 130307766132901)) (node (lf 3375425) (lf 138004683096168) (lf 3375425) (lf 3375425)))) (node (node (node (lf 79791760605869319544422404) (lf 3375485) (lf 1071971069650927624) (lf 79791760605869319544422404)) (node (lf 58827831894059) (lf 774702702281457688) (lf 58827831894059) (lf 58827831894059)) (node (lf 1679437) (lf 9150566939844758159404) (lf 1679437) (lf 1679437)) (node (lf 16040902862) (lf 134702523547656) (lf 16040902862) (lf 16040902862))) (node (node (lf 1187981) (lf 5637472267) (lf 7305658332095684329492) (lf 1187981)) (node (lf 1466419) (lf 1008889885857857560) (lf 1466419) (lf 1466419)) (node (lf 1008921229322190992) (lf 7379562422871689527354) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1153058410180968632) (lf 1130514567211335702) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12416393365) (lf 981886982677020730) (lf 828753601236353050) (lf 12416393365)) (node (lf 4228341791) (lf 8412697168098940895260) (lf 4228341791) (lf 4228341791)) (node (lf 15101304989) (lf 8412724209487914467392) (lf 15101304989) (lf 15101304989)) (node (lf 3227927) (lf 138002669371472) (lf 3227927) (lf 3227927))) (node (node (lf 15101075615) (lf 126452897726550) (lf 909823893161197610) (lf 15101075615)) (node (lf 1026932878448541828) (lf 1008926169741606952) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407277777063) (lf 7114244180) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342663) (lf 1071938084301602824) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597575) (lf 3490139) (lf 828752500516749320) (lf 1597575)) (node (lf 2886000675) (lf 123152416636939) (lf 130855038484548) (lf 2886000675)) (node (lf 40136939708425) (lf 1026915279751774252) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273498665) (lf 1117012562409111638) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 80999653353768227677749252) (lf 837753097467133963) (lf 7453178237092054122508) (lf 80999653353768227677749252)) (node (lf 11068532857727317475340) (lf 1116976278525083672) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912724033677) (lf 1026926274868150324) (lf 114912724033677) (lf 114912724033677)) (node (lf 679987) (lf 1130496974353940492) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 900814492534374444) (lf 7674728321559367811092) (lf 12013723795)) (node (lf 16577405079) (lf 85767678656540) (lf 16577405079) (lf 16577405079)) (node (lf 5839167561) (lf 1026922976333447226) (lf 5839167561) (lf 5839167561)) (node (lf 25636552798) (lf 138000521789476) (lf 25636552798) (lf 25636552798))) (node (node (lf 6862900449933387776138) (lf 1026926277485690944) (lf 828753601907441700) (lf 6862900449933387776138)) (node (lf 12953559225) (lf 1026915279751708712) (lf 12953559225) (lf 12953559225)) (node (lf 15101321437) (lf 1008916274136924232) (lf 15101321437) (lf 15101321437)) (node (lf 3408169) (lf 1130514569895690302) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4630683653) (lf 3359079) (lf 909823890879496200) (lf 4630683653)) (node (lf 55528894308389) (lf 136348502524010) (lf 1044943977549987910) (lf 55528894308389)) (node (lf 128106595147973) (lf 9150449846254446313516) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915977) (lf 1026940568922259546) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 139275) (lf 864776894657298443) (lf 101166882062348) (lf 139275)) (node (lf 6936768500368374268044) (lf 8412580072309605793816) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6375989319) (lf 5772050484) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 1103473178103300116) (lf 1728691) (lf 1728691))) (node (node (lf 702645114753925252) (lf 109960223064116) (lf 828753600967917590) (lf 702645114753925252)) (node (lf 1531963) (lf 8043618171436002656284) (lf 1531963) (lf 1531963)) (node (lf 6510157849) (lf 8043681241621995257920) (lf 6510157849) (lf 6510157849)) (node (lf 3350935) (lf 134702523793446) (lf 3350935) (lf 3350935))) (node (node (lf 103914386186389) (lf 112155958018059) (lf 1044936279626416164) (lf 103914386186389)) (node (lf 15235326147) (lf 102261695397928) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 1117002666804592712) (lf 1876069) (lf 1876069)) (node (lf 3473717) (lf 1103496271471706186) (lf 3473717) (lf 3473717)))) (node (node (node (lf 581639) (lf 3539313) (lf 8191237149027105013768) (lf 581639)) (node (lf 11745419427) (lf 83566373699608) (lf 8560199086184591867974) (lf 11745419427)) (node (lf 58829174317131) (lf 1035922479140995116) (lf 58829174317131) (lf 58829174317131)) (node (lf 7315742797) (lf 138002668888144) (lf 7315742797) (lf 7315742797))) (node (node (lf 1302663) (lf 94567328481320) (lf 6124994653782087483412) (lf 1302663)) (node (lf 16040452267) (lf 8412634115505134338072) (lf 16040452267) (lf 16040452267)) (node (lf 6510223433) (lf 119853881704500) (lf 6510223433) (lf 6510223433)) (node (lf 16712130791) (lf 1130488178931875862) (lf 16712130791) (lf 16712130791))) (node (node (lf 1253401) (lf 136348502523956) (lf 7674755344256643710998) (lf 1253401)) (node (lf 12953559227) (lf 981870486714220572) (lf 12953559227) (lf 12953559227)) (node (lf 122610245066907) (lf 1116998268757901376) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211535) (lf 138004682588202) (lf 3211535) (lf 3211535))) (node (node (lf 1826975) (lf 126452897726548) (lf 891813892429758502) (lf 1826975)) (node (lf 97926681115943860034904068) (lf 5772050472) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9003074085041039229092) (lf 9150566957436944203852) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3506497) (lf 7305541231908302716936) (lf 3506497) (lf 3506497)))) (node (node (node (lf 684626317392527492) (lf 3473789) (lf 828743704692031500) (lf 684626317392527492)) (node (lf 90068884532267570048622602) (lf 774702704428941336) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 59928820162629) (lf 1026915280154820652) (lf 59928820162629) (lf 59928820162629)) (node (lf 131407076245678) (lf 1103489669972656136) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 11879456905) (lf 123154362794024) (lf 792727002838024212) (lf 11879456905)) (node (lf 1532083) (lf 1116976278525362200) (lf 1532083) (lf 1532083)) (node (lf 5839167571) (lf 900822185693216826) (lf 5839167571) (lf 5839167571)) (node (lf 2105595) (lf 1130493676758532122) (lf 2105595) (lf 2105595))) (node (node (lf 1269787) (lf 1035930178205564986) (lf 7674593216869081333786) (lf 1269787)) (node (lf 106115691405471) (lf 8412724189696705167388) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510338139) (lf 9150620994035402981440) (lf 6510338139) (lf 6510338139)) (node (lf 3162395) (lf 134705745100904) (lf 3162395) (lf 3162395))) (node (node (lf 12953297041) (lf 136348502523990) (lf 1044936280029069354) (lf 12953297041)) (node (lf 98530627489893313900199942) (lf 1035951066443415592) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143526599) (lf 1035947767908483156) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375437) (lf 828744803935240200) (lf 3375437) (lf 3375437)))))))
set_option maxRecDepth 524288 in
private def p38267 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bb29ecc58d27b11f1637d8bbf05f21ee444387c5068a0dcc5e593f1866e0cd46068a730a762fa29f7ca7302622fa2776ceed27db094c78453d590f61f1c9ea53eb8d960be418553d58df64f545df53e98d721ab419953e7872a3c229f2c34526430e2c99087c4a7c71b6c2c08722a7c30be418453df812a1bec147828d004e039499953dd87464d6c75182951e3d4f6e0ec935aa7b315fc78a425383c2094a9ebc0950df21bec01880331d4e3b3408b81bd03494d1e07b9346a7ab0d1417c8bb4a7a70b949e8c4c70cf91dae3b588750e914f3e07e816f00fd4f36269867ca72b131c075538180b63d747ab939503aa4e029e5c3b500194ea607a93a8a7930b9433e53c7844209229ddc6cb27754cd60bd9334a7770be49dd47a790e61e9a9e2c0f500fd4f0e37c8f5925fe3d5a0a7c161029d1d2e432874aa783016c0a753bf80b603349c68156a77b1be428d85971e954eee184822d06894ee644387c4a64f1b2c18493270dcd4bce02292f2a76f1ae43569355065d1d5643a8754a52b1a8437e929510c14ed63a28722a6531b143a29328a76749ec41953b1809a02d29d7c8750f514e8e02e93a2a75b133c9cf53ab8eba21cc3a953a98126010c05a52dd8e0a1c0c021804503951d9e26092dc8e7f1fdc066873f0ecd1cde39b876101994e9e06684010ec24e9643287f2a747087c12c52dd81261be496e53a1876a146c203539f8df2165a9cec02705214e6e7b892ff1ed9094e04a8252a7334bfc7db53978eee053a9cac109021e4d4c78152c1808e4b029c9c09927231304075538ba71603329c7c8650eed4e363bb88650ec14e2e3b192ef029d4e260e681d11df54e1e046808f1e054e160268248a68f024c0e093468ee721cc3b9538382be01fa9a4d3490e8d4e0628d8156a6ff0c5c7b1537d847e38829a8d3611f0d1e669a88798a6f707340a7535b836e4d6a9bcc63d049d4dde4398798a6eb018403f5373a6c24dba9b8c8750f014dbe38287010df60b14164809705ba4daa9b6c2c926d7088c148536988ee1be497f849509223ef47d78fcf075e10643988fd326cf132c2cb536590e61fba398c4b700be0744066875d0ec21cc439b88050fe613842be83fea6c721d43af536183ba1bec9afc2d726bb0e641c3535b8df61be49acc09503454d5e35c86ad00c6019419753558df607741cb8386a6a7078c999535190e61d1a9a7c8750ed54b7624884708f3b026496e473d8e7a1e729a5c889109321ec42447658f3a033439e876484a71bec37c934a8497092c00a8252a69b02549a5c11d034d4d26439875ca68f012c05a53458df212fc25e93439f7a4bfc7e3408580c202129a0c88d10b71a1c3a1c74310b54cfe38086b50d4a011c02485e2a67b019c1dc8410a677005c0158248a55b012495653398db24cde3908745910a1d1443bc8770df94cd607e807ea6671bec37c9331812a069a997c4cf0b2d49f6369927ca637039c1c3422da6361f12115c22b045a1b02996c0a909614cae0c281aca6531b4c391532790d21eee43d87ba8e831d0443553258fb60e2a417c0e90b29167637e859d105e21e2991c6e10d9a1ca419b86f2a6431d143eb482f90f620ba98fc7bd0e830e343a087daa63b221498dc8870f714c6618592e18dfa4b843de526787fa499a406c86d1019206640c88870f0d4c5e4438818a62b1bec1ab8359060a0a2a989c78b262321b43de530f86ce1c6a986c2dd05114c2e16d828a8a0f140428383d7001a1f94439872e89f72214443885489e313c406b84faa613004c01483f0a60f089411192faa60b0d5c97d809704460b741455303899e4b42980c06101fe01fa2d4c3c10b514bfe04c84c9078211d237bc7270ded4bf697b9075084a419a1adc6fb06c20d6a97dc6fb06b54be61b2871aa5ef10d4210906aa5eb019c20652f380c203f40ba8080800300140018001096e108428b83ff02a24bc63fa92ef90a61de2976c0670992103c975c5f10bf21b02974c0dd01c600b2973c66325cb1b1c2e692e38dfa20dc970c86d10f9089e11282270d814b7e03384c908194b762658474a5b705dc09f52d980ce1bbc36f8414a5af03f40ed816f04194b5626980eaa5a715d425652d183be163a967c7290ded4b3636f86f4a59700a40a352c981fa076c0b7820ea58f03f4030817b00fd208e4398822a58b05a408a8140a58715d4258421781a2037c1094211842e034c10852c180c2113c04152bf8d9a1bda95ec5a3098a13e295dc0e504254ae603080ff01054ade030844d01054ad608192b387460bca958c4e10fde21cc40252af85b219fa2d4c099099211b22d3c5a90b4e1c6a953c1df041a083c395859f0e35164604c83bb254d16362c880e70b194a8e26192a2a55b0184080844b01054aae0ef85a3098a164a954c0610202112c04052a78916130423652a58986111420652a3888a13e2950c6fd071621e443d87d8a53f15e41b4871aa53b15e438d529b88c2197c94cc553252f1bf440c9295910e21da949c2df05194a461148288a51f197c2308654a51b1b1437385c710d220d643d8834a51719b4944c29b250f1bf43da885d10fd4a162ba871aa5071afc35881e103c60cb22c2c5850e3d4a062308558a4ff139c27780eaa4fb1b9c390886724f7221c44252798cce1a3293bc57d0a06154a93ac667053549ce26c84df1bc9) (ReplayFast.packedGroup 6 0x88c1688f3104ce00d49e593d11f914f2e02c80f3096a1d9406685e70ebe1a0443a84d10e664f2c7db5459899a19f2a29c0f701d550ee2a78187011a1bec1a094532876025c9fc82df0522086411194551f623cac261867ca8af03ec16454558df6025c16f829100561be426684749e5701647d88fc11e8e3cac26880f309720b4413386810bce1d92a29c3410a9e06140c3808d10d6016437c84bf289a135c08284c728a23d64a20809908e203bc01880eb08ee02841658f22a89b12fc2a7808d10d61c0c37c870128960264266847108ea11dc01583ad077612c4a2680f70e6203ac16f8f5aa897016437d8f591f82025c9fc82df01e6512aa28c4c7289f0b7c33e4731811a03cc2118730a89b1bec16580eb052203e47a8544b8522108c7a3822305a23caca24c0cd04ce00d43b0874b00e9511e7708f5ea88b3f4c28d8efca8873ad43b38fcea8833d7474f8f5b0a9e1d9c7ac543f9dea3d5c7ce810f06820642a1ecefb0a9e3bdaa17d42f1f4d4d0e37c9342a8774f0c2a78f5c90d721aca0a81dd1f4d21ae072886b06da076c35c86ad28734ad4196543788ee1382a1ac16102a150ce06980e505dd502e02c80cd0ec6214c3e8876110ca1fcc3af88750f52107c1d784010bce099410c837984f6502c1bc4ed9802a0992758cefb1db23ac408781ab031550c628d8ef6a85f0b3c7af542d88ea3d62a15c74b101121ae07380e510d550a616783410012002c0c884630501509e28d93bea84b3ef425d8fc6a8470c6c7c454219f0217d47b6541f9e9a0b447d35399a7323f0a3b2c76504b1218e43d88630d4150761b68332a837087c1a0829304f5506602c8267006a01c2a0bc34106f1505607380e50cf93af67af8ebd1e69504e1678f64a8231824340540f8bce0992a06c0e505e5502e1c4829305d550269c78782a80f0b5c1955363801a03349b187328f5b20ac3d6536b8df63c7c7a8809726d5500ea018f189d7b088c75e540580c607a40ae540386823d7a3f4c8650fd14f9611182c4a7bb1f543fb53d581261bec152828ca7570b6433e4f23a756033278dc04d0552088c1244eff9ea20d047b24ee1812e4fe275ec6fb012e0a8c1474ca1872a0cca61ec051278d30b60bb833c97970164077809f00e62abe3a5875695170d0413d49098a0615f42aa48858206094c35c86ad26c24fdc199486b8cfa3e1a433c0e51dfd1f1e047827a834724240d18253012a1c1435c86ad0e0207649ad93730f8e0cb22c2c6c527a909f616b82c083472424129827d10ce3b8404a86f90d721ab437d81d9034606d475e81611e4621ac0fd81f9110a0ccc2c28f1e910b4d8478f486b921207649ef8f1b153a2a2c9ee8aae90cf2424433824904a61ae4356802704424d4c1994867812a1be437d801303b2069a3e3c33327f20b1408187c587464fda2c2c2d505d50dde1b9838a84fb1f141368bcb0d8a4f54435886d0fb608d44848253012a0764a01933326b6009ca0293df04fa08ec1c88ca127ba0e8c7a8427d9212025411a81d926b64ccc01394050df21bec3e28253280609b45e586c527aa219c443888510d221ec3e386d300b2308c63a8931185a08dc17c93e5068a0d2461e837706ea09f419a858500d62a2a5e5c7c5046a242412980950df60764999935b004e500c5e5823b280a30b464393e5066e30f2a02c7050e021bec16482c719230b4c1484bcb8df633d46488bcb066e32841c883730fb21f8443d87e30f8e22441a286990e45500e35c86ad065a4d847b153f98df64fe22c2c7a910ea1d7c2c280cc8f7b1ef443693e78fb60e42784c87b0f8d3bfe06982f2921324247824e6b8a3a2c2a484c9091d7239ac030804501fe05d403f4e6b9cd63bfc9f38eff0d721ab478483a306593c2677f86b90d5a3c24a00c3a306553c2618d8f08a7ff040c17953fd90164fee3ea875a9dff4d8477f440d80ce130c1dc840c9dff242475c87c50d721ab408193f706563c049f48267022a05b477f8edf80a20512484c9091e120cd40b88edf27d23c1408193f785aa0bca9f2c2f906e64f929d8c09301f20acc9d84edfa6c23c12484cf091dbe3bfc4848e6b27eb011c96353bb976a1f6a484d3bb27ee1bec6488ca1153a0dcc0b089091e154eee9dd93f51cd54eee76f93f702ce2abe37d8aaf15860dcc9dd4edfa7ee1f1437d93fb1e124fd473582671e020c5c18d8f0b1dbe0584557837315854fd609493f500c21c1438181cb25ba4f129fdd3f70df632446508a9d1e120dcc785831902c63b7a9fcc22905b60a429fbcf0907463c1259dd3f5153a33240978b3aa7eb4fd4096813116cd4fd6578813314b14fce2cc858ca7e31b9c37e886910f621e23d1c7bf10ba1e8a9a4c0cd269201ca9ecc2d927a14f5636986e699bf222440dc87b10352f2e37c8cdf0b0633525dfc44309e9242618c8ede8f8b1bec5df87c517960dcc1c693d50fb11f169ec87c51e160e5c78447c58f8a1be4484890b0df607640d381a30026045c0fd81ff14e601fc9f7c16502c639929ecc7c502961ae4356836d27e20cb25dac86d10d51f163e28bb49ddb3c2c1298eee8f8b1bec5df86f917f21b2c17c87c51dda0c2c9f7825302e20c645398f0b025a0dcc5918bcb04064f6460053ef8df62efc17c86cb0f8a3bb4185890b0df23b7c0ec81a327de07f46008be90a660ce460647c58f8a)) (q (ReplayFast.packedGroup 6 0x23402c81cf019a1d8443287f31d3a144c7e94e9d87fe0eb41da94611f8d1fde3fb8fa31e8607447d380e9096e002c0468059099a3e7c1da8e9d1d4f1cc439b4e9d8fe21fcc43a88650ff61d8423280cd08f60b3475393d51ea91fde21184b707f6135c046886b00b2073c3fb941f09aa03343ae88730e8e20147a594451d3a057c0b4807300663b7274ec0e301ba1be40ae8e9d005216649b44f4b8ec221943f9875f10ea1e043ae8873100a1d1c0e780d701ba108c25b800b011a21ac02c86f907fe0eb4002800908e601cc0c6847702be06a42708599041d1fde0e784b7011a01643fb9469019a0b442898f4a9d3b035c35c86ad280208523fbc4cd039e03a406e8423096e023402c86fb28d6033416782d128863cdc1da93d5051a0ffc74e82930fee11ec9fd942ca8d701643af876110ea21943c087f328ce0ffaa34c4cd01d212dc3af876110ea21943c087f328ce1cc47955467839e002c0468009076a06441a09442a71b4f247d3427f819a4e340a8400b80161be4435827f0b2d519607c9462a86f1be49559436a8c31be423ac09908e94d5e9ab80ea84ff09fc005945b89a63e9a13fc00b04fe03cc9b3945b28c1518e03282d501d5518637c93ab25563f3a9b3c6f926cd517e75793d51eb551767af93d51d69516e13f80f32892002aa2bc6f909964eac9b3d2ab1eed09fe37c800b10d64d9c13f544d885a1382a10c0990df211d41dd801f08e21c0416a943b01d603e4961427f801621ac37c827f0966165aa08c2e3282109fe13f800b10d61be49f98596a7f30b5433e476580b2179c3b2826b28414fce26784d31f790a0606b80e905dd09fe005828104fe3f1c76cc4d31d7b0b8c33e427f801621ac37c93f904fd0a0675e82811ee13af6005944d05aa09fc9e68fc684ff019475e82cf011a073c02c80cd0ec221943f9875f10ea1ea43ae8873100a0d04005886b0df21beca25873727e6179c23b846108f63b644c1827f0b2e0a4c06b84d301723ad2a26c00b05023f1c26993aa85033af4167808d039e0164066875f10ea1ea43ae8873100a0d04005944b10d61be49f984610502165c10f84d31e99512e43586f90b2e512626284d31f9d4fce37c842327e6138275ec00b1d7a1be44359366a73f21ac9cf53f981d2165a75ec00b1e6221ac75e93ad28493af67af809727f20db4a0f81cf011a01640668f870f371d84432879b1ebe025c9fc8f4d06da507c02c8ebd04ce086c12b544785a23cea798c6f910d63cc2a21cf5928a2512aa20c6f91e63134c2cb400b80163cc47e953d585a64f52a1bd3611f414da6a1b84729e63002c798936901321be4074847507760eb416592ff268a074404680592882510c06654418ec221943f9934500b23ef47d7841f0b060ffa9b4c00b26d23e9aa1dc0990df251029b4c00b1e624da40e8808d2876510e07780f3288550ee167934500b203343ae876110e6219440287f31f0e1be497f8fbd01324d14435943b1f9e51062608107287b517423a543b80b2108c04c86f90b0615fc1ff84e1075a11dc239536980164da47d3d3511f4d4da69b4943b05a6002c7c3543b80163d7a9b4cf31001650eca239368a877026443586fb01da03bc07994410522007407584c11eee4f54757536980160db4a0f8f31268a07440468059019a1d74439875326d150b601880a2a6d30264046886b0df21bec7af828d05220a4c015822308e63cd423b9369006a028c75a540f81ae0bca798c54f00163f1a0c4cf8f072a3dc2005c00b03123cc4a2c418980163cc49e8800b03123cc616c8f7a8313062433e4737896a01641da87369e57016439bc423080106260058fc31f9206247d1800b28b5062600584d11f6e108c1da80dd096a03cc0468059039e06247ae82cf019a1d8443287f308021cc62f386788313016437d93f905223d2c11182d128923cc2005c18900160b6416580e901b6153c0e8808d0df21cc497f84710ece122c23a83ad278619dc2f38f6d00b212fc39b8f2aa78703bc7514f2b80b21fcc200841f1ed11cc616c8f708313002c16c82cb01d2036c2a786f91ee24bfc238847508ee0eb47bb87311ed9002e33e800b0a9e13347cf93611ee1002e9e8800a830f1bec04b8291003a50b2005d45903120b3ca07854f03a2061c0468059287a3f0408780f3097203343ae875f0ec221cc43a8865100a1e043d487f3031619f47e084b901e6037407180d709a23ec4211800b278609ea0c4c54f03a2023437c81891e560264266801f08e9503e9e8940ea85b1c1438086fb012e0a3414880eb0446515aa07c063030e3cac16794590cfa02342a78fc101e6074402c84b9019a1d8443287f30ebe21d43d487810eba21cc402874700c621ac06e80d709a23ec4211800b04f64f0c0c58109000601cc9e5c15f02b9002e02c82190016087c200940f1e8d4f0e0d487030e020a4c9e180b50176013c25353c39f8212e4755809d0afe1382795c54f03a202340c49455289a4f0a0c4c6fb1f823d6425c809727f20a44a25821904463caa0c3c187031250b4a1d82e527963e8aa1dd3cb1f464d547c9542da85a50ec16c82e51ec9517600f80eaa8775164a16854f1f3e0b949aa8f8ea85b153c37c86fb068250ec00e8019003e038407182912859516e9b08f7aa797023437d83411eba025c9fc82df28aa0a447a58fc30432) (q (ReplayFast.packedGroup 6 0x3b4005886b0df21bec7bb8fa11d5e517c16c8341012625d407584d30222002c38186ff0b5617aa002cf71097a3dea001c0051f0e0014001886b000e3db40c784bd0311001e0018007000a12ec25f8f7128ae3dea0c3cf771ea20b7c0c3427b88ee13d2001c0051f0e000c1b68007000a3ddc263938c800700147c38005000e3ddc2638ebd000e00147bb84c71eca073c72d800b011a016437c86fb288e03343af88750f02000c0c7944f273e3d4477f8f4b1ef5000e0028f65039e001c7bb94511ea2109c0014007800e12dc25a8edd1e624d0a0c7c6f9273506269d68f7a800f00147c38007031200147b684d1279106260038005011a3d947b681cf09a2513ca088f511e76511c10f87650ced001e0028f87000e4f240038ebd10d61be475a84230312000e0468059000a504c066875f10ea1e043ae88730e8e09c4005886b0df21bec77f897503220424001810f00e64f2c7744189800a3d947a8945505be063a003c0051f0e062426980070f8a0c949c44007899a134c0c48ee101d2108c002800b00b21be437d8007062e0c9413d864f06f2387413b8d1a8c9f108c0468059019a1d8443287f30eee39747c9871d28610de67bd851b1dd109ee1fd8f5d1eb23b941da93810a361df49ee83fe800f13340748005011a016413d81891dc2001a0c4c0051f0e0014269818903a23dea0c4c4d3000a3dec002864f03120b3479d418990d603a437d8379070e13340c4871d811a0164066876110ca1fcc753464f899a108c074800500b23cec7b8936b076a00d413380750e8e21cc3f7851307fd0de626680e9000a3d940c7c005011a0164a23818e84f7504c0c7c18f0199001e7a8800590d6001416a80070966044c13d867d268a21ac7e993ad0fed09ee08984b305aa0fec25d84bf04f650ec9d5942484f71be47e48fc12842164a089c4b30df212dc25a8edd2686164ca0894211f61001e1bc8007039e4d84a1b87c4800f001c1bc800505aa3b84032800b10d609ec33e8fa71ebe1be437d811284f73eac26384d11f65001e9b0800505aa001c33e8fa7011a01640028ee105aa0de4003867d285e0334032800b10d61be437d879b02270d044bb80eb020e3f3a003c00706f20444a248fd28223134c2638fc8800f0de40028ee100160164695942f1f4e023402c80cd0ebe21d43d4878101ae0de400282d500ca002c37c86fb0f360d04696940b03221c747d78007022604447308fcf0b2209ec7e386610c9e4a52695c08d0df21bec26684c71f823e8472f8d2b1eb53ad62cb87c486f33ad47d38379000a0b547708065001605fc43586f90df6040c075940312ed3ad61bc93f900090de69b083789cbb0ffc00483b502ae3bda693c5811c3917ae37c86fb1a4e160468d4379800a0de40e781cd28463bba1bcc5eb1f4e001477085eb285e023402c80cd0ec6214c3e8875f10ea1ea43c080d705aa002c3cd83410322001c1bc45eb800a3b84005808d00b21be437d84d3099a13443e285eb1f3a39747ab8fb71f6234ae1a082cf1a5a0334326864f0e3a1d7c43a87811e9206423e2c1cf03a23e8a2f5c08d00b217ac06687c51a560b3c7c44d2b800a3b843e28f528bd713342f547c581ae1f1400245eb800a0b540c7c7310ec221943f9875f10ea1e0439b8f2b28ce3e7a002d361031e3d0c002818f1f42131c7d3418f90d61be40c784b30b2e17aa3fbc6f925563eca2f5c5eb268a3f4a2f5c4b32755063e0c780052895063e3fb93ab1e9a073c0468059000a1fdc9d5941f019a17ac1fd818e8ff711dc27b418f839e023402c80cd0ebe21d43fd87a90f02002c37c86fb1f9e1e6c9a181070682087ca14846512ee063c13d8477013a06a414980bb1d6917aea0f86b50d5a185c7de875f10ea1ea43c081cf0016023437c86fb1fa639843cd8341043e34b40c8827b1a561c7408981110cc217ac94a47f7800a1fdca0f8f549f573ef42618fce9eab073c0468059019a1d7c43a878100161be437d8fd31cc23f3c3cd84c11f8e0d047a5cd2d03221934327871d1e93044c08892948fef03a40e78005011a016426684c709a23f047a48fb3076a0b44066876110ca1fcc3988427080100163fb800510d61be4a2d85969e8b1fc477ec8750ff51fde3fb84b3096e12d49d593428fef001443586f90fee165a74ec09705a603aa238c09908e11fde00284d3283e1fdc21193f28fef134c071808d039e0164066875f10ea1e043ae88730e8e002c43587f7068206440848003021e01cc9e58efc8fef02340e780590f360332002c7f7000a3b7474e8f43a7563e9a76ec6f9097212d49cc4e9d800a4eaca0f8e9c9d53040c0754e9d811a073c02c80cd086e1d7c43a87810eba21cc3a381cf0016023402c879b0682063c0c881a9000601cc0af886b1f36040c74e40058fee00147ce84d11f4d001625987f70016023402c81cf000a507c066875f10ea1ea43c081cf011a4d0c3cd94290ebe21d43fd8781039e12cc06b80dd001602349a1879b08ca0d0423b847908f6063c7d78eb50352013c05b4e9d87460832002c1cf096603a406e808d0df613342688fb11e8a0b44066875d0ebe21cc43a87530f021ea43fd8e9d08ca0014a148f5727aa0a34754829301453a7616880d701ba023423b847908f63eac75493d5009e3d5ca0d80b88fef1fdc9d58fa70fee4eaca0f8423096e) (ReplayFast.packedGroup 6 0x7400a80030ebe39d2398d41500da3dc403687311ea20d0437c92ab00061c1438086fb1cea3dec2a7875d02f64fd41608f1f18520a547518043268e4aa47638f690a1e3442066c76301991cc6036871d28821cc402180610ebf1d740bd93c48e631c0c38084ad1ea20d0475187311eed1d7635c86ad06551cc637c86fb08f6342c2a78f7a8e3b000c73a406d8d5a1ae419981db00d9118e223808286eb140c94d41a3898a03aa0a7cf23014501b635c86ad066601b407681128223044496b411380063a52088d2dd279d03b60b7806302ba004c9e7406d82060b6435c86ad25660caa003c16b00fd0016429876e80070014001937f26c20012001c003000a001c03682e51f0d01b612993b70009001e0888003800a000c43586b90d5a1bec16b8387072a4fb4197400580da3d940368005000e3e1c035c4cd1d790016002806d1f0d001e0368113022100160038ebd000e01ac003886b0df2165c002400b97260dcc5c8400580da3cec03680070016044404a886b029e1be437d81a7003619f416f8029288e01b47b88f6d012210547a88005043e1d92005c0071d7a001c005806b00da053c33e82df01da3dc2035c00310d61be42cb806a829f21ac9ad93c281db0ed425d8091288e1be437d809510d6069c08b810904a60164066875f0ec221d443287330eee3d440768ee31d824ef4a1a40ed8df21bec04a886b034e045c0848059043e00340198ec6801701b4088400780da000c43580590df21bec06e80e90966131c26984d1029e01ac0888253034e009c08481170522061c0038fb11dea3b4404880ec800f01b437d80e901ba1be44358111034e009c1488187022e094c00184d300d6131c071800b04ca179c0034187a8263d42003c0071eed002e03684c71eee3dc4259806d288e000c269806b098e053c074800a8223000c782406d80da21ac0c381a305aa044437c86fb0e39068e03686b90d5a0444129833281db05849c54007884603cc25980e901ba016400380ed1dee3b4c047803302c24d220c3c6b90d5a01b4088825301d250e2089c25327d104460018f1880db000c43586f90df60b649ec814f00da3c2c7d08095034e006c75480031dda3c2c37c86fb012a21ac0d381171d9a05849eb80590966133426984d11f3e3e8c7ce83b50e6101b616c867d02264f640a7800310d61be437d80dd09661334269806b00da061c78981111f82094c0d380911df2042428d8d1b06ea4efa036c00309a601ac26884b301ba4f640a782d910d6016437c86fb00da3c3404782cf04a6069c0668ef50212045c3b08ed110ca05849cb41878006134c03584cd096603749ec814f05b221ac37c86fb034603b47888fc3011e0b3c0c341a383463b8400184d300d612cc07180dd27b2053c16c886b00b21be437d846304a6069c0138109022e09942f38737000e1fd416788531eba3b9476187790a3650d2231c1a31dc2000c269806b09664f640a782d91e060b3c00541a38006134c03584cd096603749ec814f05b221ac37c86fb03463d1c0768f111f860b4404781868347000c269806b0966037416c886b0df21bec0d181a7004e0a4423182cf05a23cda231d3d9029e0b6400541a38006134c03584b327b2053c16c8f0105a2002a089d3d9029e0b64001886b0df21bec0898f0b1f4202540d3801b1d52000c7768f0b0df21bec04a886b034e045c766816127ae068c02c84b3099a134c2688f9f1f46118c7ce471d812a069c00d8ea882270b649ec814f022619f20a7c00310d603bc0798eaf26b63c4a089c00309a601ac26884cd0966037408982cf011e4f6416c886b00b21be437d80cd0ec221943bb814f0e3a3c4c0888253034e3be408481170a3650d476a414f800621ac02c86f90df63c3412981a71dea042408b814f1da11c76001886b00b21be437d800b1e223f0c12981a71dee042408b851b286a3b4a0c3c253034e3bdc084942682274f6416c800310d61c740c38ee11eb63c0c08980950eba1e0608194628ebb000c78182531dca1be437d809510d6069c08b8ec302c200cc0d18059099a134c26880ed1eba01b4231c4630e63108c28d807307fe17ae9b28746830f4eac38e82d90006037426684d309a2061c03680ed00d60b442f5471d81de03cca2f45eb812212cc16c800300b203343b088650fe6002c78981110e62094c9d08ef880db000c43586f90df63c340368f56830f000c43586f90df63c040368f3681db000c43586f90df63c447ac806da73a069a035c1d303ae3bec1298f1480171cc4003c05901221cfc39b400390d6000c07680f3000e002c9e18f7701264d4417284c726aa4d5a005d361000f001c7c380071f4e061c1a0886b0016000c07980071f9e03b403586fb0df225dca3184c51fa62eec001800b0df21bec0368d0309ce17aa035c00700d63e9a327c85f06f31f8c3f0839080d71bec37c800b030e0d045dd80070df2002c37d80030d721ab40358aa71f3606260b88332830f001c7c3800301de5174003c00301e603b4005886b0df21bec00384c72756061c9e18f6501260d044ba80eb05c63cec0c48f6d1776000c00586f90df601b41358d0308863e020c4c007098e4eac001886b0df61be400580f3030e3d941a081891775063e9b887f08313000c079936700161be437d806b154e3d8c0b883791a35001e00180f301de)))) (q (q (ReplayFast.packedGroup 6 0x3ca61b18f288fef018c3fb4f37820613d2798c5a304253cae15b83309e530bfc97d437f86fe03aa78fc1eb1e3d3c8e1d783fe92eb079c0318974864f057401492f486470c9c19186c09e3f0b9496a4f15899e4bd2789c02702893c3617c83429e1712040504f058056093a780c4c325e93bfe2ec8eae8e7305449778738866303dc1984efb903e154a77cd38f1d293bde9dc88769deb0ee497a4eef8fce11dc1ec4eed85ca19fa774c50f026d3b960a8940903193b8e1dc84149dc300741244edd8e9601d2769c4d11da30ee42074ecd8e8e4ddc02e4ec7808e4dd2761c3af08013b0626184149d6b128405c42c389a203aa15fc2c30e2e0afa758c6630ff13abe1dc843f07e90aee02680f705763aa60e380b49d4f009c0a34ea38ee63a525e5c3b907e92a2e3f0838c877f0efc1de86c0910f1d1438f488381fa22060ba804526e921fe08a815c90f70a4c421433189f21fcc27a432986521acc1984507802e4b2a0a7c08b029d1416282850690f30f049764875811e2a2a439c0f3289921b625e93a090cb022c5e5485d8d9a4b62429c61925f9213637d930488c7019c2314847811650b2421c0510491172e21b92f680eb016403a407180b201c203bc05900ed01ce02c807280f3016403c45c98d8e172212bc6c70b95062e046818a80bb017412b40a38116028a052c08b01490636046818c832302340c8440380be100a200c05f0801027e045809e87ff017c1ff440780be101a202c05f0809096e02e825a84bb017412e425980ba09620abc05b02ad054602d815082a7016c0a9415580b60552232c09108c9028604580a0861b1b2c186430b8d960c2a187c6cb061d1446364851086131b2c18446e78d8a1b9a2e6c6c70b99171636385c48b8f1b1c2e3400780c6001a41bc86d10851e8643687a0906321b441b47f990f621e23d8c87b0f611e2643d87888e6b219439a476d90ca1db2397c8730e5d1f8e43987f88fc31f8c3f047cd8fc61f323e1c7e30f851ede3f187b68f4b1f8c3d247918fc61e4240fc831103d203e418880e900720c4401478f90621e3a422c85d109920fe42e884490032174400483990ba20e2350c8870d4120b644388469057221c41f47d58faa20b240bc7d5102d202e3ea880a8fdb1f543f6479790561e5a414c8531051205642988148e6721d439947e790ea1f9a3cac8750f291bf644186fc90fb220437e487990f21bf2430c87f0df91cee43e86fc8d432184350400d8e76003239cc73900191cd639a800c8e671ccc006472f8e5e003274ac10f00b64dea749c05125b53a3e07a804326e93a2e36593e09d0f01849e74e85812e4c2a740c09726191bde36686f69cfb1b349664e798d9a4b3a73ac067254939be08092a29cd3041495e446d813211b205ec093017902e604980b88bbf1b3c2ef446f813211ba239c09908e5099603282648523025c1484289812e0a22145c09705150a3604b828c9ccb025c948428f812e0a3a1abc6fb06ad1bbe36686ee8acf1be42b345698df215a22b5c6f90ad5159637c8564881f019c207408180c20202043c061010d02de04980b6816b024c05a40bb812602ea0aec06302b9177636785dc8bcb1b3c2f245e18d9e17822f1c6cf0bc5020e03080828de31b3437846f58d9a1bd2379c6cd0de50d7637d835c86b31bec1ac43558df60d520d0c0950341067e04a819e834b02540d2456d8df215b2208c0670821104e03384129cc311743bf4187812e061a72fc3c125bd397602392b89cb704049604d2b80063a3a68dc0031d15342e0018e869a07000c7424c9180063a02614c0031cdd2a9e0018e6892f3000c732497780063a4a4bac2e527292456337871a91cb018c02193ce910b1efc3dac85d0f691fce25085a68fa719cc16047d18ce6129a3e7c04301ea01849c147c58382012c0a4441580ce10523d5c1df0b291ea608284f48eff4d840364253808e4c02003c045000d069e439877e80db01b40d386b90d5a094c19641a78f5201b404a86f90df607640d3801b00264cd438e47a980da094c35c86ad065a0e8c4424785858e1dde07c82f28d4b00a41fb41878df63242088c0031cf101fe11f928c80db01b43d48f0480db04440368f65000639f407e8ee100ca1c1438087c511ca0b1c021807f02f63e22088c06d00ca1ae43568975030e1a94088832c8d4b03f438186a50d5a1bfc0bd808700fe4b74108820d067a077c377844f0b55061e3d48f8712ea01b403280fd0dfe1ea438283ab02f601fc99f8043008a005404384170e023b849fa82c1071224541a08187039e4e1c171873104ca1ddc2f3831b279a505c3e787d30fa2219441588530fe61e143d58eb11ee2073ca1484bd0a9e1004a1f49758f521c7248ac06d1dc23d443d4c06d1dc2019438286b90d5a1c0408187a90f8a23941638043279e01fc0bd832c91cb040c435c2d505dd1ea608182d50f520bca3e2d3f50f891fde0ed80ea8fdf00ac1fb47c580ca1ae43568047279e0cb23d4c003074639e23cdc221049d1de6110824c8eef1bec02f88e512f2245411e8f288e631344a08406d8e6201b4782476f812e4a4a398c06d0e623d923b2c04925511d8e16f86808ec3018402380828e6301b43988f868aa3154494a475f899e185a3aec0970e0a1c0437d936d05191cc6380870500da1cc404b82df0df60a3414882230592) (q (ReplayFast.packedGroup 6 0x1cac97c4ec188ae3b0422d548f808a0212a46c5b10b89522e0ee9320a907196c2bf94830d361a5ca44c651290f4d2c38f5485a6a20b9433c54838afe196c4f0947ea903215c34651598b6a45629d0c6630b624e84328547f8afe154aa3ec5b30ca151ee1b4867301660b12a3cc3e307d600b2352c0130d49514e3659452a8ef20c442c5475947a189448854738dbe51c639486f0a2b318f42ee5091813202542b98568a11b456484884792119456623d847d22b151be26f939aa8db08240a0546ba4f61c82a34c1290a21519e2bc84aca8bf024c04b82c5057e19c4a18545d90721efaa2dc1290395515e9888e8a836306c437e50c1852a4302a29d2e11d15255643487bb1d15240e4aa823b0482240a4aac8e3047a2552a28cbb5289551362d885c6a89718dc37354498c32177aa23c4610ca1511631785c6a8871f0c40854418c5e2442a1fcfb1058d50ee42287ca90b7216c430543990c220e42e25437908a194aa1ac2c501b6033c1794fb789763edaa18c0110046093aa17d2dd0ca550b643094298e861a22a13c62b0b8d509627c84aca8470be498c4aaf8afe1552423c03100e62abc423542181b6033c177541f8e862182a0dc2db04520992a0bc2d52819504e02780b8a673198499c43438cc209d443b93b90685504611782310d8150361108264a8174e5c1b480b6a807034c27b4f5587723d52a00c10f04fd45e68be847d22f14fee07991b6a7f3078c1a9819ea7e71b6439053ed82064fa60ee80eaa7c30e8c17653d782064f560ef80eaa79f134420953cd85a60bba9e5c0fd1d8d4f16331884ea78714042aa42578b62095a9dfd32101d6025497d508188f611e484053bd8d0e4ede3a1886ea1cf059c0b290e6a73f337c2aa539d80624d6e23d80a083170734087818a9dd300fc7745321812e0b74075476b8862143c039876b026d4bde25084f6a5bf167c0e48212a5ab1ccc3a4427f80b609fa966c10b03564b2e0e6818b28120542959c05500593c5e10e82950f8d3a5e2dd8a3b8dc61b0251bc5e30cde19c405e4a1981d2035c13280150105282632989f986da09c41aa49e1903e223c40e88450ca2271e34a871e86a30e1c1a88f3a85eb03e405c42ed85ea035417649a384ea480a4bec37b05fe0d52469c8d3176e18bc67748d38c6e18ac5d8484f8b5e171a415c82b10650526394871a828705240098142868f25f4427878f01160d1c469808d25a925f6048808f27390d1e1a38a09011a02440478a37270e213c40f92cc92b3190437086ee8693198c43b4347a6b628ec2b983490d9a1be44f0871b068e25644be4347a6b628ec39489a30e4e2864046808f06e60d1c3e6889127c627e24acd35b147615cc1a486cd0df2278438d87271432271c78b808d0116066474b8091011e4b7c9cf8860925b21149c34349811a023c1b48363125a25644be82f906921f2c3da866725ed271e2b986f926b628ec366808d011e278438d8729138e268c0e5819912fa46661b99321068d278632c8091011e28dc9c3884513c2460e3648860938f4d6c51d8091011e1c9c50c9183125a02cc4e3866525661ffc416939ca307022c0478667053a1edc9654f17811a024404781bd146e196c9c3884f108a200c95989c72306119c33b8f1710c1460e8c1919905be19e29d6c4d30cfd4eae07d84f683631e440d853a18b8a20c4425539f908a4e769c38a3687f31b2c43043ef87de005c1fc539b90c21d0c346539990a21edc93a539781f602e29c6c3bb07e14e2632e92b68ab7160c2ad53878cb619529c1c373068d4e06332873aa6ff1994959537b8332072a9b6c66126d721dc4168654a6d31cac2d5536790c2211432b53618d76177c2ee8055077a0fc29adc9e10a4227e23e4c7c926224faa9abc36d06ad4d562b99346a69320b43ff53478332159a9a2c5b900594d0e2bf8556a67f0b741c353358fce201a986c4db0cca121a985c5b90b6e00b2982c6af0bc54c061b0871aa5fb08040f880eaa5ef022c0478369053a24b2976c13303614b7e32d8a36a5bb211443052d986da0e3296ac1b112b204cc4f052cf90ee0be49dc8348a59b4a8c4f052cb8dfa1b244f052c185f20d2295ec22305154ace048808b25654ade048808f25494ace26d8486a553023404581aea54b16c432b52a38a021562949c8010f194a460499452a43b004c1244fd38ae215aa7e7c04f016d3f26238847507764b0a7e3c051049d3cc60828f309f871d543f84fc181e603bc8624fb7876a10a420085eb00e9068e0ef810503453ece02d851b10da4bc40ab4fb18d9e093a7d7c427086248727d5c043016d3e9e16c84c70cf53e8e0f0811d033d3e8633984ae9f3f39e437b82129f3b03fc7c9c049256d3e263608227005a16dc1284f8783a64f027c0c11703b206d40cf4f7b81e200ec24080a29eef03a427a4f71809605127b6c1dd04293da608382ee9ecb00d403a4f638a9a163a302c4c50b2917fe0148119023610542ff86050d813d7e0ee820c9ebb5034106431f862a0c7c1e2c3c507861b027adc3bf07e13ad60e48eb507430ea41d0871a9d6b071c2d382f305ea03a405984f685730ae475a4f5983b60572766c21b1d9a50627abc10705e53d5621f840e9ea7018c0f380ea9ea3168c10a4f4d80a23a9c4214f4b873a1c6a7a4c031085a12047a3c0731e872abc0504f3b870e) (ReplayFast.packedGroup 6 0x3c0e181c5073a3a3403380610b42412c21892308b43109c20d9048873b070c20b801f001e0e742ba857707e2006c007814700ce01842d08ff10862446a2d0c42708363fba1cec1c50386105c07180d109e615e48b1839d0676085a1cec41729de495c4e941c5838647b47f2839d01be03440e28177041d0e7600d800f0aee4b6a0e1c5a1073a070c8f68fe5124a41ac8ad857b082e144c7fa817722c541ae033806110a615ec0319067200a41ac2cd851513da3fd62d586ed02ee27fc2a188ac924b019c213952e83873fd4213839d00ce018c8a385a1073a3fd4a65841701c6034403391071f5e070c21d8515244a249427a54cb9fea0e7421394caa4f3145447d4ff5873a018481b85a11fea0e74a92806700c240f4068841701c613d40e180610a26106c81d892589ae018400e904329d6542c24f82c9124a49e438e871aa4f3186437689ff24f244469db85849feb0e740308fe8873b105c07180e101a2019c030951f073a3f947fa8ff11cc6106c7f78f5729d6444427c4ff5873a109c7fa5111a5f20bba7facfe501c2019c88883a31ead3f960338fe5084e545a7f2c06700c23fd47f8439d9fca537c8f6839d292d537e38987172a3e03841d08f569fcb547c20b80e301a2019c0308fe523da54148258e7708364124a6f84f8aa0b47b4a8f841701c6034403384f9084e3e34218923129bf53ac2d351ed80ce54a48e4c427086e48ea8adc06700c2109c429842120e93f960bb94de9a57146c4f645a19a56109c2d04895a8ba17322d0cfe51a56019c031801d0b4244948f68431086e495491d915b2a1605948e4817711294e8e16693a285630ac442145a1aa0a3f9469585a30b4153ae07180d12a4153a61338ecca4af14ac28f89e48b431684001841701c60344033923d1f6a10c421b925724c653a40e195228b430384033872b084e54c42d094eaaa63019ca4b952f886e4882695cd2b2a5254bc030806701c24ad481e552faa521084030952d81c24ad482041c382ee006c00781c3027d54ae00f800f0aea0fc2a94c06700c2412c210904e9a573f94a8285a31a55549e20d903caa4b019c0309045084a40f282fc0612a3e1c72818cfdb203a0a548185043803e003c36783f49a57105c070806700c241448348421083641cc82f94e91a561cac7ab9042a9d3007c0078e8d89360fc2695c06100ce41a420d905f084241cca748d2b1d1a105c07180df01a205dc456854313fe0cdc10681c32a471c6ca90c49d09e9547e0718061003e5184685ce611a153f8e837847d1fc554760cc951b85fe0d5aa8cc01f001e0fd433783f0aa0b54141a88a230a6e275aa78c699061547b6033806529e247b2892c437087649927f2cfe500ce01847f891252a2f10dc891512580ce3f9489285a32a2b105ca634fe5884e3f927fac4211fe53f960308ff500c63f94a8284210a2e3fcc2d189ecaa271b8c30b55058b325412a88c5b10cba171aa87c5b50bbd543632586490b6a178aa85c5d91f8d18563dd830e8c2318543578610aa0b0d44a8255098bb25322a83c6d30e3d22561338894aa0b14f429289feaa0719cc05984b0aa030ed42325401839a5002a7fc7bb061153f611f8e8aa9f7090433585cca9f34c7c9f554f7806e01cca72c3d928e31f9c3a44fc39f8602828a5c6e1066e51c24edc6710e350d46a7293232296135c033806106a2458ca7c845913b61864a7b43518dc2038406f806500c60ce4194832f042e0e1c1a78350a9f3226c4a68529128d276e26b806700c211643208a1513b614744f954f7847e135c033806108a60f2c97354f58fb20e42a79c06700ca4752a78c06700ca01842108437205953bea7789b30a3e27b2a77c51d0a6226baa72c8ff11ea147447d54e1a8ba0c228a5d4e12295491e0b390ec9ff73ff40b18fe89fcf019403180611fce3fec0b390de9fcf0194030816502c63f9a8b1d163248e27b429f89aea48f14a429689b2a2c722bc45185251159452e03194e522c6491c8a554ed8fce0f5a8a5c06301c23d5c8a55247866e491aa72d4e529d2491c0b294ed067622bc28e88a8a9db019ca72851724c6019c07094eb9eae488aa74c06700c60184805851720d153969238337248e5394a73c0df01a2057c10a54e5867222b2923d4e1248d538e28b89aea48f491c37080e10de61ca47ab920ea9c3038c06f8594a9bf006c0078144a9bb08541b3820ea9b719f430a54d98716535e3f08890a92f038406882f2a92b5254a4b54d58ae61c6a886d10d1fd209ac87954d384ce46b2a68c6710bc9533e0338065299b16d430954cb80ce4822a64c00f003a093aa63c0e301a213e2a1fc713287d531617f94c386c20d5aa60c3af08360ffaa5fc4010196096276ec4e11dba2022a5ec04301ea0202a5dc4b508f211941eb87e90ff952e6268840ea96f17f4a0654b5892a52ce1dd846ca96304340d5818c8abf157c99854af816a02e494ec363253906462a78190a95b07340878156a95703dc0db80b4a9530f2436054a782d20572a52c2cd04b9528e02983f6a94303d4041549f88ba15a2a4ec861108a1942a4dc845103925f61af897ca9335264a4d8a5502622d8aa4dc12d02662bb2a4cca99166e04bc6625497912622a4099889aa92b524c45d81311185524e097812d1285206643488350b8906be40c81aea9231bec1af871aa5f3))) (q (ReplayFast.packedGroup 6 0x3c2a95bc1df25bd49f616b93eca4f3043c965455b8a06156a7a4c0f11e9121b602f886c90cb00c443252578d8a49f291ec6f70b1940fe2b9903e9af712d46bd4b1b83ca2c6a1d3c1e5074d48c62bc9502a4470b6495a522183b6529a12bc65d04ad3cc632d947c9e33186c9e24f1183be3cc215cc0fb0571118e07f84629e0702340488f11011e3c0ca2a8f18834b1be437d81a500524d64073847503c601b22afc1e50abd485602194a09ccb0b6c73249299252475405c51ed88e211bc01583c7268e0a3a8eac015002e4726145918b81d211ba8adc69b0ab140fe0cc8568938b06642b386bf25f524c6046808f258124a606a80d7051600ac23748e189a60b7c07548dda36a099c81f480191c2271446e86cb0cb20244045892922b62184400848907aa278a494c9c50d9619644948930a2c702444fe92771415456e3388a2c938b024404793870cb21b2c96e49298116023c479492190c2200424348dd8d961964045808f11ba19c433788f31241237646e86cb0cb2022c04789c50ce624a4479d2870539237632c915b11ba19cc4e592b70b62212c418895311e5456e32c808f0116090414f87b70d961bf246ec65912624adc2d8884b1062254c46e495d85fe0caa4a9c23f288923864ae88e112a6244c32c80910116023c14e87af105a4e1a4a9c6590ce2254c4ae92b70c5e21248a8c8570d0d451e30f823d0cd6213a892c50f0271446e0138013049d3aa607b8ea8a1871af430950578d7e0cba821c74700e540ce02393c688070ebc201502d899a1d8a10fc21f2949408e0288146a00b0f5412b4ff58cb619943318de69fe3199c6304fa98c5a3ea21bac58306e93fbe31686230c6a39527d5c6e30b6a1832429cfab10a53f9607f82f29fbf4bec151884c8b973eac2e590749f57109c8924bd59f5236e431b8bd49f5318e431a8c089b7b186c316862b1b7936d66dc86211b693e1ea3b86868abf04942af4f4b84360b4402e4ee181ea3eaa766c6c1077e3a162de802c9af70ec423c8464966f17d4a5c4b2184523a1215bc2b723a92c6e26585610b252c6658c8b1b164e08fc5964b1b847608f459b4b1996322c841208b1a8cf319e46ab85211af519e628e85271abd19de33b80e90cf13a3616a826493db013c05a49d78856120401d80f1096e0ebc4eb94c10fe24e943f3880907ae14d427049d78856120401d80f10a4614a41eb933509c1231e29185290a5e382a457c049089a020243ac20f25f2083240cc087010a035c00b92f48ef719a42e244f38daa16bc40c86e686970d2c4eb852713a50d2e299852113d9085e457851d1159070e10b81c3084e018c0308aa7082e108420d900920060d2c7fe449b836e02da1d3c5610341097612485e28387085c2138217084201840e1952d04b9070e0e18163042e145c456951503fa231c28b89470266274a1d2c6b10d7e0cca12ec1c304ba058c10b806300c2109c7ff425da3da105c07180d109f2097410b81c30252018c03085a302fa414428988ac869753ac82180e301c203447ab84f509f20bbc24d92f88663122c27a42bb83aa146c0a8425d884e085e10b81c300c6019c15d915102c201840948417239205f4a6385a304ba48f215dc2170386105c07180d100ce018c00f800f074a0e9c0b39147086e10ec9109225066213cc1f985a30bb2488c15d92788663019c0308d030662430c077806523aa11dc1a58749283254248d9434b81de019c03291d500661d540509509035206ac15d91b323160d2c766473d89160fc2198d04301c603440078331093e502a1d3c217074a019c7d743a58746525a1cfc1c70e350e762198fa8869b198c37e434b80ce006c16882cd242a4fe48fa42bb80ce53cc15bc26723650ab60078ee084bb1454456421780ce01840e1904b055a01840338063200a105c06f80d1003e003c0b189d30a62143c29b905907e20aec10b85750426083c19d8a22842f546403080671d06340c12e871b074e085c39389fe84bb01840338063200a042c032902d01c6038406f801b073e3fbc0a8877b0e7a0adc809819f06960d3482b903305a2087c12e85e70d0241b215bc06100ce018c802810b02a21dd43aa801f001e0fc423b80d1073a3f7c05a82b720790e7601c92cd0356029419f829306d50aee4e9806700c2143c82c8417003e003c1f885792a32019c0308e831a060e9481e42ad838601840338063200a042c8258e831a06105c06f80d1003e006c0078e8d1e96419c0b185150a3e10ac83490590b4a3f9438b8ff120ae3e1c3ba934f1fea0ab4809839d033e15841b094af25a60fc2156c06100ce018c802810b00ca40b47c38775269e3fd49d782d101a2003c8358fdf057602d41569023052640cc10d8874a0d700e40d581369feb01840338063200a042c0d481c7026e00e47ef4ff1873e018403380e101be0d2c80983870e2e01840338063200a042c7418d0301a2003c19f8361295e3f7c01c81ab031604dc3c1c76d0f050d2e06f801b06953fbe030806700c6401406f801b03a6073482b9013069706e41a5819e9fcb54ac03380611d06340ca8c871a9e973a34030806700c640142d1851520d13a36030806700c6401428a85250a560d445114925a76e1a123eac5b50bb916862c387d50ef90e96a4b83a51e950e7606f801b26620d8c0d041c58f860c3a0e1c417003e) (q (ReplayFast.packedGroup 6 0x1bec01683051d9958e663f86cb190e475472b55b992fa0decadc56378b022dc2b1acc7f18f6392c120862b2c671b4c9464dbb8c3218d431085dd0b6a36ea77dcefb1c4958c61dd847298a719943338c52ac4f15fca9f4efb8a0621f42c18efa98ff199c3318c7ea9ff52a4b13528d8b0a4a34434869d29fd58be40f866910f958b61b69600ac574f8c70e56298d961e4437e56278a4e14f46d2557f8afe55fab12c33312ba0ce40ae4b9d848208fc5ce56238dc616f43605621848208fc5d1561f8a0638c2b0ec5830afe389ab0dcb2106a958660bf9314ac271aec3589612ac2f4bec1ab82dd05152e8611f8ba0ac2b09045cd561384c2185ab08c36d06b1583e11d8bfcac1b0bfc1c18354ac17149c6fb560982fe4d5ab03d47d26964fcab02c6cd0df60bfc37086c0aa4b549414556038d961fe2b00c7410dcd57fe11f8f20abfb49dc6fc55fb85fe0d72afcc5031bf157de93b8cbeabeb51f49a5953eabe7140427f8e1eabe3090411f8b92a65b15e499655ef8d921fe2af6d2e3291955163648c752a8a31ea5c2c6c91bc655146ee4b7b8d9238fcaa28e4a965f1b245c08b7b165e2e14429866b252d54962dc9524abd7391c2998e38abcb1f0caf255e98d9214ccaa5529d8df64a72af3c23d2519579634c8308abc714cc63d55e182fe0d62aefc2412b1d577607b80b4abb71a8c353860cabb308ec5f2483b826620ec12b55d784e225f2aeac2ff12fa0dec370833716420caaae9c65d0cc2307aae8c5811bed4d162f285df07da4d12ae7c23f172d5736ab48e04ab97517418755c98b024ed2ae3c3630ae256842338199138a159c35d86bf109a0d5c2f182dd07da0a2c054801d2915571635e884cab870bfcae0c6e3065d56fe29085371b3d56f6072820caac733a49f18cd6815302a4ab181caa97352e472955bb8a3a31b2adccb2112b956de04d81b2ab6b27e439054a98d961fe443485850c321142244c3d50cbe1b2443e873b27da200c4188489052a40124e2c57306c627128f6c3c72951475612081c5838a1bf28e4c861108a51f2628c5210a66388260ac65d18a124a6330865f182908be8e491d512522c848f68363033211ac9748567039608bc3588145244205dc19755b3899a03aaad8c35f05fe0dec1ab4de79bce19ac3348c529bcf31fc3368de698a3198432f8c50a393009c01491c8ab5f027443e8803091156b602680b69b83149c6e0483b907620f43e1880f2b4b569418655ab8a42333aad4c51d1ba9569e09992e190fa4b84185880f2b4b1a7c28855a38cbe19746f455a18a1606742b3484f847e213aacfc51d1c555676260846eab374fe428855998df60bfc74b55978782132423755958cbe4a82ac9c45100921162ac8c2ff070a0d52ac7c5b10cba563697185c6a93b16c432e949cab170f1c09292e908e94c0637d9300ab13130427c55878b06154aac2c6db0b064ed2ac1c475098212c2ac0c02908e955fe2c08e1a82930d940a4557d909620c4a46557b8d8a1b1c67749bb838626ea4c5c1c3131526e60e189b893f716044fd550daa1a1792abcc6c50d96257aabbc2d3052155d60138029052203a423a555781ca039caab557383c60e1aab8c88f2a7d4b060bf92c0aadf00a400b8144a8a34e1c5f19451109555b626f86390d0913ae27580eaaabf007caaf556b8d9a1c9c38d55698a4e37ca952c65d2549559e19e8f20aacb07b4075556383f20512ab0d2a3025205fc0e5555f81c611d2aaec3c908e9508e3659422a2b7133416f95568d27456c34886930cae526c2ac515b90ee4d9c98b915aaab74a5c95155598462088c2ef5557852200ac23a553d998254f466455558c4254fca77d4ef1115554e2908e24a63b4c743905503908a0db4a81555187ce4562aa7c1e1023a0682aa6c10509f1552eaa28e46a9e31fe439d8869262253c437355378c7616d4a9b55498b063892aa3c5af0c36198ca1c47d58c761f52aa2d29710a5550e4249480aa83137c3424cdf8afe214c66f953f8db21c7aa9ed483198554ee2d88952aa730e1419655378dbe1832889c133222554d6988830eaa6715fc2c08deea4cf14d49335531a4ee37daa97c5270a7a363a429c50128fd172e42985ca949704cc0988a4a80ff18c403f552d802e093aa95c01d01c20a420a4c6cd029154a60728214845b4b041168e8a87fb0ff42f655258446178aa91c6170c1e18fc97a552181c200b2a8fc4e90b55546631f860eaa2f015425855158a6214746d2550b87d212c2a84d3e319a954169c388452a07223439054f387da091c2f154ef976a1612a75c6c50d92332aa6fc1d901d5532e1f684b0a98f18aca5dc7f910d21612a5cc51d1c6552be0e1893ea5bb4e1c32d92dca94f14cc28e89fea94b0b4c17954a18d8e4fb2a2ac5310a3a32a2114c22905b60a42a22c117028d50fe29885330a3a369a933c5310a3a2b2a678ccb119e2335426f9266a833149c573540b83b2084a9f6c65d27d94fe634f830aa7db16c49b341b18d9204cc0d853c78cc6395a9e2c65b0cc628aa9a3c5330a3a335a99ac5310a6632ca97bc6630cb633b276ec0f31db9449601f912489e7187427952df8e1e50fa96dc6d90bd94b361d894baa18343048d74fb383aa3eca2ffc4d10bfd254e3318952a00b1974802506b821a41aa0c8c1d103214b2e07d92f693c3196c4f04f0b81e2) (ReplayFast.packedGroup 6 0x59362948ca8ac97149454a56498b0215fc6664b8588c22e12b23c3632c3207741ab56458cda32eab21c35706b2025cb1b5641812a025c1ac563f819e036410a563b86c658dc0169639832a585ab1bc305060e00b2b1ac0950126072ab12c5b904654c663659318ac33072c07b8214ab07560c257561181f613e26bcc38b1af157ae169828aabd3314c9508d78abc721dc98b9280abc30eec23755d188c24752ae2c6cf0df60c142dc86c0ab771184a4155af8b02569e36d871ea7f34fe42aa55878b6628249f955718cb6199c63a55618cb65902aa8d5510cbe198462a5551990e19b46f6554b84e25782aa2c63b0de9314e32d8c52aa6316046b0551b82fe0d5aa8ad4d90e41531e11d8308a977118494788030ca209c41b6869b06b205fc940546b8bba57142f253bda77a16129abd27b2a7d2d66309860f124b134497a492181ca07ac98a41b383661174b1e892118b2520c62d492183664d5c490866106c61b2c22e91d525fe198422e86e116b237fca9995f4924306cc9ab866106c61b2c22e91d51c0651ac2da89251b2218f4a3f89210056005c1dd82490bc151fe3379550924b137c31a89250b0951ae6ff862129755146367866f25394d5e33083630d961174a28935725fe1b84a358e0716b316d431d8b58a8d7198422e960728b70db459154519bf6026422e84711b8a03a44308877108a49ec98b865110061a6c1b6961925014d5e70583630d9e1bec33785790e361cb4369897d04e25142972c6190d0d475643b931710c221142bf934328fe05fc34d86970cae4ed477dc2712c212e16281858313c2154a5bdc22704912d66a9b806b0c252cbe281958696471b8417f83632c49200e32886950e4106ce24981b316b22decadd81b309262d645bd88032baa2c8c09985332c712c8e2998b8c900706cc2498b5916f631fcacf8241165e200c12086cb10c21ed493a827116461b2c17f964306b92c8e365873b0a6620c443e878f02fe158ca5c8b852c0a16b44a98b22970b04cc0d64b2f8d9611745978b81826607125bdcc7f0d9631ec5c08e4b026647525accc7f0d96383c5ac95d5298e385a5acc6cb0dfa0de46ae430d8d961cec43093110f6a0c3414f809b28b5124e0d9849316b24b9449083c726aa06cc63f845d1df62dec1ea8b84a5cb15e41b192e503322714ad084670ace1afc1ab961705ba005400e80a9070a4efa972c45d036631fc2498b590d9621dc98b88532bd636ecaea8d729df706cc63f845d2a8a11743658b7b10ee090498b92e510a618bc5fc4e4f8d7e4d5c9f14b5998fe1b2c6308e0f0482393c2b989c516b208ba727c45d2a6238025acc57918c20d8c0cc89c50ace37dc13886bf06ae0db49f188890f6249d2249c1b318fe392cb1a8e53092624841e383c92c09124e63d82410d9611742498efb1c71124e2bc83630332121c2b38e251c9e1afc36d8f1906ae20cc1b6946a890f1b7c2bc8199138a11a423385671642513c35d95228367124c24383cb0d9611745ac8c53036631ec5c095af1bc52d66249848707960f9c5ac95150d963fc46cc94ff89be50b2a54c8570d112d663658e0918f62e0433395a68927121c1dd89210cde0f9cae3849316b23fc43338531188d2d661dd8475099a4bfc1f38b5907ce1b2c22e8877262e214c2988daa9b771b2c66fc7f929e92d666cc853d2bd1124e24383bb12421b2c249492188e615cc11789c4892731ec3338e0906c60f2c22e866f09261254ae38e390a021cec43b880d262e558428848038a3a35a2243ccdf0d96117424388030367248462986cb0ff2215c43e878f16b204cc28e81b29a4f0db4a8d41b3836631b404e8dd296b32d645c4c4db0d1124866298c611b962d9c26d809d1241200e24388031fe2199cadd4803890e337c69385711b76200c36587f910ae21f43c7887724f619bca5c87d5171214745b881b3013612c47c4c4d70d112e260998b892c6e54fa401c66f0d96385c3ea88771c2649ecae8953e890f349c66f86cb013211747048c7b1702199c43e88031f12565c6f1809d090e135c26c8db12952394c32084509f131b2c63d86670ff2215c2b895a12aa6394c3378c7b0cce287436786fb0d121a1c26b861905fe1b8425885dd0bca013435d8f889a4f337caa5847108e6314c06b84cd0052005c05a81472ae2349c23884c118a64bfca7f55719c1231ec5c08de302660274843554b88ba19bcb1d954b1fe2578c3338c75190e15fc42987d5103e55c464155e39fe2199caf1554b8cde58ec22e8dbb0d965914b1f954aac8b58fc70b564386da4a82a98c877262e54c266fccdf2c7b15cc4e2822f0cde571a66fd63b2c7a337c2388c53099a349aaf4c6cb0e8a57a2693d2ff08ba1b2c43b927b2bd2552ca9b8d26abd3385ca9b962699bf58ec1b186cf0df619bc2bc871b2bd23fc466f87292c83199c6434cdf8e5a1f5422e866718ea337c641562586ae0d540c9819516425892af4c45d2c821ca4af48e16ac831174396963f8faa349e365887724f64c5cb1388531c86349ca9f56279c02589c709563dac7658f4b1f847108e603a4015828b12f958fe6dd85331fe136ee365866f297618846dd85332aa2384ab1ed63b25fe58fc2bc847118a658f2b1fc3632c761b9497f86cf0df61cb438d86590cde11c4b1ec4c129fd58ee365845d1c7231ec3338efa9d9b))))) (q (q (q (ReplayFast.packedGroup 6 0x16d4337966d0bba0f9476649fb8d960d8c4fd8c531b621fe443e817f10ae222440f962718a62abc5c48ddc93f70d8c17f96610cde59b46d583e70bba58ec4fd83509b570d8c17f866f2ce205fc3708dab1fe214c429a86f506722b526d5c7f910fa215c444881f2c4e2abc7218dab0c461a1aaa4d64f0ad554961a8858113d52fe65fc86190cb64a6e365885a97f355245fc8c4f86c60664b34857304ba0bfcb02929b2c2e142c19c8c4ea5370d8c0cc825d0c820bfc37095250e121bca5fcc25d0c825524629863b03661b2c3fc88892c4e2fe40bf929aa8d300540139656a5370d8cb34825d06c60bfcb0b9605004e00ac2864bf98ff221f442b881f155e2fe4ab68daaa5170fac2f04d278d7e142cb0b8c4f802a595a0d9c25d2baa5a2462781b30d9609741b18d270ff221dc444882d1bc657dc2bd871f0e4a1a541b6929a9bc70d8c6d8c2ff0dc2585c01595c49a4f5a24627836303661b2c12e8de30ff21bf439d88890f6e20346d88d2718f638246f18c4f06c659a43658e390a0257a4138928b053a08d404d85df0bc21c541e59469039557a6365835906da57a26d8c6190c824e6c26c8db0ad130d8c33781b32a920bfcb38554984ba5a24a2853078c32216a542c5790cde0d8ca3583e707da50949834a0585fe4bec1ab967104e20db4320863b0e4a222442486530b66388c28f8dae924f19dc8de41b384ba57540cc819502fe1b2c12e83630df606cc62787f910fa21dc42b881f105a249c50282ff0dc22a146388dd7267238dc344863b147613646d48dcf0e121bc419c8e190a462c026e7c7d507c61432542c501250215542c18dce940b37ec6e292810a0637c2493c6cb189e21f440f8e091c721404aa441b384ba06cc17f866f033259b4b4586cb0cb621dc416887d103e1cec40686fd0f6e1fe442b817f012a2814951845d25ca20bc28086e1124e58ec2ee83cb0a2204c437a8339150920be2bc8363267220bc2da8a172c755a2e2bc81992cda05fc04a86cb1c7231ec50e85012c76199c3fc86fd10fa215c3db881f0ab21174417c6670cde1a2434384d70c3212b42ef809b046a0a820d9c6cb03663fc4a0f882e940b066404a966d140a58ec33794512d1217741f38da90dc21bd419c853916015a2631d86ed05da5a1633b9212905f15e4337882e9413215c42a884924f61c7c3928695141120be344868709ae129c1f38d930c722f8a12ec25d105e5946665934719d1554626d942c84bb20bc12e95510d961fe4444885303320d8c693d5f70af6349c392563d899611baa92d2fb06ae0b74a92482f90a60974afb857b105e0db46299328905f0d8c0cc965b06b2025c4179314abef06642b9963d0ad14a6e1ac82710ca5214e429929b19c233042908ccca537214cafb8ccb04ba32f467494eb0a0233d4b28929aabef097442994eb2c8a5a142998c23196a118443e881f2bed5a1e0bf9297155d5a162998cc8ac8b56ac66154bb99ce32e461194b990fa21dc40f927b105a52ea429c25d2c8a214ca5c55fd84762feaa5cce3b1c06147470f4853abfa52e428086cb2d0a1474aa8887d103e37542308852ad0b3794b0e929aacf7321c17f835706da1c8c34c830904763032afec6cb2aa221f440f8e0b1c2e373423095fcac8b5914b3d85332d09376e38485e4989b313499c8ddaabd7088caf55685acf6149c6f7567b9bf6148470c564584ba59ec2999644ad0708d42f056818b6a1782b3fc47b0d11591617f86cb189e21f440f95530a020d8cb3e8461250205fc97d827126ce1a5434e83632c2e0054365873b176a1b9c98c861902525914b38567d8a42373a99cd3390b662822aa4d5490aa959eeb3d86cb2cf221dc93d86d30afe1c7ab3dd6790d96371443e8877103e49ec4168e0906c652eab3cd6790cda197c63056799b9619846255677a52e4f0ab22c7152ce5308e4949645184559d665a8cc12a7b3324230953cace7072c07b80b8aa4b54941458d4d802a00ac1f84d3f9a7e0f3c6a65671acd221342ef4a3b8d9e16d451d4aaf8a022aba627d6710cbe198462756719bc619b463d563b8b7216dcb1d530786c659a433785dd0bbe0f94983963aacd759acb3355419fe2330caa08ca69fe3196c7f8566f8bba17942dc8248a99715e433780af299559b62bc866f002e02bc1f69582acd714d429c8db283672c6c0d956698d7a16e4b0b5657828a591a99ad3351966595c6745335acd24cd429e8ca6acd332b429b8cc2accf2c3456b853115e509761b1825d033256fcb2d85790cde165406e80e308ce133c26995c71fa60f941f383ed0d621aec35f850b005a4bec59095590c2e1922b2dc0d91241571e2628467094d56fe33795c7207d50960498099019e0374a12425d84ba0f9ca1f48a38386228aa97c0950032590aa1fd5bf287e54bcb2d4ecdab8a58ec00d850d1d995716013850d2b895996b1b8354acbf0074119828701d53b3636795c51d9a4ba4032806701c219f430b55bfacca56fcb2f56659be2382c2958d92acc74bd43085661812a008cb0b565f9b66147c713565d81a25972b2dcdf90a4a366a12ec66f04ba514439685790cde560c04980af2cb625f2b2ec0e32abe13e4253565baa4a0384143963a84bb00ac00b85b704b959664a7894d2c75595e2928cd6acab33842938cccaca716cc32956518afa335ab27c4cb0b29) (ReplayFast.packedGroup 6 0xf2c22e94369bcf516c3924c7f8d8e33c40bf829f19be31fc36387f910ee222498b8de70aaa1a5c38f4de7ab4e3582678c29f06c61b34678430d84820c32678c2ff0dc227ea676c57f0b022bd263fc57f2a61124e2d88652853f0a7c243c57303320d8c64186b10d7e142cb0b92fb18fe0054590967306724884197429f853e15cc0cc81b306c63f4c35f85092c2e00541fa94bb090e596c2ca93ed2b8d121e1b181991fa61afcb0b80150ae6142c054835706da4bec138829f036615a422e848708ce40b427c84930cb633c467685310a3a3682678c573033215a422e94a099db581c70644939cbe124c678429f853e15cc0cc81b306c6320c35886bf0a125984b0b92fb06ae31fc00a801d16420b74b3983f7045e596c0d185950672133c197816b08a508be2b98199045e15a2641c57303320d8c9aa856b2cb6593a63fc5730332379a14fc1b3053e248632d8c7e853f0a7c1b181991fa61afc1ab836d19da1b2c0d98921190631a2490cced29763f4c9f6829f06c6066435f835725f60b741389617003a15cca70850b0152598436589212642138c23384ad013623ca490c19906c63f4c35f92fb164209c4b3086b10a121aec36585730366039c490944f0ad2548c22e849326ce1a742d9830d047630129f6c6b10e12393e19c86f299071b6cae4429f83660a7c32e8c7e853f0d8c0cc8fd30d7e0d5c97d82dd29761ac42b994e10a1602a41b682712c2e0074b308ced1c9e4c84271833908ce1bd4379903f0c3218fc384857b2b8e12b41e5809b053e1b2caf68c830db24ed214fc24129f60a7c3db883c9c9f06641b18fd30d7e4bec138966119da1b2c2b989210ad211749f6849299db06cca7f8ced198a574c36487f9111206cc0cc836319a2393c7e954ff86c606642b994bb29c206cc17f86e106725984b0b92fb06ae1bcc00e802704e20b741c292f70e1202a427180eb08ce12b404d94ff182e147460c54ff8d8e23caa70c13d015e072aa5dcbf91fa706641b18fd326aa119cb2d8594a97308f452f54778c32193aa35d4e12899193e327868ca8d351dc346543789ae12a29abc8610b6250da99cc2ed1a76356461a8ab7178601bc11e901ca00b04c455c4f1388ce15a26f3c36328d2585a6f1c0151e25373e6ad8c351786186c11e92e689d713348f6847489c7138c2754db1a9361942161c067058512162308484997703f40434c15982a379a4fdc6fb2c2e4bec01389fa950b0f1420a49fb80561434a08493f8d8e563a417c6c925c6401212ec5dd00aa09220d9c93f105e06640d9825d128657dc4fd857b150a186431d86412a82331c9ab8854940b36c46c78529159124fe417819903660d8c49f825d19ce196cafb89fb0af619bc5024c4f9b9e367c2918ace927f06cc49f851d19a924fe41781990366097462795bf0af60d4454286190c8224fa627c82f13f732ec62789fa997757dc12e857306c61ca40cc965b0b2a037407484cb262a15ac1cb86b10de532de29f8d9a98a71d0c3ee49298a7232b22c7c4d30b1d214e082821501ce13da417c1b310a6339c41781b31bc6214c0d98c531976136c0d98cc90d9250b2429c1b310a6336441781b31bc6214c62981b3198232dc364955090a720bc0d98929267259b4a35885294131a1c42b8a0910a951ae33783e70c8217742dc85b72cb14ce649481b306c6330c36494ba925320bc0d989291bc70f9cb36866f10a60d8c320946b0bba0254b1d964906a124a642981b32cea1b2449496871bc520be417885299634d3c3f84a09909249ecac3482fabaa20bc31d8619036628246738cc30cb6308e364885a94130bb433b8a091fe2329c26f8f832735282649f8531196124fe29886c91826198442d482f8366308c2bc966d0cde509499c83e5127e339c6618c1d129a336432d86c9150a58dc43b87f90dfa05fc98b882d10ae1edc951845d105d24fe611966d0cde15e41b1942526720f940d9893f1992329c66089431fe2137c2bf963714121a2249fcc2303661b2449f8cab2ae253fa49fc5310d9206cc49f8c1319622a1433096869847308c0d994b91971549698b8554a973308c0d98cb5184614c40d98ca4984706cc1b18c229b9f147c29c8af69b63149429f8ae6984711dc6118db119ce330c66c86c9297136c66e7953d08ee308c2988db11961373e6608531195536c623086c923a936ae19d8e789a4f1604a9f41b384ba57540d94bf9833215cc1b18d269713013c0e541b397f206cc4fdc19906c609742b995f70af60d44542966905fe1b84b0296172ce2142c00a87092cae59cc0bb86f083672fe46d589fb03661b2c12e8dcf17113136a3c85dc9713314c43b882d10fa207c3fc888910ae0d8c17f8db102fe54945c48c4caa4b47542bf8aaf08c254fc6e44dcfacda19bc4fd8bf90366097432d8dcf07ce59ba99cd66d0af219bcb2e963b0bb9373e1b1866f05fe59c40bf96612cda1b2c6e78877105a4ce4ad295252c755696365873b101a1bf43e186e10bbe177411a83cb2b4a04c42988acd2adb0ce437a533998b24ce46ff4dcf86c60bfcb30857f10fa0d4440f963b0aaa13f4b0249fb97f206cc12e89fb1b57097436f85b506c61b3c37d82ff2c0a36ac6d881952ada373c38486f11646143418b83c50c2555b62da96050dbe4d8438486ee9d9b2c846eec31706a936ae1b182ff2cc2)) (q (ReplayFast.packedGroup 6 0x1c9c377861916460e14490952309d2547c63081b70af6165c26584a907960f8428686c10b5a171441a883110ae0d8c36689fb02fe373c36393e72cee379a6e7d3e71b9d4efe9f693bf0a72148c6d355259ad6148c5624c578a6e150c5734a8198ae148429d8a8098af315c2978a7eaa3737dc2978af0aa131b5c4d7549fa93e54240548ca8aa13147c29c8a94a93f32ac28f8ccc9fa73f4c6535427a84e2bf428f8ad4a937526c540851f14f5526e29c85231885509e29c85231b4936666fb8af10a5a36629f6cdf915e614b46cd53bf95ae147c57f539f98c631bc2918a8c912b2254184539988b2564c9ba53678386247a9a5c27108ba195a994c20300fd4a3636b9600a3ab1b8c307503f8482573a7e9c62d1fa53a1611e944c990738cc0548e4698ff549443b4257a88601fc2bb836318ee387c36d8ce10482095c390836d06aa09c49cc8492900f3bf44034c7b8dbe31825fcc36303320d5c1c1838517f13186393882f8c7e1bba117c36318c21b4436f882f18ae08bc6fa482f8b06300438f817f111220bc97d4c618a9a01fc39386cd06c627ec0bf8c0118ae3f4c30c86ee98031b6c2c18503273e1c7a5fcc3632cc201fc0cc96170402007407584670b1240fa14fc5012bf108be30d8fd2836713b427280ea8153160c117407f80fe06cc054829f277e3932557d49b25011a5e1e58456815302a403f81b318a255a203fc2ff00fd12262dd8e84861b095c38f422f8a0621f4ac2881f06da546c2aa407f845e0c3403f8c7b048219ac05486d3251a18c4600407f861a08bc054865d0b621b4c03f8be30a422fba117c30d19ce0c3460e84890da608bc5d74489861a0a7c674430d86c602a418684890a4e1a5c2bf8c6d0da61b1c3358aae8d2f02a4244830d06c615fc34b86d30cba1b1c557c241276a1cec43e836d2622207c1ab830902fe1a7e34f8554905f09c44248492845f16c432e822e891302a414f8527268e32fa186c0a909120c3429385331bdd0c36054836303324bec138830d0d2f149c2998c56861b0904335857303321b1c1b1830d0e761a74418942689130a7cb2a80a90912149c60c448986c6066497d827106ae0db42b9866b0d8e1fe44309329111221142bd9509293e4a92118c62f17f508be31895e681530bfc054829f0366393470886c91cae320433083630ff2222411793671c8108be1b1819906ae0db49f18e2c81530bfc14f822f18fa33a41208e53288631843638363015238ec24486fd10ee15e43db9317190609c411892fa81530a7c1178c7d19d20904729944318c202a44178de48aa31bf43db8bf912f908be14f94430d8e0d8c1178697190e31dc2d891d50aa231ba34bc2ff053e510c3638c6110ee4c5c37e87c30ff2222411783630d2e33d4723857f155e05fcb3d4697853e510c630822f06c631fc34b93671bbd1a5e1b1829f18c2510c11786c710ee1fe444493170dfa1edc34b817f155e3384641827106aa0db49f18e1e9907090493a4697853e08bca21869698ff1b1cae8882f0482338234bc6c706c64bec13887f911120d5c1b693e30af2387c2bf93b50d320c34ab1423182fe31fc951422f853e510c3638363033208c41ab822f06da1fe444493e318dd08c635f8c82845f0a7c36394430dfa1edc0cc836325f609c411793ed19e908be0cc836325f6585c00a835706da0a7ca2186c718c21cec4068573015208bcb39857b025214746ea83d5276a1a5c28840a9853e510c1b196612a4606641ab92fb04e2585c00a823116420db4426857301520e149a554e184824a22a2dc7b10fb1510e335865d190d318614f8e170b62318470586c706c6510c70191d50aa237e2a21c29f06c6066470b8c610d8e21dc41682ff25f609c424953bf9c0a1484710502d8c563f4e3358f138d8e216a6bcd57d092519e633c8d6298c319ac32e8c6097f309c414d44899ca638ec63e84891bc920a629d852115ed121ea218510853f575414f81b3090e392c63c86611aee338c365945b2541121eaea829f205a121c71c8e250db6160c591836d0e4622443f08d78890f121c14f902d1c4a15cc0cc8c7b19ce09043358a1d06c63f4c36d86bf0a162fe497d835729c209c416e836d01520a6c3d7927b070a1c8c9df857b1e25033606688290b0d54c617f961b12b9513632e862f1f0e5132816d5d5205953ee36d85030b064e7c391502d853e53ec591836d2059548e1b180272c7140b632e86c7205a197436392a0a05b35b4ac28d6284af16c432e8889111a20d43d888490e86095c1508651205a1a22a1ec099287953eeaea8573033219741b18c83090e1aec35f850b17f259841ab92fb2c2e2134a70836d04e22c8405494fb2697597c233903f0af64d2aa7fc8311e3153ee64181ed17f10a7eaea829ea97708fcb0a534b89264d2c39249c7938e194a9f6c2410535154643b93170ff2222436d93e312124fb42a8543786721bc29f6c36d02fe0bdc1ab448988c2122214fc1b312420a7a9b3c57f0d921fe49b38889138d4d9e2bf87f910ee222498b882d0e4a2abc329836d2a954c8609881c49bcf2f1c678c62f0d0d31fe22e86c70dfa1edc150809b10c220e412b83cb286e50b214fcc7f053e33c40bf9321036655fc9b38cd10d96379a9b3c6db1212207c447871ea64306ccabf8e1b19b61b6c36588869bcf1d146f3502d8136) (q (ReplayFast.packedGroup 6 0x4d5ab58c0691fa73f4c90856af80c6590c08e802cad5b19a46f6531586c60d5c3558359012e4a743399314ad570a0c03f539183b202540829390ad5307640cf439f83920e7ab53c67305d94d760ee935cad4b06f40d056a3812e024c15f88dead3b075428a95dead3712fca6054e7896e145ca6054a78eea4d3c09c5339812e0b6c075513b89760ed41ff4f47886211f47a34d2b823a0e9a3b5c0330ed50e4e1cd83930e3527ae1d7841b0a1e0f5a4e9d3390fb1085eb4d88ff00c601844f5821702fa274c695852911660d4689d83509a57018c030817d13fe22b4379872929cd274e031806102fa149c2a088ac842f0d2c47f82170b0214741a889e4842f23fc4ff89d30a6a0ce410b49eb91fe27ac2c083512d3127ae00d800f028a051c47f80e301be1654b4d89d313d6529c2998d2b067215cc0328063036a415c2b354a7a94e23fa4f5c8ff13d6529e1a894a6ad371b841a5969913fd4ede1b18356a6733c248e552e3830a24228e5c2f9068927ae47f85810afe27aa89dc581115934ae2c089fe94474b8c3bd4a17a76e1b9a50ac06500c61af4357832e929b0be435048ff929a23fa4d9c06700ca018c37196610d7a0cca4a6d69d038626cc4a68a1700ce018c007801d06a2287431f8a15049e18bc11f913b1a56472a50ec5b500ce019499c4a17942e038c070867e942f5a6c0e189b3143a288cb518a170c4a0d440e189b300ce018cb528a150c8245ac695926aad4b070c4d996a3142e4d049f9836d00ca018c19b8328a683198c9a056a380ce019431f8610943b18dc50e96a18cb64ef2b4fc6370cce4ef2b4dc0d101c20bccb4d969d8696288ab4dc06700c60d449138d2b229d5a661a589e50a3a288aa8fc5752a3d3dce0598f728927197424954f38ce653caa46c65d29194ade07b92b698c315cc630565b8ce2596aabdc6cb2af5488608a9220a6a71bec9a9538b8dc21c9c7274fbd8df23ef49a892ff00d9491e02d938a9d6b03ec75a44ab84ce491a254c4ab0e2a12a201ec03d084a0ebc2e0850f07b55a5e216803700e550060469400ad2b1ef49f542e985d20b9c07556938cca1fe2b48c13327d55a3e0829394ad1b0a0c1ac532ba6564c4e98993eaa7af0b649eb568b8cb619946f6568985920b1c1738290ad0f0124042567b86e65452b3bc093013212bab3ac159065d59c617c8373263d049e35886b3024d54be1b18095012e036406d8f3b2a5d03d607a80b8acdf0dcc644552181b65482b35c6bd0d5e0cb2303c6070d8159a62808510accf07ac1c356618dc6184ab2ec1dd267d596e2dc82450bbd596608d81caaab35564148552981aa54a2b2bc1d9266159560cb813b0395593e01681952c855076a0e9600a63b0dcc98e8e8aac7709d414d51ffa37e434c14a91feac73025404b92faa18343048f955e78132579ab13c3730689586e3028568ac2b034407082ea98c3065c63055f98b2a15a2afbc2d3051157a60f0815c9e1701542ee425d80763c2a112c6bd044a097290ec0272439579e1dd802caaff55fc68285371a2555fe299957eabbf042c0a85551aaa230929a9c02b004e1be4998935301ce5756a30806caba70f1c23655d1ac3a387c2c08e3aa63f4c7c18454eb8d9653aaae7c2e104c95726267840eab8b11a42534de78ae6142c0cb8de72c7a15aa6f3c5731bce159c237819725d156fe3588b58ab4f1b8ca9e86c0ab4b00cc0395593905a194aac7c5690a1955fe29e8cfeaafb08ec74555719abe0dcc68c5569865e559609086c0aac703540698386aaa3324c13a8cf4aa9731142998c40aa7b0c04a9e4c6d80ca03846365541989231f42988c62aa7b0c0c0165533838623baa92c2e304c9548e38f87250db234d41b98d7ea4cf54cc9334cb7acd6599c65b8e0aa8ab515465f8525194d546e0599466a9df1afc19552cf8d964b3a933cdf10b0637ea676cced1602160c57b4a05a4ce2812a69d1d329a640daa4fc0530289526e5d485211755509e0f48328a7db15dcab541198232046c36053e781ae039c10a53398c761b7c30941f983f25592816c1dd070d3f4e8e9826b206d3dce2bc8fa09bcf15cc2b24dcf86720caa4aac9550b0936661a0918c9b0f0dcc9f94a8b89b22a2a641cf73273531b603180df070e0ca2630c50b0acd2e961b98ba49647185442b4a8b8cca4e6a4fdc4df09b6361a2e2d4ef2a0d0dfe1be837e861b171418685390a3e2ae22e2cd551a7614b455b43e18b8a148429d8af4861b2acc2918d3c845f142423740a9a652248454582ff0d8e01fc1b1822f01520f8464181fd17f102a663a80a918d908be03f822f205a07f45404257899e1162117c92115160bfc3638363061a08bc12b80a918dd08be54582ff00fe15dc1b186cd0e4e1b8459186ef0de627ec1b683850c320ce40bf822f293613a4a8f81b70af6165c26584a907965234419883d262e1f849e1838d187108be1178c58861b24841f0830c97f3546c290853b15f92a2e17f8bf88b8b2ba42978dee861b0bfc363836317f2320c17f807f17f21b1c2bb8257061a1bf43f081fd07225492186cccb1bf2090436d858306190f8649082ff00fe1c9c3708b230dde1bcc5fc836d0c320ce41f085c5284e36622e2c6c706c61714aef949e8b8b16c41258fd3048208042e38087107a2a2c99c43e186c60bfc03f85770df62fe436686e113f6) (ReplayFast.packedGroup 6 0x179cb9b80992e6a18cc838851b11fa18bc4fa4633812a41e448590168adb18cc04c80950c321ff449e85690ada1c2c35886bb0c260c5c378896b9406289c28e89e8927b24f43fec099012a18642b7856b0d621aecb9a860c87e718cc06e80d90132025430c83f32e7216542b7856b0d621aecb7d860c87e70fcc31980dd01b61864371832529b50fce2f397370132009400880950c323fe480590070a9e12fc1da83f308ca1ff49d28401082e10741fa900287e7402c04c9007012a3fe42a780931fb20094008847708f611f4804900312d60fccb9d8a1292d7026480380931fb203740678025002211dc23e900307e631ec27b46338c66510249ec0dd01b21652485c10f1f6518ce36f80dd01b6033c0498011012e008c04a8619229657ec31986f10e121c3433e82f3058a093448590348c67025404b95fb0c32452c06c80cf067228bc436897b11d218cc4b58c7b042921b60088023049e025c04a8373133e24f4476823f10d928be06d80cf05e640e2436d00d0682406a0c8c097012a0d841ac418f90da063c0c8490b8126025c15f890b0c5e28bc495827512f5242e48596a304ea23a2a20d44114695cee04c80950ad203740678025002215bc2b884f707ee1152b9cc0dd01b2165ab9bd06d2e6b037406d867cae530bcc15f5723804a00441fb53458cde4d12b8fc66f0bb954ae16382c92a563a72b86c6312e194e8625884ad079611749d0571986c25c641429664ae3300b40ce9642a68f0b1c17ec0f9016d04ae17e812b06153cb63678f2c9d5f1b3c7b38eaf1ed532de1ea948c915f332c1ea8cbc8d8722bc36686c3268e32fa361d719196e143c36786cd0d8638b45fa823f0d9e1b349738e2c8d8722bc29986c2996f1b3c3668cb71bf158ce3349632ae3703cc7ba5715a8c6183ab89c10b02a5096e10d826704b5583e708823f17d522beb0788af03fa5c64b89850f02665c6c58f823f25cd5c4eb0788af03fa5ca4b8c86cf196f37cc65b9736ac1f22bc10486cf197e334464c86632bff57bca7a5347a68e333a9becbaf19c608f460e4f0580aa3c141fa4b9d973a583c63c4f91a6fa2fba796c2b304953a6634e83089cdb1b3c366864a996f1b3c5ef8df3047e32fa57cd365102522be57c9719196e14ec2a081671cda3a64792971301fa021c74786cd040622bc19e8f951d4a113c2238f279f22275c7c64f258d9e38145f1823f19853a6607e80871d323c92736caf92e3232dc29d854102ce1b3473b833d2e26080c6f84cb782ce058c36786cd2e3e57fcb918cb717d6332c708823f2e6a07fc793971507463c9473f8e6d04960154127802b044651ec1fb4f25a6ea4f2c0248f249e4f1b3466586cf1c222fac11f8e991cee0e8c7394e999d1e4f2c74c8f33089e111c79689d71e4d5cd6366833d1dd65b3473b55ff8d9e1b3410188af067a143c73b8beb199638449e595feae3f5cd4b8f48af8d9a080c19e8f951f1639dc10088aeae2b3e547c58e7703fe22ba57cc6cd15fe2a5457c9715047e5c64b9bc6632c652be63678af88bd717ac89d57358d9a14ec098812f16795c4eb8997290a762d740968cbeae67166427b5731a6ca1f92958c4b7256244eab97c49507ed5cb624f8fce9f8703c489d847b1f8533be36786cd19de04cc5c3572b8cc65bae2d794388d871b3c36686c31be2389c710850f0cc65bac712569781e65a5ab94c6cd2e515c6e367971b19a157b632e95ecae53335c3668df902662dcab93cb830266382ab92c6cf17955c8e3668535026233a2b90ca9f04822c4ab8fc6cd19962bcc0968b68ae3b2da40988b3cae3704cc5b657198d9e1b34b8c8bf50c562fc2b8cc6cf0d9a18dc3178e2cae2f14ec57c57158d9a29ac5ef853b17e95c4e54a8a5102662b9a4f5c03f13d53ed628b85151f695c46371833283cf0cac19781e72ad20572b87c28506b55c3611f9632ae1719c42ef570981fa083ab83c4d90d194f5e26993d687fb188c1fe54138d9e0e7c252867128255c1682291d904ce46ea8b3c1cd03a2459ab81c2fb06155c060158023003a00541b19664adff08847e34c2b8ade15dc0d040f5808603d2607cc2b181e08fc5c856fdabaa0eec03656fb89a64f22b7cc6c90d962a4ab7bc66f0bc92c567188b150a463852a77c6b129dd539601b83b108fa53940778074adeb0b7c14848038cb65bd4422865110061a443a256f5911a21843478720ade7130c20956f1820a16aab75c62b2bd9301660296eb1812186c60556ef98122edc1208ba2addb08ec11e8cee942f285c3464c058c6e18ac3108c0496f7011c5bd56eb8c5e189472a56e98cce4e6ab73c03500e50c76132831d04555b960878150adc7089c7e356e1821e0632b6fc54d03415b7621e840cadb70ed425d8400adb300c403956d7813a2a32b6ac08f011a425ab69c7ed0eb55b46023824f04925b3e33885dcad9b03f40ed8214ad97040422784f9242a13c426084aead9316d431d85dea7ef03fc9fb561983b65862af4c11d2bd15b1e0228144ad8b03f410a56c389920f0420a54d9a9b24fcab60c2d9281e4abab5fc3bb2c791fbe02a87ef04a15af602a8250ad77098412456b98d76159c2b583c92c794e7e265846c95032a049cf48258b0e06349b88824ad6f20fc44653b3a7e64ecc78c5543aa861942b5ac0552bcd4eae24893aaad671c9c37753578d8e)))) (q (q (ReplayFast.packedGroup 6 0x9ca506c1c1134527d628b86c293e301541fb49c98d9a2722423c0ef108d2756366833d1d49272619e8f8a934b1b34ab349a38096051a4c4c04f0d9e26224cfc053028d26261dd972e9307297c53481331489256e366898312b614742938cca92b7260c366895b1e49260e36786cd13063c942908e4d047e300a4c1c6cf0d9a1474293960e92ff2f94604852117e125ee7798ecf1f6a1b0a4b5c5211b41256e2908ce892571b3419e8e7692231244acb4907809e5c92481c3bb07e923f600483fe84d309a48df91e704ce414a134c8fd04d609a480f48fda33e09b481448f994ae2d940988b3891c7431c7ed826b214d164e134826b2049053e2c9814f01d50606b8288e303024072476c8ed11f22d7429c8b5091f314b42918b4e91db2934527851f14a123a65d395f11791238eb82826d04d2409a46fc6e1286d236e33487f8912f3be43ab486d81fe1ff602480828f5f0fd401596bc8e8b005401583f48e7f0dcc95047358cbe578a326c64d0a4214cc4f8464d93aa149c4ec4019803218dc47c852111f91006099931887e721f43c781ac86e31b1466f402188c2197c6d8855280330064010896a829f037406c8099012a57e200cc01901ba00940a7841484e70b3c923414f8c32452c36f86192ada0084b1f40a3852a43b2010c01901ba009401092f518f61052010c021126e290c13983650406236c04b897d13121cac051801907f6037406d80930022008c33e8fbd029e0b1c7d8871b0aea15bc4f489d114261b24af981852bc5008604b827312fa2624521820311b6037406d80930042004404b809504ea19f48c390bd035651b48804273814626b4139836d12c60dbe36592a084f31b1ca4e4273935a025c04a95fb04e6262213bc673253d09ce05180dd01b619f41b98fa50e8a1c8436d8a0284a358ec13a95930f5d028e32d8a4280b3199c950401984a2036c06780a3030609cc00c82f328bd006600c8183019e036c175826d00b2026404980890022025c0118095049209dc8d691b522de46cc85191a904ca0c6c18b84bb076a10a407785e7226e46bc20081cd059e1cfa139c01904da1b840c180db019e004404b8023012a186438686f1067209cc13c82eb049209dc8b791a9062e0d048d742798dc2186438686f106720364067827884e70364067827304f30da4106427384da016406d80cf0132024c0448011012e008c04a82eb049209dc8b791b3214646a48da831b062e12ec1da80ef006244dcafd91af130607340878919059e09cc9b1401983061b8400c861904f20c4437780db01b21c34b1c838684f31b8406d80d90de20e1c386892e8033060c47686e101ba036c06780930022025c01180950c3257ec474836f0de21c24386801906e60bcc33e826504f20b14a9b877886df0ce444b88fd0a4623e213cc86d2d4509de06d80cf0022008c17582490301006630c80dd01b6036400c80cf0132024c0128011012e0254384870b0e1a1c9c33e96430b2a0bcc2b482c52d62033c06d82f311da23a43fe88de830718648a5418184d609b48ce40a3814606041b38183125e26220c1c91114860944136865b28a6258a0c0c9ad01462444521825104d6016406d80cf0132024c0448097004602540c195fb13120604175893704ea473c8fb91f5216247cc132842909760ed4077837106de179c9d3418181b6033c17983690301060e05180db01b2025c04a8f3a8303024c04b82c5029f19c4a2040a384a22444136826b01b6033c0088097004602540518989029e57ec48582eb0492467418b91ac829f0254ad840a39222290c128826d04d6036c0118619014609944719440829b140c2aa40a391b609441f9814d029e028c0498021012e02548b990a5233606ac74990f0829f02640498021012a468c857917d03563a4c87c414d8126008404a90ad22f646840d58e9321ed028e326825107e6024c04a86190852028c85390951d360d048558395254226b2051c3b5097609e413a827700b203640448021012a03bc0188181230245d48b68183029e028c3ab874b0e6a5b640a6815f02ba44d20c1c099012a11dc23d917922fe5c8c2e996611f4d06060c0818326c50fce02c80990126022404b809523c242a48bb91df23a203bc0188181030612ec1da827704f24d8a128c903120e094430c94750dc25acc30c83f32296037406d867b01b2033c495893d0af2084a49ec66f127924ae01180db04ca037406784f71256286c4e484db208124ae495902e927b50941f39676925f0bfcb1c492b8bd241b2483c903120d242e04b809505fe0d6a483c0db019e1864179914b28e9240e128861911c75cd47d5486d8126025c86047fd86e6025c4d19219144215fc50646338d66430a2b6c56f0ad50946128861928820fce37080cf002255b49ba425187e6036c06c861904a215b451e897f22960e1c4d2837301b600440118265120e093c8158269204115b612883f32e6e18642f4856d0c3e244406d80d90046452c1c3826511d221b4815456d81b603640118a3512f6452c1c3899f06e60994815425187e65cdc06d8011012e008c04a82ff06b609442b685e90c6624ac4818265203118ceb9b85e90022008c12883f30c3e036c011826511c6237c12090188adb00440118097012a0bfc1ad825112fa036c0678a2912b624bc12082eb20390fce2b6973907e6) (q (ReplayFast.packedGroup 6 0x57ce0a3817cabc7105c03a53f9835a1e2c3c39311262e4fe2989c185025a4c4c0d655cbade20832749c1011d25571e07b820cab8b5714b8e812f025a332aae2caf314b604cc54f53b586e621dc9da93b90d32589aadfc6c90d96325a803c6bd200d51ae17c823f28d556f636486cb1751372e32d8dcaab671af41818c4cab270dcca6c558b8bc610fc2ef4b118cc6196c588556d85220afaab4c66315bd559e23d8846aacb199c3435327820a4c9a858c30321613c9625f8f24aa73196c329552f8cc258ea7a8c1df1ea1379e0138de6a8db1aeca3640a98b7e02a2a80c4bb2a012f2621c8bc8a15f0ce485747df896e1f7aa32c09328c9548e07796d8aa3f05bcb66535d85ae4d729d5c4c12755546e266944eaa0f058cb4e54db8a265a6a99cc06526715176012945ca9af1c9ca8f510183824402894c1b522514d3604596d483c307849a654b181f65cb2a4ed5072a450c16182965ea9230d8cb275475860655a2a38c3652d1151ae32e946aa85b199ca164de78026379aa36c5092b7d5176008952ea77f15c4ae24c5798ae4efa6bcc65d1af151062b895c6a86f0c04b1145638ac6562a6d4cd9d0b0236a22d0c5a12bbd103672f840d0959509607b8fcea8331b143658ce08f0752c43c1906a893703dc24d5409839a5b9292ac36306d257da833d663081d0cc62608330979300d41368bc8a0af1ac482b5059a0b2109c210841b20b9416682c84310856419a82cd255086e416294ec5750cde13a41f384a699cf113c226923099ab01fc664c67325392a766648cd5153a1474673540384ca505c2dc85dea7e3116c7718458a7d318fca3953d5a8360d52861c66521853b662da94cd1db2183227dd53f09f61a2a119c26104654e9e30c96b2a6434d04a9f50f18cca43c2391c6db06e60ddca6b872299eb4e2c0ae4a9da64233d46648cd52716148c54e539586560cb4aa7835c98ff061463f53638ce64c029abc6670e75276e36789daa64f131c80d53219992148466a52b38c7e39f294fc63b229513d6b7884f50b554a2e2b8866f08d20f94257524782f6021a911c09d250e0a8290cc6c70d9236528fdc66328d2523262bd1fb0a56315a8fdd1fb0a5e14ec6c751fb959214845654c4f940a313c6c98aeb0a5a37c28fbc05307e947d60818214a3df4fccb5b85eea39f572c78c5007865a0cbc1709006955f11845578650845708aca9251cd8d8a4fc28e5c23f23451efe34687430f7d46be01d83d72da602828d1c6cb10c21bf441c87c32345469e3358241106a1eec8d1ce990b8d46863659320a03f407c307519d86e64f8a8cdd25713752d1609681311689225617c88948d3f0f9cb7b461d8c3a1b5499343459e12206c34f8344a0b7417423d905aa2af42348ab514380a655bc1fa4a35946a450a8c3c3c525e9460606a95bca2ff009c0158d4d268a0fd28becca507aa329a47cc8f922fa04bc0998a9aa2fb2bbc0968cc6a2f703dc05d51798e5652428bac7f10e920ffc0638072a2e709b42e0807728e20f6a3b5c10d0ed545b60739402a2d309d483851478bba16dcac15135822e0682894c11703b20682880c0f721f3012c05b50f7878a10427f7cddf0cda31da6dacfef1b6943c626c864e8b9308fc2e4830ea1c7011c04250c78c5e199c7c39146a187136c34243c9879211ca83dc665277940be32e93568b27164c8f791cd04ce41ea2c9c593205e09b48d350c199b62eb460d914719b942c6ad8897d06f60474a0d8332a15f1b8437a50ad82b60bfca9c477b87aa1dea855c5b50c7a4a2a853c12d2d291726a2e85c8a14b0144023817ca12b198cb864fff96425c421c7c38f18a61a1a2a0c8c71ffe14ec2a08df0a117026403282e32b65421e04c84cb27a936f66de90c6a10b1c2438b83aa9fff231c7ff8e26a10713a49614fff918e14d46fc4b0d83b25c22414c82915ff2c34579851d15fd3fae7f590e302ce3ffa7f5c16502c63faa414d08310522baa841c5332831420635886bf065941e68b4907902c244c283fc6e120fb57a419649e18ce613d22abc46113c2155a804c065201141c632d9652a07319c42f14ee5821e3b9281ac3cb08ba3dca0f5c1eb0b2940ae339807ea04b19cca8d501f8d7a1abc19542518cce16cc128501b85ca4fa280cc4952c61405e08b96a49b7b47ec14a91ba9b6b36f46da500d81f20a949e6500b892202ea804c2211d351e6620b8e5e8f2f130422483308e9f099c10d80351792090c3cb874e85870b64161425b84b600d43cc5007845609927fcc04926e9286622385fd1432104a761c4b708323b0a52bc3b914ad3e960838fa49fb7048c092860a9fb3035c97a460b8c06182c3604fb582ae4bc489d46078c02181a1aed4c316420d72780c4431e013ece18096132c453e9616c93948fbf1064791478f8f1e1f7c1c84f8b8efa4f742024f258a36101277cc1030fed3bce843907f244641f208fc11f2ac91e663cc80749d9f1fd497781549d370efc9594e93889e021a6d8c1db01d92f260798074967311043fe4b378ac24bfa593c7c92395062ea5694090315295e21f8b36949b0dcc5dc4a35a26e0a548454a2f9abe2d2c0998ca280af12c402b8579028528a65148a2f165204c45934a2f825a04bc60b4a2994fe291c0998a76944f420488f4a21944244a423e90849443120423c908294371b3c3cd4273811e) (ReplayFast.packedGroup 6 0x3934716851d1c21054e1b0835480fb08841299525008e099406a9375049e16fc0af95cf1d1a054c03e84170c02113c50c92270a2e05543bc921e82ab5c4c0aa81d322311de61d787750efa1f9c9ee83db29ce44ba300c22104a6573c0a9814b00fa4fd43cd454197ba18bc6f4446d8a8220a2129c221008e4de4300415380fa08840a982530ef211b4110804700c209940ac824f01b64c2cb6847798ef208847469525229d1e6eb3596d08ef31804129c0471d0e094c1108e8d27ea45121edc50f007e0f6a129c04704a5193637c86c10c07142c284802c8c0301f4110846d808e093c2da96d084e710247ed802c84a708849bc418fa11a455c129908e82a7011c9ba80d5281a01f411081530bee1804b684153831e28640a9418f808e4dd406a940d0442063a129c48122bd063eb52824e82a7011c9ba80d5281a01f411086032da1049e339908280fb4f2c226815300321104023822100c2057c435807d1d1a506c13295cf2a4a42bc0748c050c9a0f8c1f394792a7a04249fa8883065a094c09389d1093643248fe914f243603c4139407d90d611340a980190442011c030879b07c60f9ca9e824900fa0aa4770849b04c61b8c0c781dd03f63cea0c7d3f5065901f676d844d0f3601841108153003201f443586e3008e110475e83e328f254f4124810904c6176c1f3846d0c02179c50d93f50ef20cb478f8fcd058a5bd419f914524124624905818f241d3f367ef935c9db74ab4023822100c211340a9801900fa21ac37184411d7a1e6c1f1953d04920d94386871906d24fd476d4fbb8a4214cc5f74edb865a3c7c2d581dd04253af61108fab049d274625b84b524c1094e2268253024d21ae2268153003208840238061049e0564a3c4253a55a094c4358ed5008e286c1108061049e174cb69486b844254948974253a796088403081530032011c12794790246174c819825308824ab420b8a1b02be01f49fa877904ca03a432691532476145cb89877d27ba44ec921477983b20f9c24d86e31f565b4c196908b0efe4dba129c15300320884023806110d5054e956815304a61de48b2486b823a5b623bcd2ad06364922129c0470442094c12745bb807206ac9ad42538b76094c06e8ebc84a70f8c2dd82212a4a1804129877902a6011c50d806128f24534192812100da569a2ddc25302a6011c11080610b76099406d80d526ea093ca3c815922991de603587788c9b0eec32647798776088402385bb04ca03a4127864d87ce11ba129c221008e018407f941705aa21ac12785bb056a0f8c1f3825308db11b4266946084a7011c0a9822104a6093c1f383e301fe21aca0b85bb0c0242bc15982d5143601847f283a304120e64743877f2102424c8b095a708f619344e84153910611049568417008e286c110806102a644b49328fcd02c6145cb89824f0efa0f8c2ed83e727ba44ec93680992bce56ccb588fab231609920a9c441082e088402380610ef23a3413280db01aa03a49ba815f049e0f8c1f3947908de04240a9922484e7074c139415382a61df49ee8517227648a23bcc4170bce3eec76d877d27ba1de276dc5bb0c02220c0238a1b0442018486b93cb02be093c76d85172e253b6e76d96d321d1054e28b8152a1af145ca564fbb8b76180413185e71106110420b8047143608840308fbb224e03f49fa8163049e0f8c2ed83e722ce5b4c8ca846d039a3a543be93dd24be12d4085816300c2481428a90d688db0264266846d2b665ada902c10b02c6018492f925321af49a426996fb03be4a4490280f121ad494e0b19252ada70f8c04a9479024a569a8b3c3e707c6058c7dd86e30296025cb5195b328f2569c92f832d024a12d478f919522ce49a428a92538a9e166c2d052058ef24814929925f096a09ca3bcc4b72de116ee3718441008e3eacb69860d0ef219cc2dd83f6ade3145c20256e5823628ec12756d9a8f2093ab69d6d30f355b56023824e8f37011c3cd56d39f5611048ac564b9eae03a4b2556cd83be16aab65d023133e178ab5ec04d049d2e063658b80ad6f019401682650a1628eab58c4cd2a4a52cc2858606ad4b18f47d556a3899a11ba470c09711c15a7628a9408ad37160c667447f88fe11e4328568986be0d52622c5370a663112051c0a31de55936176920cac97041c27c50b7811e022c85b4f45aa023d1489d47a38f4609bab21c6b30d7a183aa21c0b30ce6560a72bd4431902198472b529586d22dcc5b492950a3e2d5294ac3692d122d6c59e8b73252a1b745c5947f170e198cb25529586d22dcc5b484ff167a0d845a182f90d96590c5c386632c9a4a52b21c36916e62da427f8b3d06c22d0c17c86cb2d36590c94a569b86d25a245ad947f171616cc5c6568986d22cf436583651696598e3328cdeac97592c5924895847e18bc44a565f899a52cab29c66510ed593e8c3861693a705fc4e9564d86d216c45c6564b8c5e472ab21c65b171924a6b2596431252330ab25ca8f2c962a5ab21c53f2c9957b636395eca9e31b14a78563ba55a5b2ab18c0fd0ec1589e36a86270dcd588e31e950eac2716d481c49d393a60e32872c26306653fb67f6816521c90e1e1728386a7770e342c2d3bb0b09583e32d8a9cabf7196c9cd55f3801e006c03095f2abf3198c8e555f782e2076cae54c4dacb63132170d08105c2415a77fc0551dfd))) (q (ReplayFast.packedGroup 6 0x4d9c06880e105d6007c06f806700c6018400e820d035202e442181b5038220448188ffd207a403c1448517067e062a408c35109e605940328063226e0ab6133913c849b13cc9b380d101c20bac1a881c300c60184007801d049a26d411e901d02ca44da05cc0df01a2007c106936701c20bac1a8806300c2003c00e82ad01720d8c75482890cf740c40b28a3481730ab41a5936701a203841758351003e417c071806300c2003c00e833d143a4fb433780b9051619ec87390308c630074007863109e6019403080d101c20bac12481808c63007c1a586310f730cf400f905f01be034410a8a23041918c6279806500c2038406882f3299206021a8c7b9003e0d4440896b3003e228c3dc88ad0c7e18c2408c6e10f710d461a888fe8d2f0d8ca8e4627896e0ffa279c6970386189c48284f3121a18fc47747b9803e0cf41a546278c4e1a5e34b801f01be034437096b304291a5e279890c8c4f54cc31389010c32198c363806700c21fe442b868509ae114c1e5972a8c4f13cc0e1862711de1904486462789e62434a99806700c2115c1f3845901a2038c27b85c58dc25aca279c34b0dca0cf400fc34b00ce018419c85c50c4e007c3dc890d1202241433186430d2e13ca3dcc01d001e0d2c00f824f0c4e0ce407080d100ca018417986d18c86060200fc7b901c2189c071867f00ce018c00f890511f62674aaa401f8f72007c36888eb0d031a04a2547b986960ce44ff86270c63038406882f31341007e313834b067223ac0328063003e28e431887b90f7649ec3ec838b06da0ccc17f8d87130918c600f86310c4e0d2c19c8a3911d6019403182f706661d061b694d88c6323ac2e2834b0672007c4af8627147218c4abc806500c60c24a638235126619c41c887d90fae49ec3a0833306da4fca3a0c6bd0bc60f9cb4989cc803f007c30c862711d61d0434086e70dae27da3a0c8eb0c62589c340c37910e118c61a5833909fb243447a852111f5007e00f834b0672243431389050daa1714033806108ae11641f384d711e218843328a16803f019403186310e820ccc1b684fd046a007a27ec8eb06960ce42e295790d3e2734aca8a3e803f17143138061003e003c00e824909fa174c76044fd8ce218c43a0834b06721714367905f0d8217741e584fd13ca257c4ff868110221f0c187813311ae07f410b468193ca417c03380610d011d061a5833912be17144f286cf20be019c030800f003a0bdc35e891f13fe08d412484ff061219c43e085dd101e0f2c340c5112d3204cc22c92950b4d18c603280630c620db419982f70d7a1a0448f823506121f0c43896270e81247e032806103025c2cb0a47418c4e277c29089f68d03250c29089468c6323ac313863112ae1d04b13463191d60e2c3ec87bb11d60384068806500c218dc179904523b23f6c13383088c4f171437186270c7a533a313c34b0c4e0ce447586311462240431b96010dae27ca318c6310696189c19c88eb0d02257c11f838b0fb221be41a87bb1d32254a340c06500c2038406882f3003a003c12786310302186447586310c4e198cb86928d128d18c61a58339121a189c31592568c4f17141a5833906da26cc30c863d0c4e2434480863111f5189e1b685c5136618f430c834b0672189c4af8951128e18c633185ee8c4f0db41a585c5136618f430c8339278a189c51f970d1455189e3438857106a54ec51889f30bdf1b5c8e645c586960ce40e189bb11de52bc2e285ef0c3226e432d9509239917be0e1823f136a08ec48f8671046a23ac03280632e16543c35e86af136e0ccc31386d52c5917161a594af067226ec0e188ef001e00747ef8631136e189cb1386d510d221bc3dd883f06123a2c34e82f712ce1a0412485ed0bde070c4db89bb01c6018c2e2919b06da054c4d787630a3645aa340c0e301c2019403086810b2518c60e186e3299e26d44dc8631127d3f7e30c88eb069652bc19c89bb038619243718fdb06121f0c43895090dcd3f6e032806305ee1a64a0e4fd986d202cc33982c894470da433893ec9343038c070806700c619fc4d049a98cd216bc511434b9fb23f6c45489a918da0d2a7edcfd9135214cc47f8c6d0a4222b2636c06318d926a64d48fd900c627fc45995f303fa5a622e2c5e90b893f6603180610036003c0af81451fd531b60fe95f2935301940319057142a581463649a1a29e145c9134997aa4e40ea4c8c24f29a5262e032806129a523ae10b898b01c603840338063132e26444d48c7b11d619fc4cec5130a2a45724c8c9970a422642475c9971316038c0708c7b134219fc4ce862511d526760338063133a49ac28b916a933b1904990899c9713014c5c44fcd8d8e551a7c5c3e72e3d3cee09296729bb719046ed86410dde1abc2f04f2588fe1a1278fc5b90442177a76dc04501053b3e5ce937c9d7b3b849d485750fa1286604a94de90d721ac50c93f699b35924b4d8cd8943328648a58ebc90d705ec50c8e7d00fa21ac50c817b2d022f549084ebd841250fa3dbc7b72a5d2f5675e862b17a93af67d48bd50c5e2f5a746c09d1de527461fa83f10cde543a435c0490882020c1dc84411fb101f603e963087b3120401d8419075e3b0cb9883d89053075428d8ecf1e491e6e0458091213d1de62ae84cb2ba5094e04a92830c9a44d20e9cf8b02a101f6441807c82ab) (q (ReplayFast.packedGroup 6 0x3f1e35783329f7704541994fb58052005c99d86711d813e9613282d505813da616a8f689f43035407484f69f1f18dc5354a3f8c6e17867dd8a3e80f718642da85e10dc6006403d807d299a183c2058409279222b40b946018c0217824cec115022e26727bbc5332cf93d4e647837319393b0600c86191146235c2ee4e619cc23e3a0adc3350702056c1944ebf9a1e149c6894ea9888201f4a66438782b21b8c197807d02fa0444b7241e383c60e1a112c6bd04493a7687196870bc9089611285de863b0b5418e4e9b81ae039c10949c5938a5c5c6f94aef9d3637d42978aee9d3714ec2908afa9b53197c23091c89b3f4b6434b4d958ade1c6a650d4bb175931b617f837b2b6225f4aa78ffe98a7098cb884c4d9a161c72300c60108a905ce1958173066528fe5ef852717c528e6a51845494630e0c1c280ea94570bfc50ec32b065e0e0c7a94a1988e60fa40589582942f1424285846f2d5215a250ac59503ca15aa4ffc2ff12ba41f41ae49f785825af416249f397a214845e749e580aa11524efc4c3230d26ee31589ba939b134c16c80ea8cdb19b491149c58a5e148457643718cce0dc24dec6e305ae0b6480f4303860659d24ddc63717e218dc2908be4937357a419949b784c259824dac0b1096126ce1b6827102a526be371860f2cc2102c33e4903a04a48c402a89028283045c0a048cf86fe233a1a8c57906a1121e280848727d525ae4b58d94934336a42bf85831b3d089e16282272d790a3ea08828e933b0d741994991aa9e0cca4c5c6c7287115663358cde835f06bc2ac4985906620b4249496f81aa3dda4b3c0d52575257e06b80e70419255e4ab895f08f611e4865495fa4661204866401f803e3f8c23c84811fc1255e867924308fa48d24a8d6570395251e2be859c86970da41a547858f0a0b024a1d5e92c31238635d86bf2c9d003e00788e09267003c50c4253801e094a326c00f0c9909ce00782728c07003c301491f801e3132486c00f2b65241600793269203003c84348ff801e45fa244c00f091123ee007939291eb003c74d48f1801e5ad2477c00f1f4923b6007901a91d7003cb8c48dd801e569a46bc00f2615053e007814e919f003cb3242e9801e0ba2461c00f2d1d22ee0079390916f003c9eb48b3801e52420fcc00f03f122c600795e686ff003c1bf41b3801e06ca456c00f2a79138e00784e29153003cb1b48a7801e4d12451c00f28f12276007948a9137003c74e4893801e49f2421c00f252120f600792fc8347003c0d140eb801e03aa408c00f24fd00b6007802c8c6319ac31847b991da04cc0978a8e8f6f0f5456346d188c209e2318c241170113f69b180a889e704b4a7c43fd8c5e57e21a8c00f016648c47b99391039505263398148842f085ca88434b8ce602cc163424d8e86198c34342178f6e20f20e1c663259d067e42b956483170d8c9bd415784324b5208fc39118a65592071c2850af202cc07183bd078e3e82071c00f06c6524401683532cb1038600789c526aa0a1430140df8cde4b0a068c6e30829019e08194a480cb09848ea4063820e518a030c11f02b9007e82d8fdc801f003c991801e803b16cc1fe400f801e13f200dc65f288d003e10b801f00c2037c19a806500c6003c00d9494801f038406882ef001e006e101801e801f00740078249003622dc09f88bb047643b2032c5771126235c29d88c280c7007c030905f00ca018c03392f90d561a8c1cb833280cf007c06f86590ce2080c46b88cf2e1a22ea030c01f0e56417c0328061001e0074071815706ca062c38d867100ce26420c5cc6d01be15dc0e1889282af0384068806500c2003c00e82ef0492534a071c06500c61aac351832e80cf285407180e100ce019403082b50cfa09a4a89864281bf062c0ab801f066a09341a880df116222cc84a889a81bf055c0c5801f066a09341a8800f003606a409f949301be0e8c87640df801e007c19a801b035204fc82f80d100ca01841a580df016e19cc97c8e6304ce3afa06fc01f003606a41a580df00ca018c03084f30c62067c4be82ff06f60a9cb8886d08c63007c070801d2b620a441d182be89e7007c1b2905f00ca018c97c82c90d561a8c650434b803e0d940d480d1001e1c541a54351801e06a400f836520be0344367867125f20d2e2ba80b707460b22126c00f0316007c19a801b02ae417c06f801d046a3ec4127867125f230ac2ba95b1049a0d2c4c2853b12dd0d2e1a5895f0a76250a1a5d4530cca273429d89bc849b226c45488a70cca2e020c5c01f00ca018c636818b046a0ca41bd824d1166227431b89551135093663681a90387003c0318061003604fc7f5418b9316019400f806307320ca20abc1a9031652540ab418b8412007a0abc0e101a20bbc03280610036003c00e8249027e02e68798fe904ce43b200fc0e101724ffc40880e127fe018c0308ffd01c24ffc0328061204e038400f80df0172062c9ff80d1041a06d40d4806700c240f48078517021e07340308067207a13cc0e181571f6a1dd446e9371031a1534aaf418b86a213cc07080631fce09349ff818a849b059c0b2826721b9062e03180611ff502e600e80b9001e093c318801f0696190419e40b9842e525c0e1806700c6018405c8ffd29c640f205cc0b906a205940b3801f0696018c00e881121c21ee47e340b9849a) (ReplayFast.packedGroup 6 0x1ad438d522587d60f8c4595223889216aa295c52b179d487e31e9680a4371c64164520f83ca03aa12fd41b04be1e12905d13d21f2035414849919322530a467c287119d3776a0d8ddc949b29345e14d958e5636522d0c1d50b41301e32d8c06a40b025c04980cf01b65ca281ecb0708c22b9215bc2b720790a66a2d8298930b2614a884d259a66346428e8d24a40718bc5ee51fd97d618bc70842b3809a0aca6f0c6651bc147666318c6f0a3a31f28eac6670cc62e7a8e4d5a91bc926a61ea89a8a337554c70451959c66394c28e8e168bc317846018bf50a3a2faa8c5c6670cca29f25cac6670cca2e528c4c579288531e63318c78a2ff199c42d517383664b4a8b5c65b278d459e32d942ea2cb53fc39d425784ae4fc2172c2e522bd1a4e2308692a2c338c470a851d1ca12b766318dcd013a2da2563cadd158d43868708356a2bf55ccb338566a1e71a54879503ba076129a75fcebf0a4214cc68e4c798cce31e28aed5a32d59288636396ea831f36fc6c684611b59007e510801f02c2063a3dbcac90f6e2b428abd6cd0419454e3338663150d4536ac484ae905716bc2f6882b0b8d451e37c94d4a27b4d1c1604acfa4e62b3a893c56f2b4137a633286631bd1447639386f2a2331994ab44d958df23652879c6c72b1943a6aa48566a1931c0c37c870100da5bf48645061a0c210ec217843520b9289e08594a72bbd28865108a27223941868308431085641d2830d061086e4962873c02907e92b3e6c684db1b652b1e56384db159d4386af4832895bb137c26c8adc8847108c81450dd82ca44fa2f4d1e90bd2490286bc0170821108e8ef842323c5433e30493ce8f5f17643d750cba33e42a414a91d0859b0b341689202a19312c4238509f854657aa84ac3c525d2461a43ac67310e9424e08284f6a123567c707508d8df215cc4ed508bad9a571a74bcd590a423592244ce9709122372843c1970059420e7ec947b24624094111809700aa0eec47888b318c255d2840c097012650d2288c69b0a2141fe04b8093058d3bce17b8ef29b8337046e2505f8cde51fc1f3929d09d2420cb6193a908a5416e0798072a08b48547ce82c89db33b6465f8527198540eeb618452a067196c3fc50318cb64732528ca4f0a422942603c663180d409e33783e5277d407e2ec9230a0373f64033834a968b0b1cabb82c89497292c5a28ab6a01f48c445890249fff57c4474823d1821210e8c088429e8f03bc7a349bd85aa26f24a6c6cb1299038684880e089fb15e427e45bb81e216ea47fc02311fd229e4d788a680cb16f4032418b8ae6062a7a8c1051ea1379e0148de6935f16dc4d7479b811a1e6a0c3c7050e020b240c382c69fcf0cdc83f4fe3806a45ca7f0c65b2a853f7e31793409e8f00ec7a3482583a22092182c02306092abe32f8aae9fbb18bc9904fdb85aa500a7d2c66f228d23fe00a88fe8ed7059c3b5425b84ce096a577caef1629343e07b941291d75904b57453d8a7a55020c8c19111d5007636e801c988b0d2c9a58f728a7b552c622853d18b514ee68785210a762a92687caa30a5e343a7c7c0170162014cac14f3b87a60f4456c4f118e2a1c0436081191e75204640886009de709c41ad42f58e121c3416042b385660bd263fc5030b0631fa76cc5332b55372e0ca802c98a714ccb054c5188b2116c20483f6963f3144ae648cf86be233a51fc46104ea027485c4a2b82863bca4f9c65b0cce311a295c52b17bd26ee1b489da935f0f94b8f491fa8363e92476c1210659230e3328dca89df16d4a6683b916b10dc62bb872b261d0c0e17f958685c319c497c407b8c6e01ea0fac3e709d24a7497f845080f701ec3108be70a422fca03dc8c305c226ec1b886712676176c18185b5147e006430c807b08b6139c0fa88ad049209840328ed9135d07d61818a3f13760b841b885db0c3201ec22d84e70ce2487499d87150e021964a3f8235003213bc19a88ed147614340fe81f502e23c4450b88110706314a476c33505ee0bfca4d89f303fa247a277c2e113760dc42ed83030c3201ec51f845b09ce13bc32c82350b6a1b8c00c90a50fee07f410482630c1e28ac476832b05ee526c4f9891f963e293498f437186e2230e4618bdf0a5e29a2461c5210a763e3a1b8c019060626ec8ac83e305c2015445686190dc63aa42da8a3f06e207d448f8fab299a116417188c2923f081c37180190c32102c0758263123e183a76cd3c902e25c4258fc52117022c7a48fc20702e20e1e476833286e300644dd915907c6015445685b50c320dc4b2d8387123d0dc600c915907c6015445685b50c3226bc12442e1937616d43718a3f0d9e1b9400c86192a1e5a0438082e106e20cf418190ab07c622b4963839703ee082c030971104c62044075840b08b118d608d949e86e30b844dd86192d02543c38b87150e0216d4b8586e3147e1b3c00c837121560f8c46e88ad135e19344519475024a0484131961721020774816881126d24cbc76c437186e214ec2a18bce86e318d453242e1937618642da970b05c20cd44f98fdb06e22e5a7edc52106e22e624f9cbc30a422f12170c9bb147e0b84181c63513e50b8630c950f0e2e1c042da970b2d021b8c367801921560f8c46e88ad135e228c0ac8303024a0b848408b2125f6082481649af8dc6098403289af05ca0caa7dac02b1f69)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f6411a8f091e1a09c437e8297190a491c6f5865f1cb1491e1a58b151afe33cc87f9694a34f1b2497051618b0638c2407c67309c649b48074511901e14427dec6cb0e752c567de8b14a22708ec93a4c0b8476302a888c6cb285e1a7498c4fbd841245825fecbfd17e214745f24f3389160fba6d3c6cf0bc61c043604da581fa491a6c5c65b0cca362a6d1c561273d095ea6b84e904ad3686291851d152d367636392d49b0b15342c64d3daa7e37aa680cfe1184932a61258f3318133024b774c818afe4fe2604cc092dda58846124c438c121162604cc092dda32025e8c6df2a892d4614182852cda06cc8074acb8dfa57948e649b185ee054a378c6df0de1268628e84eb99522f446d2865b09d6368c4aac6cb261d206617f8ddd123d13ae2758da119520ff45e844ef847e59c20cfd1a7033d13ae275865b1b4913ae27586190c76369c88892e509d732a437185b50d9e20644d88fbd188619c4b85965b0bba08d412383cb09de098c03e89551b0a26bc96c88a71b1e19346ce8acb1a021bec46e8119024a53141ad8317070a13ac15480e322e62d444d0858d22252b2e74584870f7604cc09887d916a22b2c0fd83771a79255623b89551b4e4a7c69e89772ce234024bbc6e30d9e1beca2549558dc61b3c03d895512ee3404a25c2ff1eb53ef65e882930cce32a4365823b2d3e369c94f8d3d2ce2340417f8fbd1b0a19b45a88363229f01644fc92889f7b1b8c2da89af2e3e0fb45ac96bb13a120665e88fbd103234f46d2865b195251243438da710ae4a7c41a953b1b413ef640c8d3d0c3201ec6d3833728e520666d28ca92892369ca2586190c5e36842da88191a0259c444282352e16310a40ccda52892369ca25862f1b4254dc1fd8fbd0dbe18642da860f0d9a0e24032960505fe461c9e2921306720c5c18d8acb10320d748a79047024a05841369095221e01448de544b8dbe1b3465483890cb61a1c42b885f106a1f84a9d83771b423404a9b863b0df60bfc8c393c5245d512632d9228910b08eca9788852af9490e35f86b12485510e80496c8a87303f47c954358fc20ddaa13d66f1929507612382450059504e370833c8e4716043914fffa3923732474cfff11d2327c11d8c3a9fcb0b1c16482d31fc950462269686a81f1c3438482ed10ce226c16354038c765c2a8b2cc5d2bb23312828c055009e2d12244c6fb125e1222826c093013212b2808d04d20a2153c8084c458cc6459249fc65d0d8e57b449f8861079608d44228c44a7af18e4b8353c78e56437a942c667251245fc11a9448a1bf1b3c94241c58d960712403cffd100e35ea7fec4b508f221ca47ec7e31af50aee3b993650a3612fc47e82ba8957059c255816521bd0ab615b8517226e0ab47fe42b5856a0bb29e2c0e9281d40068f6959c8827257c2094fed9fda059c0b19000a77f219c8fa510da21a058c0b38ffca1cf004c87352fd8d8e4bf29c9d3e72a994a163379284a23b1b8488e53918e1a1c2c0e581d92d894df62b990e8a6f75c8454641e78d62079a9bcc6770b1a5744927475f89a61d7a9b7d1df097e4792378c63b0de118069e88600a6cf080c236535d850a08ca9adc67702254d56a0d95cf06a94d2e6a69344914f596c0168247114d4d1e320914aa68b19c42dc82450bc547be90a84a882931be42b881489d1b1b648f748ed91da1b0205dca8d15ca050cae280bb1d1a296a9a0c66718494cbe2d9942ea64f215c04d87b105414c8666c953ea637199c987c62510b54c2e32090aea0fb0bfc83e8356a5fb1b2c5d849158af2245296cc3e507da22b296ac6c90d963312458c8b109594b1e3178b2491b71b1c46d514d971a04cc70b50ff9c2a04cc5c5503582662faa7f0cc6302662cc2650d1fb206a3f82610c51d0a622f425d0cba11841306e65094bb047a306a7bbd14d09e1028e05190fe94cf299c1ea8a6894ef3ddc52e823f14ed21fe43f89429fcf0bfc1bd8fe72b614aee8f6847283cf1aec35f81e685cb570cae0832920ae0b94b214cb587a632d24d4c6c713514a7636d8583110d4a4636386630dbb1b74941528d9cbe103425752838b02221a7bbc241297137067bb8dc08a5714ac290853717a1122617f84889fff16fc7ff527f812e024c1624101820212c2737c2852e010fd673784a8824f02c41f48126804b004401283f52ced49f649f8a9ca4e715e40579516a4db15e4057950aa337065497d4c5398a6466a935d581266149a6a0a88ef28b24092930c02b2a59497e363866b29c13ac63638eb0a41701ec83d4f3ba4162d1256fc57b110d2b4656f8aed079e2b423dbcf3b0f6d45762df915c86a30da41a842338b7a08ca129c6bf04a509ce04a8272a1e758d40fc4a19802e2862754c44d1d512676183899c81c7025c07148958cc62252486c30112193f8e2198fe290770f5441d508da1e647324dcc3692119247616380670591246648c83731239247e17f89b906ad097e12f891e9867199c3328c32a417012c90541eb8b2a07aca13525780f61b4c373886924be230c92b525f8da601ec37388690a42495c6e9c65b0cca374a92bc6c50ff1494e074931aa487098419950078d761ad480352338cb61994571522980f64ef2870c203287d238608c96ca8edf0bfc1af837b12fa2c848704233860208ca146c6e316420a343b7828f01d22382913c6cf0bbe) (ReplayFast.packedGroup 6 0x14f499a957f04762f02610c3b9146e3bfc8f387fd205210ec6f58fd317a72f3c6108bd29bd70bbc07482d920cd10360298bcb07720fc43378095022e235cb65805317960ee41f8866f0af206f42064dcf8a2a3c548f24d0b807a5a5c3a8880b1ffa342a6d3ca37085610dc8ee902900a6020a3e8c4a90fa24ea269ac59b26064792685ce5f23c133ceb4b8479076253b43a44ca1946e3282676c03d0b1a33b48f24ca1898213da57ccaf90a8d2c36041902893af109c3e748fba81245da3e7c5eb2a4506ee28b84ea807b2c344eb91e30376168c8f2815f0eca4774650844f088a479c8ef94db0fe21f9c44193cb21ea00f48cf41bb8376220c87a42df85be47420ddc9d723c6057c3b291dd146e058c287913f03b64b2467985790ae606ec8bb87cf23c23e8447d47cf8f9e42a423e8dc30a9e16348f24cf382be04a40b1913f259228dc0ed94dd0f9e57a40e547cf8f9e33ca43acee110ea4ea24ebc9d702be3a3c4eb8cf399e643d40af87c499e7059c8144c8585b213343fb49d793ae47740af8a371ff22c324ebc15f146e275c20b842d010e40a24ebc9d7161b40a40b390f5244243724ebd0a9190a00440238045233e43d44eb91e70b82474c240803b116e2c343f4850f07bd32860af8b8a961b1204078815f0eae202412e84e1035206ac2cc8b0d22ed275e0af8a37010e111c4eb91de990b057c64248b7897247a445b91e4990b28dc9ba4c0b890246ba5c5ca37010d2d46894854d0ac235ec8f04b15896a478251bc10323a526e6910913e93671534a594951ad4647a21a4c6c7069124562d880b32742135c65047d38c36067a3dcc63b09f11ece36789148eff54bca2b87b2842f08f431782168ecf24040d190248ebb19dc9284705839609c496046ad8dc2373a2c9d3452cb619046a645558c1e184c268944e815f02bc1f684ae89f319bc37086cd0df21f54a3f85b507da4b64360864d1e3e51b2154c6df0ddd065e3dc8ac9169e04b465341878b265b040c041738b66459a09dc4371db901ae35a94f3023619c403589af2e1617741f3813b2762485438e413b8e0a04ec041886d01aa1d74162413b8df2313423a84cd022501ae381867100d605cc15185d9055204ec25841738df601ac38286f90d721ad435686b70ce2369c1f3904502e60b24685915b022505ce152871c80d71ad4a7987050df2046c338806b058e28dc3e990190efd01ae38287030ce2176403582c509624f6472d811280d701ac3b3806d27a64d42035c0ab02364ec433887030bb21ad4a7984a700d61c7490a947f290a1ae4356817326e901ae035807d022504ee72d871c8237046c059857906d219c40c381ed09f2532c9189467209a0f9409d81cb20360914a0e8195032e26ccaba80e907274ffca3d413b830e19c427c923107ca15e4826813b072513e627c818703fa02cc2bc83690aaa25440ba81cb0af224f408d80b30ce2406cb1d92ad283a065c7d24555830e07f42bc893d023602cc1b4867102ee072c80d941d0aaa065c0ca918907ce5534b2580e92ab251ea4a8c4f912a2061c0fe8579127a02cc1b488a70276072c08e817c92a3046c0c381fd0af224f427c901b0aab02cc2bc83690bb25074b2a918889f3061c0fe811b016615e41b486cf005226bc1f285b725163dcc81c84c11cb613e448a85550e5913e637d895102ee04420c3c0b30af20da433886cf030e13e40158029002e4a2c80785a70df62c5227cc18701660da433886cf09f213942d393732ba913e6059867128ce061ca658579209a13e426680e902364f14a3d875d14460cf490944f9840207c41b486710d9e3f248a385a518c20384a0e952a830f046c9f384f90af202cc1b486cf030e1cb466a827713725184b368029162b05144a8418782364f9c27c8555135e061a27cd025020a13e20c3c579127a0e4c08d93e7030e11d22aac11b0c82553480f901a8727046ca0e901a830f046c9f387ab18c1046e059857906d215541c98187048e09142ec8f73246213040fd81ff03de0ba4075947b050626cc0e5811b0052051208dc3690af202cc2aa8187048e09141c985d91ee648c426081ef05d251ec0ff80eb050626cc0e58203005a462408d90e8936749ac94590868d2f1becaab9332830f15e40598fd906d219c436781fb07421adc35686b50d72061c9a98da7004e527c0e543938aaa02cc2bc83690ce2596c4d788a70726004ca389227073622ca2aac099019e037410184f8872707ec2bc86cf0ce24f2c1c9947b05ce0e849348112872707bc0ff80b3135e229c10182472cb615e433882a3072603a427c84750c06065c9be44f9a04a3dcc1f384f887271b3c3ae9559072622ca14bccf3248e155487f8b8b1c2a1b2434b82971a6a1fe42008e5911120bdc34c911113661c8251ec36d02fe531234bcc850aaa2e2c70a8cf31cb219846058b808aab38542aa8e510a3a38c22aaccf3052e34d41b18b1506da0bfc1ab8193032a0d5434b8a3d0aaa199433386631bd632145a88e548aab0a5c69a8b1506da0d8c17f835702fe1a5c72286cb10ee4c5cb0f91610aa91a5e1b682970d2e34d26bfc46110052c5658a8d7f06de491e32d8e589e1b1b2c33292a093a7274c09494f893a715e4059836913a6072a14bc29719e50d162bf818506890a5e58a8d7f06e60e2c3f086cb162a35fc1b9838b2ce2)) (q (ReplayFast.packedGroup 6 0x495c2a440078102477420d803b0002166451b84b71bd603c40a884e12052202400393a529ce44fa08ac1bb227d02060a091e30102477c9569029084e05048f192ad205200eca5890a90102477c029803d2a461d1c3b98147022a045c89f91770a2e50220a0c08123be00ec01e8a3708420504404874b036a47840b590a92a460b96440902882d7125487c41418102477c21084b70002166401e85f9205203cc0a084e1215211dca91874d102a495c0b58548836b10849d2913b02d7145c4dc408180a628dc1dc81b520521104040816b227e373c17291e31b4e13aa172c1b520520ee473a41b5836a5b748f141b5836a42a4000816908f6478404c84c923d228dc8e982d901d607dc4334169807a10dca918751101603bc000859902d213820dac03b007a52c48f181b5205203cc21b814110121d2cb738079233e4ec47e98a57242506d60298a370882020a0a0c03b2962478c51b90f90002166407984370281054601d80010b3200f46f59697285621ca01dc03b07fd050623b8495162a138201dc883007647740d48001036a45dc4dc803d039a05042d191e52d3a1dd49b896e10a9a153c2c891e0828305048f1902901de00f43a98747273a548c8f084171cbe108a0a0c03d1d4500ee01d80ef116d043e2618bbe807726e40a085170a2a477c8f281b500760f2c04d81a9000245dc0e6810f02a211dc0508753034e06342a685a325fe12a20a8d177000200ec0d4803d02a2225c05041518296080c2bb848108fa478c8f083c10b525b0c78082e48283000401d81a9007a05443fa8759028202848ef847708fa47842d4854d036a45dc0e68ee482a300f447d4141a9ce536c8f185a323c9000601e8a37060a105c000815123ba050420681a916a211dc24890a9007632848148445000e477c89f85171c2a02843ab8753271e0aeca0491e5163645da70ac305000200f420b840d03522d4423b8141092242a40a891dd00763284814844523be28dc003913f0a2e031ca6087f511f706d497788fa9943548c0778f4296a300046508140919f3b64b28440d8282000451b840d092243e2206c40d116f40a42fcca371101103618290a900020504260840d060a105c01e80010282130451b84f708ee211c1498f4c881b105c854803d146e13dc23b88470526432c8e99433113505060a0840d215107a608a89a2828307a48f38a370282001c0a88305205247748f083b1082e00f47a380ef08fa06a4a7b85c1233e014496241e9946e0504003902902a247748f083b100020c1420b803d0886477c25d840d2152548c23e87cf0e8e144c3f191e508ca13140f48f62881b070402592c5028347840008305082e00f451b913f0282110c22791df2052145c20687cf227642a43fa90f925de11dca048f4522ee15340ec9016828347840a891dd060a105c8f381410096011402890a92052467c13485c129c9050689f80010282145449e91e4828344fc8f08001060a105c01e85f9088a477c89d87f525de50248bb81b5007a0c1420b8001088a477c89d87f525de50248bb8175028117e689f91e102a247741828417007a40a401b840d0a7a1d1c3b994090bf114f6814803d00ee548c7e98269276242a2206c15123ba00f40d48f4707ff0704854415180020c1420b803d089610f481491df02a244fc28b83ff23c21f3c89d90a90fea52c497781bd11f50ffe81491df227e145c29e8ca0800310348ee91e302a244fc0008169896a478404c88b723a50546029811502d100065a891e50002145c8ef84cf0f55000620691dd00a605448ef8001039a45dc0da944482a32d448f281df081a477402991e3060a00f451b83b9087e110426791e72052006407980eb059650048bb8117036a3e04a0588cf005900068f18305082e00f400081510e8e220c82d902882a34d943b983ff001205425a8cb51227e045420691dd00a605a60b4814496a3478c25c859b081a47741828e15205239145a84e158a2a478c2cd803d1c292d4628a8417007a38c45a891df1ca310fc8f34e458a2a075401e877310465a742c391770a9a44a25a8c0f30b361d1c4098b5100f138c607981d500020aec8214b518c6e1522413d3b123a510368f18b5123ca12e42cd803d146e103489f85151c6207548bb81b5225207642a6820f0b0e05d441390290e965a5a718cb5123ca478c206913f0a2a166c01e969d25de1d34b4b90291c2b05d457b440d946e05a40ed8007041e10348144b519106488489f91e3007a40a4b4b87470ee61f8c5a88e9522ed37ae51b8477090243e4854440d807a06a40e08f4921510c1618291dd146e103449e91e31db630862c6854d007a40a4b4b87470fc635ec8f08bcb89961eaa206c40d23c92c3676d9028881b0c148ee92f3244240a489f84310a2a13aa182ca3700a60c148ef8b0d23ca144c2064b0d989e0c148ef893d23c61084275851702d244fa49ec4c50f5517e6a2291768a7b00f424f848b2152275c8f0440d89d6109c586430580a63cfc7a08bcb060a267c99e85b502321b7ca1f430580a60ee41f88bcb0af224f40298bcb07720fc408d8305243a014c5e5840d0b6a3b4c8f4440d80a62f2c1dc83f10cde3cfc7a081190bbe17e4208430580a62f2c1dc83f1081a45dc01688d7023630848e988ff233e28dc17780e501d20b4c16b83051eaa47448ed8bd10682) (q (ReplayFast.packedGroup 6 0x47720dac03908ba06d48f285612556117401c81b523ca158481481d523be109c26580ef23c602840d48d2b25a20b7c89f41d588ba00e40da91e52052075459b917683ab0f0400090f503561e6413f403980720f0473a80390992000487a91e3014206a40d5917704d244fc0ea8b3723c9075607884b90a2a0792076ca37167100e68ef803923ba0b0c8f1842103a900e68ef803904ba44fc00090f508360b940ea80c99cd2479201cd1df000243d401e841703aa135c161844f23ba479c2878039227e03248f2851329b61fd440a807b0a8d03260b78f511cf203b201cd1df075e000487a850f00be00e4045803d146e3cf4085851705ca47940ef83312982100c06485e92bbe289c39c800f0eea1df417d91d10fce205c10e83db0c3a151a198c50f00721fc43fa87e7102a0f5c2a284830b390b96a8392f129b507568ef800121ea00f48f180a101e206a40d5917704d244fc16f8b1b23ca166c0ea42df800243d401e859903aa479415dc561074e00a43ce41d58a2e042c25b81d50576074c402881309c21524310907a84d3076469592d725920474615936884bb05bc5c541b5a05203bc038d1e1000243d48148033007a01c48f184370b3612e403987470ea24d9440584e108ee09740da91dd29b6565c8ef425da3c213348f441b580e2478c2cd9029086e12e401e800121ea00cc03987511016138423b874d102a52cc2a681151cbe477c92b85130a91045681491e3086e000487a803d006601cc3a387732a0e44fc0ed882326ca166c25c811523be116428986190c4e10142c383b703ae3a3208ac1511ca101c68148a37098201c427b800121ea00cc01e8a371e7e3d0423b8491091a122c24790a923ba10c465081a9035645dca0583a123a501c626b800121ea40a4019803d0b3201c423b84e90922122c85491dd0862143c039884715921d243a6866704121f9c40a8d3b07be152c315864e80e3166400090f5205200cc01e81b500e21d1c3a693650ee6208c40a9507227e09748ee84310a1e536c2a591df07823c0408a425d8b3216442a6857b013228dc198843d23be4dbc289858723d2075c4ba91da836b40a451b825d0f2e0cc47e98269087a0acc8ef90a9037606d48bb425d8b32000487a8033007a4774218850f00e61d1c3a69365102a536c2a591df07823c0431b91e6826f17ac03940a1a3a604dc12e82df0526028420b842307720a0497a40a1826e40a400090f5014204348bb8095021644fc8f18039007a28dc650847b23c232148f4413784ba04dc02a800105ca43d209bc00121ea097409b804905cb02840858e87227d04de09b82dfa052478c01e843710c9028612e91e3000243d401c803d05ca0eec18280a120523284432847705260b7c09b80550fde0fc42ec845885bf000487a8039007a478c1728305014240a465084772b2d04de149809b146e474c9e690ca8143097451b8b3905ca09741dd80a108ee2542050d1e323be12dc12e82e5060a03c400090f5007200f451b80a10eae1d6c9d2876d101604dc270859b0a3a4794202890109d611348f382df0bd10c16210879923bd0b9612e91e301e2000487a8039007a28dc8f0847b01421d5c3b6813705ca40a418284170ff90c1612e803d000243d401c91e323c211ec172902901e202843ad880b096a28dc270851d1f862ce48ef42e5886e328212ed1e323ba10ac8f191dd007a000487a800984ba1d5c3b680f10a1e3ba40048c0a84ff026400090f5007200f4a918ca108ee16a46d1854d03a245da0f2c08b000243d401e8a370216075413f82cb1265074600090f5035604343a381a7031a07440e791e523b6132c0f242df85b2474a161c3bb0092112c39e41e98a9a16420ddc1d90375079644991d2837702648e988ef23d106d600090f50b3206ac0b5c00121ea043425f803d0a2620942a6859123ba05a6a6d8cb11dd1001e51b80071672001c0a0c3b9028224948f44141a3c640a4079800121ea00cc01e8417087e01cc8f387470ee605040a8c019146e474c16191e88283000487a81df23ca541c0ed913e822b01ec8f34081ad2e50ac7fe4007a3ba478c2cc803d000e04540fe8141010244fc8ee91e30856000487a850f1cbe363c8f0851508f247946c1859f0fa1050608a820923ba478c00090f50a1e3cf422391e70dee01ec6af868319bd04568ee91e30856000487a850f007a2b2422391e70dee03b603d8af28103076c076803ba3ba478c2cc803d000f40a4b4b8d0b0ea2116c4058ffd23c25b0c2fa91e8800326e4000800723be3cfc7a085ff23d1000604091dd146e000420b84311619000604091dd0076000408a91e50b46478c6f58883205205a450690a8822b04548bb803d146e5a74977874d05ca00ec01e9523134642a208ac08123ba00ec08a91e5028605d4814814123c612e40a8414180763e040a1817520520cfc00391df146e130c4998147059600f402580512152467ca9187470f4e3c5c16f91e8822b00ec0f283a7226a47842a681430102477400085990b4605d48f188072051001e01d8007215204540f4913e822b050451b80010102477420d83fb0a2e13ac274888108a5001e0a0808123ba106c000800723c613a49108114828328dc01d90f92152001c8f183fb0002488489f81410b464dba0a0c08123ba106c0008599007a145c79187f5102a) (ReplayFast.packedGroup 6 0x42a48f1816b026e03cc0784137800a47840ab91df22764f743a8803b03520284854816b000243d401e95a501e32394814403b82ae05ac8ef800523c2000487a803d0076478c07892c92052108c01980f3026d03c601d91e302ae05ac0ed91df000a478451b8f3f1e8216640b4816f031a42a4078847b2562105c12e418d9dc221d42518ebc82d300ec8f1800523c2477c25d90290846069a01dc16902d63cfc7a0818d02d2168c8f2815702d6477c00291e1007a05bc81489d7084e42a427584e9007505a60ab816b000a47848ef83b5000243d401e92c9205200cc4eb8427215244ec8ba94b10fea1f9c8ee881513d6143c905854682af05ac0ed91df0a2647940d781570c0a478a0abd1df02d6055c0d792c92052109c00291e1007a000487a803301e601cc3a393652db6179c3a487550fc612ec0d385270a2647940b491dd146e076c107821302b24c8c0da90a9284a11dca80854d26f106d60b581db23be00148f0800121ea16ec23d91772dbe54020d7d1df0a2647940ab816b000a478425d8f3f1e8216642d191e30842069c814816f031b079c0c641a7800a478400090f5007a00cc079808100e647743a8880b09c211dc23d94252151063600081db000a43d401e8a37041a57a4ad8932322ee15b4ae28a5107c2061429d4157831a40a40d4816b23be144c8f28157002650140fe816b03b606ec30290a923c6013c0b491dc82af477c28991e5031a40a40ab81a703fa447462b41a7a3be109c0b581db034e05ac090800121ea00cc0d481db000a47848ef83b500be024401e81bb2152024c0db860522ee478c08680f302d201cc8ee8747077a1cbc10c802c834f06a449e858d014206d49be4157a3be144c8f2818d02d6076c79f8f41034e055c0fd95e903ce4df4676415782d6076c51b818d23be144c8f281a7042a40a4213800121ea00cc0d4800523c20ed402f8091007a05640d781bb2152024c0db9177021a18148f1845301e60ef40398157005906ee0b581db0c0a02820d7d1df0a2647940c69029084e000487a8033035200f451b81af2152028465084c50ff506be8ef851323ca00140db92b70ad616320d3c1a902d6076c79f8f4103fa168c2d2815d0142114c01490a91a1e0e7c25283f6831b36c40b5d1df227e145c8ef800523c20ed425d913f02d6101c8f485e70ced05ae00090f5007a1fd4977971282d3077c00291e1007a5a5c3a387e31af615342c791e881a312844f093968183130c13d40bf821a45da05bd215215101c677e8d851af5010e00c8a3723a627348f44039942a1632003c54d08e9001601c90a900e2010c060800523ba1254220938c800b001c0d48071017e45dc00291e5000243d40868039215200f477480d10ed1001e0608039215201c4021800523ca000487a803d146e02dc248849523c64774215859b0a1e05a42a28515000e4b2489f4169800243d440980d18ee6541c06840c1807242a40388043000a479400090f5146e477c28980c1016e11dc248849523c647743ef973113d5030600291e523be144c9b78071000243d405f9177021a00e4854803d035205a48ee84950586478c182859b09d62094226854d23ce597c2f4861115f607f47114071800a479405f9177007242a422e8a37205201c48f184c1092224448ef8427007606a4b99816a8077144c00090f5007a52c492b91dd0a1e2be4a6d4005800243d401c90a9007a030423b8491092a478c8ee800520525a5c3a487e713d6477c01d8c20800b030401c90a9092a477424891e308ee000487a800523be27ac3f2936529ce0346472913e800b030401c90a9000a02c40598495093203440ef818d08c6474a0c6c00121ea467c8ee850f146e479c2f28f9f0b8201ec70840d1818200e485480050166209a002c00121ea00e485480c1092a4774287803f0922478c2158477017e45dc086803d146e034405a81a91dd21dc43f683df0b7e092c00080392152030424a91dd146e43d405f9177021a11dc24891e301a202d40d4803d1dd200143a69697205200fc215850f0ee21fb41eb83b313d6477c1ef8769034e15ec22e8f3d233e170c2e091e72532111c0c6825d039a44fa068c00121ea143c01f842b007a010c0269029233e5a5c3a487e7269e0f7c81f91248183030400b963c81835afc8ee87790996000487a80bf22ee043401c90a9007a28dc79f8f41016e06a47748769034e072423896b90a9a06340e681cf227e0c8c8ed40bf817e479406081a9057503060dd91e3007242a405f91e509961584a5a91dd000243d401e80c1227e042c774876926ca539c59b91de818300e485480bf23ca06dc69540bf807242a40db80bf007242a422e81bb23c601c4021859b0af6000487a8ee1092a125c8ee850f16c216ac393826916d22c7489f863705ca474c8f3846323bd02fe01c90a908ba06ec8f180710086166c25c8099000243d451b81a91dc211dc24a91dd007e143c21580bf09c220249d2938f0fd2536ca8383d723be44fc1d684c91f4603444568a1c817f06ec8f18039215206a422e80711dc212548ee842b000243d401f84772752166c25c817f007a030405f91d304d20a949d8913f23a2467c28a821d0b4214140d74071a05203cc03841b5836e42a201cc099000243d401e8039205203bc0ea91df084e548c0da917703561dac0e880a103d2)))) (q (q (ReplayFast.packedGroup 6 0x2cca09ac23f14e9045608a8135041e2a4208ac1370272079c3208115043a5aca09cd32303cd04d60f38a93022a04d42ba8c7b09d2535c54d857b02722a6433786410d3e0f9c81d93f50ded04e609c953e843b504c37b42158c760aa20f3c1e7153d084e2ba9362841f297c54c86690c5e1a1c46d885683d30d8418141e7952a148454941e580460044a2f824883b704cc8d341d5a07a2c5a0e9cb071c0614e46d641d19e16177a0e7c2ff132107262f784ea838f1b2444341bd8e320d541ac8307185506ee2db85e2836b2b94b6b8a5a835f0a1cb0641a784ce47020c6cc091e4102de53b80b682d70a0c40741698af219cc48a4157ab8a28aa0a8c6cf05c105061af828306fa0d6209fc4ed2659045e0258117037a04fa09ccfdf14bd04de5498135952a147c54741159526368454a40f58af20da40598705069503b62ba956a8193314c8ca40c39986030c62d80c90d9603c46ab813506722bac0768d1301ea13cc9508b610cca274c6e240f581da344c07883731aad03b607a8e0701e2355c3a080f51c0e030c62d836105fe1b2c076835481eb030c62d836105fe1bec07881151c0a19c406489d914761f54b6483bd046a03d4a0e82a3024a0d6a09ac0f11aae045470286cb01921b840618c5b13b204d46e2811b026e344c17f83611c12196c95087f906da215c4ae94c5065a0d54343954f2836186427c4137822a381406480f11aae030c62d86712ce20dcc11a94d92d92381a09ac1151c0a03243328be301e2355c36586e10ff20dbc42b836d06e64f5c6898d93261627fa08ac3fd17c503d607a8d568217196c42d40f5819203d436f8be30d9a030c62d89d90216186431786391c0a364c3388245048e24342da947f198619346f88dc50d9637ec1ba8e08821703d46618be301921b7c36680c318b62764b3883fd1a26381417f863b048a091c2da864d0b1a499c91640f581ea381c0648be30e52355c31280c318b65364370836d06e6344c17f8153283619dc4ae86ed245d03d670380f11aae03d4085941b281a5834ac98d128217330c6ab8e0701921b84b3894d91a260db448f40f581921b8472740f1a6460322076ce0901a309c40b940c99c1601ec064865b1c1103268e686d71be1030e0618e0b0cce48a2061c0c32646355a061c0c31c11031e03d85ee818719841c887d90ff21b2c66140c186e602fe36d9514810310fc99e407181820204038805b0cc64232050cbab047a3062040c05b00e2092c17680810c86192c2f380a102be02fc0608c2d02e205ec8769137203a030c36b86e710e21f841c88e968187042c01984172e264bbc3a680730186031c9fd81d3088646ca060c05b00e223a42c28390817f092c17691ad11d20e443ec87db0f762ed437386990dae02fc094830b19a102fe12591ad220602fc767853322c902fe0fe8b1922ca04cc66840a184960cf48d680b7014240dc0b28167228a488488140a1882e11347498447014102de5438a99047629c2050d1ad240e4834904804107b23b0c1d790bf0fe23bbc07a408180e20bb402d824b237623a41c887db176a1b9c36b811f18d101c603d805a80bf4b1c5c3405b9cae55ec37e8379008501368d1927c80872f3465183fd1af900fe0c0822b007b48bc823826d237900ee00c8093012e50846de8936800b035416c97148003000401e91e48003016c8ee803b009a10f48f1800523c2000423d90a9009e11dc24d9177007e40a4079854f022900f602d91dd0076013421f91e703be0542000c03d007e40a40268417000243d4019803b00b6477421e91e301e601cc3a8880b000a478425a843f23ce13842cd91e503be010a02dc04d082e000487a803f205200cc01d800523c200f479f8f410762143c67991e30986110c8f38fe3233e016c3a4952300ee14f48548fd3038e3ad415987f32595016e00090f50a1e00f401f9029000a47841d8803b009a00cc20b8cf323c6110c8f38fe3233e28dc3f3934f07ae11dc23e90a92b5a06a40db80bf1dd1013602f91e3009a016c064404d809a477401f84312051016e02f91e30076016c97a8017007e40a401e8a371e7e3d0403895232152474c0688eb51e565772038c4eb000a478425e8071009a47741d887470fc6160c232407180be478c01d8a370181017e00291e1009a477401f9029007a5a5c04087470e9216643f180711af615fc8f2405b809a477401f9029007600148f0803d0986133c8f191e5085a5a5c04084eb0e8e15f447e404d807e00ecb6e8140807f00ec076804d23c600ec00291e1000243d401e91dd007e0ec421584790a1e0f5c96687eb0a9a205402d844723ce01ec2a585991a69016e00090f523ba00148f0804d23c611e4287842b23de360a026d2ad00761114261804d227e076c0b78326809b477401d8445146e1d848cf80b7000243d4085805b000a47841d8803f0122017c39987750099017e00291e1076211f400090f50a1e00fc05083dd021600f411c813900be1da2050c00121ea1f9402fc773009b541c064403b800243d401e816b02ae028401d816f0eca47742878ae68077477c8148427000243d401980a1007606a40ab800523c2477c1da805f012200f479f8f410f9e44ec8ba90a927ba4d3c0db875122ee01dc0868733026a474c11b8eb5233e013415c40a1814205ac20b825d0845028601d81a90142) (q (ReplayFast.packedGroup 6 0x12ac7fd42a990ce23ba0e3c131234d00e601c866509b656bca14888c807300e436385810db6198c4434039807242442c086db0cb63674443414987fa0df201cc2a90cde05241f3947f0662190433b8f8b0d76071c19d85290a3a00e49858af0807315c42c085990cb657d401c86dc867715c43208f8b0b5a1aeca3f867707ce19bc2c086db0b3256bc444833b0cb652243fc803988ba3f44a2080388677147470941c782920aa4a3f85810db60cec0e381851801071e7218dff0cb6071a19dc5990b1a0aa40a4947f0cee16046938fd1111249ec43b881b0cb64b8c28e8e0086630aa40a4947f0a3a19dca3f8527052e349c29488910fc20ddca3f82971c2e357c579865b066a3e6436e41498a4a160436d814911121c7a0a4c2a906620dcc29387bb10364b8c19d96032d22199c69d8d911b360524620433b90364b8c42482a90662149c19d8529007d0cee19f9427196632ac394833b02921bc46098a9d22d232ba198d3e311221f8444483450a4e147429283771a76329c6c88d9b2c0605243338c4085530cc439182a88663112c9918331088a112c21f919d1aa218fc8578529156910fe44488911d621f841bb8d4e86630cc4391847886631494652833107fa0aca154c44b03520aa421f84798a4a34e221fd29f087d0aa6225851d0b7e11e49f188910fc214a415483771a9111e61b993471a91112e293851d1b991116293851d1b9a4a4428e85291b8e4c2c56c42a99b8e0aa456c443f887e14946c48d2711121eec65296911b0510fe2928b4c87b73ebc4cb4139827206dc4af438f8dbe20ba0e8caa503a20f6c10e41d183924c8c0e4838f18f62ab421f8aab0b5e04540e88663080a3e1c4a9443f8392103639386410dde504c95f438f871e00fa1edc51d15450e3e552851f154507462028aa3039218e4312803f155a31ec552851d0439072629d8ab0832f072420285750d9a1c9c9b1803f0c5a074413b86630c5a083c0cb889529fa10b43df41978c5a065a0e8c003041d072653b803f0c5a16fc8a981c90b9a0f4c53f41c98b7e454c4188fbc832f2a8c52483d3026608fc18785c90a221f020c3c23b28a500fe56a81870392101401f8a7b0cb618648a58ab3022a1b2c11d888525424a24550873b06da09c417f931106aa0c3c1b18196830f00fc53d81150d9645fa01fc1c9264600fc30c865b0d0e215cb018114807f1014559865b03921b340e88ad30c4a16cc3438857106a1eec4248f310ca6117413886e1022a54ec1c782b306da19c474e806d007e08d4745830913622a8201fc6712e16061c35d8fdb007d0746202840d1566045436581c907b608d433885b503a2596c32d88a52ce22a84b0284eb0c064a74566440d8566513411f811483932b5c03d865b03911016534840514ea14845354405881a10145388a67087e57b4539443f8dc24e9c201440d881a298c08a840514e210fc1348a5c887f1034531840514e21b1c33192a106da0dcc53082ff02a629cc13884238b62459a20fc37306dd10362118a75080a29c42068a5d016e19ac08a8fe7083d10362118a75081a29142028a710d8e05245368a730cba3f9c5308c7f14d5108e2028a71081a29cc32e807b022a260ca78440d822a10145388a730cba103405b80a9083f514c530440d880a29c453985b1127e186403d914b14e9101e2bb89ba880b29ac2028a750a4229a212bc6410d3e4f2c12b440588061c9c5358a690a3e25641be440394de29a428e8a6a87ff1c2448e413983b204e21f8c031194102be2bc80ae87c31be434b425798f6095a1dbc6af076d0f7e7da926081f703ec80543dd8b7a26da1edc5b528050f061e084c928c221e21ecc65b22a10f5e32d8f24877b1c5c78842538d52094a1dbc6a7200d0ed632f848487670c4c6ee429d8cce0a721d6c0550f5d0e9e09681ac86fb0df45e943a182625a521bec32306fa4e2c532437d979e0dd629184ea86634c8c19143278d8a2b2a191c52b17ad0c161b196391b96585a181c6670cca312408d8d8c85f704cc5c091a7046a0f2cb7b42e18d961cec8d3931107965a0c18742df8d964d5c15cc23b2a690ace1598d4112d64c8c6dc42b38566486466f42b38cb636da00dc5b300350aa63208daa81a30aa499180d10565060e347951481a32ebc0c180d119ca18e43178cad28fe338a0c1ca9d0cb6060c64e93bd0d0e0e3c674885710aa0db47a9884924f60d8417f835504e254e44e382b919b103460688625175d034664e818301861b2416f8d8727e608741b682ff153a03440a942df911a1d0c54e82c38cb61a1a154ced919d1060eb228ce9058632740c18c1d153a198415442c3983a2ebc1618ce50c4a047a161ca9d183a2ebc7428ce3058618e4656947f05650b0e54e8c1d175e3a14671964519d218ec1c482ed1efa45fa15dc3e322b109e613c939b08f2262a15cc94f0b6216cc67187b919c90ace0618cb9153a196c9148ce9199e2a7432d91831072147c2918cad152e4c2c8578ce30c3232da154c68710ae57bc061427f8a46030a13dc6631bc109a63358dba84bb199c6414239935e229a11bd3c51e6d0406a5e80872d0e0402115c23b0f46531a10ecebf1a660874061822b1a624c2c55485231a3908ae64783fd177908760618d050a3e3472107c23f04de21bc3cf41e79d223ee420f8fac827306dc42141379496) (ReplayFast.packedGroup 6 0x4e1a0fcc00f130e13843e5884503f2273c08d8a33271229020fcc00f09c24ee44f381ed8d92594a0f1c00f011a024427640e3801e29040078961144a078c50886cb01c624d40f6881f10fa197432f8a330236273a0f6c08d121228020f1c00f0122023c52081e30fb221249c341e3801e078c4c381b11b3e26aa0f1c1b1001e26ac4b089311e1253d2071c00f011a023c4b080e3130e08b411d890e81c70a4c03f400f8362003c07141e18dc20ce440c418b8262030a071c18b01c601fa0c5c18b011a023c8cc80e3122e022c047893911ce08ec14c83908317038c48d8965011a023c0c541c38cae1a4437e41b98dbe54620c5c93b0cce4b3a071c09103da022c0dc90db0372022c04881ed01c61e6c0f190d50316078484781c321b2145411741ed81c6062c0fc84cd03da0b4a0fcc1c301c6062c0dc81f905a64d341a5808b011e078c85a8393011e022c9a681e1211242ec2d490b70a3608ba1a5c0e524d50b4e04581b9011e42f20fcc0e30316456c0f6c2d30372023404590a08387062c2c640e3831606e40e180e306d207e42bc80e70326072c0f6956f08e9038e0dc818b03860da40fc857920560234045808f0696425c0e58f8f01c602340459605213655740bb93e68697070c0dc834b06a651ec1e491f4869739bc0ca81b90316070c0fc811b0af240ac1a880d52d560d2c478824f143212aa1a8c1950372062c0e183690d9a33548158351201e49cc1ff43518112065440781f90af2122c260835109463f64028955d0ac658120fcd02b0122022c047946721720a0c9e890da838706e4048808b038607e419c90cc83f3062c0fc43c98116023c19c90b28387062c0e181f9879211cc1e3960483874f9c0dc808b0122023c85c944f21b5062e0dc8089011a022c04781c30332062c3cd9097050a0a0c25b8de703f24f9c04481990f360234047808b212e0a0c25b8089031606643cd808d011e022c84b82850506379c0fc88012ade58f41f041f983f204f423592e8896f40ac23381f90f560f862b983690332062c63085671dbe1afc16488932985070e1f0811b1b3a0f8408d84b7011a023c516898103862a7225bc091011e4b721f0c1b9011a022c047852b099612dc84b965d213a0f8429e44b78a5612dc265c08d011e270c10e80c30cca4e0c3648ef6845f26641b98972837306e4059822f140e14142c189ee845f024426589c12906272a0dcc1b9016615cc27c85370ae602b4059808d0122023c290852b0a7615148cb918523220b7499f915f01ce08ba2a2c08d011e136c4b693830f9a22448ce89be8a7702cc29d84db0a7b0dcc4b6453b811a023c8c282a5231914de9d5916d2c3514ae046808f131e25943328527a59e24ea290c5730112379cb5c84990a12581227cc573037202b405989c30cca13e429080e12d721de4b02452193360234048808f0a4113e64cd8089011a0244787856b0ad2142c284857b09324ed410e41b9811a024404784f9033206e44cd8521943e08749c3943b270506e60cc80b307c206e2282c08d1386287c2ab8a0689f3023427c8a07180227ba27cc0b30372132e048808b261a12ec3ff931722c512de0dc819907c30234048808b011e4c343ff93b9097626049c189a683730234048808f131e272c9c3948310a227043e68199270625b2007c00f03720da425b42d3aaae55d499841b98122022c04786fb0df23c0c0dc8e9f07c23aaa0dcd3db1e05003e045808f001e3c0c9ef93db1d3d003e40084cb001e139c04493ed0e4e1b34046808b011e0e7c0dc883d212e0b4c84c400fa7da15dc39386cd011a022c04785ab2d9a08041cf81b9212e003c85044cb8996244c28889448997132c25b429d8116023c14e44cba7160d8c28284f90262132c29c896889f30d8c27c45118d92022c047829d0cce4a1a282c08b011e226444f89310f961ed414e44f9811a023c4918971045a08ec47b41b1a64606c21f0d57507c113de0d28f02896f20049f6412f825e04520d8c4b711b229044f389610cb6023404581b0896f080c25b44eda546279a270c93112c1132e3e48930897f24b43e544bb8122022c047930d26924e1a25bc4b72646280428e89e6896f4c8c51244b5a20645140b09036895702cc7bb92308947041c27886731eed089e11382c089374f941644499805a22a4b87433f867e2d6a24bd63f0059125613391c689232fec5f58bc1090e2eda247c6fd26321f0c17c830f178208ec617448d9cde01fa023c055008e114a242d16b2d16046cab044839d923b2c38d44798c4a18bc58742578146058c51a41018aea095c3378100857b0af41cf43458bae1912050c345014233421a2c23f0689112e2e5933d20c1111688d8ede87572c8cab242a386ca0eac1519688887f347c1b98d64867f2b9465e8ddf26263432063c43f067e198c063433f887e148419f844b1c1d10fe19f807b2d4238ac3319228867f495c21f833f088a148436b8479041235743408be888f31114225c65b018d1116222844b289237da225c66f087e0cfc03d853709d613a410483e720be4b0c369809b0dce21a443887890f761f848188a9d16e235a41c592ed2d220db40bf94c51a45111621f81fd067d10fea248c52868b08ec634433f80f62fe419f89c50cba4ef219fcbf90dca196c62b807b239a1b54577947f24ad0cee31582968663))) (q (ReplayFast.packedGroup 6 0x105c2f3807d20a60ec4263817d2bc239f492296db27ba1d440848093140627a486985232a45042631e8393247e105c2f381610762131ca3f817d2bc24914b6d87f525de0fac1f185b52cc201f482983dd1f2e1b3c37188a3021223720bec5b502fa59821d8c5b50c7a0e4cb30807d08b10e4e31e8161081648444de867c839b4f24195417dad9e3da490841618c7a4942090c12102323fac0be80ba82133e5c0848121024a04648aa918f222a07340b093c086a7198c3638cde86a35484132434d8cca136c09a434ba2fa0f4465a43478d5e1bd2175c6cb0c72137cb7442e58de21c24b6442d38a5a2fb214eccdf1ae90a6670e8e010a462c1214acbdb07aa2f82117c5331a2108b633395fd28a507e6312956483db38f463d8e3483c7148c70c41b186c64fb20d0c66719bd04368f88295235902963618ec88013002407f92108013021c04187fd008a48dc88a80a5249a002491f82e502de4552004c0a5249a020c02280130ffa021c90a8009246e4454287815f21a605bc8aa95070eea3bf49a7906b231e07640d08e5f0a9a491423e83b1097a1192004c083002e002497a40a58106005c0528f15247d02963b087fd0106011488a9237237e143c20d837d194e08ec11f8c4129a20aca004c083008a44543fe9237010e057c90a90d3035200248c7810d02de07f48aa850f1dd207343c187690a9a1dccb4e924d247a50fa004c1a901d2020c3fe9237005e0044043921521a6078c91f8009249206c4260924d248a11f40f68757014a0a4c90881fb05d507b69d294da80131ff491b8083008a4454043815f242a434c20c800883c7134492841d580f657120e4c49b2da9070e81a8bb6836b33045f08def0392030c0da930b0385072637096b30c8206d466041c38a522ba20dac3fd1bf906c6262920e834b398c0b28eb6826b580ca5440bb95fe02760d281ed013a075409a81b52b8a050c05d815701ae03e42389108826b027458381ed14b6070c0d88ac5022a2bccae28135162619c499581c903c64c44406830b2cd20bdc1e5837b2b6225f42f196132836553c7e3413595e607b40d28ae514b62c5c08a8135107502762b786f9034a2b9408a8b170cbe06c4562872b0d961cec41881f906ca276c04e8b1283f306940f681b522f6055a0d2c1b1158a080c2ba81c303622b1439581152b8a06940e486fb06be4f1c589822d26c6050c0fc422d962e06940e486fb03622b141af93c71626197408a8a5b26f62e0457941a5ab8a06945468b170cc2508c08a41a5ab8a15d40e181b1158a04541b286730286069437c8d9502a208b20d2c1b1158a296c0e18115160e06140d2815125f208b658981f9826a3aea0d2c1a51d71070e0e195c503db06c41018ac483872c5c0e18b130cba08d40e281148387070c98881e2838708d408a81c3022a08b40f686cf046a06c456286fb06be4f1c0fc85d70bb6174418482f712fa1dbc766909f0446080cb6884051e3606d447141f98df606c40fc8ac4845b07b4367823503622b1408a86711d16072437d81f986e257120f6c235022a54d40f1cb170cb63ef408a41c39d1607420d8cb170cb603d66dd811481c7187c42740e1825203d204ed53b14e902463128a08811f23cc8c1936d0e8659fa046ccbd167a0274612408b953a32f459e8ce1192628fc612408986263b32007c0c7001e06c44c981b1001e02244508523133102260d8800f01c24e2c4cd89930a3a2662007c0e30112003c45c8511118902260e1808f03c602240618a07011a024404592a310421e4497680d0811f078c04788510f224aa2047c0890122023c0f69387011a0244505855b13f907b6048808f262e07b49c38349145907b641087cd262e0384393800f09ee06c4046808f045a269c9c1898106c2437c4e581ed13c5078e0078091011e078c40e8845270e23520f1c089001e232c04680910ab623220e1c00f03c6235400780890386232a0f1c089011a024495487870f224c5c9a189490d961bf432d8a0a83870244a4140b18d8e0d32044c089001e024404781c311aa12fc05841c3811a024404781c325521e343c3884527724e1c9c18980838706c4046808f12ca269c32d85268163003c0d8808d011e22f49c188be8113038400784f706c2022405881c3143e15bc400956a83870d84070800f09ee0244047865b270e2144424879110ae4aa446687270ade276c4688cf1116902c60e1865b097602c446041c391aa272c954929326fd02c6048808f25521e343c88845038502260d88091011e02244d3865b270e21141fc893a811303842b8800f09ee0d84339956b01121aec28480b1143e27f42c086db03c502c6048808f270e20b432d8803294221dc1b686c9032253cc4ee4089811202c42bd800f03c7024404781e3290e4e1a058c571001e159404480b103c72354071c78f25510226047868f0d2a1b641a3916701c2003c04488d525521ee43c8834d145902c623485710122023c32d93872a0a2124416836d10ae064433980b11f1212c41f68d9d10ed03865208091011e196c9b586cb12c1003e07187b5001e038449a86672306279a071c00f01c20a7449a40e1811a022c04781f903c6066407090970f36546c85040e1801e07e40f180e303524a5404480ad014e03842c4858b01d60a0cb0641e3801e28440f1881d108a2904116c091011e) (q (ReplayFast.packedGroup 6 0xe9c181438186fa196c4aa8347831e2a7432d8380865f179c0c780bd0cee0df43128385066e0cbc54e865b068d0cbe1be8625031e1b2c42d83fd065e362a1c2cf990eba191408d8d8b10b50e061a3837c831f063c1c083890bce19dc1c2837c83631bec0d8807e870b18948bf82ed1f050e061be862518261b2c62389f3206645420c7c18f192a30c4365931b06f90d7632d8d4485cb1bec1724347992a5364a13836105fe024454e432f82360aca181c6ad007d09e613c818f068e325433786730566304c181811e84f30d1c6528659065e19c454e82b324320c0c13c432f86ba0bfc1a389410e2e1c2432c80bd153a19d41be8091065e32ba1aec347031e325464480c109d50d1e0a482b3031e0d1c6a2898d0e2e1c24380871513b630c405e865906fa221467b82ff01220cbc6a143478d96196466f432f80c21bc2181c62f06f909e62d88278831f4c8c05ec0c7196602f43658d47031e2d541818cde8647212c44595b50925063e0c783230565063e0c78347189219c4197950d0796076c6cd4347817a351c19fc6cb0341063e19782351702366a05eccb321c22d5405e8c491b3604cc333942307f234243da80bd189232cc4be827122260df205ec0bd05660c8c65940bda1c20cfc6d983471a120cbc37d8b5519660544035856f017a0fe42d688451b7e063c3284347867e36cc65990e116aa1b2c6cd96910f864c440589381056601ac6c6433f9b7e32cc3659033111256bc27543038cc60c0c159432387fa0c8a197c65b1b7d0c9e7408e65074900962ba802509d24132190cdc11ffd0ad626387a881e3148c07842738b6e596c338941d005a41442f24109840a0ad46e8866506420424139823519a6094c6b394531a420d841b7836d03c10c860848273046a334c1298d67056a374433294531a420d841b7836d0dc2257417f93d484e704241398e29064e0c841a3970a864f0ad46e88df519a604241398e290ce20c842f283cb1c5e197c0e3833915f50c8666986cb056a37441398e290c32190454584ea856b334c1398e291bea0c8415a8e2286430c843938204864309cc714810902362dbc6fa813304a6359c36783211c4615d49b196951a410c861398e29056b14d4299853115f60a5c98584ea84e7334c1fe8bf28213334c0848e2918d6067c08482731c510426635810918d60ad457d83211c4614d46fa432197e62bec669823b0dc20c8427583258c825aca190c66700de18e413787a510be1a1a15acc6b056a4e2c08442b598d60ad4084c109052d0ad67118c6b17e64c2c27582eb19a509ce3178bf284a74c8c102c0c7052d04266698667021208ec5f940e384e603360668d5b01c618fc8578ab718f6081406140e381c60ce418640e3856a325c5e18d3b0c72038c0668bd11ab5038e8e58d5880c316d417f86fb0c761b3c371833901c6598430784d127920184b8840e38b6a581417f86fb0d9e1b8c18b835d1d9a049438b94430fa903365e1862501c635640638d5f064256fc36c85e71aba19dc32d8325019a17141298d54819b0ce455b8bc3192e56fc3208d3b019a01bc65d81131446050c5258ff6864b357432d85e70cee2f0c31280e31ab2031c6af8321192e56fc3ae8f9b0c8234ec066938b1446050c5259116864330d45e195bf26350b961b1956a856b196c6ae4273818e357a071c61b0cc61a1c42b8835192e038c5e14253a506030a102c5291aa9061e3338186839b16cc557417d9cba21b42f240618c1e5054030416185fe2c8414583832e210486122935c822356c48bc812503ee30aa035c57500d60542086d5632191042603d8326819b51bc06140bd9b3632cc6c681330cca460c8d3931905c221143a1869d0c320f5c6df408b8d9e2382007c00f01990036007800c8077022c2da863d017a5b3c08485dd0e121bc438a8701007601ec00c947f021a098413181210816565c3049385022205841908381147603ac0ff820b0f56424c50b820512ae0cfa0b0d08528661e02090c2630c7a16d43008faa82230ad4909410d8c7a16d405e803b0212177438486f10e025b3c045823500f61b3c37194cd0c1e102c9e4867d29de26f45bd8fd3181a2edc5d1877f178104262da863d017a177438b96cf0dc654c40848325299a183c20593c8821316d431e80bd0bba022c37196cf2b7200ec38b82b52a620bfc426870114760e0c1c287090de201ec00c86cf065e098403e810900a2094c139881100fd042625a8249214a02ea05ec63d1cfa1b8c01d807b01163aa408880190c7a02f42da83e307d622b451d85db07ba3b043678120817b102c01d80190c7a1b8c36785b500f639f40458ea902220f8c1f588ad14760484451806520120732045c03b00f6006431e85b50d9e1b8c172921f2c4642ac1f1870111ba022c2208121114609842aa8232811700ec00c921f2c461c041f186cf0b6a42ac46e88ad0e2e18f4b8582e500f651fc37183dd1f565984451864d164204944768119077a4aecb0b96fb017a022c0848b311a0231dc9958c2e82130f2c08490ef04761242084c36d29d6571402c8a2f0732082408695d121a100ee31e947f0b6a1b3c3718f97018e0e4c1ee966102120b9490f962321565c2c1f18717164200ec45188ad11ba049408c83bd0a16585c88a80bd2576022c8ff8fe0821318f42da83932cc248fc0b080c728fe) (ReplayFast.packedGroup 6 0x1b34221864a82ab00440778f6b2202144c3618ec481df00440778ea0829700447bf86cf0d9a190a073c0111efd017e073817102ee04a40ae814b0c32055400887110d9e1c4c366870f0442092c46989f705b601ec8fe813300be43cc261845682e3057402d817103110636008826b1ce5062635186ab0666052c00c86190d4e1a8c0c489050c1d05de0ae817580b605dc0ba418982960526367814882df179c602415d8296016c35587130d9a05740b78e7f0312398c28786c303aa058c463852f1cce57a418c82031cf60d5cab841898d9e11120b7c6cf088a05740b3817482bb1b340c6414b82aa00440a584431efd052e0aa816d08ae055420b805b0d9e1b34a18911b0c86179c0ae814b02de0cf476f81890d461aac1cb90e5034506260a5897b13ea06944148ed682df052c2f386cf049650c402d80110e261c3c0af8177031208844fb82db034625ec414816e8313052c08286a70d461aac30b84c7070d05be4fa8ed682bb016c008816f02ba3b9a0b7c16f02eb0044762416f8d9e446c0b78f590d9a3bc42878167018e2bca0b7c05b002205c4773416d802239ca0aec6cf02da11120aac03f1cda057436784c324c24bd207cc6cf0776122c1fb40e780aa004436787130e1e092c9308fb107ee127c24d405b80223d82024cbeb07aa2f72008c0e700b61b3c366864b00b605bc07c90cf02aa00447488fb901fe3974043921505020aa402440f982aa016c35386a302ea03e45ac8e91002e4ae20bac16f02aa016c36786cd279e191c7dc8e91242a39747d3804882df055402d803f0d9e1b340b786471b6a3a4407f886d01063eb400b841108363ee20b7c0f902aa016c36786a70d461b3430795db02de2f54748416f81fe21ac043415582ea016c0aa8e6d007e5b740b7415580b605d472f87110e1e06240aa928c831303e402d8069007e1b3c1f7906082eb016c736805b007e05d42138fb882eb016c21d803e82df10ec2188fac82bb079c0ae839d1d05057620e84291cfd055648384a681f3016c73640e780b6025e36786cd17a9012601f87110d9e1c3c7e58e9108323eb41f790e711fe01244584093883600fa02dc05b0023004404b802301264b7ca1040a5963e055202dc0e700b64ffc16b82d50d461aac0c4832a80b7039c1d1805b014a03e473b40a582de111c0ba8eeb1f1a145c05240f981ce07ec1cc83a302be105c38886cf0d561c4c383870f01f23c84796824b22360a8c8118ea505265aa4241886503563c1a07cc0e704121b3c36688cf0bc2256c11f8b1f1c59039e02d86cf0d461aac17482f301ce0e8c1cc832d031e057488d80f91e410bce0818f5c85d3016c17982e903521b3419e892b06ea3a9479689a501f31b3c366830301f10dd6366833d0c32105c36783030176045420283f110ca271411d963286071c4438987070e1e05940b38eeb2442120a179c6cd26cd0ba638886cd0e1e3e74223844f1d1e12c417493670d9a0cf44e48f2713a90ba6366925701750b9e71685231c2103e605d811501f21012159c0c72b89063e0a187110e261c1c366870f090639dcae280ff1d1e3fe474984b124ad03e611f89c480b7031c02d40e781ce039435186ab01f1016e35186ab00b60394073886701f30e8c1cc8ef90659016e366805b02061b3c07c8c09056603ac0c7805b0206102caed84c7273103e6366805b0176040c38886cf0e261c1c38780f905660bcc1d18f951e42234c8fe911b06050ace36682d505ce0cf415940f9820603e20c6c07b0175016e02d82e903190bbe3098c04831b0dd41408375018e016c38886cf0d4e1a8c36686a9180a234c30995db031a131c26684d304121594ae882ef1e5e01f44f28a1a85df1b3c3668155047e17820c6c375018e0632174c0ff020e11620c6c335031a07cc1744281866a3e5202dc0c700b61b3c366840b031d016e02d81030501017e36786cd00bd0a0607c82e703e603aa07cc6cf0d4e1a8c366943305020bbc13c80051809016e0af84170d9e1b341ba80ff020e03e4103837d2b2e11dc02d838105263a444238eb287031b3436781550c5e17821bec7110d9e1b3438784ad1bd21c4438784ad0d9a1b3c02d829306fa234c8fe8381070a3a247df8ead08fa076c43243858d9e1b3426d8c030c5e39321c0c6cf0d9a15021bece911f963f14ab38eb286eb4f1443386cf0d4e1a8c36680eb000a063e602818e86bb0904677432f818e02ea0c6c6cf0d9a092c0c643039dbe04c424142b38d461aaca0342798d9e1b34654418f8cee3f520a4c6cd180902f66048eba807f02f49918149007e063c2754149817a4e2c0a4418f831e0d74291814904f202f45a782e519fd063e0c782b306fa0c0c1979670856702f40c786df02921c9c377818f06060df405e86190c760acca358d4486bb0df4181818f029202f4197835d061e04b49c5803e86bb0dd498883030d960d7439d43758606063c05e8149271600fc1be812d065e0d1e3de830e865f09e405e8235047e5b2415942e58aee0b920c7c18f1b2e052405e938b06ea00fa181c0bd02924e2c01f8375194d052618182b3065e0524068432f86060cbc4d08ca6865f05241594303860602f431d90af189d0c0e0c78daf1342365a0c7c0bd26460cbc0c785e7017a0d1c1c08b531a8a564c68382ff29b20e441b687d9298a054c3c4817f2836))))) (q (q (q (ReplayFast.packedGroup 6 0x2f6039805502be01ec01f840d0e4e166405e81ed017e35bcac986651a5202946ec40bf80e601540af807b007e02f4206812d0d96032cb4a80bf1a51032e03d803f00e635bc32080ca817b198c008805500f600fc09687270dc25acc30c81b5234e508c8e5829504262eea055c07328322df46ba8ce1025a5a5469780ab1c8202f433180bfa54228f41f940bd815639046708b7d18ee18c470140ab99c22df40558c772bfa199c5c08e028157015403d80731aea2df405e803f28fe0a5ca6c836d09d219bc1f392c319c204b4b4a8d2f05fe057c1b08127268a02ac0a98bfb067a4dd49aa8f1b054a534a05ec0731aea5064b318dde80f7057c03d84170a86074a03dc07b0a5a2daa03dc2d300f604b402a872700e614e407190a7072218e468887d921e21eec6e1830f014a08ec62c407b8a72330202ac0bf00aa01cc05e8cfb169200e46b04055817e02f402a8b35191a00e46664055817a02fc02a8b3f0e462daa02ac0f90d96055403d80550e7d01ee1178d2e80ab196c1b9969500f64eec02a407b80f6391a0aacdbb0cb2196c696872305f20dccac99695263e04cc11a8e1b2d9237fa07cc6cb0cc61cfc1fe8bba817f02f40398d6d01a2087405f8e3509de2fda05fc0d100e602f410e8d6d16ea0dccac984f31c6e031c58086e31c760ce4aa240bd818e02f45ba80bf16fa1b8407c833914a614d45af40f985fe4e5205fc0bd06da01cc5a480bf16d502f603980c7017a03e436581551aea30e40ae836d1ae61b2c039865b266e1b6c6b0415d85fe01cc0a9816d1ae609c42118d6e82ab031c05e82ff02aa31c40ae8e3502ce054c71c827109260de4428416782aa057471a80f906da198c1b7415d818e02f40aa8c711c7603e4365816d06da38e432d92a082ab03e436580c7017a01cc0aa815d02ce0db40b68e470cb60a720b6c01105fe054c14294c32a9e19c448583610df61b840e7832d07665b2451d87d5024a23d20b3c38d25421f5c32d927b2c5505761c887d9206631d20aac15518e60ff45cd41558d960bfc0a48663069202c4950882d0f220db4a61815302fe553c13883a70926391c58286e106720cb20a4c6cb1c7e04ee81994f481f301cc64d8a9d0cb6337c06880730b1a59247e889671d3619f205ec073017a326c0d086c9198102f603986cb027602f407c81a11ada35bc320803f05d62f1a09dc1a11ae903e633386cb0ff21f641c880cb80e635bc06682fb1702076c11a83cb1bb634fa05ec07307fa09a45e340a58022084a03cc23f10dd01ce99180c700e501de1fe8b0280e701e467080771a5e0be40398b7d1c06017c2008e410cca01ac6ef40799c7601dc6978b7d0072387a03bc07306f6391c6708b7d0cb60bfc0a9827100aa444203ac88517f501ce5fd8c770cce506439d931119c24c6cabe829718da34ba02fcce100b70ff45fd40558266380a027c23d04dd00de0b480a8805f178431780a4802300bc02d93f50022031c02d86cd006e571423686cd04060cf201bc05b02f600ba008c02f11061c3c0088713006e0b2406386cf0d9a02f201bc1751d1e00ba019c42b007d00be03b805f00221b3c36681490bce013c01b8e731e9e3ce4b8d93a326ee1d1c01784171f52192c7bf402f80221b3c7b2807500f23c74017803302be446c0a28ec4806f013c38780110e261b3c03b8155049627dc00a82c524c2446c0a485e700be1b347ba8e731e9e3ce4b8d818d1efe192c20b80371ece3abc4c489f11ede02cc02a8737028e4f7476287512b4900de01b84170bce0154039874726ee087a02ac0110d9e057c0b384451d89013e02f80110d9e013c12582231e360a4c7d8805500a23dd47398ea11ece3b14240842d02ce211a027c1490bce01dc02f80110d9e1a9c35187130d9a1c3c0aa8f751ce63c7479c80350436057430980f91efe0a4c1648bd51f522f243a784090e8e18ac2e0937723fa2fd47b38259009e032c1fb84770a3a04ea0aec0111e3a01dc79c8e7300be5c6c36681490bce1b3c325841704b505560088e731e3a099c79c40f980ee00440c081550d9a1b3c0088f1d181218ac07c4155818e09e20a4c0110d9e1b340a4407780221b3c36680770293190c6028f7e80ef01dc00881771efd02360638c0880ef0044739805f1eea10e401f861918863e1202fc0111ce601dc046805f00223c747b3826d0b8203e636786cd12fd03be30d833a812f143ca11408d80ee025c21e815d02920064008816d011a03bc07c81a302aa3de207cc05f00ee004436786cd1ed63c74136803502de3eda077c08d02da017c03b8097087a004436786cd09d2127c0778f6b1e3a09b401a8fb70c360292046c011011a122c7b7408d802202344c48f6e811b1b3c352805f00ee025c21e815d0292004438986cd0e1e0b2407c899f24ae3c747508ec515ba02341ae8d0081f300447b787110e2603e445d8b888293186435386a305c618340a44097812e01da0aec0770c321b3c35386a30d9a0bba0a5c0c718f9039e082889c80ef017c0088f1d002239cc07380111ed60574008807708923dfa03bc14b01ce057400884571ece00441d7807704ce062203bc035082e179c00880770e8e4d949bb817103133ce40bbc5f71f0901de20b801100ea01dc077815f02ce1f147624171843652fa0aec0e7002239cc01f8011084e3daa073c0e70d9e) (ReplayFast.packedGroup 6 0x2e0416f93192bde211411a8c3705ee2224b0983610212561c6b441118cb635a2008c0110221089e008822684a7004415e425180220f0211ec011091108c600889de845f0044800422d80220a32111c0111b29087e00891ec8427004487b420f80224baa0fac011212907b6008837083cf004414741e3802213f20eac01119a9074e0089362839f004466441b580220c7a0d5c011230d0696008917883470044305419f80223eca0c7c0112011063600888f4831300443034177802223720bac011063905c600896e282df004413b416d80220e7a0b3c01128e905760088f5a8233004408c415580222a120a4c0112b3104fe008943682570044980412780224be207cc011078903d600883be81e300443f940df80224a9a03bc0110b4d0186008871a80b7004436040558d8e1562020c3130c65007694684c32c2100360209323001a007401f804100aa35b49c58abb0a72033202ac00d007e010400e853101990036020800d268e010400e8d61019a015428e8d6c80ab010405f800d80820184991801d1ac201545e380412646007464d8c7b1ae216bc36d800d047e187c3318fdd218e254c4158c39106620c428c8369129a016a030c055003a01040309323067235846b692b3178e16047ee8d7080c3015403b801d01be336407880610b0235b2078c3fd17d9037e00e804101be358419b93e917da3f7412940df803a01842948d6c80c301040da851d01e1015600e8041264635ba00ec05506a6336c02086e11982007401f832501be034200ec0f500aa0d4c66d801d19ba010431d8cc1175a196c4a5800d0c721a1c42f87e106ee323437d80f90e4e101c03086f681f314c4068401d80aa03d41a98cdb175a196c02086e10c4a1a1c42c8855106e49ec07c801d199903e6020803f064a4c8207ac0551539037e28e8ccc80ab0d4c02a40798c5e01e4a4040bd8c4600fa04ec07929e9026e317820e80e714fc01f405580821b8419f805527160524192803f00e62a0c29c8c5880e701540a48041001a288c37d938b0dc20c9401f80730136107c28f8d108137196c14c40738292003408d8dd31b75015619f809b013a015405e8073007d02f6020930b1602078c0614073801a046c02a8dd70d962fdc31c8a8a80ab01cc01f853f00e600fc006811b09e227ec3658041017a0ce456d84030cca015205ec041017a18ec065c677249502f6924863917c2147c5f6407380824c2c05e807315d102f60208535036902766388c590a3a319204dce350136196c71f409b8d9621dc93d95af1c3501d61b182ff00bd01ce28e8af480bf08ec365914e80b735bc6b98cfb05fe0c8a020c0c719c2010402d8e4080ab18e49cd404180be015400680411c8e1214a0c86710ff221dc444882d03d20a5c983950e80bf01540068041090a50645098245048e387c36d8e03266e147c42d836d007e0f7c45940418082377c3328d2f19c2506400680411bbe1cfc6ba834d040638ea02acc7700e6003402a93291aea545436d8e1e80ab0db4723800d06c631dc0208fef1bbe0bfc1aa82711c061b249b688f308f650b2020c0551c8201041f3803f00be003402a8e410236380c364917f18ed01ce72380751a5d0106723800d00aa3904b36811b18ee199c02085ad0d7a16dc2dc83051c0634bc3648275285d010600680551c82391c08d8c770cde178c2ee82350c32010407480d7257a026c6978275013a00fc3b08c2900e634bc06b80e91aea494c178837323e5026e02080551c8219bc2ee86190bc608d4006811b18ee199c03f84e501be4c9cab2404180aa390433785dd0c32178c11a800d023631dc333857900820d8c03f813f2aca215c3d882a10536026c13884af2c1a5644a1e40419a5e003402a8e410236010203ac07519c1027602a8e410cde178c11a8e47001a046c63b947f04a20a5a039c367278e38ec26f8ce10cce1efc745405f8c722fea02ac231001a015463b819f19c101560b48e46808331dc1168ce0801b031c04e8a0f16fa01543658073017a017c6ef873b0dfa21dc988943524f620b40958e030266076c2008b812e0601041e6869d0d3200343d68e472a7211fc39082cf285a1f1a03dc4d9007d017e063809d16fa015436580bd1c06017c720930705f5015603d80c700aa4e2c670407380e601ec02a80c7271635d205ec09d018e196c723409d80f64e2c02a407b80f6027432d8b04813b01ec574807b00e6045402a80cb1606031c04e80f51506103401f872714a604cc0ed9423079e02f207ac07b00e62aec33380f4819701ec2df807780ee045205ec1d1014a2b6a03bc077080902ae1e9803e80f7031c03d803f00aa01cc05580bd01f2049c64d81551ade19040fa8c330195055607c8073024e326c09680bd187201ec01f8055015631ec6b88241239d049e09386630b7e01ec05e803f00aa02ac63d86e12d66306c30c83910fb220d43dd85c71d324302093c07b017a02ac01f80550b8a1864320811f18e503e605e80ab165601ec01f805518f62de459a87d316ee02fe32085c4817b01ec01f8055015631ec0af8073081a02f45bb8b4916f2198c36386d9017e2cfc1b99336817f02ac05e807300aa057c03d803f18f62de42068b770c361c9c0528b5713522d7a05ec07300aa01ec01f8c7b017a326c66e86d929b259ec1b68c8d06c21b8488e83b3039d)) (q (ReplayFast.packedGroup 6 0x10cc01f440b8a7200fa203c4df007d100e217803e87f310dc01f43f78a5a00fa1f9c525007d0fc6298803e87db18e401f43e78a9a165a1e9c54d0a190f462a68470879f153423943af8a9a4d621d1c54d266100362b3800c872b15a400643678ad600321a1c46700190cee2ae800c866f162400643238b1600320cec19d001906660cc800c863f142400642fb8a16003216cc57300190b4e2b7800c84bf1be400640e58cb61a12002c0e500090486090825e815f19bc057414d86c6053214dc2d928b201b437d867d24a60e547304279903241f2002c0db000909d63638c44849b1b2494e42398b7e1eda048c09104ee583cabd886111a60932048c3a304720e1413a80910176085c090833f04f20034301824721560a041cb4279970a0e5a048c20504ea0d8405d82bd2c1e0bfc048427584ea1be41ae960f29d6233c2b7815104f109d619f94eb04720e14006835d2c1e460c43e8845103e09d213cc73f06bd09d6b0780bb1afe0a6c1a0928e8473233c11c800d2c1e53ac94e8396847301ac1af960f074653ac3fc8857072e1b6c99b888706e615ec1ae912725ca08e210bc5b50dc60a72047c3d301760f441ae94eb067e0af410b808f04ee0e14337928922fe4cbc11a86192a1e08120e9d67b06e61a3c34c8342836756d4a9c419b8c5a00fa066ccdf193d01560668055182d0646068821d1d9e514a0c2c44b007d0536183919a81934a841be404984ee26140248d78817706141d78185029a003405d833b032203241d282a30e5a15c413c81d306e60bea0c8c18505460614064814d001a15bc32c832304ea0bec17f83a504f20db4a62815303360a0c0d9902703220fb44da4279866e02ec19d82792622203454e83cf063d09d654e80bb06760f3cb4a414d829a0ebc0c2c0bb067657fc19b414d830a0bec19b814d01920e9454e80bb06760b4c13a82792622203418fc30f2b3608d41e5961329b2081213cc0bb264a0cea13ac36105fe0db41ab817f18020c7a0a6c18505f60bfc1b083370d922a7413c9317063e160cac296090299061619b86c901760cec0c283670e7e02ec19d83730192274c54e4185866e02ec19d8373030a09d454e40c7818e5c9a1f2c0c7240509de063827687c3031c8ec41c3818e070a1edc0c7091d055e06381568087031c02143d7818e34f21e9c0c72aa10f460639340879f031c8a643cd818e58821e4c0c723f90f160638d248783031c8e443bf818e2b3a1dec0c722b90eee0638de88767031c51743b1818e55c214fc0c7053d0ebe0639560874f031cb0e43a5818e45aa1d1c0c712c50e7e06389ac873b031c6fc4399818e389a1cbc0c719ad0e4e0638cfc8713031c6e64387818e31521c2c0c719790e060638dd486fb031c6a94379818e37921bac0c716490dc60638b8286cf031c5c6435f818e328a1aec0c719250cfe0638cca8677031c6c04337818e385a191c0c714850c7e0638e32863b031c6014305818e318a181c0c7187d0bee0638d3685ef031c68642f1818e30ba177c0c71a310bae0638b4a85d3031c5a142e7818e2f02171c0c717b90b860638c6e85b7031c5fa42d7818e3092167c0c717450af60638bb6854b031c5e64299818e2dca14bc0c717d506b60638b688177031c70b80c7052e06b47298223017634dc15e8b8d0d921cec9888298835b031c15e81ac8447031c064806b22d506b65c680bb054a34da064c0c72d1502ee06382970446003454e95b102fe032405d82bd171a0b3c72986fb04d25a2c096962903590b3e0968c80857b031c06480bb04060af2064c2090191088e54e80c7059e0a5c1b2867104460322169c0c702364532070c73b10ee4c449dc80e0857304c4a1142a5807238ca14bc0c7153a321c14b82a51a6d0a5e06382971ca60d7c37d8c87153a1b2c15c823b05a64f1c6f6866d26522e32169c0c7153a0b3e15c83fd04ed0ae60638c0c8153031c054945104ed0a5e063835f190e0dec15c83352a621b8c14b8a9d181a1b2c98d42b9818e56c40bf859900fe2e3464380bb153a04b41d38c0d05721e2a15ece530a5238ca154d68d01d50a960c38c0c8547031c24241bb8cde0f940dd42a198c2003214ec6fb05fe016a0e4d2151cba0722086c0d70df6043214dc46125021a6c3284299ad222a7214ad43124090a3e2b2800c851b08243b74049a4ae09dc457823f009109de71686db2af609dc726858122d6221a13bc28d04ee08246be428d85ce2c4a140c51f007d09e6365887684ef45aca7a95ef1c2109d60998b2684df126c16492732236403a12fc67106c20bfc12282852c4a25f412f416b83de1bec134836106aa12340b542698ce615d4093425b8be617ec02d4237846e4c8c32541d787b600fa0bcc179291d06c682c8453007d065e38a921a8223065c543400f9932003c6b283fd1789003e12d8d690cb6326436581111a962f14071800f1ac6136cafd86190c4a04242da82e1026242bc55c400f84b61c9c0888d4b01c62f1464c86cb1ad2196c4ca9183108a1d0c00781090b6a18ec17088df2009044664c8bc5036204445a341b18cde35a412d811b036230dc4428cf8801f40cc444865b20e236a4a3e862527364fcca9f82cf08be430c26e81d7001d044607181330221038674593eb046a038212dc0c71ad5096663d810882230ff46b28111234e508c1e58cf907f2) (q (ReplayFast.packedGroup 6 0x51740f6807e801b1bec16c800d0132033c06c80db01ba51740ab81ed029d003603b86fb06c60b6403080df0b4a003206fc07701be00dc1b186bf25f6585c143883c81bf1bec1b182d9006e0cdc00681570d7e117426484cd06ae02ec151961706da067cb038204812b00dc038407780fe00de05d8091006e02541b68077033205fca7d4037824e09dc32e809506da00dc10180c986de003a053cc010701025617f815304e2049c13b902f017501dea628095006e15dc37d812704ee0d8c0538673016601dc0e581fd2586519c09483cb293e11740a6827101764a944258831101a5234b3483c8814f0db401b8203024e09dc36383bb014e032495080e2819300dc09383bb040609dc36383d50191029e01b820303fa0cbc09383bb06da025413b82ff06b609c405d85b10ca6212c428880d0fc2037cb3480a681bf024409880a7871a038a04ac0370aee1bec1b18095014e072c0fe80df02ae0a84006949f2d8e1ac435f822f2b2e06c206fc03704065174075820101bd03ae2bb836306b20d5c14186bf107a0cdc00640a7806e080ca2e857706c602b405380eb066e04f419182a8827b00dc2bb820328ba02b40758337014e28c2075c2a1001a0c7c24c40df866e28c204ac0df006f0d8c01b80950ce6075439683a924fe03aa04ac037033256c401b82d903320d8c396812b012a0d5c35f83671796003204ac12704ee0ef401b82d903320d8c37d836d012a0a14157834f039607740a0815706ce165418f82fb0279050605d845d2c0e0814371821f2c7a11bc150813da7ce04f4974409583323ca201bc03706c6025433981d50e5a0ea493f8140812b00dc0938277017602543688378812b02ec09382770b621b1cadd83810a061b6cad788891092218c7799538806f00dc18e812704ee18bc04a8169017502560bf803706f20e9c2ab80ba806f049c13b8037012a1b1cb174095806e05fc0e680ba806f0bfc0ca817f012a049c13b836303de075439680bb06f605ac0cd803683df0bfc2bf83892786207440f8845111e02ec24989f90e4907362309343165e0e620a0c579016607bc0ea867306c6072c0a081ff075207ec1cd876721060d5c2718f77060e527a075c1ef033205040ff876701d60d0c0ab4127839a049c05d811b05460d8c0488671049a1184365873b10fa21dc988881f105a1944947869b0d3a09c4940830902fe08d41ac827d0f09073609383630df60b640fb89db0b4a1cb2093c127033256c2093c2031b0a080c08d812703ea073409082a6839b046c10181f50ce2456410280bb053e56c40bf81cd064107d635781f52d9e1b8c32441f5877e082c05d4127823609149a5811b040609142788223040a19c437d897d2b620bfc51d819526c2049c12385d903ea07ec65d81b0824f0d8c08d80bb0ce2584c4bb80ad024e0b22122c223040a080c08d80bb0ce2588c15d863d048a091c1e7832108c2097c1d3926e854f0d8c1bd892f2449097e76081952b61088e2f3836306f607ec13c420b87960c8414f8461076a1ffc98b83a70aa507de16c819906c6055c150800d01321aec1e3820a837b124c13b82a30ca6195422e85ad06c6066416c81bd06ce1afc18f82fb2c7207dc105c671093250745c485e283ef0d8c0cc86bf25f60d5c16e963900fe0cdc41e41bd82ae11741518654824f0a9c138865b024e1a1c42b96030121055e0cc82d90729049e32d86192a1e09dc317849307ca0c7442484db2951037e0e786fb01660da42bc86730332072c0fe85a500ee003431a923080d71b1c23092970849008618e851d05b5006e15e867100360d9406f8127037a0b0413882bd0ce20084035820306ea088c10280bb0b6619c433b81570ca60e244229182837b049c15e867101be008400d820300d608141ba8223255e055c17183890c4a308a0d2c6c9283d055e1b280bb07a211848958f3b002a3a9a010c25f0041049e00d82bd0ce20d9406f907f034a082c0fb837f01d60a0c0de40df8036037c4be95b104160a0c49940df8412080c15e8143003619c41b28375041607dc9e58979024e037c1d782d280430b4c093401b857a19c41ba80210036035c1ec84e704123b1c101814312f2049c169806b2b5a055c074940d017612cc14985990cee44bc87e8ff707ae44842ec83e3079a0f3c135912b08c20b8a1ebc4811ef64ff44394021840a02ec2d98223057a01ac2bd8337053e0084126c389049a0e0200dc205017616cc1ec84e701ae037415e806b0ce21cac33b84290d6a1abc2db85b9024e0b4c1e784d507f61b6421585e50c3217b4420883f1092223400d83d70b060e02215c06b0ce2080c7e788a3216251c2214c4e70ce25c2c2f1958b24460f8c26a83cf05a50f661028649017a0f321d7c2bd040601ac33b8375075e0f4487591310a9e44aa1e6c2bd00d619c41018375044619dc7eb812705a644cc05d8507079e49c423083892bde0f6215ec4290c86301415e82690cee3f5a15ec20504ee0dd415e83cd239d0af613b8205057a431c16b442984ee0eec6028f12847308e45684375841210a20e1c1c306e910a699182030565109e19f830504760a5a212c62f063a49dc16d408d84ee08fc048808c884318642e28c04807f108401f4423884e00fa20fc429007d1076218803e883710d401f4419884a00fa037c06f007d105e314803e881b) (ReplayFast.packedGroup 6 0xbbc365800d02821542010c03b003600dc365800d028221843da8021038608ecaeb92748043071411d802080770a4c01c80370d96050404a83da8037003401d801b06ea00e401b814100220ba417782e703b60ff41e58277038a08d4b09403b806e003401d828d12fa0cd41388127150100ee0068375009900e6365814105f200e437e87c3061600dc0068375018d00e60a0803705f200e428e8401053100e60d68039073900de02f800d0406050403b803728a6023408d808f07820034038805f040601dc01b814128a6023408d808f02620cbc365887705f2024419a807b09b602ec01d8399040a16cc0214091828204d201bc00d00be080c01b83c4811f030c1a6838880ef003410185e080e3003402f8203006e01ae0a094230789017e006806b00ee017c06c837500e20fb411d83aa80e30a5c14082da80d7013405d86cb001a05041ba87f910ae01c41fe8277011e0bc498d917f0d1208141f6947f00d5023e3658141001a0dd43fc8889110a052cad782e080e300340a0829705ce0ae40fd832e80d7087426d82f6809b53ac0a083da80871b2427f86db0d410036021804d001a0bac1af83b30d92050437e87c3054a0b7cb48830301920e4a026c06b0087038c02180c9060a53ac0d0404381c6050417783b103061cfa006c043009a03640068071067e0e241d88f0c80e3010c035c1412bfd010e02680d9001a05041cf80e306060df41c986c923061fe4422874311120d7c15c9453065e08d405d804300d6430c0fe867880d719c41b486192e16543c2d68273293a511c053404d8282013407186c900d6003c36d80bc80d701341af806b072501360a094eb19bd0036a75804d028200340708090801b02ec026800d00e2023c18180c105c1023e05d8885011d01c615281d3059d013600682ef01520bc4026807128fe033c1f682e6809b1b248bf8205001a0132067c6c922fd02a608d8277001a0d741fe82e6801b02a400640bd81760034054836306fa003c8c18b85266e21140cc8efb0379029e2bd82a080db04941e9402d863e00b2035c1870549013631282e680931ad431d863f0dbe340c01f8d1b1e6601b418b93d30c2d00be4fb822105e9007600e84f080234c8c01780112b624c8c0678361125e02f40759323019e00bc3718361125e02f40358143065e02ec4be828304e256c40bf837b05fe1bec08e812506660cb410b825b031209dc1d292b5009a09a4024404d80520132035c37b2b620bfc19a90ad065a0564b6f404d817636141d3804d059219cc05383cf08c201ac937404d865e3a3c83c402f805e0cd4991837b12fa19dc06795b106c224bca0d815b06520564b6f80bd213e484a017d323003611b2008c0c912fa0aac142802f009a093c10b801108d901360178235006e024412383a505660712017c0c90dc625f411a8037050a0decad882ff06c208240f98335065a0564b6f80ef048e09dc1d2802f009903be475831f047902f606486fb017a0b4c0a880bb04d225f41048271065e012613b85b1092601244258121079102f617f8091017600dc32d80bd01de09dc06495d7205d03be36586712a1e584cb11861927360f2c203837103b6030a05ec0bb006e0d8410285b30db205340778277029e19c436c83610c3202f4b2d869f29a20fac451913d033a09c41ab950320e1053e16180ba81df08142d986d9029a196c0778686824320c429182db070218bc3bd40c9824209dc05d83a505fe03220a6c85710aa212493d81b2819316c436383610122218443b902f108a49ec13881b302a61b6c1b680c88243024436580bb02821fe443b8857111220b40f4820525ca16d437d8671006e1b8c10b814d02420d8449782ff0176543cb67818d07960494a62836d0cb61b2c0ed92a105d5053605d86cb0276038a0a0c65b017504f61e591a6824f199c36588610f6a02ec88981c3222103ae0ec96de81bf3fcc896841f224503761fc901c81b741bc2a790728133026491d80af87f2412a04cc03f0846413a03fc07f23260fe4809407f807e01fa04ac2e902660bba03fc42320290186456805a80bf033c04a803705da01fc02f81fd0679017e01d9684801b0d8c17f800d25f609c41ab836d2b62017c36480d900b2199c43087b501bd00360bf8099001a00dc06e8094801b06540c9817f00be1b24006803700c202541b186fb01b61ecc994872d0546556c22e80af005a06bca55917281bf0d7c88982a481b705fc04cc0370df601fc0f680bb001a017c28086c901b20d8c39a837d01320e1204ac077012a02a401b8674812b1bec0f6809481531c2401b80a881b300dc06c838701b6003438480a881b70bfc01b80cf00e2036c06f803701b20e1c0678303059e51fc1f6836d07161f743a182a30d0d037e1b18357032a00dc37d80cf00e2036c51d803701b20e1c067807107a6037699d81ba81b700dc1b180cf06060814a6c836d05fe0d5c0bf8c0105c1036617f8037019e0c0c16b80bb0cca0d8c1b7836d06ae0d540bf819904e21a4a067c0372651026617f86c900b20db41aa827124be09dc04c820502e602ea04cc5b52509017e14b8037060a003402f820503f2215493d953f0b060e7202fc29700be0fb401b830529d645fa02fc6fb00ee07b40718037060a199c14b806106c601c415d915907d622a402f833e801b066400640618df6)))) (q (q (ReplayFast.packedGroup 6 0x88461e83df0ce201448ac808b08a9008600680050106190431f8035067200ecb7f941b06260c6c18b8021236e47e490b80bf016e054c15f81d1022e3662010c095000601a49e282d502ea099431a802b004102fe0b291488077003404a80830c7e1bac8eb93c5007603a405f403b801a020c19c800300d21afc31a803a817f003404a80830672045420286410dd618640018171234a08fc55f809523ae0bb432781352036446201ac005006a0314133800d012a19040418339022a111405f93bf236d031601a8267164618643454035801a18fc3208619006a031430a88570d1503165d98bb10cc651a478c4035806a086c07787930f2a4ddc3a495e3018a0172077c095043600d430c80ef04860a4c176825c81df186433186c7273502fe0068083067202fc2228165244244e2074c1652442450206fc1a308b1022e20a80e904c9014600682212dfe30f433885d307c6014436f808b02320da40f288a280a30034110805106a21b8408c4005801a025488580df000a18fc077404f8b8a0032002c00d0b8a0164002912d0106052c006852302a1001689680df009e442c002813d0b32052e04a910b01064efc9ff817b05aa3fcc13590fa827b18bc71086250279013e00680df009e052c5f780bf17e1052e006808317be14d40a8404f81be44b430d8663009e2fbc09ec2590019013e027805901be020c29a840502f604f422d40df801a020c06f912d029a448c2118ff302960ce4a08414d829a052a0a8c3390809053e7c980d71de9052e8858095223e037c896841d1fe6024c8918463002e4f1497a40df81be052c0a6d10b012a4f1477a414b8832448a06fc403223d001604a800d01be16d436f93c5000a4ffa06fc0950296037c9e293f08297003404a80df1daa020c07f82ed278a052c19c8ff882975b3c35e86af02aa114206fc09501be05f433882ec81bf02548968ff301be103488f93c51da104d604a82f280b304d402c80c90cb62d9a02cc13500b2030c3318095001a020c0fe94130cb61994333814b172e317453f8c4b05da0c9403781012081052e70781418236230a09ac059018604d404a800d010607f4a09872701c651dc3774135801a04d402c80c3009e1b2c064806d16c602fc1f6939a826b003402c80c3009e1b84096c00d274e039603c86cb283e03945f4412781922d7208ec0c916c501b60648b1c80b300340278083067201b41b6811d080a0164090c0c9149d016604a80e30d960ff402c836f15da29fc332811b15b101b600680830672013c03680c9023a293a036c095001a0ce437080e3023a101445583fd02422bb43208ae70dde1c8c38486ff0e1a0744486835704f228ec0cc82bb00d9048636583ed006e0ff4b748ad915da046c53f411d8a520302065c00d0672020a027c04f019614d42948cbe801f025400740cb801a020c19c8114817702547b6404f801a020c0688339022a032c027840b1751013e00680cb0176020c19c811500de013c08e8121081602c2090c00d012a32ec68d904114460bb2027c00d07da01bc39386630d1a216442f87a10fc2013c1bb840b182e322c0528a9d069647ea08ec11508163312065c00d01761b84393838f064a108406585770b5615ec08e84fb19d50476331864e8197003404a80b101060ce40a18727071e1b8419284210196526488580efad8244ba065c663034a1a3205dc095001a020c19c81150dc2038cadf840b001a0254393838f064a327c21080ba8107003404192b301950366370800c8107003404a80830dbe2f4437987090e1a03bc90a811d1fca036208ec1c9049503be00680831cfa413c211923b083a48d452b924a8107047404180ef209d020e04180ff2419020e08e90d70105047691d84190846413c0499249246a3e7490640ef883a4cf491a40e1894a05b2039c40b00e6030a06dd11d0019036604a964c813701bc04d40cf812a038c66294992d2a3452064c095001a031c07180b101924e2c19c80c3019e0e443eb83fd24f60fcc98592b31a4e3832067c00d2716030c1f9800d2716030c19c930b25662f949488be6819302c406380c900be025436580e307221f648198af08193003405880c9080a0ff457680bf019e196c57840cf8d960fb442d403787da199401b40c9818e0fdc0068095016204b40a180bf18f6447406480cf29ae460495a93ad221d033e6e383fd17b1032633280950d96337c07140b18162032408a40b1812a0034071938b01860e443f080b1198a4c2ca2a40c9812a038c064835319890326006809502be031c1fb80bf0421031e65f80c1812a1b2c07183910fb240cc6fb40bd84e2124c5f440bb8cc64e6a054c6d90db60422053d06920ca153c8094095a6460032048c18b01a1023e06d9014811b00349918d77011a0874a11837304f6274c63c408d86c60bfc364808d10c221dc98c884524f61a7434c81b31c95023632d8e4a80ef0464a4f4071a9b24ecc6bb404d8b060132035c00d0dbe03e41e9820e80bf14a413f404d8afe2bda021c00d04964c8c17682b7055a02848da90a313ae407201dc155036100e608a80b7038900de03d939a804310540d8401ba4c6108c8394011801a1bbc36f8184801b00441cb833f001a148c00d8209065d006e46780118072004401b8095003601aa008c00d0022008400d83e08043008414984270072) (q (ReplayFast.packedGroup 6 0x2202dc6730961015e0a88173017e01740ad807f007f08240fe80810106016c77a8056805f018c017820504125192017c06300fa036402e870d0e1201a406d803f005d01f606c806901b6506c80680bf0011018e06c80db00ba01a4384870d03ee01f4a0d80bf0bfa002410282090366018c04c407d83ee0b1c162807d040a082416a8063282e52dc04180bf00ad023e2d787f92736288442084d707964b6c1fd81b081030824040407f82a205cc05f805d02b6002201fc08b0011007605f81728013007403f84f10106106c01f8009011e053c904408f80fe13c40418033240d01fe00e921500fe029c0479208814f397c1fa408f8126481a03fc0fd0ff9007600e808f010601fc0c2408fade619dc920842320a900760a8805d0e161c24047801d01a5023e9048423206d020607f8e5d242a086203fc05b007e0204057405b80660fe4824401b824a048c02d401182b616ac38a80111b4a03f40ad817500ba50e43b093048023036c00881590036056c2d58703042a084c008801b02b616ac16985750e0606c4984807e8023056c008407f8b9e056402d80f507a5006e0ad85ab0aee15d408186b300ba36940d882d3003626cc01081e48037040c0ad85ab0aee0b4c2ba81b100364c2407580a7011e01fc211854f24b9029e01f83f9014d040e0ad85ab0aee1acc02e8215004207fa06bc03307f2418a069c08307f240da065c6c90d9602c2048c40500c3102c036405787f200fc82540278122087406884870185008e63c8190800f00ac06b92f501fa0414003818507ba001e08180d701aa015c33f800724260084627400781ae041407e81b10e8a175400a8023004e235c6a680f7021a034c015815b0402081c9698575039a001c0158023002a0cec06c80608037006c1fc803f20d1015e08280fd028a06c2029c0c916c90066189825a800b0c4c0d140038006032c00c80050106000c0bc8d1b0196085c0ab825d00a605ac10a9143036217c408c85fd088a01cc09b8239083a41040ce805682af000c065800504be020c0bc81570361097e00280830006032c10b825d00a605ac0bc8d1b00ed097600180cb000a097c12e801884bf020c0bc8d1b042e05e412f81b102b6050cab785772b9216aa12fc15b02d601de8a185cf00ed09760ad8215010605e48a181b104ba1c542d5956f1e290976041815b042a11140a8816b02f2346c0d885fd026e1074820809f02860da40c642598d9600da0a2c0c50e89015e202808302f211140a28f71026e015c11c4157aade104209bd05d092a47aa029c137000600140418021010605940bc8d1b07da41d4211841d24ca49641dc8053032a103a029d1f700a6055c0b289d10b6a046476f41378006032c00cc40508160162001c0051106000c8208003003202fc10492af20ed025605b91b680e302540384111812a04da006c1110019093e04a878480ab025402a800c819b0254066404980920032086c0950219093604a8294848b02548454243864a003211fc2e5001906e60dc800c83c30784006423d812a494a117c0951ebd088e04a9528842b0854006410182020032110c095087d087e04a83fe8273025409c40ed81da003210dc5930019086604a940e842f0254a094211812a214a106c0952725082e04a93be841302549e24205812a219a101c095272107fe04a841283fb0254b2541fb812a21fa0fcc095123107de04a908083eb025452641f3812a406a0f7c095128507b604a915683d3025452541e5812a257a0edc0952059019e04a806683a7288c00641cd812a572a0e4c0952bed070e67a800c837f02548c0400b812a002a0dec09511d106ee04a963e836702549fb41af812a5b020d6d6c90019069604a951e833f5acc006419d812a5a9a0cdc09528b9065604a93e683270254186418da7da00320c5c0952c8d062604a933e830f1f540064183aad600320bfd4d7001905f604a93fe82f702547ab41758dee00320b9ce7d001905c604a836a82d71bbc00641658dda00320adc72700190566375800c82af1ba400641518dbe0032071c09501c5053604a820c8297025455a413d812a2afa08bc095157903be04a8ac281d302545d340df812a2b02062c63b001902fe31f800c813f0254176408b8c820032034c6f500190176379800c80a30254608404b812a30ea01dc095172500c604a8a788033020c006809508b2116c1dc80190e4e4efc010c3390019000e0018021001a025437096b301060ce49df4019801a02549e2885c8007003400191d7004248ac1358019000a020c37083392d66101401a8031063202fa01ac095042100c68eb921705a206a401d8fc1218a00d401887470e924ddc3aa8f4b00ba027c8db821910f500ee00680830672003402586e12ade3dc44568fba806b3f0486280312bc5000e041803500060c6c05f4003806a057c010800300d2001404183130076014431a80de80a301a4010845a80770b540284035801a00840028083006a0b5419c803b00a3378c132403b801a020c0028021006a0c5c19c826100761c5c158962302860da41b181bf24aa02dc0e89171238a0d048d5403b8042001401a8083000601a40068339062e0c4c22d800d012a0b543bb82ed04c21b84b5980530c6a03d424b8a3b0346446c4ce8a392d4e2d1201ac00d2456000c03480830672101413691b72dfe) (ReplayFast.packedGroup 6 0x56c010801d013e1bfc38483cb005a092c00f800503020064202401f800205440b58709005a092c21e809f0042056c386870b0c6a07bc00f80b7012a44dc8dc90ed0b36013425c85150b41007e000802102a205ac386870b02b618d40f78709005a092c21e801d013e1bfc00f910d0e6200f2016c3eb049206b200fc00101b205ac0ad802103761c2422d83cb003208940d685b5243a063c33e81b8803356f48ea86fd0fc20e4407481c701c5002e0008021017e00b404f800b001228a400bc061002701bc7f4400b8032004c062802d0496027c05f80d90d7e005c7f683332486007c193867b001601bc80e802f181d007e00083630111005e00086bf007e1aec00f85790026059401680c50496027c06c831703ba0cc400b819b03aa0e0c2d5875f107900fe000801302ca00b400f80c50496027c05f8021041a07c4272803f062e039c198867b002e078c5cf403f8002007c05f8021041a13940f8810500260314016824b013e059406c8fed0666098c99c883d12664c5433d81f880330004009806702ca00b400f80c50496027c05f80d900320cc401f8fed06660bfc005822d0cf500fe09f824b013e077400b816103c619ec5cf4017831219ec5cb803b171e0e845c84013800203140338165005a007c125809f017e01ac009816d094206c42fe8331010d004e00080f7004204e4062824b013e059406c8035016a00fc117814d0aea004c00b833303be5b3400c80fb2b1d01ae07b80e113d9007e0008067005a01f40628165003e19d40b6401f817e03140168c150496027c30c806b017e03141f781b10bfa397c2058331003e2f6203ec001018a092c04f80bf004203640f287a9007e0fbc0d581b0805b000405f8165018a0214010802d03ca1ea403380d907de06c403e840b01010216033816f00fd0206000802100da02c404d80ce80ff102c1fb812680cf4fbc553402d817e031430c8ff507de00b403386fb05fe083c0d8806b89ae102c1fb8df301ca32fa033c07f017e03141f78083005a08041b480d900ce020403586bd0be20ccc0d8823d0f51020e05f85f5056a06c2040c001018a098c130801902fa1c044fb406baa26043c035406783e20da406c8067031208a41998fed0d7206341558331010501ae05f80c507de02fc20580d700b100b6000836900fe15dc01681cb010a066435d80d90d6e006c35f80bf018a0fbc0f88165010201ac15a808700de3fdc83681630126400a043c40b07ee2f7a042c00101b21adc1b4807f0aee00b40e586bf017e03140b2855f0b5613d415a8231047a3fb404183ef00de41b40499062805b000403f83690d6e063406281651fea07c42bb824d017e186412980ad055e08cc04282fb005902161f7808109ae36749cd4083881607d2040c5ab0362133c1f3407f817e01ca03ec2ff035501560008021022a3674066853500a901c6010803480d300040108045080901760008021080a09fc5f74057a04210748e14015826a032400a8057022a056cb4a839103a21f6405291192bdd015e00a81430192032c0df805707221f643dd95ef061e4bda02bc23507221f843ec86fd0f1256dc0cb815b0cb204ac0ed91050a46198c110401582860324004824b21da02dc29180a1173100260008143042e0a4c004805700ba00d404f8069002a01c403180c8802b0a4c121806f1fd24854042808721c6028c00a80d5051501c61258b1921d901a603680638cce57fa02ec11500120b7c20240578012011420282df0229011e28e800e808b038c291800e8013002459d86610196337a01fc00105fe05c4189831506220c0435c8035037e0a2401f80ed0002050c06c870902d6186417f8313062a0c4435f87170e2a1c04337824b03ce01147f680350662002c12b80f1048901160a18405022a074405c949928d62cea01fc1431fda45ec33d8a290172002a017c373037900ae1b48673016609ba014c903049500767478883040500260f48111025e038a000c00100ae5a12000c09f0012007433b80010412484a000c02b008e493c06c805d040a00bc022802902f601a400484430056011c01f844924720b2c083889b003a02a400082932482144ca6d800f02121fc412a93af2cf61f1c900405d808e484a022c0470056002406c8069089e01140414047801200740d78046808b002406c8069003a017437f80db005e018c1db905702ce0a74927844d0116166c06880c3043a48e42878097222e09ec0228ce7028d018e06d81a48057036c01781ea805300a4015804781b201a4004808b003a017438686ff0e1200bc776876329de089a01fc0db01b201a4004808b17fa198c97e801d0c3200fc04781088057484c014c08301b201a4004808b003a0174386870b0dfe1c24017800101b608140d78595008e5b0c771841502aa129c0158029002e0f0c93082ff051e2d149af83a3201a0bf419491c120220b340fd80f302be53a2023c0db01b201741028595001200740d7808300d2022c384870d03ee00bc00081b10796018c03e924f20aa166c0d3826724c2011c456832b06da01c203ec0d900d20024045801d01b6042403e8e490a3a383203ec0d900d218643318f1280c7036403480090116007406d8bfd007e3f34084403f81b60364034800901162ff497e801d0c3200fc2c0924e807f198c0478bfe8013036402e80db007e))) (q (ReplayFast.packedGroup 6 0xa4062800501c601b45f394510db259ec5dc4005803e003c00e800b000a008c0124029801e00740058005003e008c20291d50052102c5f24029a07e02ac0e34023880a56f430c80bf011647540118241207e2e8429a86d900523b3a011c1bd023e2e7a00fc0052b7a2e54983800e800b007411a800f000e001400f802f006601b45ec83690cca01ec02c84f112de008c2bb8671043604ac148824e805f007c0058405005e046c030402f803e003c30c8033005e2f92019c00b0049007e007808b180e007a017c06d02d22fa2014cadf02fd007eade9306803b003c30c801d2b7a042c5f4401d803a002c202801f01d200ec010c1310cce071200fc01d001610140318523173100760078619003a2ea40088bb104ea4b9c5d980bf01550046ade800f018a2ecc36c960f01161864443939b0af6135c203801101a1007600e8c070006007c00591a10809007e5f2827517cd0076007808b003a007c0058090803f003c062808b03a619dc08996311e690076007808b001601cc202400f8016013c00e800f2df204ec00e8af11cd62bf2007c02f003a007c01983610df619c4077800f0052045a007c18301da003c01082d2806704540e880d9033e00cc0a5811b03d2508c32d80ee80670d3408b402f803a00c4b7c84052636000c06f4021970a052a00fc01d022a5be420283fd027a2c4466f401d8042007c09880e30d960074017803307fa337c32d8e0e8067038c5f2866306921cfc950882d17720db417f80bd02a500be00e8021003e04c407186cb02be337c32d814116750076010801f02621b2c7f8801c805b2e94074402b86c60002014c04701c50086010801f81b2067c00f80d08043013c0148021005e148c015802d18cd00be02780290042148c32d8e24805b468429191a7046a3e441e594d08057017411d91a08053008402780c280472f645f2807b025900862cc801e80332e7463c81c4802f056c052401386c209e2000c1e10001003610b800080170084000400782ca0002002c1590001000e00080070046001405f8da5018a0fbc041800320c60fe492d4003800a02fc01180330006143c02c40078002001405f8da5000e1adc35c802b04a23132003c00100420004006800b000a02fc6d28143026a00240038115171e28a4009400d8002002c00b800d004200240038018801b000401080010052002c00280bf1b4a03140a181350012001c51480130019001e0008005017e002c014857502ca008c0f68007048a06fc09a8017018a016c782956c805300040058070802f00040108016804f032459440178002001405f80231b4a03140b28035028604d400480a5049628a400b80288017000400280bf018a009c873816502de0eb40118da502a2008403b80291eb2002a014c0010042027c05b80dd0129009e0008005017e369401181b102ca05bc2bc80c51cbe00a425481c1036e000400280bf1b4a008c0d8809f018a05440108027078606d407c814900160c4411680b703a245bc8d4834100ad009e0008023000a02fc0b28f1525ea16ac0ca40238002001406280bf004604140878da5046e0fbc0eb402588161012011c001004a130c01680270042008a016c02d000a0314490402d800200149f080bf09ae36940628619005e092c016841d203900be0008005018a092c05f93e1004a130c26b8619005a3bd48d8402d8c9e06f2012c0010042000400280bf1b4a00ac0a8820d09ca008c01393e1004a01dc01640258002001405f820d09ca008c01393e11b4a00b40008005017e08342728023004e07c46d2802b020a03140b2879700d612748738025038620f4005826300861012016c0bf03ad00ae00080bf009232440498d02804f000400280bf1b4a03140b2816f03e6313493094608047000400280bf041a15d40828e6909ae36940628165039a07240048143045e07640058115080a0484588800d298a074417c840100f2295200cc0190075007666f80e28033101400c8b8e80370144098803080332e441d08b96800b0004002815102d6056c386870b0e12008410581f7006a088c011801b03e6046c0598019088a072c0ec84e280370004011815102d6056c0108035003a0014386821108b2116c204801b18a227c4056821e803700040a8816b02b6008400e84590812116c386870903ee1c2c37f965b035a16d4123890d114608d40bb801b05f604640c58027022a07449199452804f116c1e5801f004d008e000815102d6056c0108195006a082c00286ff0e12083400c8023035a061c1238ef500820572011c001000a00840a8816b02b6082c01a820d003201cc1f7840504722b1c1f692588033046c0154005800205440b5815b0042313c000815102d6056c0108035003a06ec0ca82230e1a1c2c37f87090f56001402083dd08b2115c01684d70422041424f848b079603d46ce83e9017624cc45981cb072a008c0948921128e00e402a81c701810016000815102d6056c01081950f5600d41118005003219f40324005800205440b5815b004206543d58035003a06ec0d48223013e1c2422d9159020a092c3fb80bb1266001408a9153016e514c89b91b922de145493c4005800205440b5870922b2056c010801d000a1afc9db8023003f017c29a80c6800b00046ce824b013e05440b586ff000a06048ea8cdf00d10066000815102d6) (q (ReplayFast.packedGroup 5 0x9640024011800e009406f86cb03422a22006c003004a00140378009001e031430c80070816014c65d800d013e317c115823b05f2407468b8345047d0036001800f018a001c0298025000a1b2c08d80371b910026001800f018a001c00580090186102c584400980162812001c0030051001e0118009000e002c022813c8013002c003801d0325001e00580250012008c00680150032004c00880070db2006cb3d8d15039e371c003816b0c32199494d401b826214d4046401180260054008802316fe047428e8b6c802700540068011004a0024011801b0bce53641b6837300262d0200dc5e7001e00a4210867700363fd494d401b800e05bc67381128033005401285e7000211e4588929a802b0044012800100121b2c00a8009003a179c0398cbb00324d6c0e94019803a01fa00ac007001e1864338801d29b200dc085837303a204ac52c857915c5004601280090016004400386cb035203240078619021600741f8840b1616564c94d81d1014a48ca008c00b0352032401281330029002601280050022002400c801d0022006c00580270816291a00dc019003a0044013809f004a179c36581330016050c01a840b006e443c53e93cf0202441c2118fe88033002c0088027004a008c59681330096005600a80348023009400280070056009436580110032003c00e8619001653641b9840b03a251448c5885a803300440158025001653641b9801b0262006200dc00f0c32008c01286cb22fe2a1a00cc00f0c3200941a3823b181e14d400c823f0cb24a6a008c021001e186401580250d96002c008917f0035004600e8025002208ec20580308023003c30c802500220eac01840218056008c012804b037a002c010813c8057000407180230bce00bc0168417003a34543a0802a805b00bc01286cb005a00cc8bf8c268067001c01185e728a2092c8b2809f124d00beac980e2805b008c012802d006659e40174033804600943659165003a00da017c0e30db24c740178c5d00ea3452017c01d04b100b6071811f1895001e003800e804b009400040298c8a003a012c00b004a00a404f800f018a022c08a840b00de305c663931b197639c2014c025001e008c6ce8c1f198a002c08a840b017e4c6c6754025801e008c0128cc5001604542918cd0804b022c0058115125232ec20580b103a61c7414d81128047198c00786191e25007e05f800e803b022c0074011801e022c2054001800a2ea40088bb1001e00745c78001017e007a000cbb300460db401683610001008e36c86632b7a4cda008c0050021007e1408baa803b001433380e92b7a337a004c00b001100160078007003e) (ReplayFast.packedGroup 2 0x3003e00140038001001e002c0068008801f001400080e31c1a0274012400b800e002a006c3fd0049002e29181088013002c5874005803a000e00580090006003c0628025000e003406f8011000a2b8400b811b03a223e4b4a4005804a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38267 : (runProg 6 (evenMask 217) (s38267,get4 s38267 0) p38267).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 54] [57] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h44 h46 h55 h56 h63 h64 h80 h84 h90 h91 h106 h107 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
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
  have u16 := (R u80 Z758 80)
  have u27 := (R u91 Z1341 91)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38267 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3675,Z6755,(R u1 Z3 1)⟩,⟨(R u80 Z799 80),(R Z4615 u107 107),(R (R Z7651 u28 28) u55 55),(R u80 Z799 80)⟩,⟨Z1788,(R (R Z5174 u84 84) u117 117),Z1788,Z1788⟩,⟨Z2652,(R (R Z5764 u106 106) u117 117),Z2652,Z2652⟩⟩,⟨⟨Z189,Z3878,Z6893,Z189⟩,⟨Z1049,(R Z4775 u107 107),Z1049,Z1049⟩,⟨Z1937,Z5301,Z1937,Z1937⟩,⟨(R (R Z2877 u117 117) u127 127),Z6000,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4166 u84 84),(R Z7117 u55 55),(R u71 Z367 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z4876,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2089 57),(R Z5523 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3197 126),Z6244,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z602,(R Z4407 u117 117),(R Z7331 u55 55),Z602⟩,⟨(R u91 Z1585 91),(R Z5038 u117 117),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u63 Z2407 63),(R Z5648 u117 117),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3443,(R Z6528 u24 24),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3741,Z6797,(R u65 Z28 65)⟩,⟨(R u65 Z840 65),(R Z4660 u117 117),(R Z7713 u24 24),(R u65 Z840 65)⟩,⟨(R u44 Z1823 44),(R Z5203 u90 90),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u56 Z2671 56),(R Z5796 u107 107),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z269,Z3999,(R Z6931 u55 55),Z269⟩,⟨(R (R Z1102 u24 24) u30 30),Z4814,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z1966,(R (R Z5348 u90 90) u117 117),Z1966,Z1966⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6058 u24 24),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),Z4211,(R Z7151 u55 55),(R u65 Z428 65)⟩,⟨(R u91 Z1378 91),(R Z4915 u84 84),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2245 44),(R Z5554 u107 107),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R Z6362 u28 28),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z647,Z4450,Z7494,Z647⟩,⟨(R u80 Z1646 80),(R Z5068 u84 84),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2488,(R Z5674 u107 107),Z2488,Z2488⟩,⟨Z3510,Z6584,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3786,(R Z6834 u24 24),(R u1 Z45 1)⟩,⟨Z882,(R Z4715 u117 117),(R (R Z7753 u28 28) u55 55),Z882⟩,⟨Z1848,(R Z5248 u106 106),Z1848,Z1848⟩,⟨Z2706,Z5826,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z303 7),Z4079,(R Z6983 u24 24),(R u7 Z303 7)⟩,⟨Z1124,Z4833,Z1124,Z1124⟩,⟨(R u71 Z2007 71),(R (R Z5374 u90 90) u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2964 121),Z6120,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z488 u106 106),(R Z4268 u90 90),Z7222,(R Z488 u106 106)⟩,⟨Z1461,Z4973,Z1461,Z1461⟩,⟨(R u44 Z2261 44),Z5592,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3333,(R Z6412 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u80 Z689 80),Z4523,(R (R Z7530 u28 28) u55 55),(R u80 Z689 80)⟩,⟨(R u65 Z1698 65),(R Z5113 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,(R (R Z5708 u106 106) u107 107),Z2576,Z2576⟩,⟨Z3569,Z6656,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3833,Z6861,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z958 91),(R Z4754 u84 84),(R Z7822 u55 55),(R u91 Z958 91)⟩,⟨Z1879,(R (R Z5273 u106 106) u117 117),Z1879,Z1879⟩,⟨(R u62 Z2781 62),(R Z5950 u55 55),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4127 u84 84) u90 90),(R Z7042 u24 24),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),Z4854,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2052,(R Z5395 u90 90),Z2052,Z2052⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6180,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z548,(R Z4307 u90 90),Z7281,Z548⟩,⟨(R u126 Z1535 126),(R Z5014 u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2336,(R Z5617 u107 107),Z2336,Z2336⟩,⟨Z3385,(R (R Z6494 u24 24) u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z742 71),(R Z4571 u106 106),(R Z7591 u28 28),(R u71 Z742 71)⟩,⟨Z1739,(R (R Z5149 u84 84) u106 106),Z1739,Z1739⟩,⟨Z2610,Z5732,Z2610,Z2610⟩,⟨Z3619,Z6725,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3691,Z6759,(R u1 Z16 1)⟩,⟨(R u80 Z803 80),Z4631,(R (R Z7690 u24 24) u28 28),(R u80 Z803 80)⟩,⟨Z1794,(R Z5181 u84 84),Z1794,Z1794⟩,⟨Z2658,(R (R Z5770 u106 106) u117 117),Z2658,Z2658⟩⟩,⟨⟨Z194,Z3882,Z6905,Z194⟩,⟨Z1070,Z4779,Z1070,Z1070⟩,⟨(R Z1949 u46 46),(R Z5328 u90 90),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R u56 (R (R Z2902 u24 24) u55 55) 56) u64 64),Z6010,(R (R u56 (R (R Z2902 u24 24) u55 55) 56) u64 64),(R (R u56 (R (R Z2902 u24 24) u55 55) 56) u64 64)⟩⟩,⟨⟨Z387,(R (R Z4174 u84 84) u117 117),(R Z7122 u24 24),Z387⟩,⟨(R (R Z1310 u28 28) u30 30),Z4884,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2126 121),Z5530,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3201 126),(R Z6256 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z618,Z4416,(R (R Z7343 u24 24) u28 28),Z618⟩,⟨Z1606,(R Z5047 u117 117),Z1606,Z1606⟩,⟨Z2429,Z5658,Z2429,Z2429⟩,⟨Z3452,(R Z6536 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3754,(R Z6808 u28 28),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),Z4676,(R Z7721 u24 24),(R u65 Z849 65)⟩,⟨Z1828,Z5227,Z1828,Z1828⟩,⟨Z2676,(R Z5802 u107 107),Z2676,Z2676⟩⟩,⟨⟨Z288,(R Z4010 u106 106),(R Z6961 u28 28),Z288⟩,⟨Z1108,Z4819,Z1108,Z1108⟩,⟨Z1972,(R (R Z5354 u90 90) u107 107),Z1972,Z1972⟩,⟨(R u121 Z2952 121),Z6076,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z440,Z4231,Z7158,Z440⟩,⟨(R u91 Z1388 91),(R Z4927 u106 106),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2249 44),Z5560,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u126 Z3303 126),Z6376,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z652,Z4462,(R Z7501 u24 24),Z652⟩,⟨(R u80 Z1652 80),(R (R (R Z5078 u84 84) u90 90) u106 106),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u80 Z2500 80),Z5680,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3519,Z6602,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3803,(R Z6840 u28 28),(R u65 Z65 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4737,(R Z7761 u28 28),(R (R Z911 u84 84) u90 90)⟩,⟨Z1856,Z5256,Z1856,Z1856⟩,⟨(R (R Z2717 u84 84) u120 120),Z5838,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4087 u107 107),(R (R Z6991 u24 24) u55 55),(R u7 Z315 7)⟩,⟨Z1128,(R Z4839 u106 106),Z1128,Z1128⟩,⟨(R u71 Z2016 71),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6130 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z4283 u90 90),(R Z7243 u24 24),(R (R Z492 u90 90) u106 106)⟩,⟨(R (R Z1472 u30 30) u61 61),Z4983,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u44 Z2267 44),(R Z5598 u106 106),(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3352,Z6432,Z3352,Z3352⟩⟩,⟨⟨(R u80 Z693 80),Z4536,Z7547,(R u80 Z693 80)⟩,⟨(R u65 Z1704 65),(R Z5121 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2584,(R Z5712 u106 106),Z2584,Z2584⟩,⟨Z3593,Z6680,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z141,Z3859,Z6866,Z141⟩,⟨Z974,(R (R Z4758 u84 84) u106 106),Z7830,Z974⟩,⟨Z1902,(R Z5279 u107 107),Z1902,Z1902⟩,⟨(R u62 Z2789 62),Z5964,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4136 u84 84),Z7066,(R u71 Z332 71)⟩,⟨Z1222,(R Z4860 u106 106),Z1222,Z1222⟩,⟨Z2067,(R Z5401 u90 90),Z2067,Z2067⟩,⟨Z3104,(R Z6192 u24 24),Z3104,Z3104⟩⟩,⟨⟨(R u80 Z573 80),Z4375,(R Z7291 u55 55),(R u80 Z573 80)⟩,⟨(R u126 Z1546 126),(R Z5019 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2345,(R (R Z5621 u107 107) u117 117),Z2345,Z2345⟩,⟨Z3412,(R Z6504 u24 24),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z749 71),(R Z4584 u106 106),(R (R Z7596 u28 28) u55 55),(R u71 Z749 71)⟩,⟨Z1751,(R (R (R Z5153 u84 84) u106 106) u117 117),Z1751,Z1751⟩,⟨Z2623,Z5741,Z2623,Z2623⟩,⟨Z3635,(R Z6737 u24 24),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3715,(R Z6769 u28 28),(R u65 Z20 65)⟩,⟨(R u80 Z807 80),Z4643,(R (R Z7695 u24 24) u28 28),(R u80 Z807 80)⟩,⟨(R Z1815 u107 107),(R Z5195 u90 90),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2662,(R Z5777 u106 106),Z2662,Z2662⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3886,Z6912,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1075 u117 117),(R Z4788 u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1954,(R (R Z5336 u90 90) u117 117),Z1954,Z1954⟩,⟨(R u57 Z2935 57),Z6022,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4184 u84 84),(R Z7130 u28 28),(R u1 Z404 1)⟩,⟨(R u91 Z1368 91),(R Z4890 u117 117),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2161 u46 46),(R Z5543 u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3205 126),Z6272,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z625,(R Z4430 u106 106),Z7365,Z625⟩,⟨(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),(R Z5059 u84 84),(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z5664 u106 106),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3458,(R Z6550 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R Z6818 u24 24),(R u1 Z36 1)⟩,⟨(R u65 Z856 65),Z4686,(R Z7741 u28 28),(R u65 Z856 65)⟩,⟨(R u44 Z1833 44),Z5235,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2681,(R Z5809 u107 107),Z2681,Z2681⟩⟩,⟨⟨Z292,Z4026,(R Z6971 u24 24),Z292⟩,⟨Z1113,Z4824,Z1113,Z1113⟩,⟨Z1976,(R (R Z5359 u90 90) u117 117),Z1976,Z1976⟩,⟨(R u121 Z2956 121),Z6092,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z456,(R Z4239 u117 117),(R Z7171 u55 55),Z456⟩,⟨(R u91 Z1392 91),Z4935,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2253 44),Z5566,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3318,Z6392,Z3318,Z3318⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4480 u107 107),(R Z7514 u24 24),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),(R (R Z5082 u84 84) u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),(R Z5689 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3528,Z6632,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3809,(R Z6845 u28 28),(R u65 Z69 65)⟩,⟨(R Z915 u90 90),(R Z4742 u107 107),(R (R Z7768 u28 28) u55 55),(R Z915 u90 90)⟩,⟨(R Z1865 u108 108),Z5262,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2740 u55 55) u61 61),Z5845,(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),Z4099,(R Z6998 u28 28),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),Z4843,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),(R (R Z5384 u90 90) u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3018,Z6144,Z3018,Z3018⟩⟩,⟨⟨Z515,(R Z4290 u90 90),(R Z7250 u28 28),Z515⟩,⟨Z1485,(R Z4993 u107 107),Z1485,Z1485⟩,⟨Z2313,Z5603,Z2313,Z2313⟩,⟨Z3359,(R Z6452 u24 24),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z720 7),Z4548,(R Z7568 u28 28),(R u7 Z720 7)⟩,⟨Z1724,(R (R Z5129 u84 84) u107 107),Z1724,Z1724⟩,⟨Z2593,(R Z5720 u107 107),Z2593,Z2593⟩,⟨Z3610,(R Z6705 u55 55),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z162,Z3864,Z6871,Z162⟩,⟨Z1023,(R Z4762 u84 84),(R Z7842 u55 55),Z1023⟩,⟨(R Z1921 u117 117),Z5285,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 Z2816 126),(R Z5985 u24 24),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4146 u84 84),Z7095,(R u7 Z338 7)⟩,⟨(R Z1232 u120 120),(R (R Z4864 u106 106) u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2077 u120 120),(R (R Z5408 u90 90) u117 117),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3119,Z6202,Z3119,Z3119⟩⟩,⟨⟨(R u80 Z578 80),(R Z4383 u106 106),Z7315,(R u80 Z578 80)⟩,⟨Z1556,(R (R Z5025 u107 107) u117 117),Z1556,Z1556⟩,⟨(R u126 Z2382 126),Z5627,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3420,(R Z6512 u24 24),Z3420,Z3420⟩⟩,⟨⟨(R u80 Z788 80),(R Z4596 u107 107),(R (R Z7633 u24 24) u28 28),(R u80 Z788 80)⟩,⟨(R Z1760 u106 106),(R (R Z5159 u84 84) u107 107),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2642,(R (R Z5754 u106 106) u107 107),Z2642,Z2642⟩,⟨Z3644,Z6741,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,Z6793,(R u65 Z24 65)⟩,⟨Z811,Z4655,(R Z7702 u24 24),Z811⟩,⟨Z1819,(R (R Z5199 u90 90) u107 107),Z1819,Z1819⟩,⟨Z2666,(R Z5789 u107 107),Z2666,Z2666⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3983,(R Z6921 u24 24),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z4793 u90 90),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z1960,(R (R Z5343 u90 90) u107 107),Z1960,Z1960⟩,⟨(R u57 Z2941 57),Z6046,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4200,(R Z7144 u55 55),(R u65 Z421 65)⟩,⟨(R u91 Z1373 91),(R Z4904 u84 84),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2200,(R Z5549 u106 106),Z2200,Z2200⟩,⟨(R u126 Z3209 126),(R Z6292 u55 55),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z635,(R Z4435 u107 107),(R Z7387 u55 55),Z635⟩,⟨(R u80 Z1640 80),(R (R Z5064 u84 84) u107 107),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2454,(R (R Z5668 u106 106) u117 117),Z2454,Z2454⟩,⟨Z3498,(R (R Z6565 u28 28) u55 55),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3780,(R Z6830 u24 24),(R u1 Z40 1)⟩,⟨Z873,Z4702,(R (R Z7747 u28 28) u55 55),Z873⟩,⟨Z1837,Z5239,Z1837,Z1837⟩,⟨(R u56 Z2685 56),(R Z5819 u117 117),(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨Z296,Z4055,Z6976,Z296⟩,⟨Z1118,(R Z4829 u107 107),Z1118,Z1118⟩,⟨(R u7 Z1986 7),(R Z5366 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2960 121),Z6108,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z464,(R Z4259 u90 90),Z7210,Z464⟩,⟨(R u91 Z1430 91),(R Z4947 u90 90),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2257 44),Z5587,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3323,(R Z6406 u24 24),Z3323,Z3323⟩⟩,⟨⟨(R u80 Z681 80),(R Z4498 u117 117),(R Z7519 u24 24),(R u80 Z681 80)⟩,⟨(R u65 Z1689 65),(R (R Z5105 u84 84) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),Z5696,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3563,Z6646,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3828,Z6856,(R u7 (R u1 Z89 1) 7)⟩,⟨Z940,(R Z4747 u117 117),Z7810,Z940⟩,⟨(R Z1869 u108 108),(R Z5269 u106 106),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2772,(R Z5864 u117 117),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z324 71),Z4115,Z7024,(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),(R Z4849 u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u56 Z2042 56),(R Z5390 u90 90),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6160,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u91 Z522 91),(R Z4295 u90 90),Z7267,(R u91 Z522 91)⟩,⟨Z1497,(R Z5008 u117 117),Z1497,Z1497⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5611 u106 106),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3376,Z6472,Z3376,Z3376⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4564 u106 106),(R Z7586 u24 24),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1735,(R (R Z5138 u84 84) u106 106),Z1735,Z1735⟩,⟨Z2602,Z5726,Z2602,Z2602⟩,⟨Z3615,Z6714,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z166,Z3874,(R Z6882 u55 55),Z166⟩,⟨Z1041,Z4771,Z1041,Z1041⟩,⟨Z1925,Z5292,Z1925,Z1925⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z5992 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4152 u84 84) u106 106),Z7101,(R u71 Z363 71)⟩,⟨(R u57 Z1242 57),(R Z4870 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2081 u120 120),(R Z5512 u107 107),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6216,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z586,Z4397,Z7324,Z586⟩,⟨(R Z1574 u27 27),Z5031,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u126 Z2394 126),(R Z5634 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3427,(R Z6522 u24 24),Z3427,Z3427⟩⟩,⟨⟨(R u80 Z795 80),(R Z4603 u107 107),(R Z7638 u24 24),(R u80 Z795 80)⟩,⟨(R Z1764 u106 106),(R (R Z5168 u84 84) u117 117),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2647,(R (R Z5759 u106 106) u107 107),Z2647,Z2647⟩,⟨Z3661,Z6748,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,Z6756,(R u1 Z5 1)⟩,⟨(R u80 Z800 80),(R Z4616 u107 107),(R Z7659 u55 55),(R u80 Z800 80)⟩,⟨Z1789,(R Z5176 u84 84),Z1789,Z1789⟩,⟨Z2655,(R Z5766 u106 106),Z2655,Z2655⟩⟩,⟨⟨(R Z190 u84 84),Z3879,Z6895,(R Z190 u84 84)⟩,⟨Z1051,Z4776,Z1051,Z1051⟩,⟨Z1943,(R Z5303 u117 117),Z1943,Z1943⟩,⟨(R u56 Z2890 56),Z6002,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4168 u84 84),(R (R Z7118 u24 24) u28 28),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z4877,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 Z2095 57),Z5524,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3198 126),Z6248,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z605,(R Z4408 u117 117),Z7337,Z605⟩,⟨(R u91 Z1590 91),Z5040,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u63 Z2413 63),(R Z5653 u106 106),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3445,(R (R Z6529 u24 24) u55 55),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3750,Z6799,(R u65 Z29 65)⟩,⟨(R u65 Z843 65),Z4666,(R Z7715 u24 24),(R u65 Z843 65)⟩,⟨Z1825,(R (R Z5204 u90 90) u117 117),Z1825,Z1825⟩,⟨(R u56 Z2672 56),(R Z5797 u107 107),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨Z270,Z4002,(R Z6948 u24 24),Z270⟩,⟨Z1103,(R Z4816 u106 106),Z1103,Z1103⟩,⟨Z1968,(R Z5350 u90 90),Z1968,Z1968⟩,⟨(R u121 Z2949 121),(R Z6060 u24 24),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4215 u106 106),Z7153,(R u65 Z430 65)⟩,⟨(R u91 Z1379 91),(R (R Z4917 u84 84) u117 117),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2246 44),(R (R Z5555 u107 107) u117 117),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6364 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z649,Z4451,Z7495,Z649⟩,⟨(R u80 Z1649 80),(R Z5071 u84 84),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u80 Z2489 80),(R Z5675 u107 107),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3512,Z6592,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3787,(R Z6836 u24 24),(R u65 Z62 65)⟩,⟨Z887,(R Z4716 u117 117),(R Z7754 u28 28),Z887⟩,⟨Z1850,(R Z5249 u107 107),Z1850,Z1850⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z5828 u117 117),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4082 u106 106),(R Z6985 u24 24),(R u7 Z304 7)⟩,⟨Z1125,(R Z4834 u117 117),Z1125,Z1125⟩,⟨(R u71 Z2010 71),(R (R Z5375 u90 90) u106 106),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2965,Z6124,Z2965,Z2965⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R (R Z4274 u90 90) u106 106),(R Z7227 u24 24),(R (R Z489 u90 90) u106 106)⟩,⟨(R (R Z1469 u30 30) u61 61),Z4977,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u44 Z2262 44),Z5593,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3335,Z6416,Z3335,Z3335⟩⟩,⟨⟨(R u80 Z690 80),Z4527,Z7531,(R u80 Z690 80)⟩,⟨(R u65 Z1700 65),(R (R Z5117 u84 84) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2579,(R Z5709 u106 106),Z2579,Z2579⟩,⟨Z3570,Z6664,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3835,(R Z6862 u55 55),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z961 91),(R Z4755 u84 84),Z7824,(R u91 Z961 91)⟩,⟨Z1888,(R Z5275 u106 106),Z1888,Z1888⟩,⟨(R u62 (R u56 Z2783 56) 62),Z5958,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4128 u84 84) u90 90),(R Z7043 u28 28),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),(R Z4855 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2057,(R Z5397 u90 90),Z2057,Z2057⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6184,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u44 Z550 44),(R Z4308 u90 90),Z7284,(R u44 Z550 44)⟩,⟨(R u126 Z1536 126),(R Z5015 u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2339,(R Z5618 u107 107),Z2339,Z2339⟩,⟨Z3386,(R (R Z6496 u24 24) u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4575 u106 106) u117 117),(R Z7592 u28 28),(R u71 Z745 71)⟩,⟨Z1741,(R (R Z5150 u84 84) u106 106),Z1741,Z1741⟩,⟨Z2611,(R Z5734 u117 117),Z2611,Z2611⟩,⟨Z3620,Z6726,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3696,Z6761,(R u1 Z17 1)⟩,⟨(R u80 Z804 80),(R Z4635 u117 117),(R (R Z7691 u24 24) u28 28),(R u80 Z804 80)⟩,⟨Z1797,(R Z5185 u84 84),Z1797,Z1797⟩,⟨Z2659,(R Z5772 u106 106),Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3883,(R Z6906 u24 24),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1072 u117 117),(R Z4780 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1951,(R (R Z5330 u90 90) u106 106),Z1951,Z1951⟩,⟨(R (R u56 (R (R Z2903 u24 24) u55 55) 56) u64 64),Z6012,(R (R u56 (R (R Z2903 u24 24) u55 55) 56) u64 64),(R (R u56 (R (R Z2903 u24 24) u55 55) 56) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4176 u84 84) u117 117),(R Z7123 u24 24),(R u1 Z389 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z4885 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 Z2128 121),Z5534,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3202 126),Z6260,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z620,Z4422,(R Z7346 u24 24),Z620⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5049,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2431,(R Z5659 u117 117),Z2431,Z2431⟩,⟨Z3454,(R Z6538 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,Z6809,(R u65 Z33 65)⟩,⟨(R u65 Z851 65),(R Z4678 u117 117),(R Z7725 u24 24),(R u65 Z851 65)⟩,⟨(R u44 Z1829 44),Z5229,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u56 Z2677 56),(R (R Z5803 u107 107) u117 117),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨Z289,(R Z4012 u106 106),Z6962,Z289⟩,⟨Z1109,Z4820,Z1109,Z1109⟩,⟨Z1973,(R Z5355 u90 90),Z1973,Z1973⟩,⟨(R u121 Z2953 121),Z6080,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z446,Z4232,(R Z7162 u55 55),Z446⟩,⟨(R u91 Z1389 91),Z4929,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2250 44),Z5561,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u126 Z3306 126),Z6380,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z657,Z4463,Z7507,Z657⟩,⟨Z1654,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1654,Z1654⟩,⟨(R Z2501 u108 108),(R Z5683 u117 117),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3522,Z6604,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3805,(R Z6841 u28 28),(R u65 Z66 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4738,(R (R Z7762 u28 28) u55 55),(R (R Z912 u84 84) u90 90)⟩,⟨Z1857,(R Z5258 u106 106),Z1857,Z1857⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z5839 u117 117),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z316 7),Z4091,(R Z6993 u28 28),(R u7 Z316 7)⟩,⟨Z1129,(R Z4840 u107 107),Z1129,Z1129⟩,⟨(R u71 Z2018 71),(R (R Z5380 u90 90) u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6132 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z493,(R Z4284 u90 90),(R Z7245 u24 24),Z493⟩,⟨Z1476,Z4989,Z1476,Z1476⟩,⟨(R u44 Z2268 44),(R Z5599 u107 107),(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨Z3353,Z6440,Z3353,Z3353⟩⟩,⟨⟨Z703,(R Z4539 u117 117),Z7550,Z703⟩,⟨Z1712,(R (R Z5123 u84 84) u117 117),Z1712,Z1712⟩,⟨Z2585,(R (R Z5713 u106 106) u117 117),Z2585,Z2585⟩,⟨Z3594,Z6682,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z158,Z3860,Z6867,Z158⟩,⟨Z980,(R (R Z4759 u84 84) u107 107),(R Z7832 u55 55),Z980⟩,⟨Z1908,(R Z5280 u107 107),Z1908,Z1908⟩,⟨(R u62 Z2790 62),Z5968,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4138 u84 84),(R Z7067 u55 55),(R u71 Z333 71)⟩,⟨(R Z1229 u84 84),(R Z4861 u106 106),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2069,(R Z5403 u90 90),Z2069,Z2069⟩,⟨Z3106,(R Z6194 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z574,Z4376,(R Z7292 u55 55),Z574⟩,⟨(R Z1547 u90 90),(R Z5021 u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2346,(R Z5623 u107 107),Z2346,Z2346⟩,⟨Z3413,(R Z6506 u24 24),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z751 71),(R Z4590 u107 107),Z7607,(R u71 Z751 71)⟩,⟨Z1754,(R (R Z5155 u84 84) u106 106),Z1754,Z1754⟩,⟨Z2629,Z5745,Z2629,Z2629⟩,⟨Z3637,(R Z6738 u28 28),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3725,Z6772,(R u65 Z21 65)⟩,⟨(R u80 Z808 80),Z4644,(R (R (R Z7696 u24 24) u28 28) u55 55),(R u80 Z808 80)⟩,⟨(R Z1816 u107 107),(R Z5196 u90 90),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2663,(R (R Z5779 u106 106) u117 117),Z2663,Z2663⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3974,Z6915,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,(R (R Z4789 u90 90) u106 106),Z1076,Z1076⟩,⟨Z1955,(R Z5338 u90 90),Z1955,Z1955⟩,⟨(R u57 Z2936 57),Z6024,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4191 u90 90),(R Z7134 u28 28),(R u1 Z405 1)⟩,⟨(R u91 Z1369 91),Z4892,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u44 Z2194 44),(R Z5544 u106 106),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u126 Z3206 126),Z6276,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z628,(R Z4431 u106 106),Z7378,Z628⟩,⟨(R u80 Z1635 80),(R Z5060 u84 84),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2451 u127 127),(R Z5665 u106 106),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3488,(R Z6560 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3775,Z6822,(R u1 Z37 1)⟩,⟨Z859,Z4687,(R Z7742 u28 28),Z859⟩,⟨Z1834,Z5236,Z1834,Z1834⟩,⟨Z2682,(R (R Z5812 u107 107) u117 117),Z2682,Z2682⟩⟩,⟨⟨Z293,Z4042,(R Z6972 u28 28),Z293⟩,⟨Z1114,Z4826,Z1114,Z1114⟩,⟨Z1977,(R Z5361 u90 90),Z1977,Z1977⟩,⟨(R u121 Z2957 121),Z6094,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z459,Z4246,(R Z7172 u55 55),Z459⟩,⟨(R u91 Z1393 91),(R Z4939 u90 90),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2254 44),Z5570,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3319,Z6394,Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4486,(R Z7515 u24 24),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u1 Z1668 1),(R (R Z5083 u84 84) u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2518 57),Z5691,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3530,Z6636,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R Z6846 u28 28),(R u65 Z70 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4743,Z7780,(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1866 u108 108),(R Z5264 u117 117),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2741 u55 55) u61 61),(R Z5848 u117 117),(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),Z4103,(R Z6999 u28 28),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),Z4844,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),(R (R Z5385 u90 90) u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6148,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4291 u90 90),(R Z7252 u28 28),(R Z517 u27 27)⟩,⟨Z1487,(R Z4998 u117 117),Z1487,Z1487⟩,⟨(R (R Z2316 u46 46) u61 61),Z5606,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3372,(R Z6456 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4554 u106 106) u107 107),(R (R Z7578 u24 24) u28 28),(R u7 Z722 7)⟩,⟨Z1726,(R Z5131 u84 84),Z1726,Z1726⟩,⟨Z2596,(R (R Z5721 u107 107) u117 117),Z2596,Z2596⟩,⟨Z3611,(R Z6708 u55 55),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z163,Z3866,Z6875,Z163⟩,⟨Z1030,(R (R Z4764 u84 84) u117 117),Z1030,Z1030⟩,⟨(R Z1922 u117 117),Z5286,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 Z2818 126),(R Z5986 u24 24),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4147 u84 84),(R Z7096 u24 24),(R u7 Z341 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z4866 u106 106),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2078,(R Z5410 u90 90),Z2078,Z2078⟩,⟨(R Z3120 u108 108),Z6206,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z580,(R Z4387 u107 107),Z7320,Z580⟩,⟨(R u63 Z1557 63),(R Z5027 u107 107),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u126 Z2384 126),(R Z5628 u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3422,(R Z6513 u24 24),Z3422,Z3422⟩⟩,⟨⟨(R u80 Z790 80),(R Z4598 u107 107),(R Z7634 u24 24),(R u80 Z790 80)⟩,⟨Z1761,(R (R Z5160 u84 84) u107 107),Z1761,Z1761⟩,⟨Z2643,(R (R Z5755 u106 106) u107 107),Z2643,Z2643⟩,⟨Z3645,Z6743,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,Z6794,(R u65 Z25 65)⟩,⟨(R u1 Z814 1),Z4656,(R (R Z7704 u24 24) u55 55),(R u1 Z814 1)⟩,⟨(R u44 Z1820 44),(R Z5200 u90 90),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u56 Z2667 56),(R Z5790 u107 107),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨Z247,(R Z3986 u90 90),(R Z6922 u28 28),Z247⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z4794 u90 90),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z1961,(R Z5344 u90 90),Z1961,Z1961⟩,⟨(R u57 Z2945 57),Z6049,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4203,Z7145,(R u65 Z422 65)⟩,⟨(R u91 Z1375 91),(R (R Z4905 u84 84) u90 90),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2207,(R Z5551 u107 107),Z2207,Z2207⟩,⟨(R u126 Z3210 126),Z6356,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z641,Z4443,Z7489,Z641⟩,⟨(R u80 Z1642 80),(R Z5065 u84 84),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u44 Z2459 44),(R Z5670 u106 106),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3501,(R (R Z6568 u28 28) u55 55),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3782,(R Z6831 u24 24),(R u1 Z42 1)⟩,⟨Z875,Z4703,(R Z7749 u28 28),Z875⟩,⟨(R u44 Z1838 44),Z5241,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2694,Z5821,Z2694,Z2694⟩⟩,⟨⟨Z297,(R Z4058 u90 90),Z6979,Z297⟩,⟨Z1119,Z4830,Z1119,Z1119⟩,⟨(R u7 Z1990 7),(R (R Z5369 u90 90) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),Z6114,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z467,(R Z4263 u90 90),Z7213,Z467⟩,⟨Z1439,(R (R Z4948 u90 90) u117 117),Z1439,Z1439⟩,⟨(R u44 Z2258 44),(R Z5588 u106 106),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3325,(R Z6408 u24 24),Z3325,Z3325⟩⟩,⟨⟨(R u80 Z682 80),Z4506,(R Z7520 u24 24),(R u80 Z682 80)⟩,⟨(R u65 Z1692 65),(R Z5107 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),(R Z5698 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3564,Z6648,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3829,Z6857,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z941 u27 27),Z4749,(R Z7811 u55 55),(R Z941 u27 27)⟩,⟨(R Z1870 u108 108),(R Z5270 u106 106),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z5910 u24 24),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4116,(R Z7026 u55 55),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),Z4851,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u56 Z2044 56),(R Z5391 u90 90),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6164,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u91 Z525 91),(R Z4296 u90 90),Z7273,(R u91 Z525 91)⟩,⟨Z1498,Z5010,Z1498,Z1498⟩,⟨(R Z2321 u61 61),(R Z5612 u106 106),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3380,Z6476,Z3380,Z3380⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4566 u106 106),(R Z7588 u28 28),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1736,(R Z5140 u84 84),Z1736,Z1736⟩,⟨Z2605,Z5727,Z2605,Z2605⟩,⟨Z3616,(R Z6720 u24 24),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z182,Z3875,(R Z6883 u55 55),Z182⟩,⟨Z1044,Z4772,Z1044,Z1044⟩,⟨Z1928,(R Z5294 u117 117),Z1928,Z1928⟩,⟨(R (R Z2874 u117 117) u120 120),Z5994,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4154 u84 84) u107 107),Z7102,(R u71 Z364 71)⟩,⟨(R u57 Z1244 57),(R Z4871 u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2082 u120 120),Z5513,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6224,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u80 Z589 80),Z4400,Z7325,(R u80 Z589 80)⟩,⟨(R u91 Z1580 91),(R Z5032 u117 117),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2401,Z5636,Z2401,Z2401⟩,⟨Z3428,(R Z6524 u24 24),Z3428,Z3428⟩⟩,⟨⟨(R u80 Z796 80),(R (R Z4606 u107 107) u117 117),(R Z7641 u24 24),(R u80 Z796 80)⟩,⟨Z1765,(R Z5170 u84 84),Z1765,Z1765⟩,⟨Z2648,(R Z5761 u106 106),Z2648,Z2648⟩,⟨Z3663,Z6751,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3689,Z6757,(R u1 Z7 1)⟩,⟨(R u80 Z801 80),Z4622,Z7671,(R u80 Z801 80)⟩,⟨Z1790,(R Z5178 u84 84),Z1790,Z1790⟩,⟨Z2656,(R Z5768 u106 106),Z2656,Z2656⟩⟩,⟨⟨(R Z191 u84 84),Z3880,Z6896,(R Z191 u84 84)⟩,⟨Z1054,Z4777,Z1054,Z1054⟩,⟨(R Z1945 u46 46),Z5305,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R u56 (R Z2899 u55 55) 56) u64 64),Z6004,(R (R u56 (R Z2899 u55 55) 56) u64 64),(R (R u56 (R Z2899 u55 55) 56) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4170 u84 84),(R Z7119 u24 24),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u121 Z1279 121),(R Z4879 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2100 57),Z5525,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3199 126),(R Z6252 u24 24),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z609,Z4414,Z7338,Z609⟩,⟨(R u91 Z1591 91),(R Z5043 u117 117),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u63 Z2415 63),(R Z5654 u107 107),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3447,(R (R Z6530 u24 24) u55 55),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3752,(R Z6805 u55 55),(R u65 Z30 65)⟩,⟨(R u65 Z845 65),Z4667,(R Z7716 u24 24),(R u65 Z845 65)⟩,⟨(R u44 Z1826 44),(R Z5206 u90 90),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u56 Z2673 56),(R (R Z5798 u107 107) u117 117),(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨Z272,Z4004,Z6959,Z272⟩,⟨Z1105,(R Z4817 u107 107),Z1105,Z1105⟩,⟨Z1969,(R Z5352 u90 90),Z1969,Z1969⟩,⟨(R u121 Z2950 121),(R Z6062 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4218 u107 107),Z7155,(R u65 Z431 65)⟩,⟨(R u91 Z1384 91),(R Z4919 u84 84),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2247 44),(R Z5557 u107 107),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),Z6370,(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z650,Z4452,Z7496,Z650⟩,⟨Z1650,(R (R Z5074 u84 84) u90 90),Z1650,Z1650⟩,⟨(R u80 Z2490 80),(R (R Z5676 u107 107) u117 117),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3515,(R Z6597 u55 55),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3789,(R Z6837 u24 24),(R u65 Z63 65)⟩,⟨Z897,(R Z4733 u84 84),(R Z7757 u28 28),Z897⟩,⟨Z1851,Z5251,Z1851,Z1851⟩,⟨(R (R Z2715 u84 84) u120 120),Z5830,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4083 u106 106),(R Z6987 u24 24),(R u7 Z305 7)⟩,⟨Z1126,Z4836,Z1126,Z1126⟩,⟨(R u71 Z2012 71),(R (R Z5376 u90 90) u106 106),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6126 u24 24),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4275 u90 90) u106 106),(R (R Z7238 u24 24) u28 28),(R (R Z490 u90 90) u106 106)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z4981 u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u44 Z2264 44),(R Z5594 u117 117),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3341,Z6424,Z3341,Z3341⟩⟩,⟨⟨(R u80 Z691 80),Z4531,Z7534,(R u80 Z691 80)⟩,⟨(R u65 Z1701 65),(R (R Z5118 u84 84) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2581,(R Z5710 u106 106),Z2581,Z2581⟩,⟨Z3589,Z6666,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3854,Z6863,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z966 u84 84),(R Z4756 u84 84),Z7825,(R Z966 u84 84)⟩,⟨Z1893,(R Z5277 u107 107),Z1893,Z1893⟩,⟨(R u62 (R u56 Z2786 56) 62),Z5960,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4133 u84 84),Z7044,(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),Z4857,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2058,(R Z5398 u90 90),Z2058,Z2058⟩,⟨Z3071,Z6188,Z3071,Z3071⟩⟩,⟨⟨(R u44 Z555 44),Z4371,Z7285,(R u44 Z555 44)⟩,⟨(R u126 Z1541 126),(R Z5016 u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2342,(R Z5619 u107 107),Z2342,Z2342⟩,⟨Z3388,(R Z6500 u24 24),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z746 71),(R Z4582 u106 106),(R Z7594 u28 28),(R u71 Z746 71)⟩,⟨Z1744,(R (R Z5151 u84 84) u106 106),Z1744,Z1744⟩,⟨Z2612,Z5736,Z2612,Z2612⟩,⟨Z3632,Z6731,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,Z6765,(R u1 Z18 1)⟩,⟨(R u80 Z805 80),(R Z4636 u117 117),(R (R Z7692 u24 24) u28 28),(R u80 Z805 80)⟩,⟨(R Z1813 u107 107),(R (R Z5188 u84 84) u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2660,(R Z5774 u106 106),Z2660,Z2660⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3884,Z6909,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1073 u117 117),Z4782,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1952,(R Z5332 u90 90),Z1952,Z1952⟩,⟨(R (R u56 (R Z2904 u24 24) 56) u64 64),Z6018,(R (R u56 (R Z2904 u24 24) 56) u64 64),(R (R u56 (R Z2904 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4182 u84 84),(R Z7126 u24 24),(R u1 Z392 1)⟩,⟨(R Z1312 u28 28),Z4887,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2131 u106 106) u107 107),Z5540,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3203 126),Z6268,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z621,Z4424,(R Z7348 u24 24),Z621⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5052 u117 117),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2448 u107 107) u127 127),Z5661,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3455,(R Z6542 u28 28),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3757,Z6811,(R u65 Z34 65)⟩,⟨(R u65 Z853 65),(R Z4679 u117 117),(R Z7730 u24 24),(R u65 Z853 65)⟩,⟨Z1831,(R Z5231 u117 117),Z1831,Z1831⟩,⟨(R u56 Z2678 56),(R Z5805 u107 107),(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨Z290,(R Z4014 u107 107),Z6964,Z290⟩,⟨Z1110,Z4821,Z1110,Z1110⟩,⟨Z1974,(R Z5356 u90 90),Z1974,Z1974⟩,⟨(R u121 Z2954 121),Z6082,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z452,Z4235,Z7165,Z452⟩,⟨(R u91 Z1390 91),Z4931,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2251 44),(R Z5562 u117 117),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6382,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4464,(R (R Z7512 u24 24) u28 28),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1659,(R (R Z5080 u84 84) u90 90),Z1659,Z1659⟩,⟨Z2507,Z5685,Z2507,Z2507⟩,⟨Z3524,Z6622,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3806,(R Z6842 u28 28),(R u65 Z67 65)⟩,⟨(R Z913 u84 84),Z4739,(R Z7766 u28 28),(R Z913 u84 84)⟩,⟨Z1860,Z5260,Z1860,Z1860⟩,⟨Z2729,Z5841,Z2729,Z2729⟩⟩,⟨⟨(R u7 Z317 7),Z4095,(R Z6995 u28 28),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),Z4841,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),(R (R Z5382 u90 90) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6136,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z494,(R Z4286 u90 90),(R Z7246 u24 24),Z494⟩,⟨Z1481,Z4991,Z1481,Z1481⟩,⟨Z2295,Z5600,Z2295,Z2295⟩,⟨Z3355,(R Z6448 u55 55),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z716 7),Z4546,(R Z7566 u55 55),(R u7 Z716 7)⟩,⟨Z1717,(R Z5125 u84 84),Z1717,Z1717⟩,⟨Z2586,(R Z5715 u106 106),Z2586,Z2586⟩,⟨Z3596,Z6684,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z160,Z3861,(R Z6868 u55 55),Z160⟩,⟨Z986,(R Z4760 u84 84),Z7835,Z986⟩,⟨Z1919,(R (R Z5281 u107 107) u117 117),Z1919,Z1919⟩,⟨(R u62 Z2792 62),Z5974,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z334,(R Z4140 u84 84),(R Z7084 u24 24),Z334⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z4862 u106 106),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2071,(R (R Z5404 u90 90) u117 117),Z2071,Z2071⟩,⟨Z3115,(R Z6196 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z575,Z4379,Z7307,Z575⟩,⟨Z1553,(R Z5023 u107 107),Z1553,Z1553⟩,⟨Z2347,Z5625,Z2347,Z2347⟩,⟨Z3415,(R Z6508 u24 24),Z3415,Z3415⟩⟩,⟨⟨(R u80 Z785 80),(R Z4594 u107 107),Z7613,(R u80 Z785 80)⟩,⟨Z1757,(R (R Z5157 u84 84) u107 107),Z1757,Z1757⟩,⟨(R Z2634 u55 55),(R Z5748 u117 117),(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3641,Z6739,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,Z6774,(R u65 Z22 65)⟩,⟨(R u80 Z809 80),Z4650,(R Z7698 u24 24),(R u80 Z809 80)⟩,⟨(R Z1817 u107 107),(R Z5197 u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2664,(R Z5781 u106 106),Z2664,Z2664⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3978 u84 84),Z6919,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,(R (R Z4790 u90 90) u107 107),Z1082,Z1082⟩,⟨Z1957,(R Z5340 u90 90),Z1957,Z1957⟩,⟨(R u57 Z2939 57),(R Z6028 u55 55),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4197,(R Z7135 u28 28),(R u65 Z415 65)⟩,⟨(R u91 Z1370 91),Z4896,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u44 Z2196 44),(R Z5545 u106 106),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u126 Z3207 126),Z6284,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z631,(R Z4433 u107 107),Z7381,Z631⟩,⟨Z1637,(R Z5062 u84 84),Z1637,Z1637⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z5666 u106 106),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3489,(R Z6562 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3776,(R Z6828 u55 55),(R u1 Z38 1)⟩,⟨Z864,Z4688,(R Z7743 u28 28),Z864⟩,⟨(R u44 Z1835 44),(R Z5237 u106 106),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u56 Z2683 56),Z5817,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨Z294,(R Z4051 u84 84),Z6973,Z294⟩,⟨Z1115,Z4827,Z1115,Z1115⟩,⟨(R u7 Z1981 7),(R (R Z5363 u90 90) u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2958 121),(R Z6100 u55 55),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z461,Z4247,Z7175,Z461⟩,⟨(R u91 Z1426 91),(R Z4944 u90 90),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2255 44),Z5579,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3321,(R Z6400 u55 55),Z3321,Z3321⟩⟩,⟨⟨(R u80 Z679 80),Z4490,(R Z7516 u24 24),(R u80 Z679 80)⟩,⟨(R u1 Z1672 1),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),Z5693,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3531,Z6642,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3826,(R (R Z6847 u28 28) u55 55),(R u65 Z71 65)⟩,⟨Z921,Z4745,Z7798,Z921⟩,⟨Z1867,Z5266,Z1867,Z1867⟩,⟨(R (R Z2743 u55 55) u61 61),Z5855,(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4107 u117 117),Z7003,(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),(R Z4845 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2024,(R (R (R Z5386 u90 90) u107 107) u117 117),Z2024,Z2024⟩,⟨(R u57 Z3020 57),Z6152,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4292 u90 90),(R Z7255 u28 28),(R Z518 u27 27)⟩,⟨Z1495,Z5000,Z1495,Z1495⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5608 u106 106) u107 107),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3373,Z6460,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4556 u106 106) u107 107),(R Z7581 u24 24),(R u7 Z723 7)⟩,⟨Z1729,(R Z5132 u84 84),Z1729,Z1729⟩,⟨Z2598,(R Z5723 u107 107),Z2598,Z2598⟩,⟨Z3613,(R Z6710 u55 55),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z164,Z3868,Z6876,Z164⟩,⟨Z1032,(R Z4766 u84 84),Z1032,Z1032⟩,⟨(R Z1923 u117 117),(R Z5288 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z5988 u24 24),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4150 u84 84) u106 106),(R Z7097 u28 28),(R u71 Z361 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z4868 u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2079 u120 120),(R (R Z5413 u90 90) u117 117),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3121 u108 108),Z6208,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u80 Z583 80),Z4390,(R Z7321 u24 24),(R u80 Z583 80)⟩,⟨(R u63 Z1568 63),Z5029,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u126 Z2388 126),Z5630,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3424,(R Z6514 u24 24),Z3424,Z3424⟩⟩,⟨⟨(R u80 Z791 80),(R Z4600 u107 107),(R Z7636 u24 24),(R u80 Z791 80)⟩,⟨(R Z1762 u106 106),(R (R Z5163 u84 84) u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2645,(R (R Z5756 u106 106) u107 107),Z2645,Z2645⟩,⟨Z3647,Z6745,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3738,(R Z6795 u24 24),(R u65 Z26 65)⟩,⟨(R u1 Z817 1),(R Z4658 u117 117),(R Z7705 u24 24),(R u1 Z817 1)⟩,⟨Z1821,(R Z5201 u90 90),Z1821,Z1821⟩,⟨Z2668,(R (R Z5792 u107 107) u117 117),Z2668,Z2668⟩⟩,⟨⟨Z267,Z3994,Z6923,Z267⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R Z4795 u90 90) u117 117),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z1962,(R Z5345 u90 90),Z1962,Z1962⟩,⟨(R u57 Z2946 57),Z6052,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4204,Z7146,(R u65 Z424 65)⟩,⟨(R u91 Z1376 91),(R (R Z4911 u84 84) u106 106),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u44 Z2243 44),(R Z5552 u107 107),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3230 63),(R Z6358 u24 24),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z644,Z4446,(R Z7490 u24 24),Z644⟩,⟨Z1643,(R Z5066 u84 84),Z1643,Z1643⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z5672 u107 107),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3505,Z6576,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3783,(R Z6832 u24 24),(R u1 Z43 1)⟩,⟨Z877,Z4704,(R Z7751 u28 28),Z877⟩,⟨Z1845,(R Z5243 u117 117),Z1845,Z1845⟩,⟨Z2695,Z5823,Z2695,Z2695⟩⟩,⟨⟨Z298,Z4067,(R Z6981 u55 55),Z298⟩,⟨Z1121,Z4831,Z1121,Z1121⟩,⟨(R u7 Z1992 7),(R Z5371 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),Z6116,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z477,(R Z4264 u90 90),(R Z7216 u24 24),Z477⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z4950 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u44 Z2259 44),(R Z5589 u107 107),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3326,(R Z6409 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z683,(R Z4514 u106 106),(R (R Z7521 u24 24) u55 55),Z683⟩,⟨(R u65 Z1694 65),(R Z5108 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),Z5700,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3566,(R Z6652 u55 55),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3830,Z6858,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z943 u27 27),(R Z4751 u84 84),Z7818,(R Z943 u27 27)⟩,⟨Z1871,(R Z5271 u106 106),Z1871,Z1871⟩,⟨(R u62 Z2777 62),Z5926,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4123 u84 84),Z7039,(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),Z4852,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u56 Z2046 56),(R Z5392 u90 90),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u57 Z3032 57),(R Z6168 u55 55),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z4299 u90 90) u117 117),(R Z7277 u55 55),(R Z541 u107 107)⟩,⟨Z1499,(R (R Z5012 u106 106) u107 107),Z1499,Z1499⟩,⟨Z2332,(R (R Z5613 u106 106) u117 117),Z2332,Z2332⟩,⟨Z3382,Z6484,Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4567 u106 106),(R Z7589 u28 28),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1737,(R Z5146 u84 84),Z1737,Z1737⟩,⟨Z2607,(R Z5728 u117 117),Z2607,Z2607⟩,⟨Z3617,Z6723,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z185,Z3876,(R Z6890 u24 24),Z185⟩,⟨Z1046,Z4773,Z1046,Z1046⟩,⟨Z1931,Z5296,Z1931,Z1931⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z5996,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4156 u84 84) u107 107),(R Z7106 u55 55),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u57 Z1245 57),(R (R Z4872 u107 107) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2083,Z5519,Z2083,Z2083⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z6232 u55 55),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z596 u108 108),Z4403,Z7326,(R Z596 u108 108)⟩,⟨Z1581,Z5034,Z1581,Z1581⟩,⟨Z2402,Z5641,Z2402,Z2402⟩,⟨Z3430,(R Z6525 u24 24),Z3430,Z3430⟩⟩,⟨⟨(R u80 Z797 80),(R (R Z4607 u107 107) u117 117),(R (R Z7642 u24 24) u55 55),(R u80 Z797 80)⟩,⟨Z1773,(R Z5172 u84 84),Z1773,Z1773⟩,⟨Z2649,(R Z5762 u106 106),Z2649,Z2649⟩,⟨Z3665,(R Z6753 u24 24),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3690,Z6758,(R u1 Z15 1)⟩,⟨(R u80 Z802 80),Z4623,(R (R Z7689 u24 24) u28 28),(R u80 Z802 80)⟩,⟨Z1791,(R (R Z5179 u84 84) u117 117),Z1791,Z1791⟩,⟨Z2657,(R Z5769 u106 106),Z2657,Z2657⟩⟩,⟨⟨(R Z192 u84 84),Z3881,(R Z6900 u55 55),(R Z192 u84 84)⟩,⟨Z1060,Z4778,Z1060,Z1060⟩,⟨(R Z1948 u46 46),(R Z5308 u117 117),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R u56 (R (R Z2900 u24 24) u55 55) 56) u64 64),Z6008,(R (R u56 (R (R Z2900 u24 24) u55 55) 56) u64 64),(R (R u56 (R (R Z2900 u24 24) u55 55) 56) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4172 u84 84),(R Z7121 u24 24),(R u71 Z370 71)⟩,⟨(R u121 Z1280 121),Z4881,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2102 57),(R Z5528 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3200 126),(R Z6254 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z615,Z4415,(R Z7342 u55 55),Z615⟩,⟨(R Z1603 u127 127),Z5045,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2423,Z5655,Z2423,Z2423⟩,⟨Z3451,(R (R Z6532 u24 24) u55 55),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3753,(R Z6807 u24 24),(R u65 Z31 65)⟩,⟨(R u65 Z847 65),Z4668,(R (R Z7717 u24 24) u55 55),(R u65 Z847 65)⟩,⟨(R u44 Z1827 44),(R Z5225 u106 106),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2675,(R Z5800 u107 107),Z2675,Z2675⟩⟩,⟨⟨Z287,Z4006,(R Z6960 u24 24),Z287⟩,⟨Z1106,Z4818,Z1106,Z1106⟩,⟨Z1971,(R (R Z5353 u90 90) u106 106),Z1971,Z1971⟩,⟨(R u121 Z2951 121),Z6068,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z436,Z4226,Z7156,Z436⟩,⟨(R u91 Z1386 91),(R Z4921 u90 90),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u44 Z2248 44),Z5559,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u126 Z3302 126),Z6374,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z651,(R Z4455 u117 117),(R Z7500 u55 55),Z651⟩,⟨(R u80 Z1651 80),(R (R Z5075 u84 84) u90 90),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u80 Z2495 80),(R Z5678 u107 107),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3517,(R Z6600 u55 55),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3801,(R (R Z6838 u24 24) u55 55),(R u65 Z64 65)⟩,⟨Z909,Z4734,(R Z7760 u28 28),Z909⟩,⟨Z1854,(R Z5254 u117 117),Z1854,Z1854⟩,⟨(R Z2716 u84 84),(R Z5833 u117 117),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4086 u107 107),(R Z6990 u24 24),(R u7 Z306 7)⟩,⟨Z1127,Z4838,Z1127,Z1127⟩,⟨(R u71 Z2013 71),(R (R Z5377 u90 90) u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6128 u24 24),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4278 u90 90) u107 107),(R Z7241 u24 24),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z4982 u107 107),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u44 Z2266 44),Z5596,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3351,Z6428,Z3351,Z3351⟩⟩,⟨⟨(R u80 Z692 80),Z4535,Z7541,(R u80 Z692 80)⟩,⟨(R u65 Z1703 65),(R Z5119 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2582,(R Z5711 u106 106),Z2582,Z2582⟩,⟨Z3591,(R Z6672 u55 55),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3858,Z6864,(R u71 (R u65 Z127 65) 71)⟩,⟨Z973,(R Z4757 u84 84),(R Z7826 u55 55),Z973⟩,⟨Z1899,(R Z5278 u107 107),Z1899,Z1899⟩,⟨(R u62 (R u56 Z2787 56) 62),Z5962,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4135 u84 84),(R Z7052 u55 55),(R u71 Z331 71)⟩,⟨Z1210,(R (R Z4859 u106 106) u107 107),Z1210,Z1210⟩,⟨Z2061,(R (R Z5399 u90 90) u117 117),Z2061,Z2061⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6190 u24 24),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u44 Z561 44),Z4374,Z7290,(R u44 Z561 44)⟩,⟨(R u126 Z1542 126),(R (R Z5017 u106 106) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2344,(R Z5620 u107 107),Z2344,Z2344⟩,⟨Z3390,(R Z6502 u24 24),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z748 71),(R Z4583 u106 106),(R Z7595 u28 28),(R u71 Z748 71)⟩,⟨Z1750,(R (R Z5152 u84 84) u106 106),Z1750,Z1750⟩,⟨Z2613,(R Z5739 u117 117),Z2613,Z2613⟩,⟨Z3633,Z6735,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3713,(R Z6768 u24 24),(R u65 Z19 65)⟩,⟨(R u80 Z806 80),Z4641,(R (R Z7694 u24 24) u28 28),(R u80 Z806 80)⟩,⟨Z1814,(R Z5194 u90 90),Z1814,Z1814⟩,⟨Z2661,(R (R Z5775 u106 106) u117 117),Z2661,Z2661⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3885,Z6911,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1074 u117 117),(R Z4787 u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1953,(R Z5333 u90 90),Z1953,Z1953⟩,⟨(R u57 Z2933 57),Z6020,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4183 u84 84),(R (R Z7127 u24 24) u55 55),(R u1 Z398 1)⟩,⟨(R (R Z1314 u28 28) u30 30),Z4889,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u44 Z2151 44),(R (R Z5542 u106 106) u107 107),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u126 Z3204 126),Z6269,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z623,Z4427,(R Z7360 u28 28),Z623⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R Z5057 u84 84) u90 90),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R Z2449 u107 107),(R (R Z5663 u106 106) u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3456,(R Z6548 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3759,(R Z6817 u55 55),Z35⟩,⟨(R u65 Z854 65),(R Z4680 u117 117),(R (R Z7732 u24 24) u55 55),(R u65 Z854 65)⟩,⟨(R u44 Z1832 44),Z5233,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u56 Z2679 56),(R (R Z5807 u107 107) u117 117),(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨Z291,Z4022,Z6965,Z291⟩,⟨Z1112,(R Z4822 u117 117),Z1112,Z1112⟩,⟨Z1975,(R Z5358 u90 90),Z1975,Z1975⟩,⟨(R u121 Z2955 121),Z6084,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z453,Z4236,(R Z7166 u55 55),Z453⟩,⟨(R u91 Z1391 91),(R Z4933 u117 117),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2252 44),Z5564,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3317,Z6390,Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4478 u107 107),(R Z7513 u24 24),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R (R Z5081 u84 84) u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),Z5688,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3527,(R Z6628 u55 55),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3808,(R Z6843 u28 28),(R u65 Z68 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4741 u106 106),(R (R Z7767 u28 28) u55 55),(R (R Z914 u84 84) u90 90)⟩,⟨Z1863,Z5261,Z1863,Z1863⟩,⟨Z2738,(R Z5843 u117 117),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z318 71),Z4098,(R Z6996 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),Z4842,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),(R (R Z5383 u90 90) u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6142,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4288 u90 90),(R (R Z7247 u24 24) u55 55),(R Z514 u27 27)⟩,⟨Z1484,(R Z4992 u106 106),Z1484,Z1484⟩,⟨Z2310,Z5602,Z2310,Z2310⟩,⟨Z3357,(R Z6450 u24 24),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z719 7),Z4547,(R Z7567 u24 24),(R u7 Z719 7)⟩,⟨Z1723,(R (R Z5128 u84 84) u106 106),Z1723,Z1723⟩,⟨Z2589,(R Z5718 u107 107),Z2589,Z2589⟩,⟨Z3609,(R Z6688 u55 55),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z161,Z3862,Z6869,Z161⟩,⟨(R (R Z996 u24 24) u28 28),(R Z4761 u84 84),Z7840,(R (R Z996 u24 24) u28 28)⟩,⟨(R Z1920 u117 117),(R Z5283 u107 107),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2815 126),Z5984,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4142 u84 84),(R Z7085 u28 28),(R u7 Z335 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z4863 u106 106),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2074,(R Z5406 u90 90),Z2074,Z2074⟩,⟨(R Z3118 u108 108),Z6200,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u80 Z577 80),(R Z4382 u106 106),(R Z7309 u24 24),(R u80 Z577 80)⟩,⟨Z1555,(R Z5024 u107 107),Z1555,Z1555⟩,⟨(R u126 Z2377 126),Z5626,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3417,(R Z6510 u24 24),Z3417,Z3417⟩⟩,⟨⟨(R u80 Z787 80),(R Z4595 u107 107),(R Z7632 u55 55),(R u80 Z787 80)⟩,⟨(R Z1759 u106 106),(R (R Z5158 u84 84) u107 107),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2635 u55 55),(R (R Z5753 u106 106) u107 107),(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3642,Z6740,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3732,(R Z6778 u55 55),(R u65 Z23 65)⟩,⟨(R u80 Z810 80),Z4654,(R Z7700 u24 24),(R u80 Z810 80)⟩,⟨Z1818,(R (R Z5198 u90 90) u106 106),Z1818,Z1818⟩,⟨Z2665,(R (R Z5784 u106 106) u117 117),Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3980 u84 84),Z6920,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1083,(R Z4792 u90 90),Z1083,Z1083⟩,⟨Z1959,(R (R Z5342 u90 90) u106 106),Z1959,Z1959⟩,⟨(R u57 Z2940 57),Z6037,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4199,(R (R Z7136 u28 28) u55 55),(R u65 Z418 65)⟩,⟨(R u91 Z1372 91),(R Z4899 u117 117),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u44 Z2198 44),(R Z5546 u106 106),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u126 Z3208 126),(R Z6289 u55 55),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z632,(R Z4434 u107 107),Z7383,Z632⟩,⟨(R u80 Z1638 80),(R (R Z5063 u84 84) u106 106),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z5667 u106 106),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3495,(R Z6564 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3778,(R (R Z6829 u24 24) u28 28),(R u1 Z39 1)⟩,⟨Z866,(R Z4695 u117 117),(R Z7746 u28 28),Z866⟩,⟨(R u44 Z1836 44),(R Z5238 u107 107),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u56 Z2684 56),Z5818,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨Z295,Z4054,Z6975,Z295⟩,⟨Z1116,(R Z4828 u106 106),Z1116,Z1116⟩,⟨(R u7 Z1984 7),(R Z5365 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2959 121),Z6102,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z462,Z4248,(R Z7204 u24 24),Z462⟩,⟨(R u91 Z1427 91),(R Z4946 u90 90),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2256 44),(R Z5582 u117 117),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3322,Z6404,Z3322,Z3322⟩⟩,⟨⟨(R u80 Z680 80),Z4494,(R Z7517 u24 24),(R u80 Z680 80)⟩,⟨(R u1 Z1675 1),(R (R Z5086 u84 84) u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2541 121),(R Z5694 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3534,Z6644,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z87,Z3827,Z6849,Z87⟩,⟨(R Z938 u27 27),Z4746,Z7800,(R Z938 u27 27)⟩,⟨(R Z1868 u108 108),(R (R Z5268 u106 106) u107 107),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2744 u61 61),(R Z5858 u117 117),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z322 71),Z4114,Z7020,(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),Z4847,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2030,(R (R Z5388 u90 90) u107 107),Z2030,Z2030⟩,⟨(R u57 Z3021 57),Z6158,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4294 u90 90),Z7266,(R Z519 u27 27)⟩,⟨Z1496,Z5004,Z1496,Z1496⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5610 u106 106),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3375,Z6468,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z725 7),(R Z4562 u106 106),(R Z7583 u24 24),(R u7 Z725 7)⟩,⟨Z1734,(R Z5136 u84 84),Z1734,Z1734⟩,⟨Z2599,Z5725,Z2599,Z2599⟩,⟨Z3614,(R Z6712 u55 55),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z165,Z3873,(R Z6877 u55 55),Z165⟩,⟨Z1038,(R Z4768 u90 90),Z1038,Z1038⟩,⟨Z1924,Z5290,Z1924,Z1924⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z5990 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4151 u84 84) u106 106),Z7100,(R u80 (R u71 Z362 71) 80)⟩,⟨Z1235,(R Z4869 u107 107),Z1235,Z1235⟩,⟨(R Z2080 u120 120),Z5509,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3123 u108 108),Z6212,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u80 Z584 80),Z4392,(R Z7322 u28 28),(R u80 Z584 80)⟩,⟨(R u63 Z1569 63),Z5030,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u126 Z2390 126),Z5632,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3425,(R Z6516 u24 24),Z3425,Z3425⟩⟩,⟨⟨(R u80 Z794 80),(R Z4602 u107 107),(R Z7637 u24 24),(R u80 Z794 80)⟩,⟨(R Z1763 u106 106),(R Z5165 u84 84),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2646,(R (R (R Z5757 u106 106) u107 107) u117 117),Z2646,Z2646⟩,⟨Z3651,(R Z6747 u55 55),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3739,(R Z6796 u28 28),(R u65 Z27 65)⟩,⟨(R u1 Z823 1),(R Z4659 u117 117),(R (R Z7711 u24 24) u55 55),(R u1 Z823 1)⟩,⟨Z1822,(R Z5202 u90 90),Z1822,Z1822⟩,⟨Z2670,(R Z5794 u107 107),Z2670,Z2670⟩⟩,⟨⟨Z268,Z3995,Z6926,Z268⟩,⟨(R Z1101 u30 30),(R Z4797 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1963,(R Z5346 u90 90),Z1963,Z1963⟩,⟨(R u57 Z2947 57),Z6056,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4206,Z7147,(R u65 Z427 65)⟩,⟨(R u91 Z1377 91),(R (R Z4912 u84 84) u107 107),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u44 Z2244 44),(R Z5553 u107 107),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R Z6360 u24 24),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z646,Z4448,(R Z7491 u28 28),Z646⟩,⟨(R u80 Z1644 80),(R Z5067 u84 84),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u80 Z2484 80),(R Z5673 u107 107),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3509,Z6580,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3784,(R Z6833 u24 24),(R u1 Z44 1)⟩,⟨Z879,(R Z4714 u117 117),(R Z7752 u28 28),Z879⟩,⟨Z1847,Z5245,Z1847,Z1847⟩,⟨Z2700,(R Z5824 u117 117),Z2700,Z2700⟩⟩,⟨⟨(R u7 Z302 7),Z4071,(R (R Z6982 u24 24) u28 28),(R u7 Z302 7)⟩,⟨Z1123,Z4832,Z1123,Z1123⟩,⟨(R u7 Z1995 7),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),Z6118,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z487 u90 90),(R Z4266 u90 90),(R Z7217 u28 28),(R Z487 u90 90)⟩,⟨Z1447,Z4971,Z1447,Z1447⟩,⟨(R u44 Z2260 44),Z5590,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3328,(R Z6410 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z684,(R Z4519 u107 107),(R Z7529 u28 28),Z684⟩,⟨(R u65 Z1695 65),(R (R Z5111 u84 84) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,(R Z5703 u117 117),Z2560,Z2560⟩,⟨Z3568,Z6654,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3832,Z6860,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z954 91),(R (R Z4752 u84 84) u90 90),Z7821,(R u91 Z954 91)⟩,⟨Z1874,(R Z5272 u106 106),Z1874,Z1874⟩,⟨(R u62 Z2780 62),Z5934,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4124 u84 84),Z7040,(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),Z4853,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u56 Z2047 56),(R (R Z5393 u90 90) u117 117),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z3046 121),Z6172,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z546,(R Z4306 u90 90),Z7278,Z546⟩,⟨(R u126 Z1530 126),(R Z5013 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2334,(R Z5615 u106 106),Z2334,Z2334⟩,⟨Z3384,(R Z6492 u55 55),Z3384,Z3384⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4570 u106 106),(R Z7590 u28 28),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1738,(R (R (R Z5148 u84 84) u106 106) u107 107),Z1738,Z1738⟩,⟨Z2608,Z5730,Z2608,Z2608⟩,⟨Z3618,Z6724,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3877,(R Z6891 u28 28),(R Z188 u84 84)⟩,⟨Z1047,(R Z4774 u106 106),Z1047,Z1047⟩,⟨Z1936,(R Z5299 u117 117),Z1936,Z1936⟩,⟨(R (R Z2876 u120 120) u127 127),Z5998,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4162 u84 84),(R Z7107 u24 24),(R u71 Z366 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4874 u107 107),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u57 Z2086 57),(R Z5522 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3195 126),Z6240,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z599,Z4404,Z7327,Z599⟩,⟨Z1582,Z5036,Z1582,Z1582⟩,⟨(R u63 Z2404 63),Z5645,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3441,(R Z6526 u24 24),Z3441,Z3441⟩⟩,⟨⟨(R u80 Z798 80),(R Z4614 u107 107),(R Z7650 u28 28),(R u80 Z798 80)⟩,⟨Z1787,(R Z5173 u84 84),Z1787,Z1787⟩,⟨Z2651,(R Z5763 u106 106),Z2651,Z2651⟩,⟨Z3671,(R Z6754 u28 28),Z3671,Z3671⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38267 ok38267)
