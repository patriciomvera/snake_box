import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s33706 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 837755296490422283) (lf 90117) (lf 90117)) (node (lf 15235080355) (lf 900814490588217388) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874249) (lf 1103509466953613406) (lf 57729796874249) (lf 57729796874249)) (node (lf 13503516619794991923246) (lf 1044939574134423584) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 106507) (lf 8486276976612030644248) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 9150611983537613340730) (lf 26941055082509) (lf 26941055082509)) (node (lf 1958095) (lf 101164197281800) (lf 1958095) (lf 1958095)) (node (lf 14093884496544902529086) (lf 855785096081817648) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1812127763) (lf 774704904928591900) (lf 1812127763) (lf 1812127763)) (node (lf 4228177943) (lf 136352864600136) (lf 4228177943) (lf 4228177943)) (node (lf 6510321741) (lf 8560081960708442816524) (lf 6510321741) (lf 6510321741)) (lf 3309863)) (node (node (lf 102815008792731) (lf 954857684640038952) (lf 102815008792731) (lf 102815008792731)) (node (lf 141300197695665) (lf 15436071014) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892455) (lf 7674701299961603538964) (lf 1892455) (lf 1892455)) (lf 3277145))) (node (node (node (lf 1204363) (lf 864793387331960843) (lf 1204363) (lf 1204363)) (node (lf 94569074278532) (lf 954857687458938924) (lf 94569074278532) (lf 94569074278532)) (node (lf 12175328513094859710474) (lf 828743704423596040) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 2023669) (lf 765702102512386084) (lf 2023669) (lf 2023669))) (node (node (lf 112711552868493) (lf 8265042148516679974936) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488486540) (lf 8265060184905422045248) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8265082710607389065360) (lf 5682263784414951669772) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3211529) (lf 1071961177267748926) (lf 3211529) (lf 3211529))) (node (node (lf 5704491029) (lf 7822284264148849655836) (lf 5704491029) (lf 5704491029)) (node (lf 11585104751532957843482) (lf 9150611993433217990732) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1827023) (lf 6051207677487115059220) (lf 1827023) (lf 1827023)) (lf 3391797)) (node (node (lf 10478164982626875818004) (lf 105560230330408) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 42336097181763) (lf 1103475377126588436) (lf 42336097181763) (lf 42336097181763)) (node (lf 1908841) (lf 828752501456273430) (lf 1908841) (lf 1908841)) (lf 3506533))) (node (node (node (lf 4630683653) (lf 116557561544788) (lf 4630683653) (lf 4630683653)) (node (lf 22542605918217) (lf 7379562422871689527354) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162573) (lf 8559982879317617229832) (lf 59928820162573) (lf 59928820162573)) (node (lf 974951) (lf 8560226089090658467876) (lf 974951) (lf 974951))) (node (node (lf 1302673) (lf 9150539907251877609496) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 8486529200181396406336) (lf 12819243183) (lf 12819243183)) (node (lf 12544200349672429731908) (lf 7010438364923710062604) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3178773) (lf 882809986475393086) (lf 3178773) (lf 3178773))) (node (node (lf 1237015) (lf 8412634117704157593628) (lf 1237015) (lf 1237015)) (node (lf 12685107357) (lf 125358553464916) (lf 12685107357) (lf 12685107357)) (node (lf 15101313232) (lf 855765297221861396) (lf 15101313232) (lf 15101313232)) (lf 3350935)) (node (node (lf 6375612447) (lf 1026943867054456872) (lf 6375612447) (lf 6375612447)) (node (lf 125907840344261) (lf 134705073340448) (lf 125907840344261) (lf 125907840344261)) (node (lf 136355080093924) (lf 747682203089240090) (lf 136355080093924) (lf 136355080093924)) (lf 3342703))) (node (node (node (lf 1122313) (lf 7822122132363240767512) (lf 1122313) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 8412634134196832010298) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062963875027648652) (lf 828753600028393480) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1040507) (lf 7231979452087373643814) (lf 1040507) (lf 1040507))) (node (node (lf 3288473609) (lf 837755296490520604) (lf 3288473609) (lf 3288473609)) (node (lf 11215841098488869093392) (lf 8265096218100487585864) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48933972287513) (lf 7010501415318493364236) (lf 48933972287513) (lf 48933972287513)) (node (lf 3391773) (lf 8781695125257353756746) (lf 3391773) (lf 3391773))) (node (node (lf 48929945329673) (lf 1008892086894460956) (lf 48929945329673) (lf 48929945329673)) (node (lf 105565935583406) (lf 126458870415456) (lf 105565935583406) (lf 105565935583406)) (node (lf 13134568226422340206660) (lf 7010510426915794632724) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3457357)) (node (node (lf 53328528777241) (lf 7084387488397454164012) (lf 53328528777241) (lf 53328528777241)) (node (lf 1695945) (lf 1103489672657010736) (lf 1695945) (lf 1695945)) (node (lf 7315742765) (lf 792724797103849504) (lf 7315742765) (lf 7315742765)) (lf 3441021)))) (node (node (node (node (lf 155655) (lf 10469212171) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 7822338316140471222316) (lf 1351717) (lf 1351717)) (node (lf 13490495625) (lf 5682227753418909384712) (lf 13490495625) (lf 13490495625)) (node (lf 16040902862) (lf 1071964470836232224) (lf 16040902862) (lf 16040902862))) (node (node (lf 1155211) (lf 7379535382582227583000) (lf 1155211) (lf 1155211)) (node (lf 97318390292645) (lf 12483117114) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553310987325458780586000) (lf 7674701293364533772296) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17248821441) (lf 1044936280431722544) (lf 17248821441) (lf 17248821441))) (node (node (lf 10403094675) (lf 7379535384781250838556) (lf 10403094675) (lf 10403094675)) (node (lf 170432221462550) (lf 8412670172889455689804) (lf 170432221462550) (lf 170432221462550)) (node (lf 6241755165) (lf 936849886958714892) (lf 6241755165) (lf 6241755165)) (lf 3162411)) (node (node (lf 12550643867) (lf 11543085096) (lf 12550643867) (lf 12550643867)) (node (lf 1153027620231119024) (lf 16644030584) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 13208400238713586335782) (lf 7674728321559367811092) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3211615))) (node (node (node (lf 1597587) (lf 1008911876090232839) (lf 1597587) (lf 1597587)) (node (lf 125355869642884) (lf 9150593961442522431532) (lf 125355869642884) (lf 125355869642884)) (node (lf 13893198019) (lf 666607517547266056) (lf 13893198019) (lf 13893198019)) (node (lf 2023603) (lf 7674638258362913259556) (lf 2023603) (lf 2023603))) (node (node (lf 112711552966797) (lf 900803496814116888) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719403) (lf 8265096213702441074752) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229187940496) (lf 6272559594774731063308) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3326217) (lf 1044942878038360132) (lf 3326217) (lf 3326217))) (node (node (lf 117108257235091) (lf 105563585773596) (lf 117108257235091) (lf 117108257235091)) (node (lf 103916399583387) (lf 13691076684) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690051105) (lf 675621313871790100) (lf 53332690051105) (lf 53332690051105)) (lf 3522869)) (node (node (lf 86322065875085) (lf 1008916274136809512) (lf 86322065875085) (lf 86322065875085)) (node (lf 46734143692805) (lf 1103492969312894996) (lf 46734143692805) (lf 46734143692805)) (node (lf 66527500755017) (lf 855785094336987158) (lf 66527500755017) (lf 66527500755017)) (lf 3457383))) (node (node (node (lf 11074084997) (lf 15033171979) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241161) (lf 8412580091001303466042) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306155323595) (lf 101164196823048) (lf 130306155323595) (lf 130306155323595)) (node (lf 2039929) (lf 828759099599880230) (lf 2039929) (lf 2039929))) (node (node (lf 1433739) (lf 1008889887871205400) (lf 1433739) (lf 1433739)) (node (lf 16040452267) (lf 1026926276613275712) (lf 16040452267) (lf 16040452267)) (node (lf 12544200349672429617172) (lf 828747003226963980) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3326229) (lf 8191291221909447508030) (lf 3326229) (lf 3326229))) (node (node (lf 10268893331) (lf 918820094346887196) (lf 10268893331) (lf 10268893331)) (node (lf 864795044787617948) (lf 126458065109076) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 6913040483) (lf 1044916484389994516) (lf 6913040483) (lf 6913040483)) (lf 3506497)) (node (node (lf 4228112407) (lf 123153758814248) (lf 4228112407) (lf 4228112407)) (node (lf 125907571875973) (lf 1103489671851704356) (lf 125907571875973) (lf 125907571875973)) (node (lf 136355080077512) (lf 936833390257373210) (lf 136355080077512) (lf 136355080077512)) (lf 3252619))) (node (node (node (lf 79791760605864921497911300) (lf 9150287705672744402968) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102815948431523) (lf 8265096210403906191418) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449747535) (lf 747672310840082440) (lf 7449747535) (lf 7449747535)) (node (lf 1007709) (lf 8781532975879558823974) (lf 1007709) (lf 1007709))) (node (node (lf 5436219409) (lf 1008892084880736284) (lf 5436219409) (lf 5436219409)) (node (lf 864788446912544912) (lf 954873080621727816) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769369) (lf 6494001588452941152268) (lf 66526963769369) (lf 66526963769369)) (lf 3522845)) (node (node (lf 101715094462613) (lf 9150611967044938924060) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015844126878) (lf 123153758896224) (lf 105015844126878) (lf 105015844126878)) (node (lf 13134568226422339960868) (lf 8560036929110215540756) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3244369)) (node (node (lf 87046200935750735069642768) (lf 837764097147093036) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1892547) (lf 134703329247300) (lf 1892547) (lf 1892547)) (node (lf 13429720636300764741676) (lf 1071947978161569824) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3359103)))) (node (node (node (node (lf 548875) (lf 327687) (lf 548875) (lf 548875)) (node (lf 3020234789) (lf 112161729380396) (lf 3020234789) (lf 3020234789)) (node (lf 128107132035269) (lf 7010393326728413020168) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407076245678) (lf 828753601907441700) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1155085) (lf 102264782405656) (lf 1155085) (lf 1155085)) (node (lf 103915728511141) (lf 1116994970625966138) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396644407632368042000) (lf 882780299661443080) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 3260675) (lf 8560172052492199690288) (lf 3260675) (lf 3260675))) (node (node (lf 12013756563) (lf 8412553052910864777244) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261784) (lf 954875279644983372) (lf 136352328261784) (lf 136352328261784)) (node (lf 69825498701855) (lf 7674701295563557027852) (lf 69825498701855) (lf 69825498701855)) (lf 3326251)) (node (node (lf 1286173) (lf 900822184887795752) (lf 1286173) (lf 1286173)) (node (lf 5570601027) (lf 1103489669972656136) (lf 5570601027) (lf 5570601027)) (node (lf 16577798375) (lf 8560226080294565445652) (lf 16577798375) (lf 16577798375)) (lf 3408225))) (node (node (node (lf 872488965) (lf 918844280247222279) (lf 872488965) (lf 872488965)) (node (lf 6912598055) (lf 9150611975841031946284) (lf 6912598055) (lf 6912598055)) (node (lf 44535388921869) (lf 6051207670890045292552) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007269) (lf 855785095276511268) (lf 2007269) (lf 2007269))) (node (node (lf 7527046286980775231620) (lf 8486421091800106762264) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3154468903) (lf 116561118134336) (lf 3154468903) (lf 3154468903)) (node (lf 48933972369429) (lf 7231790286609372577804) (lf 48933972369429) (lf 48933972369429)) (node (lf 3260685) (lf 114361558040656) (lf 3260685) (lf 3260685))) (node (node (lf 117108257235077) (lf 7822320292945868685340) (lf 117108257235077) (lf 117108257235077)) (node (lf 102816351084699) (lf 1117004866230616140) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555800609) (lf 828747003763834900) (lf 53332555800609) (lf 53332555800609)) (lf 3473719)) (node (node (lf 103364630364308) (lf 954875276826345512) (lf 103364630364308) (lf 103364630364308)) (node (lf 97926681115941660810297348) (lf 1103509462121775126) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500738601) (lf 7231979443291280621590) (lf 66527500738601) (lf 66527500738601)) (lf 3441003))) (node (node (node (lf 13221601413) (lf 868359) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128457) (lf 864793391492759610) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306155323589) (lf 6125057697579801018376) (lf 130306155323589) (lf 130306155323589)) (node (lf 206716307046488) (lf 855785095410728998) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1695919) (lf 9150611964845915668504) (lf 1695919) (lf 1695919)) (node (lf 8781505959783715651750) (lf 136352327729216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 2023647) (lf 693631314334793740) (lf 2023647) (lf 2023647)) (node (lf 3277079) (lf 909834882774548548) (lf 3277079) (lf 3277079))) (node (node (lf 18143619768341) (lf 116558702215196) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362592303) (lf 136353669906516) (lf 4362592303) (lf 4362592303)) (node (lf 15369789635) (lf 7010501419716539875348) (lf 15369789635) (lf 15369789635)) (lf 3227973)) (node (node (lf 12819095707) (lf 125352782102568) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182341) (lf 1044925281758674980) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030076604459) (lf 828753601236353050) (lf 61030076604459) (lf 61030076604459)) (lf 3449251))) (node (node (node (lf 110511187370117) (lf 1026904284635398168) (lf 110511187370117) (lf 110511187370117)) (node (lf 837765199746654346) (lf 954865384040333370) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14027448523) (lf 7010555456314998652936) (lf 14027448523) (lf 14027448523)) (node (lf 2105581) (lf 1071947978161979430) (lf 2105581) (lf 2105581))) (node (node (lf 11879456905) (lf 10469310492) (lf 11879456905) (lf 11879456905)) (node (lf 105564995944592) (lf 1008916276150272072) (lf 105564995944592) (lf 105564995944592)) (node (lf 12691900407449987383320) (lf 828755799320117260) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3277089)) (node (node (lf 101165338640532) (lf 1035913684658733084) (lf 101165338640532) (lf 101165338640532)) (node (lf 175926223028256) (lf 126459138850916) (lf 175926223028256) (lf 175926223028256)) (node (lf 125909316706469) (lf 792714904183635988) (lf 125909316706469) (lf 125909316706469)) (lf 3342675)) (node (node (lf 2885984291) (lf 8412580083304722071596) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852101) (lf 134703328460868) (lf 48933703852101) (lf 48933703852101)) (node (lf 130307430383788) (lf 114361557975072) (lf 130307430383788) (lf 130307430383788)) (lf 3506559)))) (node (node (node (node (lf 1138821) (lf 1008900883859898412) (lf 1138821) (lf 1138821)) (node (lf 6778298373) (lf 8412670155297269645356) (lf 6778298373) (lf 6778298373)) (node (lf 1044949476249731208) (lf 666607513789169672) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 974931) (lf 8781397866791225835556) (lf 974931) (lf 974931))) (node (node (lf 81000834017446539126980612) (lf 864774698452910104) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 109964048269376) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724066449) (lf 8560226073697495678984) (lf 114912724066449) (lf 114912724066449)) (node (lf 3449251) (lf 8781695110963702595632) (lf 3449251) (lf 3449251))) (node (node (lf 5704425491) (lf 9150422815860589019164) (lf 5704425491) (lf 5704425491)) (node (lf 1531963) (lf 9150593979034708475980) (lf 1531963) (lf 1531963)) (node (lf 1843423) (lf 882782498684698636) (lf 1843423) (lf 1843423)) (lf 3244337)) (node (node (lf 15944730714125) (lf 102263037575208) (lf 15944730714125) (lf 15944730714125)) (node (lf 1663171) (lf 1103472078054785036) (lf 1663171) (lf 1663171)) (node (lf 16577847527) (lf 7010456384819777716246) (lf 16577847527) (lf 16577847527)) (lf 3375461))) (node (node (node (lf 1409392645) (lf 13422911560) (lf 1409392645) (lf 1409392645)) (node (lf 15436406946) (lf 1116987273641803820) (lf 15436406946) (lf 15436406946)) (node (lf 59928551710733) (lf 6051225685288554807304) (lf 59928551710733) (lf 59928551710733)) (node (lf 8121147495) (lf 1044936279626416164) (lf 8121147495) (lf 8121147495))) (node (node (lf 385055) (lf 8412670144302153367576) (lf 385055) (lf 385055)) (node (lf 7449468967) (lf 1008911876761583680) (lf 7449468967) (lf 7449468967)) (node (lf 51133264076869) (lf 8191020978444014092300) (lf 51133264076869) (lf 51133264076869)) (node (lf 3244303) (lf 130854232637528) (lf 3244303) (lf 3244303))) (node (node (lf 954848893111279762) (lf 9150485866255372320796) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 846779546229620890) (lf 123159530176596) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12986944728738600452128) (lf 693635712381304852) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3440955)) (node (node (lf 1302559) (lf 1026937269984591912) (lf 1302559) (lf 1302559)) (node (lf 117111747289283) (lf 104461859536928) (lf 117111747289283) (lf 117111747289283)) (node (lf 136904835916005) (lf 8560172038198548529174) (lf 136904835916005) (lf 136904835916005)) (lf 3244399))) (node (node (node (lf 7231862348606289805445) (lf 16644137080) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400875) (lf 9150485882748046737466) (lf 1400875) (lf 1400875)) (node (lf 1062963875027697860) (lf 738665111585325064) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1153058410315284712) (lf 101166210547750) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 2214731789) (lf 1116976278525526040) (lf 2214731789) (lf 2214731789)) (node (lf 35737416605737) (lf 8265060189303468556360) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332287332425) (lf 882782497342226444) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162395) (lf 8781587035567761784900) (lf 3162395) (lf 3162395))) (node (node (lf 48930482233367) (lf 8486511165991677591580) (lf 48930482233367) (lf 48930482233367)) (node (lf 8523341883) (lf 125359358771296) (lf 8523341883) (lf 8523341883)) (node (lf 1035953273856082082) (lf 8781388850795878055956) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3244363)) (node (node (lf 14966841503) (lf 8456585256) (lf 14966841503) (lf 14966841503)) (node (lf 8412670170696942895236) (lf 1103489671985922086) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 109412288176132714901618730) (lf 1044936278955327514) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3219847))) (node (node (node (lf 109960827576452) (lf 7379472332187444281368) (lf 109960827576452) (lf 109960827576452)) (node (lf 26941055131685) (lf 123157785346106) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695947) (lf 8781442887394336833544) (lf 1695947) (lf 1695947)) (node (lf 1941693) (lf 792726998811541546) (lf 1941693) (lf 1941693))) (node (node (lf 1204243) (lf 7379472334386467536924) (lf 1204243) (lf 1204243)) (node (lf 2523172) (lf 126457259802696) (lf 2523172) (lf 2523172)) (node (lf 1818778) (lf 8560054939110678544396) (lf 1818778) (lf 1818778)) (lf 3162407)) (node (node (lf 1269787) (lf 10470015004) (lf 1269787) (lf 1269787)) (node (lf 106115691389105) (lf 136354743648356) (lf 106115691389105) (lf 106115691389105)) (node (lf 9003074085041039229092) (lf 101165002588180) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3539285)) (node (node (lf 12013838499) (lf 864785694911365164) (lf 12013838499) (lf 12013838499)) (node (lf 48933166948361) (lf 1103503968455868496) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826438324271) (lf 909831583300042784) (lf 69826438324271) (lf 69826438324271)) (lf 1008889885857349639))))) (node (node (node (node (node (lf 155653) (lf 918820090991050763) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 109962706092076) (lf 12013887651) (lf 12013887651)) (node (lf 57730333745161) (lf 1103512766159634536) (lf 57730333745161) (lf 57730333745161)) (node (lf 13503584176538449985582) (lf 107758045659168) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 221195) (lf 94568200896536) (lf 221195) (lf 221195)) (node (lf 11068262641749675245580) (lf 1026922978078392378) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040845519) (lf 1044936277747367944) (lf 16040845519) (lf 16040845519)) (node (lf 14093884496544902398014) (lf 882806693846089776) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5570224147) (lf 94568469331996) (lf 5570224147) (lf 5570224147)) (node (lf 170428463366166) (lf 13422805064) (lf 170428463366166) (lf 170428463366166)) (node (lf 6510321693) (lf 855785093665898508) (lf 6510321693) (lf 6510321693)) (lf 3326247)) (node (node (lf 10671595675) (lf 1008900880973791272) (lf 10671595675) (lf 10671595675)) (node (lf 869299194305118384) (lf 16643981418) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 61029942616103) (lf 855765298966937620) (lf 61029942616103) (lf 61029942616103)) (lf 3342681))) (node (node (node (lf 1335435) (lf 12482723851) (lf 1335435) (lf 1335435)) (node (lf 125355869642914) (lf 8412724198492798189612) (lf 125355869642914) (lf 125355869642914)) (node (lf 12175328513094792527882) (lf 7010429355525432049672) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2007267) (lf 8560054952304818077732) (lf 2007267) (lf 2007267))) (node (node (lf 95118293049477) (lf 8412616101106624823320) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 8412634137495366893632) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 941365585509941392) (lf 666609712812425228) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3227913) (lf 909834889216999492) (lf 3227913) (lf 3227913))) (node (node (lf 5704425477) (lf 8265006121918684200988) (lf 5704425477) (lf 5704425477)) (node (lf 1414197357163397146) (lf 1026932873683042380) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 1826975) (lf 828744804740546580) (lf 1826975) (lf 1826975)) (lf 3424565)) (node (node (lf 10478164982626875817996) (lf 12885426216) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 46734412161093) (lf 1103478675661520916) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500755045) (lf 738672808166719510) (lf 66527500755045) (lf 66527500755045)) (lf 3539301))) (node (node (node (lf 4630814725) (lf 14227767307) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241189) (lf 7527136375461634375738) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827885064449117683724) (lf 738665108095631368) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16712130791) (lf 1044925280483475492) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433745) (lf 954846692342661144) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 1026926275271098432) (lf 16040468655) (lf 16040468655)) (node (lf 12544200349672429731860) (lf 8559964867118130970636) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3195157) (lf 8781532989073698357310) (lf 3195157) (lf 3195157))) (node (node (lf 2080579607) (lf 918820093004709916) (lf 2080579607) (lf 2080579607)) (node (lf 12953559213) (lf 9150611997831264501844) (lf 12953559213) (lf 12953559213)) (node (lf 17181712606) (lf 882786895388737556) (lf 17181712606) (lf 17181712606)) (lf 3375425)) (node (node (lf 2080595991) (lf 1035951066443415592) (lf 2080595991) (lf 2080595991)) (node (lf 112713432342661) (lf 134705744511008) (lf 112713432342661) (lf 112713432342661)) (node (lf 128108541542600) (lf 101165404782618) (lf 128108541542600) (lf 128108541542600)) (lf 3482023))) (node (node (node (lf 40134926082057) (lf 8412417942723020161048) (lf 40134926082057) (lf 40134926082057)) (node (lf 90068884532267570048622602) (lf 112162668904506) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695823) (lf 7010510420318724866056) (lf 1695823) (lf 1695823)) (node (lf 1007723) (lf 8560145025396877279270) (lf 1007723) (lf 1007723))) (node (node (lf 5435957257) (lf 864776894657396764) (lf 5435957257) (lf 5435957257)) (node (lf 11215908654132681310224) (lf 8412670170690432434248) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 66526426865689) (lf 738667310608580620) (lf 66526426865689) (lf 66526426865689)) (node (lf 3440925) (lf 1044949469739286608) (lf 3440925) (lf 3440925))) (node (node (lf 48930482233353) (lf 8486529180390187106332) (lf 48930482233353) (lf 48930482233353)) (node (lf 105565935583390) (lf 1035951068054077536) (lf 105565935583390) (lf 105565935583390)) (node (lf 13134568226422340206628) (lf 7231871355800711905300) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3490125)) (node (node (lf 53330676293661) (lf 7527109346167288709164) (lf 53330676293661) (lf 53330676293661)) (node (lf 15503843529) (lf 134701986283568) (lf 15503843529) (lf 15503843529)) (node (lf 7315693645) (lf 101166210138144) (lf 7315693645) (lf 7315693645)) (lf 3473789)))) (node (node (node (node (lf 548871) (lf 85770362912779) (lf 548871) (lf 548871)) (node (lf 2751766563) (lf 8265060173910305767468) (lf 2751766563) (lf 2751766563)) (node (lf 15638077641) (lf 630578716770140168) (lf 15638077641) (lf 15638077641)) (node (lf 16040902830) (lf 127550328864800) (lf 16040902830) (lf 16040902830))) (node (node (lf 1269899) (lf 7527109335172172431384) (lf 1269899) (lf 1269899)) (node (lf 97318390292621) (lf 102263037968442) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396576851988690042896) (lf 855758701897170952) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 141303889002688) (lf 1071957878195994672) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 12013707411) (lf 7527109337371195686940) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184537) (lf 954875278302806092) (lf 136902151184537) (lf 136902151184537)) (node (lf 12839366271999003951132) (lf 1044936278015803404) (lf 12839366271999003951132) (lf 12839366271999003951132)) (lf 3195179)) (node (node (lf 12550660251) (lf 1116987273641295912) (lf 12550660251) (lf 12550660251)) (node (lf 1153027620096901296) (lf 1103472077786349576) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15638257891) (lf 7674755343157132083220) (lf 15638257891) (lf 15638257891)) (lf 3277151))) (node (node (node (lf 1597603) (lf 1026926277485690944) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 1008900882987483180) (lf 1368103) (lf 1368103)) (node (lf 927853687049044106) (lf 8559955857719852957704) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1859763) (lf 792723700276658212) (lf 1859763) (lf 1859763))) (node (node (lf 6346382602072256233604) (lf 7822338305145354944536) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 8412670166292385923136) (lf 3288719399) (lf 3288719399)) (node (lf 5704933395) (lf 6493920523659648335884) (lf 5704933395) (lf 5704933395)) (node (lf 3178765) (lf 1071964475802632260) (lf 3178765) (lf 3178765))) (node (node (lf 117108525670547) (lf 9150449837458353291292) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015911276715) (lf 1117004865827848268) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690018385) (lf 8559964871516177481748) (lf 53332690018385) (lf 53332690018385)) (lf 3359031)) (node (node (lf 103914386186389) (lf 1026930672914726952) (lf 103914386186389) (lf 103914386186389)) (node (lf 55531042086981) (lf 134700107235348) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500754985) (lf 936849887629803542) (lf 66527500754985) (lf 66527500754985)) (lf 3342697))) (node (node (node (lf 13221568645) (lf 123153758814219) (lf 13221568645) (lf 13221568645)) (node (lf 26940786647049) (lf 8486367067296275890234) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724082829) (lf 855758700152094728) (lf 114912724082829) (lf 114912724082829)) (node (lf 1693419988264484952) (lf 7010555472807673069606) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1695883) (lf 8486529178191163850776) (lf 1695883) (lf 1695883)) (node (lf 12819226791) (lf 126456722931776) (lf 12819226791) (lf 12819226791)) (node (lf 16376307908) (lf 7010456379322219577356) (lf 16376307908) (lf 16376307908)) (node (lf 3162391) (lf 999903577189843006) (lf 3162391) (lf 3162391))) (node (node (lf 10671562903) (lf 8265096193911231774748) (lf 10671562903) (lf 10671562903)) (node (lf 1564735) (lf 1035944470984310868) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 1071938082556870676) (lf 7181475939) (lf 7181475939)) (lf 3522881)) (node (node (lf 6375596055) (lf 125351439925288) (lf 6375596055) (lf 6375596055)) (node (lf 125908377247941) (lf 1103496268921569316) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030211084387) (lf 84668301180954) (lf 61030211084387) (lf 61030211084387)) (lf 3375481))) (node (node (node (lf 79791760605869319544422404) (lf 702645113209454616) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 102816082649251) (lf 8412670162993851039802) (lf 102816082649251) (lf 102816082649251)) (node (lf 6375989323) (lf 8560036922513145774088) (lf 6375989323) (lf 6375989323)) (node (lf 893021) (lf 936839987864404006) (lf 893021) (lf 893021))) (node (node (lf 9731940489) (lf 1026906483658653724) (lf 9731940489) (lf 9731940489)) (node (lf 105564995961004) (lf 8412724213885960978504) (lf 105564995961004) (lf 105564995961004)) (node (lf 66526426767385) (lf 828753600296828940) (lf 66526426767385) (lf 66526426767385)) (lf 3178785)) (node (node (lf 101715094462601) (lf 1026906485403975708) (lf 101715094462601) (lf 101715094462601)) (node (lf 1581121) (lf 136354475212896) (lf 1581121) (lf 1581121)) (node (lf 130307766132963) (lf 8781397857995132813332) (lf 130307766132963) (lf 130307766132963)) (lf 3260753)) (node (node (lf 87046201075363972919787536) (lf 7527136367765052981292) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1892559) (lf 134704134553680) (lf 1892559) (lf 1892559)) (node (lf 15906676941) (lf 101166881308704) (lf 15906676941) (lf 15906676941)) (lf 3383707)))) (node (node (node (node (lf 286739) (lf 327691) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 9150503889449974857772) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912455598217) (lf 8559919828922833928200) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407076245678) (lf 7674593222366639472676) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 42334217805837) (lf 837753102030815256) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 7822320312737077985344) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858317001) (lf 8191237149027105013768) (lf 114912858317001) (lf 114912858317001)) (node (lf 3318163) (lf 8781532981377116962864) (lf 3318163) (lf 3318163))) (node (node (lf 801725406134829203) (lf 8486340029205837201436) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 16644513944) (lf 8412724216084984234060) (lf 16644513944) (lf 16644513944)) (node (lf 1576312652513787934) (lf 855760900920426508) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3457325)) (node (node (lf 18143888236565) (lf 102261695397928) (lf 18143888236565) (lf 18143888236565)) (node (lf 1614019) (lf 1103509461182251016) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 8781587009179482718228) (lf 15638257831) (lf 15638257831)) (lf 3490145))) (node (node (node (lf 1409359877) (lf 954873077803057159) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 1026915281496997932) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132458688581) (lf 828744803935240200) (lf 51132458688581) (lf 51132458688581)) (node (lf 2007253) (lf 882806693040783396) (lf 2007253) (lf 2007253))) (node (node (lf 253969) (lf 112160387203096) (lf 253969) (lf 253969)) (node (lf 4228243499) (lf 9150539929242110165056) (lf 4228243499) (lf 4228243499)) (node (lf 51132995625029) (lf 7453151215494289850380) (lf 51132995625029) (lf 51132995625029)) (node (lf 3326221) (lf 1044949475108126800) (lf 3326221) (lf 3326221))) (node (node (lf 117108525670533) (lf 8265042150715703230492) (lf 117108525670533) (lf 117108525670533)) (node (lf 855787295844221098) (lf 8412724220483030745172) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332287299617) (lf 7010456383720266088468) (lf 53332287299617) (lf 53332287299617)) (lf 3522871)) (node (node (lf 103364630364300) (lf 13690830888) (lf 103364630364300) (lf 103364630364300)) (node (lf 97926681115943860034904068) (lf 134701180551200) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731139051561) (lf 7674701301061115166742) (lf 57731139051561) (lf 57731139051561)) (lf 3457387))) (node (node (node (lf 11074183301) (lf 868363) (lf 11074183301) (lf 11074183301)) (node (lf 10920940892388331929636) (lf 7822320309438543102010) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 114912724033677) (lf 6493992579054663139336) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303956300009) (lf 882806693175001126) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 927837191354318986) (lf 1026904286380720152) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1450033) (lf 12885934144) (lf 1450033) (lf 1450033)) (node (lf 1826967) (lf 747674506507845644) (lf 1826967) (lf 1826967)) (node (lf 3293463) (lf 8781560013969997512772) (lf 3293463) (lf 3293463))) (node (node (lf 13745439023113) (lf 9150539909450900865052) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592287) (lf 14228111444) (lf 4362592287) (lf 4362592287)) (node (lf 15369789603) (lf 7231862348601457147924) (lf 15369789603) (lf 15369789603)) (lf 3342661)) (node (node (lf 14966579355) (lf 15435874344) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172896167502018) (lf 1103478676869480486) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 109412288176133265261609034) (lf 8560036932408750424090) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3473785))) (node (node (node (lf 110511187435657) (lf 83569997578264) (lf 110511187435657) (lf 110511187435657)) (node (lf 837764100167843978) (lf 8412724206189379584058) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1712335) (lf 792708307113869320) (lf 1712335) (lf 1712335)) (node (lf 2105533) (lf 8781695105466144456742) (lf 2105533) (lf 2105533))) (node (node (lf 14026940553) (lf 1116978477548240924) (lf 14026940553) (lf 14026940553)) (node (lf 12550824099) (lf 125357748158536) (lf 12550824099) (lf 12550824099)) (node (lf 103972048137830297449857048) (lf 7010528436916257636364) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3326241)) (node (node (lf 828746454143238280) (lf 10469851164) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 175926222913568) (lf 15301689444) (lf 175926222913568) (lf 175926222913568)) (node (lf 128108474179749) (lf 8560081965106489327636) (lf 128108474179749) (lf 128108474179749)) (lf 3391829)) (node (node (lf 2886000675) (lf 864785693569187884) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874309) (lf 1103503967650562116) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 12348751904) (lf 1957999) (lf 1957999)) (lf 3539327)))) (node (node (node (node (lf 1204357) (lf 11543085063) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 954857686116761644) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 6051198663690790535176) (lf 1663051) (lf 1663051)) (node (lf 1007699) (lf 828755800930730020) (lf 1007699) (lf 1007699))) (node (node (lf 81000834017453136398098442) (lf 105563317338136) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 6936768500368374268044) (lf 9150485886046581620800) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085556881) (lf 1044909887320686600) (lf 123709085556881) (lf 123709085556881)) (node (lf 3547567) (lf 936853188446388286) (lf 3547567) (lf 3547567))) (node (node (lf 1946361877) (lf 837755301054070812) (lf 1946361877) (lf 1946361877)) (node (lf 34638576050203) (lf 1008918475173527628) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321423) (lf 1044912086343942156) (lf 15101321423) (lf 15101321423)) (lf 3309873)) (node (node (lf 51129237069845) (lf 954868679756480552) (lf 51129237069845) (lf 51129237069845)) (node (lf 1859779) (lf 134699570364428) (lf 1859779) (lf 1859779)) (node (lf 16040911015) (lf 101165136347158) (lf 16040911015) (lf 16040911015)) (lf 3391845))) (node (node (node (lf 2483134469) (lf 13690830859) (lf 2483134469) (lf 2483134469)) (node (lf 15436464295) (lf 94566456573996) (lf 15436464295) (lf 15436464295)) (node (lf 51132727140421) (lf 6125012661583527231496) (lf 51132727140421) (lf 51132727140421)) (node (lf 991351) (lf 855774095059959844) (lf 991351) (lf 991351))) (node (node (lf 647199) (lf 8486457120597125791768) (lf 647199) (lf 647199)) (node (lf 7449600047) (lf 123158187999296) (lf 7449600047) (lf 7449600047)) (node (lf 51133264076821) (lf 8559955859918876213260) (lf 51133264076821) (lf 51133264076821)) (node (lf 3260687) (lf 1044957171689521246) (lf 3260687) (lf 3260687))) (node (node (lf 954846693886673028) (lf 900805695837372444) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 855786745484361882) (lf 9150593983432754987092) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12986944727638820388896) (lf 738671705165398036) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3473723)) (node (node (lf 2214846491) (lf 116555346772008) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311491) (lf 134703328296992) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608659657) (lf 8781532967083465801750) (lf 128108608659657) (lf 128108608659657)) (lf 3260783))) (node (node (node (lf 73735) (lf 1032203) (lf 73735) (lf 73735)) (node (lf 25841543503907) (lf 900822188511789114) (lf 25841543503907) (lf 25841543503907)) (node (lf 936861435992506508) (lf 8560027915313891016712) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1153058410315284664) (lf 999900283486847014) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3288473613) (lf 136349643374616) (lf 3288473613) (lf 3288473613)) (node (lf 35737416605713) (lf 8412634141893413404744) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526963769429) (lf 936825693675978764) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195163) (lf 999906875724726340) (lf 3195163) (lf 3195163))) (node (node (lf 48929945346057) (lf 1008892085552283676) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115691405487) (lf 9150612004428334268512) (lf 106115691405487) (lf 106115691405487)) (node (lf 1876069) (lf 6272640663966070390804) (lf 1876069) (lf 1876069)) (lf 3293515)) (node (node (lf 35736342749213) (lf 16643981352) (lf 35736342749213) (lf 35736342749213)) (node (lf 8412670172895966150788) (lf 134701315194918) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1941613) (lf 747687700647411744) (lf 1941613) (lf 1941613)) (lf 3375485))) (node (node (node (lf 109961364447364) (lf 7822194189957278826520) (lf 109961364447364) (lf 109961364447364)) (node (lf 26941055131661) (lf 9150593969139103825978) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 855785093397463048) (lf 14966972619) (lf 14966972619)) (node (lf 140753864851644) (lf 8560081977201117233194) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 1543675923) (lf 7527046286976412385308) (lf 1543675923) (lf 1543675923)) (node (lf 2523156) (lf 13422641224) (lf 2523156) (lf 2523156)) (node (lf 1654938) (lf 828759097855049740) (lf 1654938) (lf 1654938)) (lf 3211559)) (node (node (lf 85231410240267290920763402) (lf 1116978477951549468) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 141300197744825) (lf 15301853284) (lf 141300197744825) (lf 141300197744825)) (node (lf 9003056068993060733092) (lf 1044936278552674324) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3178841)) (node (node (lf 15235063971) (lf 7822320301741961707564) (lf 15235063971) (lf 15235063971)) (node (lf 57729259970569) (lf 1103509466014089296) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438291535) (lf 936853181466918944) (lf 69826438291535) (lf 69826438291535)) (lf 1008889885857349643))))) (node (node (node (node (node (lf 286725) (lf 954848888546885643) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 9150485875051465343020) (lf 15235113123) (lf 15235113123)) (node (lf 14027399365) (lf 5460866824533992112136) (lf 14027399365) (lf 14027399365)) (node (lf 13503584176538181550126) (lf 999906875724562464) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 352267) (lf 774702707247513624) (lf 352267) (lf 352267)) (node (lf 11068532859376786292772) (lf 126456320278586) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1712209) (lf 1071957875511640072) (lf 1712209) (lf 1712209)) (node (lf 17249018081) (lf 936849889374634032) (lf 17249018081) (lf 17249018081))) (node (node (lf 5570256915) (lf 9150359765465805717532) (lf 5570256915) (lf 5570256915)) (node (lf 170432221659174) (lf 1117002667207360584) (lf 170432221659174) (lf 170432221659174)) (node (lf 6241820749) (lf 882806691430170636) (lf 6241820749) (lf 6241820749)) (lf 3457321)) (node (node (lf 102814874558611) (lf 1026915279751708712) (lf 102814874558611) (lf 102814874558611)) (node (lf 1153027620231151800) (lf 1032298) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13208400242012188368994) (lf 8781505944386189901844) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3293533))) (node (node (node (lf 1597579) (lf 102263037575179) (lf 1597579) (lf 1597579)) (node (lf 1026915284114751620) (lf 1008900881645305900) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893214411) (lf 7231790284410349322248) (lf 13893214411) (lf 13893214411)) (node (lf 2007219) (lf 828759099465662500) (lf 2007219) (lf 2007219))) (node (node (lf 112710479093893) (lf 900803495471939608) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709976289488437388) (lf 112163071557696) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1008921229322190992) (lf 6051198665889813790732) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3260681) (lf 936856486981271620) (lf 3260681) (lf 3260681))) (node (node (lf 83418980732527781374738436) (lf 8412580074508629049372) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105016045559979) (lf 1035940071595622476) (lf 105016045559979) (lf 105016045559979)) (node (lf 1843297) (lf 7010438369321756573716) (lf 1843297) (lf 1843297)) (lf 3473717)) (node (node (lf 10478164980977407000588) (lf 105561572507688) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 55530505183301) (lf 101165002874900) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273498697) (lf 828753600967917590) (lf 57731273498697) (lf 57731273498697)) (lf 3359079))) (node (node (node (lf 9463472261) (lf 14228217940) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663433) (lf 7822284280641524072506) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827939109294114897932) (lf 747672307484590088) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2040055) (lf 8781695104366632828964) (lf 2040055) (lf 2040055))) (node (node (lf 1695889) (lf 8412724187497681911832) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 125357211287616) (lf 11745452199) (lf 11745452199)) (node (lf 12544182333624451366932) (lf 6125012663782550487052) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3227925) (lf 7674755366246876266558) (lf 3227925) (lf 3227925))) (node (node (lf 2080563219) (lf 112160655638556) (lf 2080563219) (lf 2080563219)) (node (lf 12953559197) (lf 1026937271729553492) (lf 12953559197) (lf 12953559197)) (node (lf 17181712592) (lf 936830091722489876) (lf 17181712592) (lf 17181712592)) (lf 3408193)) (node (node (lf 4228112411) (lf 123152416636968) (lf 4228112411) (lf 4228112411)) (node (lf 125908377215173) (lf 1103478676735262756) (lf 125908377215173) (lf 125908377215173)) (node (lf 1117020816129425608) (lf 855768595756744730) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3359091))) (node (node (node (lf 79790579942186610048679940) (lf 8486204919017992585240) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 90068884532267569981440010) (lf 9150503897146556252218) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 7231871349203642138632) (lf 5436465227) (lf 5436465227)) (node (lf 1007675) (lf 7674728331454972461094) (lf 1007675) (lf 1007675))) (node (node (lf 3288604689) (lf 918820090991149084) (lf 3288604689) (lf 3288604689)) (node (lf 106114751783085) (lf 954873079279550536) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769417) (lf 8560027917512914272268) (lf 66526963769417) (lf 66526963769417)) (node (lf 3473693) (lf 8781695128555888640080) (lf 3473693) (lf 3473693))) (node (node (lf 10330573015638421438472) (lf 1026906484061798428) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 864796144299262110) (lf 15033253984) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 13134550210374361710628) (lf 7674593213570546450452) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3178833)) (node (node (lf 53330676293657) (lf 837764095804915756) (lf 53330676293657) (lf 53330676293657)) (node (lf 1892553) (lf 1103509463866605616) (lf 1892553) (lf 1892553)) (node (lf 7315693613) (lf 936839987327189024) (lf 7315693613) (lf 7315693613)) (lf 3506557)))) (node (node (node (node (lf 155659) (lf 126453166161960) (lf 155659) (lf 155659)) (node (lf 3020202019) (lf 8412634126500250615852) (lf 3020202019) (lf 3020202019)) (node (lf 14027399305) (lf 6124949611188743929864) (lf 14027399305) (lf 14027399305)) (node (lf 131407076245678) (lf 1071984262045827104) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1400971) (lf 7822257240352062128152) (lf 1400971) (lf 1400971)) (node (lf 103915460059301) (lf 136351925076026) (lf 103915460059301) (lf 103915460059301)) (node (lf 12396644407632502292496) (lf 8560145008904202862600) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3195139) (lf 8560145030894435418160) (lf 3195139) (lf 3195139))) (node (node (lf 10403111059) (lf 7822257242551085383708) (lf 10403111059) (lf 10403111059)) (node (lf 12886417560) (lf 116561923440716) (lf 12886417560) (lf 12886417560)) (node (lf 1826911) (lf 7231979437793722482700) (lf 1826911) (lf 1826911)) (lf 3260715)) (node (node (lf 12550627475) (lf 94566456066088) (lf 12550627475) (lf 12550627475)) (node (lf 1597507) (lf 1103473177297993736) (lf 1597507) (lf 1597507)) (node (lf 16040927463) (lf 8781559987581718446100) (lf 16040927463) (lf 16040927463)) (lf 3318163))) (node (node (node (lf 873787397950750852) (lf 12885426187) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 3154452519) (lf 1026915280154820652) (lf 3154452519) (lf 3154452519)) (node (lf 1679437) (lf 8781316786604770230280) (lf 1679437) (lf 1679437)) (node (lf 135256306630834) (lf 8560081973902582349860) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 7526974222789667537028) (lf 8265060162915189489688) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228259887) (lf 8486457142587358347328) (lf 4228259887) (lf 4228259887)) (node (lf 1522262859110170642) (lf 828743704692031500) (lf 1522262859110170642) (lf 1522262859110170642)) (node (lf 3195149) (lf 936859785516154954) (lf 3195149) (lf 3195149))) (node (node (lf 86321931657349) (lf 864776898818342940) (lf 86321931657349) (lf 86321931657349)) (node (lf 105015911276699) (lf 136353133035596) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690018337) (lf 8781325800401094754324) (lf 53332690018337) (lf 53332690018337)) (lf 3408183)) (node (node (lf 103914386137229) (lf 13422362664) (lf 103914386137229) (lf 103914386137229)) (node (lf 97926090784102505085681668) (lf 1103509461987557396) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273269289) (lf 101165136805910) (lf 57731273269289) (lf 57731273269289)) (lf 3359083))) (node (node (node (lf 10000375941) (lf 15301640203) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128485) (lf 105565599039546) (lf 57727649128485) (lf 57727649128485)) (node (lf 112713566560397) (lf 74772696530952) (lf 112713566560397) (lf 112713566560397)) (node (lf 206716307161192) (lf 792724799788285990) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1433759) (lf 1026904285038542872) (lf 1433759) (lf 1433759)) (node (lf 16040452263) (lf 1035933475868033088) (lf 16040452263) (lf 16040452263)) (node (lf 16376307860) (lf 7231817308207136849932) (lf 16376307860) (lf 16376307860)) (node (lf 3211543) (lf 1044939574134636606) (lf 3211543) (lf 3211543))) (node (node (lf 86871620378770) (lf 8412670146501176623132) (lf 86871620378770) (lf 86871620378770)) (node (lf 4362592315) (lf 14227947604) (lf 4362592315) (lf 4362592315)) (node (lf 7181492323) (lf 6125057704176870785044) (lf 7181492323) (lf 7181492323)) (lf 3547567)) (node (node (lf 6375858207) (lf 15301640232) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289221) (lf 134701180977188) (lf 117111747289221) (lf 117111747289221)) (node (lf 61030211084331) (lf 6125057707475405668378) (lf 61030211084331) (lf 61030211084331)) (lf 3408249))) (node (node (node (lf 79791760605869320014209030) (lf 774702701744554008) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 6862972516324592599178) (lf 116560715481146) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731147) (lf 8781397851398063046664) (lf 7449731147) (lf 7449731147)) (node (lf 208915397443676) (lf 8560226090190170095654) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 11879456909) (lf 1035913683047612444) (lf 11879456909) (lf 11879456909)) (node (lf 97318457409680) (lf 1008916274808094792) (lf 97318457409680) (lf 97318457409680)) (node (lf 12691792317210304249880) (lf 7010510422517748121612) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3211553)) (node (node (lf 101715094446217) (lf 126454307012636) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738356162593) (lf 15033417824) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108474425541) (lf 7231916391796985692180) (lf 128108474425541) (lf 128108474425541)) (lf 3293521)) (node (node (lf 1335331) (lf 7822284272944942678060) (lf 1335331) (lf 1335331)) (node (lf 126457663258818) (lf 16443179096) (lf 126457663258818) (lf 126457663258818)) (node (lf 15906676909) (lf 1044931877552914464) (lf 15906676909) (lf 15906676909)) (lf 3408255)))) (node (node (node (node (lf 548883) (lf 136348770959400) (lf 548883) (lf 548883)) (node (lf 6778331173) (lf 918828890439909420) (lf 6778331173) (lf 6778331173)) (node (lf 128106595131529) (lf 5534689829625983565832) (lf 128106595131529) (lf 128106595131529)) (node (lf 1007735) (lf 747687704002871332) (lf 1007735) (lf 1007735))) (node (node (lf 80999653353768227677749252) (lf 7822284261949826400280) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 8265042170506912530496) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085573325) (lf 8560172030501967134728) (lf 123709085573325) (lf 123709085573325)) (node (lf 3326211) (lf 1044931877553242160) (lf 3326211) (lf 3326211))) (node (node (lf 1220629) (lf 837755299711893532) (lf 1220629) (lf 1220629)) (node (lf 136352328261784) (lf 1008918473831350348) (lf 136352328261784) (lf 136352328261784)) (node (lf 12913288357932668928030) (lf 8560145011103226118156) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3178801)) (node (node (lf 18143888236557) (lf 12482723880) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 1103463281961631756) (lf 13624713411) (lf 13624713411)) (node (lf 16040911075) (lf 1044916484390453268) (lf 16040911075) (lf 16040911075)) (lf 3514795))) (node (node (node (lf 2483101701) (lf 1008916274136809479) (lf 2483101701) (lf 2483101701)) (node (lf 11678310562) (lf 126455380754476) (lf 11678310562) (lf 11678310562)) (node (lf 42336231399437) (lf 675614716802023432) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023543) (lf 936849888569327652) (lf 2023543) (lf 2023543))) (node (node (lf 647185) (lf 9150503878454858579992) (lf 647185) (lf 647185)) (node (lf 7449468971) (lf 954868682575216704) (lf 7449468971) (lf 7449468971)) (node (lf 51132995624981) (lf 7674512144379207122956) (lf 51132995624981) (lf 51132995624981)) (node (lf 3162383) (lf 1071971072872398928) (lf 3162383) (lf 3162383))) (node (node (lf 702645114753925252) (lf 8412616103305648078876) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 855787295844221082) (lf 8486511196778003169364) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12986944728738600517712) (lf 7231817312605183361044) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359035)) (node (node (lf 846763051944411276) (lf 1117004865827602472) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 117111478853827) (lf 16443179040) (lf 117111478853827) (lf 117111478853827)) (node (lf 66527500509225) (lf 855766398478565398) (lf 66527500509225) (lf 66527500509225)) (lf 3195245))) (node (node (node (lf 13221666949) (lf 136348770959466) (lf 13221666949) (lf 13221666949)) (node (lf 10920940888539839889416) (lf 8265042167208377647162) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 130306155323533) (lf 828752500516749320) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905775456441) (lf 909828290939273254) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1187857) (lf 126454038577176) (lf 1187857) (lf 1187857)) (node (lf 35737416622125) (lf 1116998269160849472) (lf 35737416622125) (lf 35737416622125)) (node (lf 2023575) (lf 101164465258508) (lf 2023575) (lf 2023575)) (node (lf 3326231) (lf 936856480538820676) (lf 3326231) (lf 3326231))) (node (node (lf 48929945346069) (lf 954848891365916700) (lf 48929945346069) (lf 48929945346069)) (node (lf 8523358271) (lf 1117009264277127252) (lf 8523358271) (lf 8523358271)) (node (lf 15504007363) (lf 7674584206371291693076) (lf 15504007363) (lf 15504007363)) (lf 3162443)) (node (node (lf 12819095703) (lf 868392) (lf 12819095703) (lf 12819095703)) (node (lf 7822338331541218279556) (lf 134702523793446) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 109412288176133265261609002) (lf 855785094605422618) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3539321))) (node (node (node (lf 83572548509828) (lf 10200875032) (lf 83572548509828) (lf 83572548509828)) (node (lf 837765199679471754) (lf 8486511182484352008250) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14966989007) (lf 8191147077034557440008) (lf 14966989007) (lf 14966989007)) (node (lf 2007277) (lf 828759099868315690) (lf 2007277) (lf 2007277))) (node (node (lf 14027202705) (lf 85770363011100) (lf 14027202705) (lf 14027202705)) (node (lf 12550824083) (lf 9150611991234194735176) (lf 12550824083) (lf 12550824083)) (node (lf 14966939803) (lf 7453250294686092181516) (lf 14966939803) (lf 14966939803)) (lf 3227941)) (node (node (lf 101165338640520) (lf 85770363551772) (lf 101165338640520) (lf 101165338640520)) (node (lf 106115691421881) (lf 1117018059967381604) (lf 106115691421881) (lf 106115691421881)) (node (lf 130307497435301) (lf 8781442893991406600212) (lf 130307497435301) (lf 130307497435301)) (lf 3424597)) (node (node (lf 11208532131) (lf 105564659515436) (lf 11208532131) (lf 11208532131)) (node (lf 44535120437257) (lf 1103509465208782916) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438324327) (lf 127555697704992) (lf 69826438324327) (lf 69826438324327)) (lf 85771235328007)))) (node (node (node (node (lf 1335429) (lf 11543085067) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 116559775957036) (lf 125905692565667) (lf 125905692565667)) (node (lf 12175202411205714526218) (lf 6124985639985762959368) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 811091) (lf 7010528450110397169700) (lf 811091) (lf 811091))) (node (node (lf 95118293082253) (lf 864774699795087384) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488486564) (lf 900825487046672448) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123709085524113) (lf 8781695088973470040072) (lf 123709085524113) (lf 123709085524113)) (node (lf 3383707) (lf 104465953390654) (lf 3383707) (lf 3383707))) (node (node (lf 46731190542357) (lf 7379562406379015110684) (lf 46731190542357) (lf 46731190542357)) (node (lf 1414197357364863018) (lf 1026932872340865100) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 15101321423) (lf 8781695091172493295628) (lf 15101321423) (lf 15101321423)) (lf 3326257)) (node (node (lf 18143888187405) (lf 1008911876090232872) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235375299) (lf 1103509461450686476) (lf 15235375299) (lf 15235375299)) (node (lf 16577781927) (lf 855766396733489174) (lf 16577781927) (lf 16577781927)) (lf 3424613))) (node (node (node (lf 4630618117) (lf 112158642372619) (lf 4630618117) (lf 4630618117)) (node (lf 126455515504802) (lf 136350985551916) (lf 126455515504802) (lf 126455515504802)) (node (lf 59928820162629) (lf 6493947543058389352456) (lf 59928820162629) (lf 59928820162629)) (node (lf 8523800679) (lf 8560145024297365651492) (lf 8523800679) (lf 8523800679))) (node (node (lf 81605370723245044590002182) (lf 954846691000483864) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 9150593972437638709312) (lf 11879702699) (lf 11879702699)) (node (lf 48933972254741) (lf 8781316788803793485836) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293455) (lf 1071984267011932264) (lf 3293455) (lf 3293455))) (node (node (lf 954848892909928580) (lf 7822338307344378200092) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953559227) (lf 1008922873220038740) (lf 12953559227) (lf 12953559227)) (node (lf 141302345490641) (lf 747678904554356756) (lf 141302345490641) (lf 141302345490641)) (lf 3506491)) (node (node (lf 2214846487) (lf 14227767336) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182403) (lf 134704133701664) (lf 125908377182403) (lf 125908377182403)) (node (lf 136904835915977) (lf 1044917583902081046) (lf 136904835915977) (lf 136904835915977)) (lf 3285391))) (node (node (node (lf 188423) (lf 6346382606463792283672) (lf 188423) (lf 188423)) (node (lf 58827831877675) (lf 7822338323837052616762) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062963875027697804) (lf 8781388844198808289288) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1121531563521933496) (lf 1044936279760633894) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5435957261) (lf 10201579544) (lf 5435957261) (lf 5435957261)) (node (lf 35737416572945) (lf 112163608428616) (lf 35737416572945) (lf 35737416572945)) (node (lf 53332287332377) (lf 76971719786508) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244315) (lf 1044942872669519940) (lf 3244315) (lf 3244315))) (node (node (lf 18143619751945) (lf 123155772080156) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115691405471) (lf 1026943868799320160) (lf 106115691405471) (lf 106115691405471)) (node (lf 59930430971941) (lf 6494001592850987663380) (lf 59930430971941) (lf 59930430971941)) (lf 3342667)) (node (node (lf 18143888220177) (lf 1032232) (lf 18143888220177) (lf 18143888220177)) (node (lf 8412670172896167501956) (lf 1103509463195516966) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7315742821) (lf 792723697592205344) (lf 7315742821) (lf 7315742821)) (lf 3391869))) (node (node (node (lf 109961364504713) (lf 8264916047727113371672) (lf 109961364504713) (lf 109961364504713)) (node (lf 59926672416811) (lf 1008908579568877626) (lf 59926672416811) (lf 59926672416811)) (node (lf 16040714443) (lf 882806691161735176) (lf 16040714443) (lf 16040714443)) (node (lf 69826438225983) (lf 855785095679164458) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1812111379) (lf 8264916049926136627228) (lf 1812111379) (lf 1812111379)) (node (lf 20669825044) (lf 1117002666804592712) (lf 20669825044) (lf 20669825044)) (node (lf 14899822746) (lf 7010555458514021908492) (lf 14899822746) (lf 14899822746)) (lf 3227943)) (node (node (lf 10404098780955983101962) (lf 864785690750451752) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 141300197744817) (lf 15435907174) (lf 141300197744817) (lf 141300197744817)) (node (lf 9003074083391570215076) (lf 1071957876316946452) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211609)) (node (node (lf 11476983971) (lf 8265042159511796252716) (lf 11476983971) (lf 11476983971)) (node (lf 57730333810761) (lf 134705073340504) (lf 57730333810761) (lf 57730333810761)) (node (lf 69826438291503) (lf 104459510726688) (lf 69826438291503) (lf 69826438291503)) (lf 1026904287253135384))))) (node (node (node (node (node (lf 548869) (lf 1008892084880637959) (lf 548869) (lf 548869)) (node (lf 8338730055520019054755) (lf 900814491930394668) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012101) (lf 5534653800828964536328) (lf 15638012101) (lf 15638012101)) (node (lf 110621361574202983892762670) (lf 1044942872669356064) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 614411) (lf 7084387477402337886232) (lf 614411) (lf 614411)) (node (lf 11068532857727317475340) (lf 1035930177333149754) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53331750395977) (lf 7231979435594699227144) (lf 53331750395977) (lf 53331750395977)) (node (lf 17249018049) (lf 101166881636400) (lf 17249018049) (lf 17249018049))) (node (node (lf 10134659219) (lf 7084387479601361141788) (lf 10134659219) (lf 10134659219)) (node (lf 170432221659158) (lf 8265096220299510841420) (lf 170432221659158) (lf 170432221659158)) (node (lf 6241820701) (lf 909828289194442764) (lf 6241820701) (lf 6241820701)) (lf 3522857)) (node (node (lf 10537361555) (lf 94565113888808) (lf 10537361555) (lf 10537361555)) (node (lf 1153027620231151792) (lf 136347898544234) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 108203214782563847118798886) (lf 7453367392674450538516) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162463))) (node (node (node (lf 1335443) (lf 900825483422728199) (lf 1335443) (lf 1335443)) (node (lf 125355399856260) (lf 123156845821996) (lf 125355399856260) (lf 125355399856260)) (node (lf 13758980291) (lf 7674512142180183867400) (lf 13758980291) (lf 13758980291)) (node (lf 2023651) (lf 7010555471708161441828) (lf 2023651) (lf 2023651))) (node (node (lf 112711552835717) (lf 109961363914776) (lf 112711552835717) (lf 112711552835717)) (node (lf 1433647) (lf 9150503900445091135552) (lf 1433647) (lf 1433647)) (node (lf 1008921229322158224) (lf 6124985642184786214924) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3293449) (lf 107764488273988) (lf 3293449) (lf 3293449))) (node (node (lf 86321931657363) (lf 864776897476165660) (lf 86321931657363) (lf 86321931657363)) (node (lf 103916399648923) (lf 126457528238156) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690051161) (lf 7674521155976508391444) (lf 53332690051161) (lf 53332690051161)) (lf 3506485)) (node (node (lf 10478164982626875768844) (lf 954873077803057192) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 55531042054213) (lf 1103489670777962516) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273498665) (lf 8560036930209727168534) (lf 57731273498665) (lf 57731273498665)) (lf 3408231))) (node (node (node (lf 10000343173) (lf 116556688949259) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128487) (lf 8265006138411358617658) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912724082885) (lf 792708304429383688) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023655) (lf 828755801064947750) (lf 2023655) (lf 2023655))) (node (node (lf 1302667) (lf 123155503644696) (lf 1302667) (lf 1302667)) (node (lf 12819226795) (lf 9150611986836148224064) (lf 12819226795) (lf 12819226795)) (node (lf 12544200348022960848916) (lf 6272586616372495335436) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3277077) (lf 936853182003937342) (lf 3277077) (lf 3277077))) (node (node (lf 10256524826167014998022) (lf 9150503880653881835548) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12684992669) (lf 1035944469642133588) (lf 12684992669) (lf 12684992669)) (node (lf 1859683) (lf 81369766297620) (lf 1859683) (lf 1859683)) (lf 3440961)) (node (node (lf 6375596059) (lf 15033172008) (lf 6375596059) (lf 6375596059)) (node (lf 117111478853765) (lf 134702523777060) (lf 117111478853765) (lf 117111478853765)) (node (lf 136355080093896) (lf 882790193923620890) (lf 136355080093896) (lf 136355080093896)) (lf 3391859))) (node (node (node (lf 79791760533807327459983364) (lf 85772107743256) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 102816082665643) (lf 918836587021303866) (lf 102816082665643) (lf 102816082665643)) (node (lf 6376005711) (lf 7674593206973476683784) (lf 6376005711) (lf 6376005711)) (node (lf 1007725) (lf 882796792335859750) (lf 1007725) (lf 1007725))) (node (node (lf 5436088337) (lf 954848888546983964) (lf 5436088337) (lf 5436088337)) (node (lf 106114751766673) (lf 116561655005256) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287234073) (lf 6272640659568023879692) (lf 53332287234073) (lf 53332287234073)) (node (lf 3490077) (lf 1071984262045827160) (lf 3490077) (lf 3490077))) (node (node (lf 84122774184073) (lf 125354795368476) (lf 84122774184073) (lf 84122774184073)) (node (lf 105565935485086) (lf 1117015860944126048) (lf 105565935485086) (lf 105565935485086)) (node (lf 13134568224772871192612) (lf 747678907909849108) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3211601)) (node (node (lf 87045020344130017658339344) (lf 102266124582956) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1695939) (lf 134702926594110) (lf 1695939) (lf 1695939)) (node (lf 7315497005) (lf 1044926379994693664) (lf 7315497005) (lf 7315497005)) (lf 3539325)))) (node (node (node (node (lf 286731) (lf 9329000488) (lf 286731) (lf 286731)) (node (lf 6778298403) (lf 918828889097732140) (lf 6778298403) (lf 6778298403)) (node (lf 15638012041) (lf 6493884492663606050824) (lf 15638012041) (lf 15638012041)) (node (lf 16040706222) (lf 6494001601647080685604) (lf 16040706222) (lf 16040706222))) (node (node (lf 1663115) (lf 8412553050711841521688) (lf 1663115) (lf 1663115)) (node (lf 95119232770189) (lf 12483280954) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632502259728) (lf 7674728314962298044424) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3252619) (lf 7674728336952530599984) (lf 3252619) (lf 3252619))) (node (node (lf 12013723795) (lf 8264979100320919928860) (lf 12013723795) (lf 12013723795)) (node (lf 16644571321) (lf 9150539935839179931724) (lf 16644571321) (lf 16644571321)) (node (lf 69825498701903) (lf 7453340366678639755276) (lf 69825498701903) (lf 69825498701903)) (lf 3309867)) (node (node (lf 6862900449933387776138) (lf 864793387331960872) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5033730115) (lf 1103478674856214536) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777063) (lf 936830092259754004) (lf 131407277777063) (lf 131407277777063)) (lf 3342687))) (node (node (node (lf 1089541) (lf 105561572507659) (lf 1089541) (lf 1089541)) (node (lf 6912548903) (lf 125355869110316) (lf 6912548903) (lf 6912548903)) (node (lf 44535388921925) (lf 675614713043927048) (lf 44535388921925) (lf 44535388921925)) (node (lf 2040053) (lf 8781442902787499622436) (lf 2040053) (lf 2040053))) (node (node (lf 7527046280383705464964) (lf 8412634115505134338072) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449485359) (lf 954868681233039424) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 7010429357724455305228) (lf 1744981) (lf 1744981)) (node (lf 3244301) (lf 1044946176573243466) (lf 3244301) (lf 3244301))) (node (node (lf 117108525703317) (lf 7527172387765978988572) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015911211163) (lf 13691240524) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332689952801) (lf 6125012668180596998164) (lf 53332689952801) (lf 53332689952801)) (lf 3424567)) (node (node (lf 86321998758028) (lf 1117002666804314152) (lf 86321998758028) (lf 86321998758028)) (node (lf 97926681079912863791333380) (lf 1103472078725873686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500738633) (lf 1044936278686892054) (lf 66527500738633) (lf 66527500738633)) (lf 3391851))) (node (node (node (lf 11074117765) (lf 15435874315) (lf 11074117765) (lf 11074117765)) (node (lf 57727112224777) (lf 9150449853951027707962) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886871693) (lf 1044909887320227848) (lf 130305886871693) (lf 130305886871693)) (node (lf 206716307161176) (lf 8560081975002093977638) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695903) (lf 125354526933016) (lf 1695903) (lf 1695903)) (node (lf 16040583343) (lf 12885770304) (lf 16040583343) (lf 16040583343)) (node (lf 134154714382484) (lf 7674539165976971395084) (lf 134154714382484) (lf 134154714382484)) (node (lf 3227927) (lf 8560289153779092930622) (lf 3227927) (lf 3227927))) (node (node (lf 1253401) (lf 954848890023739420) (lf 1253401) (lf 1253401)) (node (lf 69823350956091) (lf 116556689129556) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504023779) (lf 6493992585651732906004) (lf 15504023779) (lf 15504023779)) (lf 3195205)) (node (node (lf 10671579287) (lf 1117018059967332392) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311429) (lf 1103509463061299236) (lf 125907840311429) (lf 125907840311429)) (node (lf 59930565173291) (lf 6493992588950267789338) (lf 59930565173291) (lf 59930565173291)) (lf 3424633))) (node (node (node (lf 84122371432581) (lf 900803493189976088) (lf 84122371432581) (lf 84122371432581)) (node (lf 783720904639398026) (lf 9150539925943575281722) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449862223) (lf 828759097586614280) (lf 7449862223) (lf 7449862223)) (node (lf 2105589) (lf 1044926379995103270) (lf 2105589) (lf 2105589))) (node (node (lf 14026940557) (lf 85769020833820) (lf 14026940557) (lf 14026940557)) (node (lf 105564995960976) (lf 123158724870216) (lf 105564995960976) (lf 105564995960976)) (node (lf 12691900403601361141784) (lf 8560036924712169029644) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3244321)) (node (node (lf 84122707067016) (lf 9150620974244193681436) (lf 84122707067016) (lf 84122707067016)) (node (lf 175926223028272) (lf 1117015861346893920) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108474425509) (lf 7674638249566820237332) (lf 128108474425509) (lf 128108474425509)) (lf 3342673)) (node (node (lf 2617548835) (lf 8265006130714777223212) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 134705745166440) (lf 1646665) (lf 1646665)) (node (lf 15906480301) (lf 104465953177632) (lf 15906480301) (lf 15906480301)) (lf 3441023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8456044555) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6778363941) (lf 8265096202707324796972) (lf 6778363941) (lf 6778363941)) (node (lf 128107132035209) (lf 5682263782215928414216) (lf 128107132035209) (lf 128107132035209)) (node (lf 974947) (lf 8560036937906308562980) (lf 974947) (lf 974947))) (node (node (lf 81000833945388945089052676) (lf 8265006119719660945432) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915460010125) (lf 900825485704495168) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085556937) (lf 936823495189987336) (lf 123709085556937) (lf 123709085556937)) (node (lf 3350935) (lf 1071953475720118320) (lf 3350935) (lf 3350935))) (node (node (lf 1946329107) (lf 102265050841116) (lf 1946329107) (lf 1946329107)) (node (lf 136352328261784) (lf 123158993305676) (lf 136352328261784) (lf 136352328261784)) (node (lf 1576329145188204574) (lf 7674728317161321299980) (lf 1576329145188204574) (lf 1576329145188204574)) (lf 3211569)) (node (node (lf 51129505521691) (lf 1116994970222805032) (lf 51129505521691) (lf 51129505521691)) (node (lf 15235326147) (lf 666609718919331852) (lf 15235326147) (lf 15235326147)) (node (lf 15504007335) (lf 693636808134836246) (lf 15504007335) (lf 15504007335)) (lf 3539297))) (node (node (node (lf 4630585349) (lf 1008916274136809483) (lf 4630585349) (lf 4630585349)) (node (lf 126455515504802) (lf 11543593004) (lf 126455515504802) (lf 126455515504802)) (node (lf 51132458688525) (lf 693629111553441800) (lf 51132458688525) (lf 51132458688525)) (node (lf 8523817079) (lf 101166076330020) (lf 8523817079) (lf 8523817079))) (node (node (lf 647179) (lf 8265096191712208519192) (lf 647179) (lf 647179)) (node (lf 4228243495) (lf 8412724209487914467392) (lf 4228243495) (lf 4228243495)) (node (lf 46734814781461) (lf 666609716570521612) (lf 46734814781461) (lf 46734814781461)) (node (lf 3211535) (lf 127555697705048) (lf 3211535) (lf 3211535))) (node (node (lf 7822122132367603810436) (lf 109961632350236) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 855787295844155546) (lf 1008922871877861460) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12986944728738600517664) (lf 7674539170375017906196) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3391803)) (node (node (lf 103364630315148) (lf 1008922871206674472) (lf 103364630315148) (lf 103364630315148)) (node (lf 125907571876035) (lf 12349038624) (lf 125907571876035) (lf 125907571876035)) (node (lf 13282196222757367775272) (lf 882787996242837526) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3162479))) (node (node (node (lf 13221798021) (lf 16643981323) (lf 13221798021) (lf 13221798021)) (node (lf 10920940892388331913224) (lf 109963645616186) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 130305886822541) (lf 7674584199774221926408) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303956185273) (lf 936849888703545382) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1140957193) (lf 10201415704) (lf 1140957193) (lf 1140957193)) (node (lf 35737416622121) (lf 7822338331533634011208) (lf 35737416622121) (lf 35737416622121)) (node (lf 16510599318) (lf 855760899175350284) (lf 16510599318) (lf 16510599318)) (node (lf 3408153) (lf 8560226106682844512324) (lf 3408153) (lf 3408153))) (node (node (lf 18143619768329) (lf 8412724189696705167388) (lf 18143619768329) (lf 18143619768329)) (node (lf 69823350956063) (lf 8486529217773582450784) (lf 69823350956063) (lf 69823350956063)) (node (lf 15504007331) (lf 738671708655091732) (lf 15504007331) (lf 15504007331)) (lf 3195211)) (node (node (lf 14966579351) (lf 136347495776296) (lf 14966579351) (lf 14966579351)) (node (lf 8412634141899923931268) (lf 101166210834470) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 109412288167125515646877738) (lf 936849887898239002) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3187075))) (node (node (node (lf 900803498022609028) (lf 7084324427007554584600) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1417261) (lf 1008908578226700346) (lf 1417261) (lf 1417261)) (node (lf 16040730831) (lf 8560081958509419560968) (lf 16040730831) (lf 16040730831)) (node (lf 2007229) (lf 7010555475006696325162) (lf 2007229) (lf 2007229))) (node (node (lf 936845489248239752) (lf 7084324429206577840156) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 102266595197074) (lf 1026930674659786824) (lf 102266595197074) (lf 102266595197074)) (node (lf 1818826) (lf 765688908372852748) (lf 1818826) (lf 1818826)) (lf 3260709)) (node (node (lf 101165338624136) (lf 136349911810076) (lf 101165338624136) (lf 101165338624136)) (node (lf 106115691421873) (lf 125352782151780) (lf 106115691421873) (lf 106115691421873)) (node (lf 9003074085041039229124) (lf 936849887495585812) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3490133)) (node (node (lf 11476967587) (lf 9150449846254446313516) (lf 11476967587) (lf 11476967587)) (node (lf 57730333745221) (lf 134704133767248) (lf 57730333745221) (lf 57730333745221)) (node (lf 69826438324303) (lf 882809985133166624) (lf 69826438324303) (lf 69826438324303)) (lf 864774695634010119)))) (node (node (node (node (lf 1597573) (lf 94566456066059) (lf 1597573) (lf 1597573)) (node (lf 125905692565637) (lf 9150539918246993887276) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291179273090748661770) (lf 6493920521460625080328) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1666398940256026706) (lf 7231889378995314442276) (lf 1666398940256026706) (lf 1666398940256026706))) (node (node (lf 112710479126669) (lf 7822320290746845429784) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707655931444491223180) (lf 7822338327135587500096) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1008921229322191048) (lf 5534689831825006821388) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3178761) (lf 1044939579503476798) (lf 3178761) (lf 3178761))) (node (node (lf 5704458261) (lf 7527136358968959959068) (lf 5704458261) (lf 5704458261)) (node (lf 1414197357364863002) (lf 125358016593996) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 15101321375) (lf 675621310113693716) (lf 15101321375) (lf 15101321375)) (lf 3375413)) (node (node (lf 51129505521685) (lf 1026926274868150312) (lf 51129505521685) (lf 51129505521685)) (node (lf 1613893) (lf 1103472078591655956) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 82469277925398) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457381))) (node (node (node (lf 2483200005) (lf 1026937272601968724) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663461) (lf 11543756844) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388872717) (lf 7010456377123196321800) (lf 44535388872717) (lf 44535388872717)) (node (lf 1040503) (lf 936838888352776228) (lf 1040503) (lf 1040503))) (node (node (lf 1187979) (lf 116558433779736) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 1008911878103760960) (lf 11879702695) (lf 11879702695)) (node (lf 51132995510293) (lf 6124994649384040972300) (lf 51132995510293) (lf 51132995510293)) (node (lf 3326223) (lf 7674728344649111994430) (lf 3326223) (lf 3326223))) (node (node (lf 954848893111279748) (lf 8265060165114212745244) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12685107373) (lf 1026937270387376212) (lf 12685107373) (lf 12685107373)) (node (lf 140752589668560) (lf 101165002129428) (lf 140752589668560) (lf 140752589668560)) (lf 3522875)) (node (node (lf 4228128799) (lf 116556688949288) (lf 4228128799) (lf 4228128799)) (node (lf 117111747322053) (lf 16442392608) (lf 117111747322053) (lf 117111747322053)) (node (lf 136904835899593) (lf 8781695096670051434518) (lf 136904835899593) (lf 136904835899593)) (lf 3309935))) (node (node (node (lf 319495) (lf 7379400274593406222360) (lf 319495) (lf 319495)) (node (lf 90067113590792198824411146) (lf 8265060181606887161914) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1062962225558880396) (lf 6494001586253917896712) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1153058410180968632) (lf 1071957877524906022) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 2214731785) (lf 774704900767809564) (lf 2214731785) (lf 2214731785)) (node (lf 91880723694654925561987088) (lf 918844283602698312) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526426865737) (lf 828752500785184780) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277083) (lf 1044946171204403274) (lf 3277083) (lf 3277083))) (node (node (lf 48930482233365) (lf 9150593952646429409308) (lf 48930482233365) (lf 48930482233365)) (node (lf 864796144299262110) (lf 1035951066711900256) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57731139018789) (lf 828753600833699860) (lf 57731139018789) (lf 57731139018789)) (lf 3391821)) (node (node (lf 35736342732825) (lf 136347898544168) (lf 35736342732825) (lf 35736342732825)) (node (lf 1646787) (lf 1103509463463952426) (lf 1646787) (lf 1646787)) (node (lf 7315742797) (lf 1044925280483049504) (lf 7315742797) (lf 7315742797)) (lf 3416479))) (node (node (node (lf 1138699) (lf 8412490000317058220056) (lf 1138699) (lf 1138699)) (node (lf 24741897609229) (lf 125356808634426) (lf 24741897609229) (lf 24741897609229)) (node (lf 1827023) (lf 936849886690279432) (lf 1827023) (lf 1827023)) (node (lf 14093884496544902529118) (lf 1044936280029069354) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5570207763) (lf 8412490002516081475612) (lf 5570207763) (lf 5570207763)) (node (lf 20669825044) (lf 109959619362888) (lf 20669825044) (lf 20669825044)) (node (lf 6510321749) (lf 792710506137124876) (lf 6510321749) (lf 6510321749)) (lf 3260711)) (node (node (lf 10404224882845061103626) (lf 900814488306286632) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115557171377) (lf 136354877866086) (lf 106115557171377) (lf 106115557171377)) (node (lf 9003074085041038983332) (lf 7231979442191768993812) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3227993)) (node (node (lf 12013854883) (lf 8412616112101741101100) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852041) (lf 134705744511064) (lf 48933703852041) (lf 48933703852041)) (node (lf 13503584176538450182190) (lf 999903577189629984) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 83572212711448))))))
set_option maxRecDepth 524288 in
private def p33706 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfbc247509586362932849c40d00f1424635d80bc9ff305ac7fc508f81ea423623980d2a11703d48394fd79fae0262844c355120d421e0b38074a10b0b0c17746c78f7a1b1a841c36d03cd4206013901ca0ff0b3c801507d8902034a83dc42d094541e617c90778c6e3f223abc7d90ead41d604682bd01a51ad602d80bd0d6a1f5c34f8069000a08a2839c47501a541c61608368a0df03b4834506d8eca123a835c9d313aa17d44ee5069857e034a833c3f5091141967f981eaa0c7031406882eca0c3053c0a6505f811e11c407a80d2a0bb00c404c505b8a4a145235ec0bd0d7a1e343df8604a0b3031417746b98d7202f282bc7650915184e2408612a0ab11f430750538592183a35cc6b91fe201a235fc6bf0179145e33e8516828f016c0ab8146a0a3030406682eca09f14bc819504d9fe21da2825c6b5017908a611482328f8f1f7c3e3861ea093016c120803500c9411e06780cd0c1d41167f88718a087016c01b83fb00cd41061b682e2a07f14bc2474fb5817a3ed40f5503d81820334177503b8d9e1b727dcc017017a3ee4346470f8f1a1c3a3a8c7c90ea140e60fb82a0a06f041c7fe4fd79fae02f281ac1f704411ade35b80bc9e3f02f478f8488a06702f42478f1f9e3e1ad2818cff303cd40be02d80d7012a019c816cff10d5d097e18d825ea057021412f5029869e0dba813c7ed0e6f1f7c39b50258d9e1bba386c7bd0e19407e076901ea0470afc1774fdf811203b41498fdea0431f3c3a346978d2e1dba80fc29305d9407615f8234a037193480cc66d0f9a1f7c3ee50178e4a1c163e18704a02b03047e35013857e3e5a808c6370c993dfe31d864d060a091c1b747359efe1cd23e7c7d10f9d403e35e80bc8ee71f7c3b9500d82a20bea805c36f1f0b3e1439a4f099e1219b2804c359063d1fa63f587e91f151b0e36187d90d41401e18f90058e6a1fac3e5864ca00711dc069500183a20da27ffc2cf0c1d3ff60ea814c9ff705ac0a6470b84c202f47dc870a8e131f5c3844ff981d601d27fbc0451f253fd61b582e28dfb1f2437e4ff38dde3fc63e486a29fdf01740a34fed85f23dc418f4feb8fd61cd27f4c2f91f933e2432646ad9f921ab27f3c70b1f933f241704fe58fb21ab27f1cfa105c13c0630f866d1e021f12341c69d0d053f8634e8f8a9fbf013c0554fd1810a017c0f98fd104c21bec7eec7d90e153f6e02f8fd09fb306ec0ca80bd012e3f5e35a87d70d551a5e05e86970d7d3f5635c80bc9fa71a4c1704fd183e608ca7e7c8d511ba17d446b4fcd93aa09744ca4fcb80923ca27e4c7d90e2d3f1e02380748e37023c23880d28d9f1f2436746938d261c6a365c7d70d953ece02e8fb29f8b017401a80df02ae3f0e0328f9f817a3e7c34f4fc1859608d27dfc7bd0dbd3eb620780788df33eb437c4fbd8b76089a7ddc7d70df11b6e3ec86da9f731f6435b4fb78dd607a27dacf9f0dd53ece080868f817a1ae434786cf028d3ec6083814c9f5f1b2c7d6c7d70d3d3eae3768fa98fb21b0a380c6930e013e9e02280749f4b1fb43d7c7df0f5d3e8e0b4814c84531c0405e86930d79088e111801d04513e8605e87151f3f1f5c35a4f9d81823e6e06183689f330b2c7cbc1f504693e5600f802b04413c4e0258f129f2703ac03c469d8fd21a743edc7db0cd93bde31b8ef686c70fb423f84d686c30d8c06683608e6718cc1df84ca8d371a6c3994f719ee21cd27c8c6330cb53e3e0ff82010c593d7e1a28f5e9f1b18bc2de86589f1718dc7ba4f6b9ed61cd27c4c7cd0e431f7c39046998f9e1a643a3836e9ef319b429c8f790fb93e1e0fd802c9f0b1a743a14f838c7e1a0a7c0c1e506e13dfe34e874306e13df61b883071ef71d0c395c7eb0e553de63ef87909eef18cc09784cc9eeb198434147238e460dc434c87469ee71fa47b8c7eb0e3d3dbe17d8f398cda3ce43914f6d845e0c123bac7d10ee93dae3f587ca9ed31a6439783069ecf0cd419b82f304dd3d963e887229ec7009c01485589ec30814164826e9ebf027c0d94f5d858e09b2254c2c504dd127e24f80c509513d6e31884ca9eb318fc1aa83049eaf006c01483d49eab07e40fb83389ea70cd419c808d03ee0b1c137428d83ee0a341364f5181e201d27a7c10b0269197e342865e9e9b04d401382269e970b8437c87d70e293d2619f83389e8f191432e4f45868619ea7a1c64707d91b463de86d09e8311e479fc3ed0b1616443164f3d819600b279dc66d0f3a3ce63e887e083f707e40fd862c9e6f191c23c83ec9e6b191432c4f339e6617bc2b3854b146d3cce2f78a2e9e63120c0694f2f8c4e135a796c6430cb93cae232848c8f0f1f5c3c349f793ee0cfc5274f29882e01e2793c475094d3c962e485c30c8618b2791c0f100f13c8620a80789e3f1f5c3b24f1d8586184278dc53d0cf53c6626b86471e2f11cc2028f1587260fb2786c4731e193c4e079841300f13c46239840d07d93c3e079841300ed3c3620684a69e1719b41b787dd0fbe1d12784c7e10d321c8c17c4f078c7613a43274f05868e19ea781c3450cf53c063f587da9dff19342b18efd8f9a1e6e3ef879a850b0a1433687130f861f8a77dc5ef0cf53be62cd823c9def19343408ef58f963bce3f587e89de30b3411a4eef8b6a13943284eed8c76193a775c5e113a93ba6332834d063908f60fe82c50479) (ReplayFast.packedGroup 6 0xf147ad51698aa600b28b3c6370c9d0d961638364a2cb0ebc3a78766a2c71f3432751618f9e130c30c864ea2bf04cc267515d8aa6154401641a38a06068a8adc18909f1456619f867aa2af40841b85155824206928a9c7ad0ee145463ed8feb0645453e80c864aa29b07dc137514b810e02148a35149a032193a0d1c0830102078c0d151478a96175a800c2c7065e40028a2c08708da1e528a1c01b044143760f390dd0129450602880aca27f014c113513d8d961aaa89dc19d012944e63188226a26f00dc070825107f601a289ac0db086a00f404c513381b610d401e8f36a2630114056512f858611dc306512d8a4213da895c1cf021a063a894c5ef08bd449e04a90dd03d144960788f2180963c82891c1cf1f45448628c84f6a23f05dc0a6511d81ba00f421f80989fb309e47ec511b85da446606884a2a22f0304176511581ea0bb22ccc5950b3218b22acc5590c59444e1608366a2230e6c31646f98df208ca887c2c106f24412886c3e51175442e23983eca0bb0a5482e51099fbe0a4c0d8834505e1441e1a382a2a20b03d41775103880e0fb2880c4670f293ce679c82fca1ff15cc2e4437f86fe19ea87ec06721f740b404b50f98d521dbc24750f7820e05a409a50f583ae05327dbc6cb1f6d43ce37881e6a16f0ac40f9808500be403c38790b6a1e305ac7a842e985860ba2877c2c305d943b607a84a2a1d70ad47ea437d86fa19ea874c37905820bba873c35d01a5422e16081d9211543960ec8f30a1c7015c1ea507f83aa41fa870c58107d9437e0f4809721bb3f9437650db8556160c3004f31859e3cc286cc6c50d5d435e21f80969e5303cc79450d58d3e1b2c82550d38056089a868c2f90e421d141b750cf8a6607a2866cfef0da21a4214cc47309410a5e14c82970cf5432e1bd867aa19300ac1eb50c787fe01b2812d0251fdd431615585831e9608ca861c7951f6d415e3ca9056a1830b3c30850bf897a049285ecf55044142ee7f7903b02f942e63638690a16f099418c835ea16b3e0c03650b39fe201a2833c4811e293f4607083ff1fa1417622a80aea097070c0808fee853f0b3c83e429b853e19e414d5041881a426a81fc393080e0f62817c765091140263688feea00f0c641b5835e9fdb03bc22980ae9fcf0e4c1ec4fe18d9e3fba7ecc2a903e23f9c1304fd78cda1d2c1b84397872e18b222bc04f0532115c0574fd188d2122a7e2c2cf06cd3e0e34f86cb1fdd3d361828f478e561c7a7a0c40f21351ab606d86ad01293cde0408fd68453017c11446838cc21a0a79ac63b200d3cce06c8fd89def176c79947eb837a3f123f3cf3709ad1f961cc8f4084bf021412f47e381c6419a3f0c467207d1f7e15690408a2f11bc28b47dd8cc23f823ecc081205d1f5e3308ef68fa318bc7a347c980a63d320a3c1bd028d1f16040905c8f870ac47e847c18cca3fb23dfc66520111ede3308f8280d3016c034406580b60192035c05b00d5019e02d806680db016c03645d98cc617622ebc6630bad175633185d48ba7198c2e9409981020262130c08504c105f6041817c82ff020c0bf40958102025220fc087083d08ce02f8232883b021c20e4421810e108204bc081012d026e040809a84cb02141324423810e108a33fc6610cfd0c76332831c8647199419143218cca0c8218fc665063d1a06330868084c7021413147b38c5e3cd2397c7d10e5d1e763e8879c8f0b1f7c3c2475f8fbe1d7a370c7df0dc11dfe3e4877e8deb1f2437a46c58f921b123cac7d720951d563eb87b68e9b1f5c3aa474b8e9a1d2a39fc74d0e7d1ca63a687288e0f1d3438346e98e9a1ba23c9c7950f251dde3ca87768ec71e543b146e78f2a1b9a3d6c7c30f651ea63e187a88ec31f0c3b0479f8f861e7a30fc7eb0c3d1e963f587ac8e831fac3d244ad8e8212b23dec7410f811eae3a087aa8f1f1d043c747838e821e0a3b7c7410edd1d4e3a087528f1b1e343df478b8f7a1e2a3c0c7bd0f011bc63de86f08bd31f642f4468d8fb21a323a7c7d90e9d19b63f3866c8f6b1f9433647858fba19b23b8c7e30cd91a563f0866c8c3f1f1430f45e98f6a17a2285c7850a1512b63b884ac802f1a5400b46918d22005a346c68d002d40c606f805b206105ee0dd817a9f4f03ac7d350b18c863e327c8c6451f213d860468f60895302342544f5d811a3d7232fc62f0cbd3cb63178f2c9e9f014c7a7428d811a0a32786c0f31e1902c604480b0815f022405745798c6215e2215c08f085509d6046827484db0234136426f811a09ba138c08d04e109ce04682728cb318bc32c44cd8c661332056c089015902ae04480aa8aef18c42bb457f8c6215fa2bdc6310af515f6318857c899718cc26544cf8c66133a32ec62f0cb9196e317865a831f022c0c74f2380923c8a7e5c0f31f9542be2f5867aa15b058c0f45031a06201920bdc08301fa064c0bd50ab8d1619ea351c6a30f921c6417150a98e4a1c4e3e18712a14f17bc14e50a5855a03941b682de9ff301147fc4efb8d120d0c77d470d8186184236fc04d02690e2638686de87070e2433983828ebb1d043ae4f5180923d42843c047210d1b663eb86d8a147020406d828100760252850c2a3213f03b41774fad81e23eb284ec2151dfd1aee0fa8226817b02f435d87bd0f16144a787c04b1e1d426e0248078a13329341ac8ad2a12f)) (q (ReplayFast.packedGroup 6 0x1824068860aa07740ec0bf52fd855a03a48194fb9810604040e18fb8a5f7012c20a80768ac3178c2b0526b8c721524935864ca5f315242d1864d0f9a1e6c3e386670ac14b960ce92e48deb1abc37a821aa5ef19fc77a864ea5bf00e496f52c783de4b1a192c11509990a36192828ca5e306f497852f581f6409286ec0d921b933460ce819319a14bce3428544a5e3039434752ef837a4bb607d8feea5d7072c7f752e9888e4b9e26683d4a5cb0a0404a52e381f63f82970c19d25c11a3604281f30d194b8606c8096a5bf067486f52dd8072036486c52db8502026296cc54f0aed1a5e289878f0da90dfe1c0837e891b1a5c24652d784ba3ba296ac0e1048a0aac969c7950d1e1a7c0018064a5a31a242a152cf83e608a2966c5e5042e0bfc965d2370ad13f6e1588fdaa5931fa480852c7847e4a5a962c4cb02794b0e0ac81bd03d53f267e482faa583090471a52bf8a9617742b14c778a9e15e2635cc7718d54af62e485c70a9e15f2799c0831e654aee2a48560a5731c8417f50d9833a4362694c1571a514ade31b867e9f6717bc0548460986f0d3c7c54c1783863eca605c21505f130266048c19180a065460b4c099812302c0cc8c36981306740c98c08a1b3025c86c8124a54b0d0495252b5806e019c959c3af0e9e1a82958c11f09914abe11f824118e54ab691b82f8986732040ac8c32a5570d543db92a986de4a9e3a587f298ef08fc63b5197868e465a952c18903614a8e6228247188d4a8612482511bc14a7e19e8386a53b35cc60f82491ab94a6e12282411c494a662f6857ea52f0aac1145295867e0cd2949c1ef057208ca859d0b30ed14a4602280eb00ed4a3e232842f251b10741d6928b8ea21d62944c48107d94a1e2c991eca50b37b41228de6a50703143865281855e036c7ea527f9f1e08d293ec3410cf549ee02e81cb201d49e6212912ca4ef070c080819302a242ea93ac3d100a615f2939d1570ca149c6316847d073a10aa937d26f10c6047c4a6526f8236048445c526d846e008c069526b8f9a1e6c2b05269867a19ea7a2c6891e89499e023807a898b0e9c3bc84c50c3a159c91b82fa8ef31de4932c72905f9498e1d392618a961582916c6192459497e8c184f6a4bb18dc325525b8cf249660d981b1009a02ba924c54f249145f62bc857700ae45f23b0c5e701261dc43b08444a4af0d1c2f780a9054149561db83c90059494e1aa8370a4a3391c72a85d11cbd493e34387b28df31be4034524d8a1a14e2925ce7f1a1609ec74452498b7615da8fbc4ff06b247da678c28119e1491e3438f90a37346e429b5245892e1512698cd3f1a62065465652438f9a490639082faa47f0bec39487d50c9d48f62f686310cf548ee044808d05420a6c2f6921aa473158c91bc79f0e4948d608d82fa8d7b11b435e47d786b21f5a67ec27f04f233f2919c7cd1c4f1c8417c4ce199c209ec71352318a96158a8b0c4ff09b61ed434a877722c148be1a29200a45b130c915c2fb0e521de2914c01900460882913c72f02820c1a912c03100c9488e177829aa2a319948a85221861645ea90fc7710f3e158290ec2a1019202fc177521b803248660118226a42f484432651fd8cca1e128fbc66523ed34ce8fe8d32a42718ec90951fda3fa35040cc8cd69ed33da43f74d339a66371290ad211060d484e183864f24231a6c3ea520f894e1172906c08f011613ea905c03100ce40b43e25209868a06ca903c3450709481633c81b2a407045417d4f7d8c760d347be52018112022c0d9517b8c8a196a667c19d0326333a260d17b098147fe32286870cb534ce699819d199547f60c98195195d33760cc8cdca3f70afc8f651f980a202ba8fbc5e104ba1f6c7f5831ca3eb19bc8f9c203040a18b28f8c62d040a0ce28f7c0850552403a8f6c1f5046d47ae8c08347015947a607a84a4a2070e4c88151e7810e11ac3ca51e584a239728f1c2b7039a3f5276dc52b0a293816217843f1a1d380e701852b0a663812701cedb0a5e380a8f0c0ed051602ba8efc1d1065e063a8eec63d0d01476e75383f51d61476615e82eca3af11cc25151d5857a0a248e9c1f704d91fa63f487caa3a33bf432651cf89a244428e6c54b0acd472e218842f1961472680c8eeca38f32dc0ad8c9ea38b1e0c35451c38ba23f628e0c0310862025a8dfc053027546f62e8841ea3773efc3588096a3731e4c3da51b788ca1a3a85fc041217d46d62e88602a367023416380d28d870fe425e86c300cd46c61968360a35f03ec0808ca08d871b0c09251ad897a28728d5c74506e11a3e02e868ea353015c01651a785ce0d0c2f780a10541469615481f104f209828d1c0d1018a08dc00e8078a30711e48c151a183a20cbc1b2519f865e3d728cec5d50696096419942f181da02ba175c2f101860baa8cdcf650e8d46667768ef51ee9465e05481b6a327464c1c5519589063c728c9d08b0a8946462a48562a31f1d043cc518d8a6e1fc63c987f0a3171a1c33d413f8212063a09cc13f003604e28c4c5bf0f65461e1638366a30b03bc252518387320fb21eec5450a860e2c845838487a70f4c00f83dca30303bc057517f80a211348bec39507a945ee3bb87b4a2f317748a5517786aa0c1a8bac7710f5a175a8b9c51902923cba8b8c3cb0af91ce639c916f9eca0bea8b6c50d09f145ae37387b49eb7) (ReplayFast.packedGroup 6 0x508e12c9422a88b480c267544383f60882a20c121268550fe10882f886e71e143a28372a87b05e427c5303805a0bcc981543b9652179c51b543996e6179451b46159ede185491f54378796132aa1ac04d015550ce09784cea86307840d0516fa2de1b8aa17c50122914d0e2819342a85b085c10a8982a857046c0ef93c0a853085c10a898a82cb018c0b2542786720cd4163826ea84b121c29a542386960cdaa10c4cb073e3e92a0fcefd0c95507626584cd072a506e02a83d6a83328ac10889c8a82f0e7c08a9412a82b08444e05413a4ca4732a08c32505f5503e07292c6a81b0d54a0585310a4e0dc495387b6a8170d5477693990f9614a477987b6a813501c55085091245501e2808503123d5016a028b1b0a122582a02c5010a062522a01c1e324a550061aa8f0aa7ff0b6478553fd8bbe177458446998d3219328e8c35521a13e962ee91d124c1174e2e98fa50cfd4fee16c90d092fb085c10a897ca7f33cec9305161824245829fbc2171e114fd602b83d8a7e718e48a4467f8bea18f433f51638f8e458a9f8c1e327814f6628393d8a7af08444dc522ba45613229ddc6951eca4f5a3d0d3bb0f41263610a898ca7df007480e53ed8c82187a8b4c57f0af20f3c8b453eb842a26029f4c62b1ea54f9e2a586630c7e0be4392871f0f3e187c25991cca7cb17e42fb80fb25e14f8e10b93e1a4663bb29efc64f0f9a1e6c39091cd097e0bfa58ecb1d170d498e2d79262a76718e49d953dd89b645229edc21705f14f669e98b5ca7af085c17f53d58bba4f522e9c54d0bea174a58ec6611e71283e58e85e50bc6283a58eca2d0bce2c729eac5e10bbe28329e9c4db278704849e153d1927e4f3c49e850112954f3e2818509160d24fe28284ff0a0e24fa9e6c1e31fad4f2e1aa8fd6a4cb49943d153c985a60a729e3c4db27854f16238853ea78748b491f53c186aa1c8a9dfc5df0bba2c4a9dec5df0bba2c829ddc77709913e267c4864aa773082417c53b7831a13e29dac47108554ece2d1864ca7631c9c39487770cda186c26353af873211e421553ad8cc6152c2ee8f3b0ac54eae05382a0a753153c9d3c6470c594e9699b884ca747111c26553a1811e132c2668395025600b29cfd39d15d613ac462539d89ca13a4451515f879a457a3d8c34323151e763d8879d24c14e6e1a69358a7330d549ac5397a57a15fa9cac2bd04e94e4e0798078a72305e4191538f8932034a9c6c11f05f54e2e31786850cf5451e2ee9146a71316c44ec53878c7e0d543405385822a05e40da53838d124d829bcc6630a9a18e43e39378a70319947b75077a0ee0bea9bfc20503ee15e23e7c7cf0fdd4df626d84df15d94dee26d84df15dd49261e092488e471c8c17d534f8cc24d3a9bcc7cd0c994b662dc92d8a6ef25cc0908b4ca6eb1c7c17c53738bea2be29b8c5f516c14dbe2fa8b48a6db4ae43e6536b805a0bd4316536983c60bec8cd8372a0af03a482b509d8b6242728edd1db19014d9e00f8226a6cb188433d536385ce0a928c5c62f23153dc61918f7105f117662a685f50bb14d8624b853ea6bf0f0c230535d82424d6e9218eeca6b3455c7765357879e4d5610f857c8f9f1f3c808535392ee04845a85351879e11829a7c7850f9a40428bac66322e94d361a787c0a69719843c287cd24b924e626c84db12714d2626c84db15e94d1e322862ca68b0af417747798ef213229a1c1e303414d0609081e31a8d4cfe084813ca67b078c568533b83ee089a984c5dd12cd2f06984852b0a662f0299cc5dd16814cde33185dd0a9645d299ac6610c6e452280cd0190ca14c265df852f17f94b9633191488ec314243b0512781b2449a884c0ed22113cd63328f349def17ac77b52df81c64c22935c5a324d54a8607292e4a51f036496f5285871e4a3a67ed2a12509338667e8ce0a5030204940533381d20b8a8f1c05f23c542b606f90ac9db7119c76d50c5848e4312988c5dd26213cc60448f30a5b700ec96d468d80be1a32931c5dd24c5435e06e90d6a66303d48eb513b807244ea997c16d0619097e159825e8fc3039c3f047df81ca1f7a28bc1cd0a2d1f6601887d8a65b07fc11c530188ca4c02970c03925c147362ee91cca6570d543db532983b23f128f5c0ef23d5448e0869122a0bb03bc82e47c581ae1f12146c2c705194c9e342917aa6470c2c8ff514ba2964c8c057532588560e542675323803a007c13780d10855454e04180850645452e06180c504de00ac2154287850e214a389c4830592034a143d14b0cc6176c40e87710102021438982870422204a8a5c6630bb617b4426915322954c862dc86588427169c10985e523214c7e15f823aa63b009c00d8226a637041c00d8029099a0f6298cc1f504714c5e7d78066a14b09e4852531580a604f2989ceaf1d7a174473f5311875647326e5ccdd16e6178c5944cdd8bbe177458f485f90c2217c26f886899a3334466e8dcaa61f233c45983ab117d4c3607a8540a61703c4177493595c6048449a4f3181d63cc2984c3ff0a66123a7c9c045082e3e4a898c0eb22614c1e023810702ce04da112c1f704494c160e9813e9e6f03742348f36a60718b41cb85578aae00b2980c38f085e107297fc36906ce0cf419c4fa38b1a4a22254c1fd095123fe0868ffc91bf237c108821511fd237e46f821711d5182e0838fa28c13))) (q (q (ReplayFast.packedGroup 6 0x85c420854b0bba18ec77f93df0b4616bc59a83e515c11ffe102818909f648343ff84a90ba6528c9a893ae9083177433193f68fff12a42e9818922b613ec286841b06824f8c515863b2845174e10282f505e6113c2e98841117a1334265812f0266215445284e9076a1ffca33485590aa236401684e7076a2bf245ec841117a230e1a0818922b613ec23d94b1264922f62e9844f1472085ca4d88551082081417a82f3068206248ad84fb0a424c9408a8133163a00b42808427165521062e982050952230c27484db117a48c44208b4f143619849fb8501031213ec9a88b0a918708142e984a9241a456c286818909f618ec17a834127c628ec32787cb1de63e2c1a583371dea06cc9a8914a913f085ca0945d3840a0bcc1a0818922b613ec29093a10312081427d841b22b6143490694ad0bba52cc27284e909b6174c9a894948ba7227c46185d3221952ce0c48341036252c608a935aa847193c3e687cb0f5e3bcc8a394231f1552bea5584cca95b12a410282f30682456c0c484fb0a424e86992813327414c9626781b5089a4c92a55c1151edd52a695685628aaf191c31685558aaa155aa51ca1709c621f2a48c3b9099d466631b9198a8ef4ab48e64205840a51ae1a0915b03124f9e29191869dfb177477e4205868251ac1024f5fa9424cda254c4a929213d4e9f38f088953113c5b5844f28ee28f2102c18906723d4ca1384a90682062419c820500560cd41ae915b0a4213ec1358f5f085551dea3b844f293613fca4c93f6a943106c27d549b8bca177451c5491830a113c5bc548781d2122a3cec79d0ba951de2278b50a8eb168c2d889c2a2c718ec8b153dfa7be12e425d9412a46317942ee8a1a9dfb192c77e9230a89f0eac1d38adca6e302940db535183120d04213935128cd47c69b88b6c931b085c4c6444fa3e21a1c3178341031249a427d93af089e06caa1cc179036146368c68f74a82f132ca0b84cca83350e42f085dd145d4fe635b875726014fa6a40932a8bab152c2ea53d5842a4c428f8c341031247c4906915b0a46148427d842b003e526c06180af036547c60c4862f0682191490684fb084e47c4a0c9466a3e347c4a13538f8cc64fe29a8c12d014a06d2988d2ad24613e067c0919ba3360bea93ec22f0b0d48860b481b08927124c9c749cb8422272a907c39f0995283e9ea8a0e9da3198c79d93109a330e8c76a8ed10862346277ac1b10366013409d469d8aee015c11045358c9e3bd43404185a6a206149279351030a1a1c93e93e928be16fc2dc915b0a1a1a7490785012876198c3c287ed289e488429a8487160619fc57c52218d0e136426e9221114d513e5a9867f1691483e280944f28762e145a68afb0cc2136429a469da8762ca43318b2f161a2c9c33f84ff0d3945f62438ae6a17b01440da4185a6a2517c1a090bd0312456c9078185230e18a427d808f294645f285ec34128ea06248ad947709f611ec215801f072a42f4a50857ca8eb4d442df83410c6217ac93e80cb0ca60624a3b9419217a15f41dd9474a83302940d951878672461c19a53e9a6a2517c9f4868724fa3d54a438b3d16362da428286630cda1ca4a0c82f8a90f19849a893e90d0e49f47aa94870cda1ca4a488a26a90f4d449f4868724fa52a216ac2db05aa42428bed477290e45f2a54d45f0f231e4459c53e9a2b61434a548b6c830b17ac1a093e907820f3c0658184a9532aec51389c705b24aaaa53c6452641529608f8f6ea94719c432c54a18682483c0d9925b0112030ca4d5351a6a2527e0c4949da75e13eaa4acb0d0a022d3433187850fda2d4ca4a92b709ca4dbc1f28ae68f23141458b45358f0a1e440c4916d0a69526e1b38f66a93319843318b86a92f11ec2155495a9162d32a49c501161945f68be84faa90f521c9f482f305ea4952a48c2f90422271aa47c1f728c552362a7857aa917198c8e445e7a916179c2ef8a1aa9172c2c2f08a08a913007401583d4a90f51dc7a98578a90b2b5c2808ae09eab3d542ef85e114153d5658a85e7144906161a094770bd615dc2bc83bb1eaa0612a3ccb4d0bc228729a8c341031251dc2f59351078215f485e80a500a606d29a8d47903123d7c1a094770bd6517c93c84fb094e4d4485e857d22fe06ca9a8c5eb014a4d42a41c9c70b6a2bbaa40ce270fd951fe1088f0895d32cf42728ae8a8fb2cf427488c2a8f718ec18254798d1649f2a3bc62b0aa6509aa38d471155151d6a33862ca8e70b641b7547189ca2a4aa23c3711c4e1d12907c0c7288d032e044808f017e032c907546fa8ce0cca135c20704d6034aa36c08b018e03241b39468a8d7022c0119426a8d30cd419b808d28cd3b26045808d066d06161a09467005a0614a134dffa8d23b242998dfea8d314b42958dfa9d9737f4763852f1d95519e17982f50059519622f80ef094d518e15e826e9ec30ccc7b0862ca8c304947d581e8a8bf456c0c484fb08f6132ca2ec3cb28b70e5421554598c6e48faa2bc63105e6154c3165455970a178451f48a99eee22a2a29c733094d50eea1d85df0bc22842a28d203036d513e2438afaa33b15342fa919d23b9229627484e51eee2292a26cb830bc228f2a25d44b0bbe1784509544b9472179c59553e98aee4fa42bf54498bc2289aa23c0cd03b23d9a924c5eb249149f631885eb24f94aa69c383552551) (ReplayFast.packedGroup 6 0x1a92a98c2b70f2954be3c084ecaa5b00c4033552b8182033c251545b88e2516aa94c2231835548e00d9522aa4f074c0c755258d261f7a7d0c2af1f424ccaa91c02907ad51de015802928ed548615482e2aa3f1d4c359551d8092089c110951b8bda15da867c0f3082e129c7fb849f08e2117a765c0e7219d37fe6ff8ecaaa33153c2dc8578aa2f07f41628234a02b041c80a814ca04703c48115515808e04eaa89d513157e22740f0892caa27544c4b081df1191544e0f281e310d5544616190591e39543e1ce84fb09f215ec1ca9496aa1b017402f8308a78b0b3411d451b8a364f1427b54a9867a13e427d847b072a439ca3446179fd2185ca54448b88ca122aa85c6850f650e7627c84fb073a525aa84c62909ad1e26289817d0db61e22a83cfeb063d541602b8cf6a30b112c8c255038d0a1962a58c63f29614ef64ea8f698bbe26ca5bac63f1ed21eda595d3bd16ea178c59555018bde0baa35cc05b0d7153fe7c78238a9fb197c25354fb8b26440aa65c03301fa064c06f817d2996019a87ec0f320e7076483950ad811a0b140694cc387f210d487e4cbf8a5a070485646c380661b0a603ccc3180e092465f44c389861d126d1c1571b4553e60708068a9ef1a9403354f58e720c7a9e3c4ff278d53ce3739342a9e33dcc17d54ef869a0c7aa76c5010f0953ae0c483410669130e39b831e8207040c07d84c2a9a713a4a6954e982f21efa79dcf3b0ac1539e9c393eb1eb151163909444a9cb0d3418252a180724a82999c2af26654bbe0a892eea9c702a489445d58bba17529e7c507279d4d5e2f79356a4c3177493051718bd645c2798c1d91e614b6e06d92daa9c31a142a1533188164cc289dc0d9227546fe2f691be951719845454fe182aa3f8235ec0870d790f7634483dca1b300e486c54df87ea00dc03354dd8dfe1a9403280050465305e0418c16a9b701247c354d985ce0b9406954d7808e01daa6ac12105f5455e8ab864ca9a7046c91f519ba33652e229bc1e30a0614da9bec5b513a92cde28c8ae5a6fa2b942728b36a4bb2e0c2ef8b2c8fd31fa492e5363813a4d8aa68c04b00f5533e044808f08bd51b61a0946c815f03ac05754cd8aa20ef42bb54cb8db61a82a5dc345036d5216a4284ff0a0a2b62a39c14b02e94fee1b281d1036546fe2a9821d0af139fe0db81b3021246fa73cd20d1e7a00b273bd4bb15a939d67218c9b048239ba710c51909f1387671c8d0b04fe39fa70dc21127f534a613c836e99ff14642a14a8b8cca198c5454cf3869e51ca678ce7519e2386a670cce11cee33cc1408e1c99ef023c6944ce399c639e467f827f1c55338e6718279050233da671cce304f63882a64c34f063d531e0c384f8a98b097418e50d7807a435a34ec62b03f21a728a1c1cf021a05326cfc027228534a61ca802c94a7294c52a84df14d1294e26d8a52986b30d46a38d29185100367f7800d0f2930d66268c3502ba367a626c15102a63132130c5d104c1530e6408e87048a3962a60c2cb046d52fe23f83eca97b18fc8bb54bb869a2a42a5cc34f06e152de2138458a96b05240b74f3d830e3cf4a59d49709f53cf627b84f90856061c79e54b185f23d1c8bb54ad830613e2527c355149d269607d81bd0d1d26664cc834d13494a6e1088f7098df31bc62a929b1c21528e108825294a71394529548b93fa136c4fd4fed80a23fb2514ca051452136450f4c6fa91631ba250c47509413a367468c8d048a398a4c7c35506b2263aa4dc2cd046d14d631b8534a5ef18dc97b52d580be4b52a4ac5012929293e1ac8a4ea92b121c29d54938bbe2a82a45c24b047e3182a38cc831d12091472e4b05805a04ac2664ae9960a522c5744a9b8152117254aca9515362acc26c8abc952b51c426f84db15292c165828b5509b22dbaa45c4df09b62bc2a40c34d112531be724929b18dd51de17b8396a847015409d541386b229129fbcb03090e2cba9f5c72f0fdd4f8e085862ca5974b2c724824918dd4f7ea409386a74308bc7ac47918f2213fca49539d869a2a3a992c109036548c62439230a5cb02740d952cb848e094463052318746136476a47cf8f9e4ada8a5c51f0a81439e1ad90e6a21b0f7ca334879a21a137c2718878a21b27ec275887a9f1b14342a14eff8c8e167a77ad2cb05f12c761c983d694731f34516c7212821175e12c85d69397062427d45d78836175a46cc0c301820d9a461c5af0b6226b245ec50d265522963308663169d21f61aa836e90ab16c44d14841842e4faa41fc185103314648ad47ff8be24e2a3fec6890a89174e32186851f1912a63429244892b0e94a3b4205893612540694185895208140c28b58889f050418442058952113c0c2820516ea174c26d84e9167e3ddc46645d3830a113c254820516ea28b44e593e0840b12a40c294ad040a174c28087fd09d21ffc7bb84cb273a0efc45747ff8a0213fc41f8b09117206249a884fa8ffb52b446185d309fe12a40c28b408ba70814a5684a9030a1ffc7bb85d309d24e7426684cb0ffa04cc1da94668fff0614a0c94ad0952522c26d8b408ba7061425494ad0ba618dca0c92e48ba7198c51985e1239112a62e98b650ba6081417a82f309521ffc42084cd099604540978133073e227c40c887d005a13ac1da89fc90831ffc2e993e3144d1ffe22785d316d512a625485d30ffe)) (q (ReplayFast.packedGroup 6 0x45e08b82fa9767140c3c244c3869e130ca5c4b998cde15125c8c47d218126ae81687c492df0fd4ac145a38b46235249cc96b042a23d2451c63b1fd1048e02b90d307b1028e5d984bd176a04545cc816f02ee053c45186310cee18bc319812102460c3c1b58939036e2f0c4b789ab232e028c2698b9107260f6a5c8c63117922fcc5dd8b910526089c0e08be103ea40c41228bd8935718c43198223179e2f24028903e92df05bcaae81cf0cee48343178177061e19bc4d583871796134c4b74bcba9b2148423c84f693570824317830f0cee19d41bc84d312de400414e496f8c6225a426d8bbd13564d224b4d42d282a288a49ccbb5022a2e640b78bb3114619bc49c9543024225bc4b482152ae925be317852509b625a410a88f2927304540b7862f024205045e584db1272389c396896f0c7e25ea4b7c62f11e60c2411783e512dd2f2e0908c0117962f0c4744c018c5e2f0c4af4bcb822a05bc09081410c76485c184822f178625641f28bca978719bc67f4bb39766228c3199461167218c43178bbd180254bc5e14c01977a18c4317852d180254be20585c8a8c32ed408a8b9909a605ba86cc387061d2ece5da8115173205bc3379542976354bc0334b99976a053c451866f173212f45d990d917de2fd40b58f13176215145fd92ef037a1b3c3778ecb032210245e550d9881e2eba5e5c62f0c66048449c895f09be2b825d9c6310c662f0c5dd804b207d2e6645186310c5e2e645e1840f0b912e66a308b992b162ed44518533176605ac5f78beb082e2eba5d9d58b0a662ed40a788a30c42135c5d98ff7175e2e745fd8bb101b203cc25080fb085a43625d9c40f2b1d2ebe318862f0b912e665da814f11462eccac48bcf178e05ac5d780fb25de1b3436a8fa90f062f2c7fb8b99007206740924bcb87de105c2768533179556265da814f114656341f7958917de05ac5d892ef0daa1e0c27685332b1f10345fd55898c625622ac6c6310092089c0fb82230cee19d47fb8f2305412ece3188bc3176656261118049044e07dc33b8675081e3eb47fb82a0a8c3228c33785250a8a5624a308bc31f962ecaa30c0f3176a053cac6909b1fee01e45e38b99005e05ac06c819d28c22ebaac4c66f0a8a14945da88a30c6218bc01f95892b1a3fdc2e4814f17de2e740b580d9033a51845d8558d976a053c45183ef082e13b45f7877b02d61b2c9778bb0ab1318c43178bc3082e17225dac62f2b12057c1898bb4ab1718c43198b33042a26daac4d5890c5e236aac4c633117e137c45384db118e228c25e85190cde26ac29f5587889603bcac2c4710945185e2f28616895b0e4400bc4ad002d560e5fa80572ae15606155823297f33f949704ae195c204844994bbd97822fe45de557f8f061bca5fcc52d0a662fe2abec453228126ae202840b17e925a6318862f135625a290fc549243d55ee07194deaaf319bc28f8542a71f17749c751578c76455a9a4c62f0c6618c4514821716864d245ad557780963f9aab8c6310c663f9a575c11f12a526ae3188633129a136c4ab48a3aae2228c57584df135555d609088e8935755cc31888c313552bae451862f13b5228e45185b10b6655cc5754af587ca555a575c62f1601228eab886310c5e228c26f8b78914718c431788a32ae62bd2451d571022a18c433b863309b6138c57584d32ae6228c49a81b71fee05ba575caeb2ae70f94ab94aeb8c6219bc2a18aeaaae718c43179556aae318c43199571168218bc31985b116a155c631989bc9f4303a47d0432384ba0c8aab7ceff2adb0f942e4556b842a41e293ec64124f9405e80b94a29ec30cc47b045878c8208bca1f85870e821c7a9e4c34d1dd20dbc12c93c8aad3141c7b7521189f64c1427b4617842e185a7a4c2691e91432600e90c8816301340584e4f842a185a70bc5ed0af131ae1ac863b0b563db4908901098b7385c6358c5a9c2f385c12282411c59385e70b824b1c9d559e0158023003a0d04a37553daa66092ca9e55658c6619eaa30c0fb037a5182945c38f083e4a2c1d740af808a02ba931d26309be507aaadc4cd290f01542654dc386b20c72664c055026910ee2418ffe86a7556c6e18cc88023001c07180690d521dbc3538693002211a499994870d724b7c1a9843d08763f5a7a5c28101b63d2aab1c71905c155862f5857eaabf042427c555d8cee06c2aadc19d19912b360ce81931989292e566835914954ace01b838f086a4acca72555984fe10d450854e581ae01a2953c641045e5392805cee9069a402a6e3d2a724a533662838784999b33340cc819319b13336666819d1b8d335666a8ca69a87007c03c4d39996e34e40ca8d469a6b34d40ca8d4299ab34bc0ca8d3c999333540c98cc89b8706646e15557aab2555c4ed5559aab227342d189d29a670d6469955598b5616c45b854438092510aaabcb790b4e2dfa37ac5b316f100ee01d82810dea4b6aaaac24519dd54ce01a9532aaa709440364dad806a019a619cc3302c6055c6d64da39b3e04d2618cc3102c6368a618cc5902b230c2aa8c24529b9553e0138134aa9b00c404a554b8d1233faaa4d3e30269551e0fd913eaa8b04040be554389a6150aaa0d1f304d954fe0fe858f046d54f682282deaa7706f481292c2aa7319242e45537855a3ed26ccc1bf1b3154d6906802caa67092c032552faa5e) (q (ReplayFast.packedGroup 6 0x577e0788c0501ea32d465187eb194e030c11b80d501e2301407a8cb5194600ac0ab81bd00b603141f683ef196e36b429986a51fe21bc4a9f92c32bbb32bcaedc36b11b157665ca8467290232e23f5c085056209043f5830108ce11a46568caf197232f4a9ec379265140ae0a68c9e8a2b328c65b816f0a66134c65c846703821452803c2a904f254f4803902aa09f119c82755d781e232ac20795b91976091c1268ca71f323292adccca300e632dc0ac8874a343468427a8cb2a34311fc0ec91b3196e035402e8465010e424437881590a6607ac1b591a0ab670ae4079840d08e656ccaeb85810b063c44adc8cbaab671bec37f8fdd0da23fbc1808101235e32bc045909b03a246cc65280d319520b04ad98caaabaf4a4c84d8ca4abab012c97355d3802608caaddc40d01e601e478fc049194a08fc65595bb193e32b40788ca3048632ec00f8fa3197a0ae478f8cb5221e57461808cae9e3f327c03e814f01ce3c7c2348cb32306191c60b8ca12b9f13d426b400d8ed21d94367800c9e3f119404380e7081e3c8403e80791962472c00f8fa3197a5734653805f057232b40b58cb7193e14cc1f881bd1e3d5736207859323460fb2ae5c0f101a5571e0df82ad0f2954fe04282b31fa90e5e1cb91a8a8b70a9c15482ab055e32a4653953f1979509e1bc8cac8403008c0fa8ca5130607f400e8079081e32ec10084090af655744c29069081a32d465b8ca30a66452c4e0498599523294655829b04f226124c1c20103fa32a410480c501e603c4655829b04f2260c2078409197615ecaae8985849a26124c1c1fd195209e465b8cb5194614cc0158b9507da52042c98541197609344c153ef882e01f2967c67d1db54a8e0718068a1fb03a424750c5a7de01e27cbcf9719493ffe204959c9feb02149674f8b995246846504f5d81ca328a59bc44728b51eae07281c1001d17fe23a8ffe8b6f328c146c1bd2b8d02ce0598583048e3f6c38187bd051a1744ae58cb2851b0d2c2c18247241a0aac86d85ff08d211bc65a8cb903b20a3400281f319520b1c87e8c0500d21a9c3498ff506cd0a3665c8583048e0aac11987030f5616dc1468c05081a32dc2668b36851b1c0c3d585b71f161fcc3a586fd0e320b8c1b887031f761eac34f85b72aa6058c8cc400f8b06091c14680850106003c6548ca1218a0cbc163827704e10a36155805f04524b1c7f181ed03e6329413b8ca9051a467c7ae832b284d1be62c186f92545572e65181bb0382572a820c4790b06091c8d98ca903e63f6c8628fbb04f21a7c65293af088e32c489b90411809572e65c84f5194156feadf8c9e8df3000400786f8ab93021c23286b4ab8f134c64f55c58602327aae1c24b1949570665181c12b7f134c65c55bd81be328a878d5bd1976090c65290f1195956f620795bb81e256d6ada807cab73007c79447bb857611a43dd55b7857611a41f684d30b0232e465b87bb8cfa07343028edb0f161eeaadac16b195956ce0f8827929ea40aaad8c4071f4556be1a3809d036d56b6097813e9a63138c2748b32956f2adc26d8aaa86a70d4c6984a8784a2092c7214a4b94960d345434a8395920d345414a4986aa0d6452449f986aa292a4f0d5ad13c20d644fc55ad86aa0d344f4548189a23e3a691c15f02b2348a6f9d4811139366e6f98c4902b6366a73bca4f1ced291e52783552826136c1ac8a46ab572ad455f84db15a9347e0ad816102c6347a559cab3024224aaad4d1cb1b11569ead38d8b086a32d2ad3c43f085e32ca859c0e32166122a37bc01f07d91b1e36386f6a417035c90555a5809a04f2ac4c42f09161744aaac7670eae107aa38c0550279122e217848aa5470ae412486b4a53b038c1ff848f209a019a8dac23d23f60a8a674c44b275d3156317830f17dd304e15a91b4981f303c71c8e5d0482320a607cc0f0492090c62a4c0f9c22093c6304c0d982633a46078247181933a6124825119d1304e68095551825383e965947099fb33f49518c4e8d3b1a741114d698486092462e4c5ba41a034a615d29d18b630ac1228d6898bf04440c74c5bab12091c60e4c5198b6317c7078c5118b6317c7078c52ab4703cca6b4ae38abe2b8aad0ca71069a2ad24cfc97d133d317e62d824d049e090c62f4c51848e3142acfc0f12b3b012c03c559b81e201f2accc01d00560f62acbc1211edd56562028576ab2714148a45569824255a2a67c5eb299d34e67768f6b1dd133466688d38a99f0f2ca674dc79b8e4caaac8c7b30d0e0c343e8558f8ce64802ac5c089011a19c433982a2ab1309241288d5c9e0b17bc7825583832e511a9e6c503279936a66f781571b51383e1248251049e383a065c5eb01960f04a6755758332334aaaecca50abe32c2aa1c19503d154be1aa8c7aaa4f0234045942ca8c30234045833f066d50b619e8336a2d317ac8b4536d8b6208549b69010a83f460c885845ca82b00ac01482f6a7ab17ac2bb53558796133a9a4c6630bbe14243c252638bba4f5290bd217121e13fc48652178a06141c53450d3805240c627d952709ed40b6554850312413fa6a0f92609c9f16bc9314c0192a613fc4af4bf38b62393a5f0c50309fe25325ecc12f232d2f2e19f8bcb04d251ba5e5c02d031a51a25e4c5ef05ca5364102842508b92f0e2808509121d2eee2f683d126a92ed615180ed0159) (ReplayFast.packedGroup 6 0x417e234846d196a417c65956118f7623b64768066ac1711a415d8fd4ac13017c65480850d3e1e54b01ccaf2b770724ae08c9ea9f30914a7c55b58ed21f82ad9c3ef0a661eec248952b885a4eba98bc7bb090a32ccad384650911468624081dd05864682801c481194607741808caf059e400c65591a1a41a572a801c05f010e070423385330f760aac05e4fad8586400a7cdc23f048e32947e58cba9a87328c4c2c0df02c6019a130c2b504c120c698f8ca68bff17fc00f898519763ca4146c01f1f5a32aca2d8ca301ca0e646598087072632c465a845b2b4e119465b853307e212244188765051a1e524c2c5ff07320e4c658898508b6569c65a83f315b926162ff80f31a8517fe23f8ca3297e134c65b8c9f0bfe329c2cd8593197a32ec90690491f36261465a4f9b88d23e6a824c1dd054e0abca954985997648340ee80f31e26426c8569069291a55744c24f9b837a01743dd853307fa003424745ff88fe134c64f94bf194607745ca85ff196a4c5c3dd90491976163479f8cbd0572305c18091a1194232bc78f832d1f3601e2824d3170bfe32d423f8ca303ba483482491a1054e0aaca95d5cb19554686a5f858109a6327c0de8301195e1eec7fa8c171952468465053178bfe32d42698c9f297e07745ca846908ca32f46598fa30b32023c1808caf21ca0b3c9948369195a0deca3387b300de0c4a824c243048e32947918caa8bff134c64f8f1d197a17fcae84f1d9946327c0de95bb2b65077678e8c0503ba0fbc8248cb5018232dcace83f119613c760ee9049196a23b61ff8cb683bb3c746539049196a07742339609197107768248cb50372328c0ee8caf03aa07440ec8c9f235e32e44768fef0daa478e3b787e083bb412465a87bb23c6328c78e8ca700be06e415b90910de2584464f81d7197214bc98b81dd03d54c5e06080cd06d60db41778caa83bb32dc0eb81dd1971478e78e9617194d1eee0738ca283bb07743dd8cbca0933c7465380c1209230148f18cbb262e090c652952b21354c5e98b952ba09210346025317a09230140608079003e006c84d91e319763c4caae80c72a5645a44e651e3a09230146518f1d194e2e5497e8cab055603948f152fd882e033c06080cd05da44142538efb2a55478e8248c05082e03048f192eb829e01f28f1d049180a105c78e8ca72c1632e498b96172092301420b8f1d194e017c0dc90910da24bac8f18c9ea5d70304ada51e39e3a329c8f191af03a257428f1c1b91fdd4126b018caf03aa07446518c9f235e4124897c6d1028d41268978cbb2c0632bc0ec8cb923c6075464f81d1235e328c06f92eb262e32840418f1d194e017c0dc86a52092329497e9090a62f11bc2358cbd2c3232ca97ecf1d194e033415882ab25f94bae1f78411196200dc98b92eaac330e647d15603ac22327c0eb96031971584678e96058602329a97ecca919560a2488a512fab7a4a5c89751e383aa471a897d12f1966021cb028cb71e3a329c124960b1972100c036869f1fe21b2c8f192fd195d44be78e8ca7049258140dc961107de101465880372c2a32f4b0c82ab19560f948975619a52e3c74653805f03723f0cb0bc0831942073c0e89606ac2b092415c86f8ac230e6478e8ca70492582c06780cd172a460c7a185812c2232c401b83fb00d21a7c7dd8fdb195213e40c59613a3e609d2b08c0cf0182583ab02cf1d194e092406780c12c1632e42358cb32c0a0fbc1fd8cb12c1f111c2515605816a581434f960da52e01b2b05cf1d194e58260eb81d92c0f571465756058d963c746539605195e580c65c81d72b8958160ea81d11946327c8d78146ac073c74653850d2b8a073c27c55f5880257d297ec1b903aa074497e8c9eac030abc17155ff81c254caafec593046d57ee64f95f991da328aafac4670d714bf68d78fee9e3b033411a95f5047523b60ac8cb683bb0304066814f252e301403a801d03ba23ae11a8ca683bb32dc94b8c051946056464f81cf1942020c0d7814f018201d40248ca5009606e415b81ef2bf232ecaae82431e3a08a40ee88eb291a23b278ed297180a053c0608cb71946056464f81cf1942017c041807d07de14b40dc80cf0b02103465a92fd1e3a32aa3ddc0c103ae32e465181d5195e57e465d8163180a053c066807d00ea00742068cb50f7616042c18237194d57e60b18c05029e103c03e5297996e058c65150db8b2632ea820d517010a32a214fc28905d902ce90680d323660a9c16582c11952329c655808503e60a7c11980e1252e1c0c05987bd0802436c65a85d1208232caafbc2b90492118c23f847308f2181465c8cb51966100407195c90a22123aafacb952be716747c747eb856a32f41548cab0b361faaaf8d517195157be8098ca4abdb1194af5c38f083d57a62068d431e2157961f783fb07da0e4c658429fa41a160c14f8cbcab6f32f423480e90b020a9c06883e52b6e327c02e81c90602329c1628ca923de1e3430086050ba219f465995e5197156de1f495b6abcb0fa4af184d30a32327ca4b84f5194257a46558cb7010a0a9c061842d2bca3c9c65a55e9857e0b04af3d5d1194d57960e1805d01d2415c24684e7182d578e65e80c308d211bc65a8cb907ca146479355e18552577e13c82e0abb307c4158824104651fae0788c05194603d465a80c30fd6329caef95d9046d))))) (q (q (q (ReplayFast.packedGroup 6 0x32dc1fe8159001a43f2146cf1d196a470c64f8aed197a103c2c68fa3230600ac1468cb31de232e46539003196d2bb62f991c3193e2bb46538f1f010a020c6548ca1060240046574f1f881e470c64f8f1f197258a465b4f1f9e3a32d43dd84692386327c02e8f1f1956516c65181bd0d7e1e3c297851295db3c7465a859315da08e278fd125196203c46518f1d196a103c03c92eb003e32dc29983f10bfe57342a08f1e9e3b16843868cbd2386105c07992eb00f2007cae68f1c9e3f26a478f8ca6a38732b47fdc0b503ba3fea8d7ccab1eba120423c8cbd196608dc0fa81fd194a32a412691c2a1f32bb4afe50b3972a520411c50ad87f232da7cdc0351a852e5e1228f5d016a07747f8806d0d1b053c0a691c6828b3d742474011996200dc1ff8485048a01848598cb3002210648c140118d521a9c349824505563d740ee84792306440c65890f91972134c64f95c5195e0b8c1b58367006e1a7c35083ff048a0aac7ae805b172e0b1c1678ca9197a02142348795002205143464f2987f232c423991029e3b3c74653470d8e1a163465d470d9e5211dc3864f29996e32ec8568cab1f363ca46028ca31eba11dc0b191af00da1a9c349931708ee077462d5317859e5892794cf29082e007c7d14f9b88ee077498b8ca7048a3e6c6025317859a163c93651af87f232c42c69102a21f0e4cad850ad997611dc5ca80f50586102c2518cad01ea44141bf85ef05d9304e0ee90ad19521a9c349869f0eaa016c90680d320d20b341658cab197a32bc7ae825108da4514b008357182542360e091e6a07748340ee8493275d4026296836d03d53eb607a8fac9f7f48346518c052012329c7df8b950b36520411b50099f7e07741808caf06d20c6480491af194202ec81d8146a013118c0ee80d3172a0cb42cc92829f7f0b3416795e69f5f0dac9944f838222587a05ad627193e4204b138c9f1f7e329c6568301195e3e0c60280b51f5e1604b0e81dd211a4024655837906cd4026b138c9f1f0630147d785812c3a03e47ae82451946055c80494dca11b0b041638cab19523d741228ff49f7f3e0c60280b51f5e589c64f805d004e164c80e9517046a32ec6558ca905963d741288caf03923efc8f7834d0d2654827c1cfaf07ca3e0cb138029003617fc03c80c51e86135a05ad627193e423465795f9016942367d79627193e009c1808ca70b36578c11a40b5816a30142318faf2c4e327c01081dd211a034c16795e2a11b575c07985ff196a119c65c4f83ac4e57ea05ad6271f06471c05a4f8388c63ebcb138c9f0042009c0ee8f830186423465d8251049232ac8348ca6a11b164c2c68ca7197a0c041228469195e32ac8878cb49f07077411a8ca70492091465d8cab0b1a417c65e40b59f0602d405d8faf0b02589c64f961d01f201b47f786d129ba329c2c996229f0702ecb138c9f01f23e0a821ccaf236632a27d7d627193e03e4014962b07da423465a840d180a471c98b80bb016a3fbc7d79042a62f00a4b1583ed211a32d42068c05080a32c401b9627238e102c65d83ef193e03e401081dd262e32e40e58fef29ee1b4406a80e10d4a034c655806b057e09246535317a11a32d4b159627193e00840ee93171956422c07a8caf20d2581298bc0292c560fb48468cb5081a3014b138c9f1eba4204a7b508dac4e327c84080292c56589c98b8c05238e1eec1f683ef193e03e47f794f70da211a43528cbd211a537c0368ca719620924ad88cbaa62f00a4b158cb707da0fbcb138c9f01f21024afc8ca3196206f42998fef0daa1dbc98b54f7805258ac1f683ef2c4e327cb0e80f92c5a3fbc34786d1000253dab16d627238d58aeb138c9f2c3a03e4231847f08f211cc65c8cb3196a072c04387bb2bf61a3ab14c5ff02b2328a821c40b080a471c65d904319614236013846921194c5ead99316a10306f46514fbf9f7e32acb149081194d42367788cbc9f7f3efc6508111172a58a4653961f211958a6b1395c49f7f03e4b138c9f03923efc0bf508d804e08e27dfd627193e0724042805d2c3a00a436e8fbf1fe21b3c84884630602329c84682cd197a11a465a962907da3c5c788840b1962301489b8cbaac530b34af1508dac4e327c07c802703ba08dc2cd8cbd08d232d48468ca3028e3012b13c10d09a613e2b12c7df195d588e65d9615880632da35ac6b50d7258542c080371976440c65856218fbe328aaded5bd1809443e8878cac8a2f145c65c426f84ea4a54137561f8b2e1674316508d804203cc846561dac3a0a9c0138234ac3b0a9c65382b9197a183c65382b92c37120465e50f987de14ac233876f21f941368c18c0507fe14ac23387bb209a32ac87c8cbb080e32c4a6f88ff23f71a7c3c38512a1f31eec87c8dad00da329412491fb194d43e623387bb21f1413623c8c0507fe14ac23387bb2c3632c48818cbb2aa6413487e561bac36301247fc1cb038e073464f8ca1195e586c0a788feac3700dcb0cc52b08ce4a72b0bc05b0a56119c3dd80bc95db2e54a408cb9196e32f40fe8ca9056a021423487bb0056007457683ed29f6103c6588c0500b63e3c26a8c9f238e072c7cf94deaaab11a42428cb32b4e4c5c2e8838f2aa92bb665e8ca9018a11e41f08cb30ba22bb403c8c0495db14ac1ff912115d957de0e0904e8e07160c15c824904661c0c3b787bd2bed) (ReplayFast.packedGroup 6 0x32a404287bb001a301402d82c3058232f465796032c150a462c68cbd0ba2203a12fc29f195508ce65581dd001e32ec23982bf194e08cc83a8ca903e6102c253870d197a4cc405b82ef05d654041608277195e0a4437d86ff1fba1e2c130825f1966328465e84f50a2d0a46175800d180a57646528291195a4e2c18742bf857e164c9364233801e32ec239840b172a1eac3868cbd03ba41d465482b5266210b405b81f305da0b041198caf089211446598cb108da17441c7841f0eb61c3c3c6826506b2181a3d5c4a31df6129a208c4112c1d16dea8b9013054508ce5ca837f195902de2c0800f197608cc05b91830b6e32d49988f1722520baa2dbc233268a003c65d8233210a32f42c080b7230632cc0068c0519520a34658910301a20bba146c5d1090a11b401b83f52b4e4a2c2ad85c2816f0fbc05b8ca7001e32ec1199085197a0ae40ee840b080e32d4658828d20ea16dc6548cb9010a1c0a2dbc1dd20ea32a40068c05006e32d43dd8cb7016e329c23485b7011e034c26982c1238e582403345b7996a55542998ca2851b11fc23c8cb91966021c3814233816e329c2c0800f19760034602823321de0bb465e80d1054e0b0415e8ca9220632c401b828d0b860fb48c1838d196616dc65a93310bd6117a2dbc46d001a30143dd83f52b110a360078cbb001a30141f7840b196a32dc3dd84692c12350a119c0b7194e003c65d800d180a016c0ee82e5051a32d43dd8233080e32c401b85b71952021415881f30e0632e423f80d30116023c6508cb309a611941c78fb9193d1c0e2038cb1196e003460288ff2c2d16de0ee83e120e908ce1728581016e329c0ee823308fe586c65c9427195e19f411789dc846708cc069428d8b0232ec0ee8473211e102c119c02507d902de2c0931e801f02dc2c08831016e48340ee8583001e32f205bc00d180a02dc124824f2bde329a05bc0b7197a003460281dd051a329c1199075195256f47ed8fbb0d3e5834006961518090a36146920d03ba0fac834428d906202dc65e800d03ba08cc83a8ca92b7a3f6c7dd869f001a3014af2800d2c1a3012119c2b9241a003460281dd01a208cc847847f08f232d465c8cb30802572438181c7039a07cc6508caf19520cbc8ea81ef194908ce00695bc816f48340ee800f858641f2006c00f197a16dc05b800d194a08cc6538983293508ce1468cbb001e32f48d08cab0b6e0034652824d194608cc3b686930fbe32bc7ae82ab2bb60b8a006c0b7051a32ec0078cbd234232ac2db80f3196a030c7ae8ca3009247b4653805f0556091c119876d0d261f7c5768caf193e06f4aeb918300f632cc0a78465001908ce05b828d1976003c65e91a1195616dc0798cb51eba120465187ab07da0fbcadc87e12b7d02de1468cbb001e32f48d08cab0b6e03cc65a8f5d241a02d42c0859b194e0aac12380b70e321c7437e876f046607b40f78ca500922b6e01687ab87260e646588cb307e6122a05bc00f197a4684655828d1976166c65382470b6e03cc65a8ca315da327c65b8533016d1d5602490348b6f003c65e91a1195612041468cbb241a328c0ee80d3054e0b3416482cf194e32a4657824703e616dc2c082330dfa1c643ef45b79946003c65e82cf195e06fc1648ca9010a4684655828d19760b34653824700be0a9c7ae85b7196a1f7c38a879508ce0c04adf400f851a32ec90680b5001e16042c18ca7047a32a42db8cb50f7611a43aa8ca5009207d48f6802d01860e341c983990bfe32c465983ef2b111d561468cbb001e160c65385810eaa030c4c182368eab0a3465d800f0b0216dc65a84690f76160c653823d19520ad49068ca303ba17fc1f78409196232dc299848f2aaa1db423c869320d232ac12695de8bff01e48d186f68b6f03ccaf4439b9956329414fc2bd053d0806176827704c1003e1468cbb001e03142398479196a32cc1008cab07360f8c791959d1962116c8e5948d2aba0fcc56d439b801e11cc65a8ca308fe32e4297854116c1080600784791966021c651847f197207042398cb50a5e1eec23180c5055e08044e9881107c61234ace91ca84030b4c06280d1051a32ec123824d194e32948d783e32135003e1468cbb241a02d400782011956091c1268ca7194a01240fa802d07260e6ca8e4201801e48340ee80f12b9641a41608ca721e2581a007d20d03ba003c6538201195603c48344201801e329c1008ca30b6e32e47e08caf037e0db42ff8cb508d21d522ffc0f3081a01f40a785fe8eab32d440988111f4116de9069049194616dc7e08cae8b6f11bc33e87df0c0a1d5438a400fa41a4124651800f197207042db8caf0f5632ac7ae8f1d0fbd1eae0078cb90b6e32bc33e8ca3038211bc906904903ba03c483a8ca91fb63fd437f87bb0f1632d4206905b094d16de237828d1976483465181dd0f5632ac16095ca801f16dc1468cbb241a41246518ef119563d7478e87df15da32bc64f800f08d232d465b840d2c513c7602f920d016a1c6438a86fd228a08cc9498cb303da32941cc804900593bc690681dd2b960b046578301195a3fec64f4aed994602d43ef8caf195a05ac7fe40b7816e328c0de82ab00be0a3465d8f5d241a0ff48278cb92c5256e4576846908ca32f465990e52b6632bca92876c95db0aac02f9032816f328c0de82ab00be3d741468cbb016e)) (q (ReplayFast.packedGroup 6 0x7ce0028cb50286003c0348ca70556003460282451eba02d40ee81f3195202341008cb1006e0fd405b86b90d3e1a9c04387870d2632cc23c91b301a632bc1648301197a327c999814d06aa1452100c1f3195202340028cb50286003c0348ca7055600346028f5d00b607741c982011faa021c65984792366034c65782c9197a56dc0438cb308f201a46539103109e160c65d420183e632a40468005196a003c0ee820104520fb48d980d3195e0b24adb4229801a301402d800f1eba01a465382ab08f232cc122847f1972479c38a82e306d603440ee822906ce32ba114c00f00d2329c1558f5d001a301402d814308f232cc04386bf0f1e11fc65c8005196a120465e867d1db632da0f9c005196a050c0078069194e0aac0068c05048a3d7402d81dd010a07cc7fa91ef1faa1604387878d1fe202dc65883930402460c94483ed196632f406885d11f420994301836b069e42dc6574201801a30140078069194e0fbc5cb40b7806e0fd495140058286003c0348ca70556003460282451eba016c0ee8473000a1c3490680d3059232a404280b71faa3fd47f88581226e3c5c65840b7800a11cc0ee920d01a60b3cb014005801a30140078069194e09147ae80050452160478b8cb1006e08043ac8ff1016e0192100c23308e608a42c083ed071a08046598cbd03ba0014b0191b3195217440a1907b083d08a61008cb3197a11cc0ee8233000a580c8d98ca90ba201a46538143001e003460282451fb61bec3ab84a3085a1082002c2011966021c2398143001e01a465382ab001a30141228f5d03ba08a47fa8005208508a60078069194e0aac7ae82011966021c0068c05028632f423982450d6a097c65d85811e5232da002c143001e01a465382ab001a30141228f5d00b602d40ee8229000a0c047e19061193d097e1008cb3197a11cc0a1800f00d2329c155800d180a09147ae805b03ba160c0598caf2c061af48a283550e2a5802119c2011966021c65e84730286003c0348ca70556003460282451eba07741f7840b172e1ad465d87190f72160c05996010c0a0d5c6574201997a050c0078069194e0aac0068c05048a3d741008caf0466460c1f7840b1976571437c84d3039a32e2119c3e500d2077438d800f05a632f410082d10732023c23980b5172a3d0c8f9802d005e08046578143001e3d740348ca705560c0464f84d3197219f40e6800d180a091402d8233102e3f0a119c0b503ba4182100c47302860034602800f00d2329c12281dd236602cc6548cbb0816460c2c084111fb632c47dd80370d3e42b4a7c4143801e01a4653800d180a09147ae81dd08c6050cae291c7195e46cc6548201196a08cc12f8cbd1e2e11b46588cb3006e460c032840b0d3e32ec7dd85831fb508061008cb900d2329c0a195c5195e11a42328cbd1966023c872425f83ba08cc65e846d1966578c38d4233840232e40348ca702865714657920d21c908060348ca70286571465781dd08ce11bc2358cb5197a32cc167871a828702d40ee814d01760034602800f00d2329c7ae814f09a632dc65c846708de32d465e870d241a100c83f8b97195e1bbc8048ca2816f02d40ee814f028640aa034c069040232d405b82c519520b3465e80d1001a301411994fb0b2632c48c1828d196508ce034800f040232d40068c051976094420089ac80d302dc1668cbd001e080465a8469058a32a404282cb195e0a9c0648f5d001a30141f78069194a07d412f823319760a7c65c83e521650a7e0068c0500b602d40e695f50f2a00bc3b28ada84bf0034602800f016e0a9c1628ca9040232d40428251197608ce2c98703216632e2100c0b7001e00346028201046609442058cba84670b2c657800d180a102c2028cbb196244dc35386932c4101a601a824b00d21a9c34995e0840302dc1628ca9059a32f40078f5d001a30141008cbb04a208cc6528fd92bc2174438c8cb31fe22cdc89b8cb08467003c1008cbb001a301412880b503ea08cca828cb107f626b2119c1f5001e003460280b7054e034406480b51966304c89b8cb100ae0e4c0164201816e0b1465482cd197a003c2c991831966174498c8ca905a600346028ca50536092c13c8986816f02dc65a81dd08e6316a05bc00f05a6077405b8cbb241a034c8d7800d180a32ec200800f04a20f8c4d640b78b2643e42c981dd090249b2007ccab001e32ec05b8ca70b264c7a05bc233196a32ac0ee829f016e11a42328cbd19660b0c04780d2816f0a7c65581dd016e32f41618c5a816f32ac12f8ca9056208cc65a87bb001a301402d82bf010a1afc3c7829f03ba02dc659808f01a60b046578301193e134c65b92cf197102de65580b704be32a41588233196a1eec0068c0500b60afc042900f0e1e1afc3de81f304021744160860704ca0d6465742bf995a32ac8749602853f097c65481f3056200346028233196a1eec655805b01a2118c23f8479090232e46598cbd04020a46ae081cb193d0806042900f0e1e080212fc00d180a097c120839a84bf08cc65a87bb195602dc0ee829120ea097c231847f08f212046528cb9196632f40f7808725260ae438082bf04510a461198cb50f7632ac05b800f19760034602805b03ba32a404282b11fb61bf4380829f0522034c231847f201e32e415fd5c124f6327a148cca9011e20341488cb2853f) (q (ReplayFast.packedGroup 6 0x3f414648eb8cc21e143ee93350e8a14b41b848b589962872293d2c90a4e14a4939428d863a532414691a4915b00f41d6951f012d22ae10b8e26906f0d3c99a916723321f5429487ea906319842668115233614c47b7480f89d2459a406c34f0c6e1f7c7ba91990fe614c43f5c74b29711ee65ba87ed0fe61c8439b874b0f720bea3efc50d0a5213e40bc84c28f7718fc33087850cda3dbc39687450e7e45dc3dcd4b924ee53223d5c4ff27b91e1e3d9830e8ef7384471883011b411d6ea278ae7074a2c323acc1bd03d11d560af8eca8e33057c85f471582ba532a387c3c12ac102ce23680b28e1b024413d8cf08e07009c015948922d20f62380c28104f6387a37fc43f086a3b1237ec68924d11be614487548d870d341ac8a9c8d7b0fe435cccbf1fe6261235ac15f1d963eac85f46a381fa1b0a346c1b3009a06c233ec51d08e61502303c04d0159181610a83e305fd180e26d914e8acb15943018c4704823782301c24b047e31122b2cddd188609146ed4561807a03640ca91bb02f9145e024807a8a2b14547398e450482327228acd6918da093c70c444987561582208c34703610f8e91b8564877f00a400f81348737047c08d895083bb07746808ce504f233e21cbc49708c10e2645588ad09b622d21abc689240d0b462f784a2859f30cc6cd42c58a0e04849154283850642a417c42bf877e133a158c5ed0af90a7e7b987b6852339bc1808dbc851b0e240be4265820242ea12fc25d1b8508ce60085070a062cea116c5ef030908a62f78a9a84030d141c341dd83ba39ec13f8e2c83bb0a0413d8e22828b112c8c0801f276902d6073910081670e3c8de400f8bde1182006c0ed05164762002c00d194e003c64f80b3000a02d48098ca50fd657c205ac0b519550036656800f001a02cc15b8caf055632ac1bc814382de0c3205ac0b3055232a41578cbd05563be465340b3816608a4655800d180a091405a8ca6816702cc0068229000a03dc0a28cb31946003c64f80c3180a077465381430d3e1b2c7dd903b23061604ae98146828b003c64f800d08da11ac0a2414399460774653800f193e003460281570452001407b8cab01aa01940a1800319623c5c2c0912f2aa1077600280c31f2e003c64f800d180a055c1148cab000a035406181dd2a661a7c35387090d2608b465490a5040232ba116c6a70d2608a4655800501aa3be465e96010fbe577205ac229195602cc0068c05016a570a114c0b3001e327c00280c303ba03d482f8cb5197a119c1148cb9194e32b4a9e95d08453119c2348cb9197a166c8594145997a3efc65c40b583ea0014061800d180a08dc05a8cab04a24a1c65d40b5800a030c0ee905f0b3632f2059c0b3028a329c05a800501860034602823b1f32329412790da816b003c64f800d180a08a40078c9f210202d2100c1f1200d02d60598145194e02d400280d5001a301402d82011f8502d600280b5010a020c6548ca103fa477cad7919e8453055c6514145801e003460291c7028a001406a822d195608a41b586a3028a001406a800d180a019412f8001046508a6059800f193e08a4840823284bf003c8408c9e846708b4655800f193e003496a8c04845b05140598cad06f208a40078c9f000a328c0de80d5001a301402d92d2828b02cc0078c9f000a03540068c0500b609146558cad01ea0de465a8ca302ae06f411487950d3e0514001868e845302140418f8a828b001406a800d11da3012059c00f193e32bcb0280b3195632bc0068c052026329401a8005001e327c651815701ea32d40e480d500b6545c654953f1fe25842059c00d180a02cc1258245028a32940fa8ca68167003c64f8caf2c0a003460280b3040300d465281f5000a07ce06182348167003c64f8caf03920034602805b000a035405980b503ba1a347e14143801a301401b8142828b0014061800d180a09144754143800a03540068c05016a077434680648167003c64f8caf20825812008c1f5072d003e0068c051946003c0b18cb6801f003c0088ca7263e191c0594011800a003c65184d31972070407a8cb508ce32dc299800d180a0ffc986801101aa016c0a181f307ca26a441b814483e7270c4278145845a1e520a1c005001e328c07a8cb5196e134c65c801101aa0034602805b0b0241346598231211902ce00280c3172a49fa008ccb7000a0034602800f0022329c34f80f5196a0ffc7cd95ee80231dec34f8005001e328c07a8cb501aa003460280110492090465d8ca5196e0ffc0b18533130a537c276802f196212bc034c573207d0046002800f194603d465a80d5001a301465b83ff02c601b2007ccb71956003c65382ab001a3014122800501aa01a41ff8403196a32ec0088ca31e521bc40b1858129b901a60068c051956003c6538b970dde00462698cb9196e32ac0068c05000a03546518163038214b40f5836b06da2364657400f800a030c5ca84d524fd00160f9800508fe0a4465c4005800a32d40068c05001e01a465382451eba07741008caf236632a400885811fb63eec34f8cb7252e431a008c201195e07cc0028cb502860034602800f00d2329c1228f5d03ba051464f81c30396328465c808b21ca32dc8e38cbd07fe02cc0368cbb220600420a2c005196a050c0348ca7001e003460284d3196e32e41ff852b172e1da40a24201ab76) (ReplayFast.packedGroup 6 0xcfc1a386790da60d344a4850d0f7214641e68b6c8f730d343dc932a879b19e419f83470da60d344a4850d056e09dc1e68b5312f21c8e0f181210e45252627c84f702f244ac3e084d71e5e08241cc84791e86251e2be84070af114fe7d591210a3214fc24b853a8da70adc1468347067e0d0c33982770da51f96588894914ce04841a682fb0e3e1c847f5874529de0dc40bc81e31c422c6a369c6d30f0f2e142ee8b7a8da72a5c1e6850d09f213dc0bc912b09ae191c322839908f20fb43698da126c22c7a369c5dd0da61c7c3e582f90aba40445c146d39fd6532454443cda6561fb43f787f30e421cbc3a582f906aa52f495583711eb20bec97780e5047e0aac7e986d2856f0d1c19f83430cee19cc15b87870e663eac4a38645099613343d983cd022a484467f853b0fca1134286810b2a8e33dc17d91f30e3e0a6c77982d314924cac54bcac514cb17745674a4996da25e49b48ad292b7233c2ee88d6928f0d0c187878706860cfc1a382b70ce625041b08fab0e6613342658cff0a764e8c08a844d260a251c48885dd12b62924532863b09ca48fa532ca4f170d29265b489c526da2d9a4adca9706aa2bfa4a3ce9d1d36340c6ea8def0a6606544ab85dd12b5250690884cc8f0f292426681150ce633fc4a387b3056e0a341a3833f06861e1c4a08a671216290c9f88a5e92830a341a3834314ca2a8c4a08b232336078c5894a6585f61ca43ea828d0bba4ecc1f28b2494930adc1a3833f283a48448189523099d251e19f8347056e132c26687eba422101ca0e4787928e29945538b1914922cc215bc347067e3d6c26583bd07961e1a159c2b70566391a3c3c4cd0fd64842146c28d0f0e1332801c35515753e46463889b03c6219a541cb6b267a25da3c3c33f068e48443c3828d085a3d6c26583bd0fd7525c29dc4f922561f9a21ecf5b099613343d98f9107a20ef490890f70b7252fc3f3428d9c4e0d0c19f83470bbe1e1c1468a89200619cc8c4842d093e14ec21e8b3915de2a0c4ae453b95622a645418928887b14ec21e83611d8e0d3c4bc8a83160510f621e8487058a24da29dc66b12a245f40f1853b0f2e1fac5a950038ce6389c5a6918920062a6449b8aef0242078c8cd8b02a007191432c85b909b225740908abb05f61c8439689c716da4e845b0428d867e19cc801828d14da2a3426d8cff14f10a3680187870bbe0d1c1a18673051a25dc5a88ad102422e248cd81e319fe2daa146c347068619cc80384db20260a342a1937aa027143428c8abb12ba2db409094f1186d0a361a3833f068619cc33c84f907ca05e48958f2f09ae18d414689791702277409085ab1f910a361468543138d0a36809901120ee41e43e687cb0faa048439b8ef30e960a3449450138b4216ac2bc8acb201f08249a6500796a6401c4de83e52011401e3398ae709ca33fc59c428da9920a340c994b8851b0d3ca649029186e071c1465003a006177c1a39006a01331ac5a45007969a4d744b95003885a49727fdc34f23313fd6492812115553fce4b38b4127862de2541c3a3058929260f1919a92d730dc5a293d912d524465248a828f0f0d0c1a385e30f0e244428c8fe192ce2b145bd8b4116b23f6e0f18121278136864b38a7f158a2dec5a08b5929920484a79873c92231e1c2f18347067e13e48958f2f2a1230041a3833f068619cc0bc85431222259c5628b5916f6078c2614a6ba256135a3c3c673067e0d1c2668cff085a4844a0e84cb0f0e1434535478786860cfc1a3867309f2557c8958da1080e10243c381749fb305e48b64a6b8bc60d1c1a184cd022a29ac5ac8967099a04541a18ac5067e078c8cd8a7e94d7178c3358ac912d62d740f182fb0e4e1b9c3c981a7088214e2488ca6b14e6244470f8a809f7f04a4098802c9ecf3b247b34da9837636a238ac1bb0e291af601b86bc9f7318cc9d34fab884e434a7d0c5b12ad53e6e07095529c5b009c7164f97868a4d8a7c5c50722a93e1e12291e49ef710bcaf64f7581ea11da7b9c0f121890ba607a82e89edb02248374f5d81ae54b27a9c16720293d2e01894e49e7b11c48c24f2988fa414a711c0251c453c7e077957c9e3b19849e54ef98cc23d4a135c2f304d53bc607d8fe09db717749884ed1811e4d42762c5e31da139ee31c92f89c5b006c79e4e278ce633fa626c1551899388e00c946c8f3b17743ce4e1f8a0e4f4a34bc69725d90a6620282989c33014c7c34da981b2550a6d0c135290e04e26cdc16d2b4535a613d954c9a873bfc1f64d0180a20e5422683d699f311c4b07437d83a246ca1bbc37706f90b26164914c99cb0f0422c4cbd859608ea65dc72f06091fc63f885369973541c3ed4cb78c823db265ac1e31b8d32ce09883c7099d0d5e344834523260d5a658c3b5099532be08a9438995b153c8b84cab8bde4562654c54924f9329e2de8f2c994b530411e83329947048428381a0994349ac1cf93b3288a1f3264fcb7f0bea2e0a636cda918f5311e2f584270776117a23bc477094d30ce11f8f4a8fd307040df87e898272ad4090892c980b148ca564c018c5e4d1a385c0850e152e5e28c9121166e15025cad41522212c761158f5882af378c6d2815718c12bb6723831b1ca12b6e26684cb153b015458e4a9b9ef60c124e1c98117e628624c1c63b203523fe10a8f0891db19943e3428da992)))) (q (q (ReplayFast.packedGroup 6 0x252c1b99513099a0454298861512c2246c43589f7869a3e0230ac61514fa0bec3908745069a0dc230ac5030c2a13a49c088928a6324b455f889d0a0613a430a437386860cfc1a3828d087a1fc427d8775129619dc26681290262132c08a8cf723e607ec1b9892d157e2944281938086e70d1c19f837312c2246c33282fb069a18ec7b78721247e14c48d549c98cca0d347eb4373867e0dcc53e866505f60d347b7871f0e423fac3a2831f032e0dc21b9c3430a06078c8b781a701220a6c1698373061e2eda4a5c97b16de2a4449fc5030fbb1994a5747758fe213e4286843d06860cfc1a3828d0eea1f7449f894b1322143465a49918f7224624a5c50d0f7229ea4a4c63f0d0524fe55e8661127b24ac49cc503295d1f761a1833f068e10f452447758cc20d0c1a3828d0cf21f7449e8aaf0d2a3d943ba89392696168455889290242132417e839f0412157c2bf8ac492730d0c3ee893d1272136c558493d864a24e43ee8343068e5164272893d123b140ca038733123924f6330828d1edd24e61a18abb0fbb0cfc1a387dd1272140c28084ff101a2434485873312121394a0549398fba1fc427c850d068e24e461b834f13ee3fec3f687f30e421d2c17d8371022a12ec0c984cd129524e619f8a788fbb1fc427c828d0a1a0d543ee47f1867e0d1c146817912721434982893d129226443f8893f266a133453684db14f11fc6146893d06860cfc1a3894902f224e4286930513221fc4491933509b6133449047f186860cfc146843d068e24e4982893d129205e42868991139219843c287ed256e18dc2669149152a136c1f287f093931984ab48a6693230d0c19f83471392140c283899114cf1334554499193ee26424e4c9c9121e248c4fbcc37204e53224e4c9c9099a2aba4e4c80d1323133490b4949867e0d1c49c9305129226444b084ff099a25524c8c5030a0e133459e4949868e0cfc49c9305087a252453e84cd053d252649e833f068e24e4982843d06860a343328949099a56ac8e4496b8abe25aa4a4c665051a1f6c7f5817929dd24f61a3833f12724c140bc843d06860a3449e897b16de2b5454881e30a0619943da86e7099a328c5aa493d867e0d1c49c930502f210f41a1828d04ee24f249fc6610fb63faca64493d899a198411986950fb61ed47b28feb0dce24f453d89f712325104537493da9922acc17d4939868e0cfc535491f92f62a445aa88f58cca55a2400c0d901311f7e3ef87ba8fd7140c31d864f0f9a1cdc3f5891b29de24b23f5c5030f7e502c483453f8a7e1efca778ad48a7f2a444fb9403123110f61a3833f087a1914710851914d510f61a1833f068e0a3429f87eb0ce610f440088f514e20d1c19f8673087a485c14686610cda1d2c1a18a45280629a247ac7eb149a19cc21e87eb1002485cab4812122de19845338a7d05f6078c9a187272762069c0bc8793087e238692684f89003485c48d89071002243c33087db1de61cac9958f0906aa3d64470850f0a223c2c7eb822f281d1fae33986790cca10f447a891f0fd63c243ed866d1ede1cac7f5874b127255a44c88ab092731fac49e8939127e25844749029047e3d6249fc4d90f7624ea49cc91d09b2248a48fc665087a247a3f5c93f279e24f221ec4cb099a1ecc21e87ea91eb199447a891fa312247cab493cf1e121f6c3368f6f1fd61d2c4c8899b042a2aaa48fc665127a24fc78487db0cda3dbc49c872b1fd61d2c53b88e3042a3fd247ac6650f66272449e893f1e121f6c33687b51ede1cac7f5874b0f2623d448f892d123a238c4919425042a0d6428689491fe923d653b893911ea16e4953897094ef5324a5c9277297924f649e89551242252c28087ba93931994ab493cf0fb619b43da8f6f1fd61d2c3c98991153e304c5498aa90f7e064ca4a4991924e1f940c994c8924f52e4ad083708a7f1914339853f0cb12456557834f242d14fe1a1833f068e0a345568673154e16e47d58aa30a7e14345458915124e2b144d188ff042a505c55749279586268455c8aff124d24562d089c9151624543dc8a7e922b264448a926311e124563dc89149323264453b81e30a0623fc7eb834f132529de4e28a7711fe08541a79583269926464c89263138d26460f185031fae46e47bc88ff271e0d3c1f8899093932dec4e4897512723b6a4e4ca8b2ad22c445b489c9167a2c6610a94169623140c47f89dc95ff140c47f4aa7954e2ab632286730a7e2ab42868a6b09f12ab63d985a123121ccc5564aafa05a141c27f8922955b2a2c7f08aad1346498c5674aad955a25e43dc8916955b55a453687b916a52a0e5a984ff16d9297652e84db14bd29264bb8a8315a22e245468b510242466a3f8caad0bea2aba3f2cb3d03c625521e6c7f126550ade31f83592332193c28687cd09f21cdca74429f923629c470f8a90851b0adc1468347067e0d0c339829f149a0f343f28a5d121604849f88cff14bd0f36339853f079a1b4e5368121122d0f3653c8a8f27e2245a14fc6d3067e0d0c1a382b7051a19e41e68ad314920d6454f891f12920484286829f05f529261a1833f068e0adc36983cd15a60d641b086731f5649e429f8a4907da0cfc1a18361149218243399189061e3a747508acf26de47c426d8c9e954f49e47d583ec954714ec27b4a49868619cc323924926420c3c54a8e9c879b) (ReplayFast.packedGroup 6 0x167433c86730cb2587c17b9269061d0f360fe801d1f8216742ff83cd0ce219647b990d8879b14ec0fe801d003205ac1e684790fce587c29184f5123d0f367fb8a6703fa01bc0b5816d0b3a2a442ff8f7309ae06dc28682a3099e523428c845f09424f4450783cd231624c43308495116a077438086951ede3d949ed8934916b28a449c89c2892b338c24a88b51a3223e49ae8a04916b284c9e188fa892b472450f43cd941e1254671897f122a0f3468c88b4879b28544f583cd11f5245650b8d191415125650793d1122a25fc24a8a171446282c51289691d89125626c89811412286450d894b092925fe4bf89ff140227ec4fe8a0712963be248ac1dd0e022a6454d891515b22b8404980049537237c9f4893a922b32d4581470187fa0fdc68b87011d1d14ee0fe801d1f8201bc00d8ff702da2a4433b81b70c4a19dc33a9517066640c49d7853b0a323c9c23041fd83fa009c0f941fd952205b403c84cf01e617fc07880bf1fee05ac2ce8a67291a00b40ff81fd0536135c28685192c3e506433a862f0cde19dc230830f036e0e1c9d78a9b0696028c48a8bf117fe157c5e64a9b97422ea40028ba72ab22e7a548c40907262a44a5f925e952b09e466f4a919536102402585ff14ce0e4c548859d2ae22a540948f8f2a692a6e20494d0952b13345484a93832e0a92548c3d907aa17ac63b4a67809207d453381f2839306f40e48dfa94f728fc16c8ad294ef0cfc1994a6b85b228f2533d31914d6299c98c4a759f7e133a1d8c4bd00820ec2533c04914cd29be26d89bc94d710240fa8049044e153ca8e4a6783ea3ef21cbc5ef072d297e4b985df12892156562885515a1123e234848e94b701241134a518d0a33fa527d31528e215f2524c04f044d291ea6a8b409457056c85a41c5838a070c0de81c91b89071651581bb038a3672515cd991b2d264628381211e7125ee9d784f692e316fc3e8496ba3e22d9223ec47d0855257e0c681128bff103cae68593005617fc061823692b33cbc77f4713811a1c4a48dc1d1065a317a21ec0c1019e129a15bc43d056e246a4a5c21511be27c465a8a32929348cc325493f867a0cca49ed4bf1e5d24e626f84db13f924c65748ce3140e28ac50a9231144124b63308f089257017402f8da6924f57cc77f41f383e601e248fc01b00de034c165833705ed247669584bd1b7124569e8894916ba2d1457b92311645244e28485051261243e1cd812110cd2436234905692130d84a339186920f00cc06f815d00c91aee02b86ba91eb03d425348eb8ce215123d0cc9f1711112628283ab0f421122460d305099922f654d837090d713646a34735869a1cd4a77416589ce0592434c63b1f9120de7ad8a9890630d5452d480d9e26433a3f8c5bb18ed1fae5a685df16191f9671b8e87047e39623efc54d24f91f7618781708f773e3499547ab8e3e150c77988bc8eeb056460a463581120a6a30dc3712042404230aca890bbe298a298c029003e04f2293c40b2b29130e10a8ef486e70dcc377406980ae01a221ec2b721110dce367904a856f0d341ac892c853f035c912428d81e64fba119cf190995066e0cd811b15d5066e460812110d1065e3398cff06860cfc1a3843d051a0dcc3238233053e186c330819703360adc261891306aa52bc5e18527121616a43998908898720c441b42b786c20d54298419b832e186c1a1833f068e0a3421e8233053e19840cd8939120d066e33082b7295e139448e41978c360d0c19f8347051a10f41b98233053e191c55d81970c2a243a0cbc3550cc2065c53a94af1786297c2659437073e49ac53941978fba066c17d919b0e3e065ca83419b833e066c261461b86860cfc1a3828d087a0dcc119829f0c8e18d430d896114fa2afc5b187dd069a50143998af10b523f240cf91568c370d0c1a387750c3624b23bac343067e0d1c146843d06e618d4119829f0eea186c1a6891a8c370dcc1a1833f068e191c146843d0c6a08cc14f87751496140ca5794d30c3637cc26684cb022a48440948131073e3f2467b8e7b0b4246fc48847758eea24b449f8a508eeb0d84298891b0cca52bca0287331276139491f87eb26b214fe93b92128a63078c5dc93cc853f0a7c4bd8b6f15aa2a4428181e313910a7e527829f14f62af43dc850d09f213340bc811529e90a7e5278661127a19849e689910fbe2462119c3730c6a10f41a1833f068e0a3413b8531053e14fc11987ab122a1dd2119c23312561eec48c47ab8cc21eac27f84db23911eae4868921101a23aa29fc6610a061e143ed87451fd61eac3ba86830a1a13e40bc853f063e472426d8a448eeb19843ba47ab8cc2140c9e68775949e291c8e4453186e60d0c21e833f068e0a3431a829f0cc214c4487956914d114c61b9833f068610f41a3828d0c6a191c14f86610a6255a44af861592b231ac474453186e60d0c21e833f068e0a3431a8647053e2cec59a8c6b136d0a7e30a891f0a62199414f45318a6224b48b08ab48a6314c43d589548a63140c0f191c91fae136cad04373887a0d0c19f8347051a1fc427c850d0eea0dcc48f86790a6218564b08a7d11ea2cf2298c29f0cca14c428187850e8a458455a8a710fca249a298c91b125a255433284ff09b61eac3c28f0920324fcc30c87ed041216844b884c118ee25aa1b9c775087a0d0c19f8347051a)) (q (ReplayFast.packedGroup 6 0x298e2f79564892b12542608a59972e132a52acb73145e29fc7938ac49227153c323955b09960ef437a4889864a4d6a29dc54f1b4d12562da84c10b4212542a78da713aa3684a4189b30c763da4272942e892b16bc24a44c18a76153c260888915ce14ec2a784c10b42222470b820912262a644d682f90e3e1ca4390872b0faa1d147bf83551605244e29d84c10b42153c70b82091ee64f82444c5a11c2e08242da8d4f27c113062608ae7098216d44de468394aa3c1c44444c1898214ec53185a10d061414271854f0c624dec4538add0c8e17ac9ea83cf15e2448463b814903f633da341ca5914c63dac50a85a115321a0c58144c18a76298c7b584c11e5e153c90685a1155e244c9ea8e7b079e146432386f515453cbe50a8f4694c714ec2d08a6309be14ec260c5a10c76365c797866b27c248fc10484bf18ee17ac2604f2f8c9e1f3439091490bb64ee463b4a6389be4f841048c770bb617ac79d863b239248fc331812112e52966531853b0b423cbc52c93b91ea9296626f871f1fd6552c52c4ae98bd6367252cc64915ca2ba4a45818504be29627b9d54b26f53dae57d85e114053d5626f948d18ee176c33885eb1eaa552ca424f55868a137c50a866d0e521cfc17d8115036205e47b58f5529153dae2a28fed29753d563248ae5030a0c8c52c4f2f94c614ec2d084df1eaa082450a8afb14063cbc49b4f5589be285463b85db0bd6244c7a3d597126d298e531820927c1298e29d85a1291a31dc2f585db1b2e3d1c2d08c770bd6176ca46839f0983365c31d84c10c9e14143e68b2f14222ca439b923f04be04549528a629e8f0e7c2608f3b8a0e14144a24f358e3e1cac7ac4f2f8bc22642793c25d1a71337631d866326ba48fc4b38115232e2c7c66e95929e3318ec4ff4eeb85f652f40a893989d8b3dac12f4ead89d6137c45c4b1d842e4f6c9ef93e929621c7c2f9850d02821cac58e89589d4715542cf468386aa1a0a750c3bd16093a6e332866313c93a3e1a3923c9cf70eec9ea4e21937a16ac5a44df3809e014c0db4dd5934616ac5654dc59b7216ac9de4db996fa177c5934da787964f526d0c66326fa28525c3c127170d36763448f029b3317b47a24d978cc2198c5c24d5d9aba16d457d8a5704ba280a6aecfcd131126c6835868091cf26c428488e691cb14144724d4f89be26f26a3c5ab170134ae6958a6f94de271a681cd191a0534ae2d58b6109b62d22694c5ab16c225b470f8b4893b3198c4ec4d039a0626f268ccd170b562d2427f8b609a2f271c27f89bc9a0f3bac4c44d0596fa178451a4d03938e4f4c47845a98b5226b42d58af88b5316d42d489d299ff2e142ef8b2e86eb0dd486543cd89ca0f32672c3c5286501c690685a10aee1064038915c99bf030c0564cdb9eaa136c2f34cb58aa224f2462c8c509b622e2651c5e329d92d5e5ab89c088f713e423d921096af16ac5ab4c5582e205d40239392988705c40ba812d00f130de02881b69863556c0164c13808e133a5e1c19705450ee626684cb07723efa5dccfbf0999292614e8a4905412ede2da85af13a12ea608a94191743465c6e54b87830e044a584c50109fe2c225bbc6610cc62dda5b7cbe10a0e255a56bc45f16dd2ace0848136950f326c73a8a87203a3a52489cab312262b5a5b7ca410f9a1c84499c93315e52da61898eb695e3146426b48a991522bc25b3c31306ad22a627488a88fcf1f9c1f4918296c70d1c5aac0a9036527fe27189fe96632cc45804b3586b23bcc7f587b70a1a2cd259dcdc71fb21cd259ad43d063d2cc622f8a5716060d64964850d287a3cd256cc68904012af60908fc88f871f0ca3d4357a45e0d5c96846838c7e1e14341872d0fda143418283070d0208ac0a085f312b1290631d864c90632af457946c390621b0c5204831869a20c23d2d1f304e517563cc87a50ba924ce60589ac925f24bc284850315b124be4998501125d2c960619118964730c46214b1b96362c8c218842f1a092c8e751843f1a0d2c6e6848ead086a3a92588c2fb15ff04548cb4af7873e4b32575d47707ad28961a38a2495c3428414e4ad58b92117c5ff4ac38bba2bea55ec5e514052ae6655883e9567141c282892e955f141c27f89328c330dbc12c82d324ad1306260861922912ab62f787b0954f08542a493ed26e929665298a5895374c8c4534a258bde02a41514a158cc22c0a509c5c70af1281e2b6862c940b17ac2304a018772132a4ffc11f247d27f62f58ce493f7046c7e449eb9aba307c1208d4e938733f40ce8c0c9303146492f497f869a34a4774494b868e02a42f782a4926b0d1c2f6938a9263178c2a48f3a924f07040f4491f849631a248ac055217923e631683312a81230e52b848714c522d6104870e8ef34ec417d47018cd61de237ac63128ae4daa2cec63327c638622cdcf470611165e2a981f50af10b2e023807883330b2c0cc81951a890b2e002819319b507f622f8bee83e7342c0ce8df483bb07f47b981dd070607f47b9859b0b2e17fc1658235124e19bc33b838a83bb3dcc7fb85ff14ce545c548948d03fa3cb422f81dd053616740f980471af63aa426791ad1d6d16762ff8a67152252340fe8f2d08be3154af9445f88be14ee4618af3092b16d44e6445f96021bd44ed43cd96d64dec59c41fd83fa006c00e85ff0a76117ca8b83cc88bf) (q (ReplayFast.packedGroup 6 0xe24446888b112612ec2ef934e871301c446e8a71136220641c448af8cc622e445784bb0bbe260a1c8c03f0c9a1f343d786630a9645e47d2820f0f8e03fc1c890b9217d0e2631d864d0f9a1c84331864905f62c441c485df130612ec28088b694e318ec038882b0c9a1f2c39587cd0e4223744d88a4511ba20ac31d80710c9a1f3439087cb0e5626c440c84e909c60bec0aa94bd1679291627182fb02aa057ca5e8f7d14e126c6038889b8c7620de51c864c9057226c31d88dd00e2138c4158837148a2ad47e4864d06b2055490a483791ba13ac41b863b00e25084562482b91ba138c55888dd09d620dc1a3863b00e21a0c3998cdd0c9a5084265882b1591264e13489f8930f014c112497f85f201c44bf8699287e26c24bfc98712fe264a6e2cb3f181626ea6e0c5eb077652da6d3d4d5117d34662a78fb893ff21240d1880883bf077c65a48dd93fe01c444d88750c76192c3e5872b0f9a1c8446e83550d3318ec17c8699047e51ea4ffc9ff111201c431d864b0f961cac3e68721271a34624ffc88913fd26764ce860313353686a1f899a93ff18ec4ff8ab09ad322fc66c88669abb0a8c9ca82a49a9f4a4493381b69a8f04cc095915c9a634d548b881330256533c8ae4d29848a37aa66acfb319ee08a2560cb091665005e31d864b0f9a1e6c95f92610f5e1f2c395872119aa005a415c82b0f963bcc3e687af07ca0ed41e38ac128ce4672487c17908210e6e487839b117d34665a98eeb117d340e4fa8ad304be29324ffc9ff113533962f089f499bb177c5524cd58bba3bb43e586630c7612cc8a4404395564f6c4f64017808645e42a586630c760bec10791632a1a0e4407f80168baf177477e854b1fd208241cf85d6813b0274069433b8a02260a137c26f0675330e4b388ab120532d649481e512b91e2606b87889963153c65a4c338c922cc25f0c34325c9123e074848e9797035c6b446a380461a8a4b7c3ef12dd2e5e5a7916896df00a47164b4f8aa239ea58bc32f1ec12bd61558c3295e3016c7e14ad788ca5622566d20d29512abe2ee8ef88c0713fc301490d855e24323c4c03d19851c360e3878884d7008c135470385a61c32351c01d0e0505860b086a294530394ae340b5838202d24b7c40112dd28863328f08927324e45144a05a8c22f2a4fccec928dd175e51285d729c526c61a689e49273522c49c84e5142d11ee2f58578827f484421580cf027e11ea45ac07120350f3632483cc910f01c480288868967152c7d284b30c3d21565a08cd912cd1ed690685568cd301c44c1435786ae3ddc18945a396e633745a0451b969e29c455a92d7144101c6566849507ca12542d1851b19ca01c433486630c7612542d08d2b0f6a4f8445a8dc48f6b3464695914880e319240388af5092911163388673053901c624a85a30a360f942228f770c7601c471087b51ba901c62d0849707821c3c2f58a050152367c03847b593f20d546cb88551b8a1d8e28287db1e163c24779824d136111162d1851b1b2e3ddc24a86891616151424283e51c4221546e285051ede47243da8115097a1d8ca5d8091088927e66a389dc910f2d345a98a1d04be29b22d1caaf15ae27e424a83e5099a221c2d1811509d24d6a56bc9f90a322b5c8a184f895af08cc2a04aaf892a3d6c4fcc49507ca27e2178c29305e127e67108f19172d21564d985ab164d19a64ea85ab16f9168e2d188ce8b63287496b8a6c8a37146c2d884950e6612547ad86690cd62b5a28dc4950b621ccc324851b155e12542d887fd1eb621546cb8dcb15e21e144e6872d0e8a1f3458b45b193f22dbc71085070b612dbe4fc864916de04e47108313121e35e42718b9791aa16ac43a4b6f93f22abc28d84950c921684aab8e210b6253543948b6f0bb637141e093d522e601c25b7cd970cd92c5e5bd83551efd2c2e3449244929f1fac26d8b650bbe2c5a4a1cb0b129e14144a14b0b8a0e1424585495f9e76257a56bcaf115ae2c7a4ecc66113b1146e24a851b155e3d6c24b8d9707ca371471095690b6323c42d5896c8a37125428d84050995146e28d8495155e125c6e58b570b6226f4ab488f096af2d04ab4896695e316c447889b315bf1424a574ad78a12259a557c495159a0f947ad8aae959b12543248af4955f34a46814a4b949625442818b38949713fc283895c93f30f9424a497582ee041c0ba495f961a14244a848a58cc2229249dc4cd19623efa452c663114a53544ba492f93f2292a489c07301ed239e66a8acd2aea3702472c6650cc6264a462c2f512bd226669888c4910f51d45ab4877913221dc12f88869153014c01647a5803e02aa361c8e70a0e23922d4cbe116de2cca28dc6610cc64e245bb4495892a16a2260c1491969125628d84950b42153c70b84c1241a17b4a6686470b3a133224ac4950d07192456b451b8a361254324868315ae1304319920d0c8e244c7bb83610d860c443d28d5d1cf91a0e2608a59125d146eaa584950982146c0c28f77111222a4266811505f61c7c39487d5166a1a0a29dcadd0a1224da28dc5a1098212543248ad70a762abc49d84950b4213043248ad70a7624bc34484cb099a146c08a945d0a860bec908850d0e3e0cf477987b70a8a0d2c8768386955f130424a8a151ed652ba497c49509823dac2d0864915ae14ec4978a15295d24ee49d850915bd) (ReplayFast.packedGroup 6 0x50dc08c8043029e12fc0c281910c7601c432687cb0e561f3410785e12892279c26d8104897f061431d80710c9a1f3439b85b0802f046400b94190c7601c432687cd0cc6260c44d8cc310aa141c25cc6171439083e31d80710c9a1f3439b86630b62180c53c92d7144d005e25c8043023200fc10781551eee005c31d85190a82125c6198e4f09be295225cc03f0d320552107c15502323ddc31d883f110d005e331941900e2260c31d864d0f9a1cdc0c28017030a18ec038864d0f9a1cdc415940d0a3504660388155029e010c107803f286e12fc08bc1170c7619343ea874b0f961cac77987cd0e420beca6a8119101225e41aa887d0c364e1ca5e85f90971045e4a8863b0c9a1f543a587cb0e563bcc3e6872110862d4c1aa887d0c364e1ca5e85f9022e12e62fb92f0841f083c25f863b00e219343e687210972535498444b98c76193425787cd0cc6406c42a863b0c9a1f2c33184b2841f12fc02180710cc605540a785a314b24ce425c89830c7601c432687d50e961f34390814f05f622040cf820f24a62d122d1c63b0c9a1f34390814f2822198c99c85a31305041639b834d29de4e6c0dd87370c7653bc2e78307020a42ea25cc63b0c9a1f543a587cb0e563bcc3e68721100a255417d835510fa186c9c393e52979005e301801714e64b5c51140178c7601c425c80168b4716a410780168a7f1f5c2e68dc2808700fc03880430a7e168ca1b8ce50cc618ec32687cd0e4221dc43c8ab08b4718ec44d864d0f9a1c8443b93db10c114fe021853f00e218ec32687cd0e6e2064681453f82aa3ddc021807119ca198c31d864d0f9a1c8429f860310ba27ba29fc63b0c9a1f343908ce50cc621744f64043807e01c40219437097e18ec32687cd0e4221ea25fc03f00e20e4631d8aff1f91010e03880430c7619343e68721113621847d28ab10a7e12e425f935a808700fc0aa80711eee010c054863b15622b147278fa50d060e7c1cb4043807e05547bb80710c76053c021839109722ada1c8c63b00e219343e687af02aa3ddc01f85d70b45010e31d864d0f961caca8687cd0e4206445558aa91f920be41c880428d33272c768946a8a7f198c31d864d20361f342ee872110c105168908519028a150225dc54d0bea49f201fc03f275e448219dc1150c7601c47e4403f8cc601c401f84bb067626c466d93d113050cee25d803f0c76055403881851eee14fc32687cd0e6e0cec41588850d32282a415ca1725ae20aa19dc63b0c9a1f3439b84db0676282434cd2d714b912ee25d803f0cc601c44d893d1129e260a25dc07102aa053c01f8f77113a12ea19dc6630bbe0cea25dc63b0c9a1f3439086630d324efc4c1820f05f612ec59946998cc6136c9fe8983041e2c2229fc03f02aa3ddc31d80710cc6193444b87cd09b6524c457403f8d3200fc331863b00e222249e88893229e4d7444285e111f500fe0aa8f770d3206140c888951dda1f343908663029e01c4446855b007e0bec4768eed0f9a1cdc2f089e3069a53bc29f939a807f198c2ef88851306140401f8a68911b01c450788dd116d1a66446863b11124f4434c488d911a2276324889c91db1e444c1488d82aa3ddc0cb88951dda1f543a587cd0e6e1c8403888b711ba228c17d8209022a22342ed93c8911b4a9444648dd910a198c31d8603002e2c4a442c663110922de33193fd1306005c5604895916e5024331863b00e2225245bc1551eee198c31d80710c961f3444b8cdd115f1e143018505154122762f681970c6242aa44bc66315522a7c2ef85012035225666e914e8973198c2ee84b91f49224e03885e7203522362ee85df14c1173e31d85ce91170f3c01645cf9a72173c47648858bbe14144c146c78c92171a34cc6632292177c3f5935d128914de7fb91250549086e2e391be83e314dc7ec9342807f228c31d864d0f9a1c8417d803f0f961cac39b8f27069a53bc69c8699060e04040f8821b0d8e049225cc4b9203522060388649002e22043358ff29103198c038801716ad21ee49494d5156121e666c943f11c521de47b94d513d9218649294d51555217e2f592bd2ac1217631d943f133912b692a82b0808718ec32587cd0f5e1c8433185dd0bae180c0214389a96613e20aac15511ae2374271815513622d320aac66300e218ec1c489b102aa12b432687cd10ba17846b4485d8c7601c432687cd0e422174a6a887a896318ec331901a895b05544d883890c76198c46e8071095a19343e687cb0e423bcc45f84b10bc2260c25d82fa896321e444293870bea0f9444044ad82aa26c446e84ad113a0e2403890110f9a1cdc40c887682ab01c446e89b110be0554258485f871226c425888dd00e218ec32687cb0e561f34390883f148920ae0c28a688963237427189b1071218ec03889ed0c9a1f343908da0895b225426d889687130e2446e8071105626c431d864d0f9a1c8445182fb0412083c93785ed1b4e192442f88610fe212c49bc8864841f18ec32687cd0e420bec451803f0f961caca8687af0cc617742a591791f4a083c1c88cd90f8e045c256482b8712237403889b110560556271863b0c9a1f2c39587cd0e423f2491a8155297a2552415c4e30c7627ec490438980e223744158a71136218ec32687d50e961f2c39587cd0e6e1c841a3819105f20bec588950d04120e4445785ed2792)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cc2514acd8b4e32a2194c329162d2b2607395f695830e3c56b44c18a9e13022b0c1bb0ac12afe26789bc906f137c4af44b1842228ba1abc07109620d5c41b8bf313b920de2f18b2e89630d5c1db8b7a86af0edc1ab8dcb158220dc2588abe9583372c5ac84b1163d20de7d089c68d870f945b843578d860d5c80887cd0cc22b045648837157d2b267d089bc95830edc6e58b1f269e14145a048378a0a20da55fcfa1136520de2f187848d8718dc1db88370d86404455ec7cd0e42291e52389668d87372c5f986c3269d2ade8009204956b25a417c4aab96f6185c51f489da0221f34390943e912f225c44e4aa9979e2f741208b92922712744894a8f825a30da534c92509be168a4a0c57d082a15e2472c13d02ed04fe4a084cd09960e5409f48c9a7c6293a3f8c05900590e163448345070912c6280934e876f1fc42588017028a232454580710c760edc3eb93bd203523262f68f97068e06241ce8aab05611fc62588145076e01c431d943b030a239480d87d7938e14044d941458c6205142f68a8e8d1b2eec750461585620f366a384ce876f26c434685ed096218ec03886490c9a1f4c3d48aa9002e0edc30a8071079a23243f887d714d2136c6358b608c2b12c43468aa9002e19241db879100e218ec32687cd0e6e2a2c31d8fc92392045420881790c2a1efc67f43b78bda3e5c1a38189076e4e5c555c91515992aa62f68631151f3d1400b468d80e20514346943f15522a3a346c1450d1a50ec31d80711d36180e50e8603144d05160a284b08d1b12c400b8631030a36740c283450312481434691810ff92aa639487d5202223221abc64906ad0ede5b7920d03120e7415883c9076e49548ad8a0528ce09a40ec835b25fd2a8e1178b4a92bf048491692430c9512c64d8895f00e22a8c5a687eb09612a8e31d8071154619343e6872129aa297a551c9b112be2a8c0388aa895472a8c4b94aa98c762af2551c07109612a8650e94d512052a7e4de94d511e116ee2dd948c951f18ec7c4943e94fb38dc640824b1d0d26ae4d5829e94e7253c5974a719c62394411f8e8094d7084445144e389b6138a534ca85151e12ec5444a61a8c60de419947d7924a1f5c5364a5d9ac2308c1208d508d2f072c34b4a5584923932522ca2709fe2872504ca0913b521e643c89d4948745743164a23811a022405f80c92445285e102854494173e9c7a882a0812723cc4da8093131528265358ad08bab175495f49fb8ce215f24f9c3bb10bd27be0fd855885e3013c17849ed845e278a4e1c9c31399278e59385e316e124c61d589309387178c4d9445d840a11724d0cb830bba2de24a9ca1f161e024c4a9499d999a34d4002497f94f213fc5364921a00624824aad143230e075419a43398666074419c48b1916228f2449c8930a85253e1ac83551485250e75b8df502b236ba492cb5326de2d32490ca7d069a2afa340c63f0d0232ec3f7491f976a0a7247dc519154523dead08355282523b647688da91eb1a1432d48ef9166178c46748ed8b5e233a473d4bf2a1123762b4919107562c9a464cb5309b62db245bc1631be9138e27188c8916317945bc48af947a2e0c5468b6b16a247dc5c448a5ac260a6a44ecb3307462c4a44bc3a5074e2c1a44ad0f30d6121eea5f83ed10f6135a40cc22f1161187640c861c912711d4251487d919e0e9c45f440190fa100420183f707fa323a446c9c31855221e1fc8c0890cb08bc4324885ab4e56a46c34881983608fc60e487d880221f41fc83f1193121f664a83ff1dad21ee0678fb090f317744e6487780520f62430c683135d1006200886107e60fd464d4861992e0fec771429185223b3242ece3d1cc6090464645a38b462bea42ace5902b63692415ceb31d5210fc68548199032319c1fc8e6490330ffc1f88c64900b08bc47344019dba3b542008c908f5f1ebc9578c59048a38aa3d7ce4d123e385234cc05507b1019615580648c3b31a473383f51cd5186e06c8fb485c73844675827f1c8d0196070824505c6411403245f9887e482a144c289291d17de23988f48baf00cc01880048b9f037c0f545cd81ea446a263c4c70b9a10041f98c7c8b9b320c1fa8ea88b630f2c24f45a981e601f22d1d3731605146e2438b2c898f3acc63f83fb1d490e161c5838520e20b0488b44bf880e132a1e6d37b079a2b9a1c4c389072a13ea107c94b144a0af4b09415584962bc201fd4cf26aa45c4094813122b9005e00b8071114600fc108863b1f92083c4d888ef024226ea01fc01700e218ec01f8fc9022a083c480812102a9083e00b803f0c7601c410789f30c7601c432687cd0e4212fa107c64d0f9a1f2c3ea87210e6e1cac3a5820f12fd12fea1f89a0841f01c431d8fc9022a4a920aac4cd143504660388616820b0234044921c807f041401f80170c7601c408c943726ee3f2208cc017007e18ec038864d1f921f3439089b1023204846e2411992ca18ec038864d0f9a1c8460588ee820b18ec038864d0f9a1c8401f80171362250c08294d50fd618ec038864d0f9a1c844528982822f3fdc1524105802e00fc4b940438c3a131a01fc03f0c7601c432687cd0e6e005c3909203082205e4a778189151100fe567801782aa010c00b803f286e04140a78071022d04160828119028b18ec038864d0f9a1c84713814528a1041601f8155002e) (ReplayFast.packedGroup 6 0x2bbc08d8a990a7624dc56193cc8a7710cc577853b114e046c54c81e512661ffc2d18af310721fcc3918a570412085c5018a2504d222aa08dc933160618bc343811b126e2ae452b889f166a1c7a08dc933155a14ec453811b08662bbc28185a315e628545018831277524ce29d88a708662bbc56e85010b462bcc2f18a15294a36847b7489f8b4624ca29dc53b126e3ddc3ffcae7135a168c5798b03042a2abc57d472387ba511a29dc43315de0f7429d8ae726461c8c54c453b88662bbc581932315320c949f84433aa1616842d18af315f6498c4d643dd8b462c0c317835506b22a6452b8687067a10cc1ee818515721ffa1eecafb0b462bcc5818355153210cc501821706b2295c19e8839126e14ec57789f115ce227c08d88a706160f7244fd20f113d27c609082fd0e4a1e7c4f892be8a77168c57984331406085c4188a150a063c22219c433126e2c0c1aa8a99135a168c5798c0b0e5208541ac8a57067a1a1c50a8ac3132219b45738a630a7510ce581835515320d2c343835914ae18bc55c8add08660624a1644338b462bcc2f189ad18161c943d6879f0e52085450a825915f647348a384330cd9168e2d18a9b15f316e47964a9b95362a6457c8d390a1a497a69ccb0306aa35a254dcd39153535a66c387b69a7335a457785a31606369c6e483551a7137269238a99099a04547c04da7960635a457785a315ce047c6d391ff15311ede31f830527d61eda6d3c3551f0135a62d193269a73491c54c47f396060d3c0f28f81023e34e457345a38b460c343438da71406065c2f6862f0cf5168e6b48af916060c2c4d68a9927421a6c3f985a3270d369e5818da7114e0c2c4d68a9905b208448e84da79ad22be45818da70e4a1ca43d48dc915ce3794577950b0b4237544d64de584ee285427f8f6b0cd9375625d8afa9b93053c6b48dc58c8a132c26683bd10f5369e9c682fb1b430c94573459b845e166ca1f4d87845e26b26b4c6430b7219643218b030ce21a1ca8c8a9904124fa4a588d5d8a1a050426b4d51845e50fc16c90169a8f16e4a854d39864a466a69bc72129a934d61ac8cb688f711ec1db4d1f992e2b12681c21f043a00b267fc0df00d931c67468c7104a209247254c7198e2091c631448b885e122c1c791649953091c4ed44618ce2118257ac5a10fa127c62d0950a83df07bc57a823f2b01267e65481b692fb25f44cf821113e132d615182a5057a4c2a0efccb503c2077c55d4ce58ce619c4175903d20ea0a8a66ec63f255640a42868747244e135a66dc5b91c2d2c265628b0912cd28669eb8a188dff1bfc7028d1099b318c48574c4d8b4e15242c44c3589a207ea437c1391a7d0b3e0ba82cf10dd30be232842f0fc5266601b80672af6037c6f24775986a347c3ba8c4d02be30ba3bacd1f0eea30624c7c98f1331333e0689058999b0a349794cc3848e31ca65dd517263e0a6a43bc01b10ed32a6992951499430f2cab04c99a6aa0eda609c07725f6304a64bc9cd05b228ba0ccc1991b9206646678d36992317b46ae4c8fa37e00b410f8b96991b17b410f8c6787a24e5a62dc5ed0aa608742be489583f6225230ac3cb0c2930de0e88fb298670f2c42f43cd8ada0f32611cce5159d2fce30487a11d312f265b584ff16a1241650f812112091f0e2f287c2977708549d64bb5957613fc5584b57842e08544c44b0f8bca2622436c217042a21b2582c3bf29210e2e3388679071524560998915099d2b665b5850116592a7e27092b093cb141449848ab9402457c582412d868a04b228dcb6b0a362c0244ad1f3123d1f0e33093ba8f373fdc03c804b08c11a267fb909b0c6f03cc23043c384d2559a1cbc0a707860e5a31ac08d0c69185e02583d88c071c8439b87c289c7026c00b41d181520d1c8cb81d103650296052935e870b138ca3e409b80e22c3c2a5839101350b1e2288d9c8137192416386890136152c3198b0f15723ddc18983848967074c8a184d688bb0d643e142c78136152c2ad818528320b1c520839f0f9a1e6c930856911562a7c10a863713c90b1e04d84cf022a21a20e8c1092845026e04d86270c46152c58782c7232e02a490481090116156c0e88189041d07465a58e188137152c58782c70152482404d81d12002495c0c490708137152c58782c7015248240c4854b161e0b1c05485ef232e4824084808b04ee10b41a2836b032219242ad845d029e12cc1c182e50b6e180cab785c11bea342c74f81bf01b2225404d4603a08e3eb482a8228896702a490491970bde0d1489184b305ce0b941c0936509ae074c25cc47f18b512ce92b894b03ee44fa22ece7f027600746ae42c7858e156ca0c854b030a2a2c31d86170c0504b60969370858f152c58784b325a202a490481d30bde48bc5e484f524ae2b64163845c89672c3c2ad84b30ffa125c34184df097112ce2a586510f9a1f2c41f8a8b1156156ca0c863b13ce287451b84b323f92c3e5878356969700ac9b347c385f632bc18f4637a0221f2c39587cd0e6e18dc1ac942119421f0c18e4b3d852e39fa599c22306ad23ee7d58519270623ea2a5c0710a96228c10a89dc953f185c51d454ba0221f3439094111666177480887cd0a961c8431b909d153d2cce80887cd0e42302c4ea4b178e9a40ba589caff161f08244514b0983c62d62583c19706912bfe1ab801695af)) (q (ReplayFast.packedGroup 6 0x2f5415682af0552394472f8e4702ae33ac21892db1c2207dc9808e53221e015c1d78c610b2a16ac6f14595818a02fc1c98409005a0fb47a1859527c50ebe7c38f4a82af0b4c16780eb18c2378c1d78e5d1c1e3e6c483814f02ae40dc6af43af9cbe0b3c04c8e570b42443c7298037085e02dc1c78f7b075e092c2ea48a7859e026472b80d5091210c467580ed21fa39223fcc0991cae396c23387f919d603ac0768e49106a31846f180991cae0b3c06a81db016b016c3b487651fe202d40008066906b0b3c04c90fd1cad1fe604c8e571cb6119c06a80810ff2369402e81cb01791fe66f18e5b0382020404c8e5708ce035405e82cf0132016c630883500e639642a087f902be3d4c6af48358a8220d2167c0991cae03145ea83ef1cb20fc41fe8e531cba0e4c45382cf1e7d229e04c8e571cb20ffc63080f11c920ff472e83f11ca6443c72f82af08d2378c29980eb19d6020406a84d31b4a01740ac81bd091a430c218889d90c23952167c0991cae39641f88e5307fe31840258393017e519c6f1853301e215041678383124239421e0c19d06d33edc97742cf8182030c05f946706d1026606a80f501de03cc6758c610062026472f83c1059e019c14f86a729850b3e04c8e5f01e631841678e590d4f0fe42018e53221e3972167c0991cbe378c16781c1037e396c21d8e50859f1a9437886a11fca1a7c36c83c101e631846f180ef19d603d472480d501860b3c6af819d254244ec0f38bcb1c2209dc1b68e4723a607dc7288319233e05ec6e842cf859e1a9a430c1950f2313d46e842cf8132397c07980f5018a02fc5ea83990f22460c7d18f430fa2165470793e3135e0b3c24d88611c320eda3c8c499275d1a9e3508fe501e631840778ceb01ea392472a811b081610147078e53086a44d495992db04ee09ec2ad8e11130e391a167ce591bc60b3c4d4861589a614b472d43c181e631846f181db82c6396204cce590782394c07a8e49055e03cc630805b01de33ac01880811bc603541fc89850d3e026472d846f03821e5204cc0d501ea03cc0778ceb1bc60f047298c6100620fe44c281db0d423f9472480c3013237440ca8bcb012a391c13b914c81331a847f2869f0782394c07a8e49055e03cc630805b01de33ac01880811bc6035430a8a290f2a39440de8da5021a026421a82de8133026404b827b0322477c723461588da0b7e27a8e5483b71a9c34986a11fca3fc472482af18c2016c6378e1125b6428c1408435032a0b7c72a8dd103b64a0427a846f1cb516ae9708d5e8783101407a8e49055e03cc63080ef19d600c40408de317aa39640b183c109a636942d5846d1caa111c28c849e8b5706f41c980d5017e2bc49788c6f01f230d48d443c181e631846f18e5901ea3924157805b01de33ac04080d51cb614b423781c1017905766f18c6102ae05747d88d5e87231d9496f425d975a19ea096c12d0b560e4412e83c120160b6468b45ab949604b413b818512fd0f065da87910c2a01c404d85ab025a0f04924889d15ca4f8410888a6913b292c0968277030a18544bf8a831d8a40422d5cd17149604b413b818512fe2a0c30a812d11562d842d5889c91572a0c30a84ff2011185630a8bc9149618c41a28687215e1e4230ac3c1025a09dc525818512fe0e44096825d042e18547b8872502f21eb4a509146914f271427f89ba8c2b4f6c0964391969a13fc5b2412d91561854096809b179104b630a8a4b0f22291409688ab114e01c4455861514961e44522812d0722229a455ca450f222ab430a41b5836a09649c848a7968613fc5ad47b5869a0c7230aca4514961e4432986150f21194e1a3818916a9186662d91bf0b7e522230aca4b068e2ed44bf861509fe124c5b64615868e124c5a943c1968213fc5ac41df83be3e420e8c6311e0a465c1a38b550212022c0548615232e0d1c5aa8109011602a40e8894b057a0d1c5aa83c10c620624b0943c1a32e0d1c5aa8109011618c4314862726ae18645cb82b10ca60f042ab85c68c33465c1a38b550212022c05481d08c2b28940e8cc471a0504b6096922f232e0d1c5aa81091a0618642b9839929c504b630c922f0c620d1c2f68a250c2a465c5aa810903a204b48ae857d07820eec0168aad04061ed42e341d1868e2d5405481d118b606246484619a45e2d3c1a38c8f232e04245aa431da32e045417d871f0e423fac3a286190639124e1a780a909261d14390873705f64e1418f4493a0520b4c5aa894b02f2403a052c5ef0926029466a456785fa4994393856700871ddc021489f8b82555c75e47358cc25002380c1790e691316318862c8873047c38084c4886f2cf411142d5862e35e2142c2151321096e022905d1e3647ac24b8ff6841b1ac421b843908d6021c06c913b2122079c106825b05aa0a12089c62b022520e600e954e8623192404d83109063021487547ffa2ba4f523f9c1951a151c8e25e92848b4737cc1104433a85210ca29dd051070d10ce4e7821114610f7632489f3076d046e08d8b0100e22c0c08d8b010d06046c58090110f9a1c849dc83dd126e046c58090110f9a1c841db9077022a465c501943f13590f7608d8b0107ba2bfc104843311450f7608d8b0107ba2b9c090843320ee2c0a219c11b00e22c021eec3dd286e2bca1eec1910236152c580411b942a168c57983dd0866) (ReplayFast.packedGroup 6 0xdcc6e844219cae396429980e700760fbc05b957b0d4a1aa4378876f0eb206441958490875f0644195c001085a10fc3038cea8597318405b86cf0da23f5435282a71eba01b46758e0f04e7407c607426b9e6a0bea01dc03b0a5e394c72c8c6102ff0fe408d412785963182065d33f1ba100ee02a829917aa3f9c1c983d5085a0cac6e8803b28e2009c07c810b020e36949d481c3072602dc8c183ed20ce3954068846320961b3436d875702fe108418c827524a100ee14c805507260f547f380cb053201547f3839307aa074401d8d9f0002049ca6b8027053201547f3839307aa074405b826b0ada153c607818504e6460c833925110e509ae02a8fe707260f542f58bd527c615e42c8910f1cbe191472c8a690f4100ee14c80551fce0e4c1ea832b1ba20004016915d00f207441d786a3221e397c72c81ed0ab600ec3518e111cb2000417680cd01a20af4160826b2206391c7288af9063624e45298211132d00ee6308e11085a02dc7248c6f2bfe00ec3548ceb0ede114c7e88e56875f39641c9800100d23974ace8c6108060ebc70789a71352136c3e889ae875f0bb406882c31a850cae72c829900aa3f9c1c983d50bd6022c084915d149e000414c80551fce0e4c1ea85eb0116042409b802d17aa06a40e881ab283e19ec26a8af923ea38641718938826f01540848137188604ea09bc055026e56740ba4299816e0a6472b8e5906560ebc26885ab0baa05d445045d58532395c1c18e588b570cac297c0010595134600083f107fe394c630805500f10ebe1958e590532395c00083af07fa0ffc72e8c6102ce304a1d7ce590532395c25780b709a6396c29584ed0efe56d46f1432b897e0caa1c1c5331bc50d468258da48657132c1e283e50fa2555c72e42998532132a194c40d18c10b7e000847109490a6616f800105310b7e000847328a50b3e0b38f0e8553412c6e840b7816e378a136c4cb0271076e21683d2816f053c00081db18c202dc6d281511f8e357a0aec43f115902de0ed8c61000239640af90871abd02662188488800303041d78ceb01d605741d78ceb01d631840768e490002396c6f180991cae0b3c1368e47016e0a3c6378cff23c61aa2136c05b010a0aa456440b7875e33ac0758c6100b603b472480011cb6378c0e080991cae14bc23380b70c5618a406a80c317aa080c13688f906563744728808306da54da0aec14f02b9000604c8e570002394c1a8832918c255ec34f86a90d961dbc2698e591b4a412c6e88de30a6630bc16f432986a2000472982cf0132395c06a80f101d639246758de3010210fc2698e591b4a14cc02e81bd078224346af8e5f008e0ca435786b10d9e1dfc378904b09da1d646e884af03224cfa194c0b70c52026472b8bd521ae44740c8819504ee09ec6e88e4706524c121a8cde309a639640ac8da4828f043c87a40018132395c000846908ca397c72a910f09a636940a3838318c221541a843839ca20b3c07884091c920e0c6f1836d15310d466f183510d3e1b2c825879086a331841678f5d19fe33ac0768e0e828f026472b800109a6369472c84691cbe03542688c6110aa051c6f186cf0a661bbc7d792c28003396400084d118c20d440b18de289a302dc05f804b0726519c7ce43518002318416480991cae378c0a386d50ede4b7a0a3cde3037a02dc16780991cae03540a3904b000637448d8836b02ad00066f18e5106a2318407883831cb20d4463080f11c920db415681bf000233ac16780991cae030429984d1029e057c0ac8d5f1f623692268c0810c3620a441389130fed0d460df800119d6020416780991cae035402d80311cb2055c4c2869f06a21e52000c2cf0132395c06a80eb01da31847248de306da06fc72c815700020e420abc53302c641944c240b78132395c05b83af19d616ac729815717aa11a42328e5f1caa1344226927082af39640ab8c611bc6058c04c8e570a664a7400185d51cbe16ac72983af19d6378c076815718c2396405b82cf01aa134c8878da51c1e06f451545d58006000472c815718c20ebc6758de302c603b472480b7055e4bc4164439180b628a41c845ab9cb2055c63083af19d6378c0b180991cae14cc0768e49059e266435286a90de21dbc41a80bb0b9e0dac1b688d91ca116562328e54875f378c0ab8c610062396405b82cf0132395c299898502c61a8435286a91fca1bc43b78da91ba20ebc21882de875f0b3c04c8e5701aa025c24484651139055e72c80b7059e026472b80d501d633ac6f1853302ae394c21f83af10c211f672a8465162e4c021d7c0eb19d6026472b81571ca610fc72c8de30a6602dc16780d521ae1ac435986f10ede122405d8ecb02b20b262698da482af0b3c204811a81730b7c6e840b78132395c72d80b70a56396205bc0991cae396c23387f902ae39541cc80b919d603ac0768c611c920abc15488351cbe391c3b4847d1fe2028422682c91ca631bc05b40b99cb6026472b846701721abc3598ff10ede20d472480f1075e318205cce5b0ff2055c72a8399017e02e463080f11c92378c15782a91cbe391c23e842d25b64b847088d5f2abe07dc45440b98172026472b846723f60ebe6f18031059e0eba0abc0991cae119c16788a70ed21d9c7f887510eae3f940ab8e4901da03c46758de318c200c41d7c9851cb1055e16780991cae))) (q (q (ReplayFast.packedGroup 6 0x18408081750d4a1bc46d486df19d5089602a80b71eba070ead28cea835b06b472c814100da394c02a803b0a4a02dc0008de30a82070c630817502021a943c084ed095e04e20e1c047212506b6045814100ba01b47298055000211fc0e984f501a6395426582a7010e04e46f18175037a011c03c840d1cae119407393f8820300dc4c240cb8a321502036c06d00aa51c452c803a813302dc72c83ff1eba1aa43b786a50de2035c01d85250912119c2328e5b1caa13d40658dd080db015401d8525016e000407c8107021236946e8805d0106070c05d8ceb0c0e3c7c72b806d1fde1b543b780992b3a318204cc0551e3e395c00086071cb200ec29280e307fe0262036c44d1caa119405b83ef0812101c6308e5d01c602643b487651fe21e5403682a704e64b2a05dc1071b4a04246e881c301f200ec29280b71fde1b3c37780ca812f395c72e84731e7d015605b80971ca6040472b805519d6378c0d48dd1037600ec292819101ce07a43778ff12af6318437686db0002551405d4101812e394c02a8ceb1bc606a46e881bb0076064429280b70202318401b80df03d21bbc7f8806707f23962080c05519d606a46e881ad009a064401d800108e6103403b81671b4a128c080852517aa112c22a8e551e36396c235870c812f01546758001012e02e62298264816b3c4c63040978002025c7ff8c60812f01546758de3035237440dd803b0a4a02dc0c88e5701ce07a4379876f0dde3fc40d6800100c2025c67f8dad1c22115c9c5809905e2383c20390fe813310b422685950911025e05a8e5680ab00ec0c8852500aa31846f180971cae02d406b80b71eba02e43528e5b0de2249a04bc2251ba206ac6f1805518c20264729803b1cb20644000809704cb10148eb40978062035c5ea842d08a2025c78d86b11cb61bc465f42259bc60154630803101ae024401d81910a4a02dc00081791b5206cc37786ed0ce63fc47f28f5d012e0fbc21688930a8904de72b8c61016b0ffc72c4055816a00ec04c8e53000202442a085450ce601540d940bba10e369202ac0550812134c09b812f00ed02d601d80991ca60a6400081910a4a02dc20982cf1e1e36940978de30eb21bbc36781370551026614c8e59000202646d280b50176374401d8525016e0fe47ae86a50de2032e6d48de28177421c63040b59bc602646d2803d032200ec29280b7016a10b404b86b10de207a40e082ca816b378c045803d032200ec29280b7000202d404b86ab0d621d3437881e9017607040df8e5b1ca211fc27a837d21ca395492895ea816b10fc21a8e57016a395204cc03d032202dc04c86b121ae025c72b842d086a395405a8dd10386099205ac4730322000427a8e5b1bc61af419484a28133064401d8525016e1bc43ac8de2807702dc01d83ef013202d472980cb044a064413d842d089633ac01e828f06510a6606c8de2851f3d7406b90fa84f7026416f80ca844b032c04c8001044a112c3034225813200ec1948ceb044a04246e8803b07de02dc7ae869f0d96041c1a842258132032c238803b05324c541f78ceb016e3d743508fe500023844252842d24164b6c13b82e31c92414483a40cb9cb208946758299019609ec00080cb210e02d46308e530322378c35e82ca84f7041cad24225851e397490680010196421c05a803b18c2394c72a838f01320fbc05b87891eba035c21a869f24164ad43a682770ab6157c7088053044a378c723819504f602cc6e88e491cbe073c7d6428f8132102c01d40cb813200ec2058e55016a394c01d83ef1cba3964065804d008e014c6758c611c22303c2af92b28197026401d840d1b4a395405a8e5300760fbc14c80b718c200dc147806b0d3e1b2c82580ca80d7318405b806b1eba383c6078fdf19d50a3e05a8e53006e00ec1f780b703221e2467581a91bc6374486a8984816b0264202803a8133395c72c838306e6394c01d84091cae378c07380b51cb60dcc7298e5900760fbc05b8c61075e0a3c6758f5d01721aa43b788611caa119404c428f81ce02dc0008089286a181c216844d1caa021c23284890ed21d9c7f88757130a36b40038e11083e3f7c14792511c9243941c88e50875f318472b8de3016a396c72c803b07de02dc0c880b919d606a46e881bb1d961bbc36783af06a102e607380b71eba1a843528fe50de247046d480b8875f02d4165c4d31cb502d672c8e570076000405a8191059636948438c611bc60fbc65f91e30de50b2e05a81911cae396401d83ef016e072c1d78c6105961b2c7f78de300061ae21d7c3731ca6102401d40b5816a378a165c3ef01c6119c295906c816b395c2338e590a560dcc729805500760fbc14c80b701ce070405a8da500ba0ebc3fd8ab31ba2101c20482cb20950ebe2048174816b395c72c852b00760fbc000908718c21f840e080e7016e1da43b580b51fe21bc47ae806d1b5a173c67582d71c223f7c72443739cb2395c01d83ef016e00041b98e5b0a56119c6f183af1b4a421c630957b0d7a1aa40c8876f06561f8a1d7c1c108ce14ac28980e7016e1e2c3c7876b0de612241d7875886e7378c1648e571cb214cc073803b07de0dcc19584211ba213d423e44219cae00ec2108c611cb214cc1f78299016e412c36a8783081e0f942788d2b1cb90dce0de8e571cb202dc0c88ecb0dda3f9486b8ceb0352) (ReplayFast.packedGroup 6 0x12f41c780b318c205dc02d83f901be04043508ff10e9e0eb421a8ceb0112439472f8831037606f46e88da5021a43d2059c03b1abe396404a8e53097a396c0368e55016e00040598e5f1e624394675808b086a4b7407e8dd0816700ec6af80951ca6010472d81d90002023c23a91b31c8e01b472a82b50166422c04580891ba206bc1a98ceb0fea10d479940b380da395472385d11ca6000472480e3082e3f2c70891a50e221d7483d80b281c739647298e5d07ee103408d4095811e02d472d81d90002023c23a91b31c8e39640368e55010e00ec6af80b701be02543538e5f09a60ad44d28da4812b037c01d8d5f0066396c0ec8001011e11d48d98e471cb226143508fe501c633ac0ce8095179609dc72482c12229038e34f87091fe2037c02d81d9000211d48d98e47069601b40448fed21ca41cc84582771cbe49441538e491062098c8d281bb0f81023e72c803b1abe02dc72b8533011e3184019929c811f00546758e591cae14cc0738e5b0176000404490e51cbe07640368e5508fe023c06991b3054e0b047238e49091e1db4560878d1ca618041c9840921c102ee01d83ef012f049c948408f80da000479881d92366494200ac03b1abe067400a406d8076025c67580bb008a01b4729844d081205d2036c08f032204946e8806d1cb6071c01d8d5f01fa396405b90bf0d821b640be408f812e33ac05d804500da396c0928dd11cb200ec6af80b7000202b4225844d1cae394c1f8852b097a13b401d8d5f01fa02dc3be8fa9011e42fa05dc06d1cb6025c675841b01c633a472b406d8076357c0928dd100da023e0c98de280db025c675808f00da02a401d8d5f03863962036c03b012e33ac047844d099e394c000842d0896395c05d806d015502ee01d8d5f1cb212f402083f1016e01140278c611c2255ec350874f10820eca047c03b1abe023c72981251ba2025c6758e590176011463083f90e2a378a05dc08f1ca6025c6758001015a01b60c88de30076357c72c81251ba203f405b90bf0d8a06ec35a8e570176075c036408f812e023c6754125824a13d472d412582ba395c72c80b70a5604dc6f181c101ce07a4379876f041a394c09287e0841b039c29580b7038207a4379876f07e21f820e1c44d1ca6133c25e8950826f025c675841b02ba395c0718e590a56119c01d8d5f016e0644898842d089a394c02084bd07e204dc24487690ea21dfc1d9854b09e504de0ae8e5701ce378a071cc6101c604da0aec09719d233aa04bcde302ba396c3c88de302ba396c01d8d5f033a005472c80fd037601b40eb80bb0d8a025c37686db02f902ee37780ba835b0e6423c8f432b9d057620d815d0076357c01c8e59016e000406c81c1033a14b486f8015085a1034ac2415d98c2035c09bce591caa00ec6af8c61006602dc09b96191cad04de72c8c61000211c409b84a50076357c01980b7085a112c2238ceb1ca60fe4147819d1bc504de6308001026e101467c41378a4a396401d8d5f006602dc72983f9097a2ec200ac03b1abe00e405b8015026e04940ae8c612a560a3a0aec15d002905d61ca92e6826f005405b803b1abe00e472b8e591caa10c409b8c6102bb00047ff413787fe0a3a00ace571ca600541f88e58802b395c72980b70076357c72c90d70d5e1b1406e84bd217e00540ae412789a605c2047c03b099a000401d812700a211341ca83db166e395c72c808f228247e409b8e5b0a56119c72d85ed0076357c05b8c05298e1a5c681915d1b4a250488f4137800211348fc9141007613d42084127899a45fa092c3ef072a0004092812719f2395a093c48507de00ecaea8136824b0fbc00084472b3a04da085cda5037a00ec6af80fb00ba067406c8039010e02dc0008bd725de0f0436686cf0da214947f28fa90dde4b84092842d086a12bc729804b08260f54250838d1cb608343484099a5de369204bc03b1abe064c07e80b71cb2025c85f8c610132394a05dc0010e3611c401d8d5f0dba05ec05d8e4920ea0b0457640bb837602dc07281e91cb218540364099872a012c20992e8812f01b465f82ca80db06ec01d8d5f01fa369477886dd02f901ae072908280ab00ec6af80b703ae074c6d28de31ba2064c3ac403b80aa01b4729806b1b4a041c01d8e570656132c9838c610132070a01dc06d0076132c0358da5020e01b47298e5900aa4c1c63083f9044900ee239806b1b4a01b47298e5900aa00ec29280b70d4a1e0404b80bb09964c1c63083f909e2042c0388e5c821701b47298e5900aa01ac6d2803b09964c1c63083f909a60fb4083858b262a150c4fd8682817701b402a84cb0a61025e0358da509a600ec24b897a80d701b47298055016e2f540938029021604246e880970176318401b81751cae06b486a806a835b11cc2058f3e82eb02ec6308127021237440368e53016e4354abd40bb824e02ec01d806d00aa378c72b80e71ca60cac04b81091ba2149405b904b0daa1dbc24840bb800200ec0938055012e042c014802102822f54239840d1e223cfc7a180bb264e4e9c2cc8e5d09ae33ac674807115fa153c928853d0a3e50d43038a1704ce2cc204bc10b005201b47298e5917aa0fbc1f883f7012d049e0368e531cb200040ba83ef07f2049a0bac14100da01540d68dd102ea318402392c482eb378c0368e531cb2015401d8525016e)) (q (ReplayFast.packedGroup 6 0xf4038892b008a016c49287cf1ce601b655189be80b7136c036891d00b63a4425e8d7280db381c25e8d4880b70394a9d40459dce36f476f8edd1c163a5477181bd010e10bc486403d8c121e8402d8045007a39c46548e96808b35d46968d931a9601146c6405b8f4218245f98ee11b7e3834772804581ca021c0de91b6807b2d4425e8dbb1cd23a4c76c8ed31c1201740de80e5048e11940438fe28077009c313951c802b011c0b6813a80131f443d986730ce219147ad86872a16192431883ef07c20f7c1f2801509ae13e4906810d09ee53fc8a19123029e05ac01d857f0012495201dc41b021a18c41048d0303f65414175869d0442168c2bb802f009e44ac2a3842b085a011468389d9025a00f41a5803b11e24f344c889b6808b30ac4468c0d19fa4b8414786af0efe011402acc691986326a022c4ef09e212f42968c92807b0bac1998259007a31c4615888d181a33f406c92e1051e06fc35890df0de201ac63a852d18e500f68ba89d48077238c4c8899a802b18c432283e50f661f44ac894ff002a30d410484d307be0f84a858f5b025a1a1c2ad83ef0a46483401d932f00e61024206944329b6547408988c501a609dc27a818706c20a9c4fe9131008a182401e8ec11d7e3b0c6fb853312d500f637f806d007a00146888d0f1a260104391403d807a016c0ce805480db297c510890a80b700f46fd8df901ba122a02acd611a4a36046a08d8500be06f479b404591ee0adc090888514e500ee3d9920d0a4618c432283e52b2253fc00a8c3509a60f7c1f086730ce23d6c343950b007610642b8925527c605ba01dd20d029e18c41f78f170a4e18ac01d8221148609dc07c8b8702de4cfc4849187073a13ec0e2842d09323cf4022898f00aa335c6898cc11822037c51540559356016c6434045808a41d402a806d011e482c6278c410ac23252047cc0706023452036c08f19dd015602a806d12420adc0478cc519a6339c0f19094811f482c6228c3b0ac23192036cc63241633b202ac24900aa321c608805b9896158461f4055845e24ba022cc0d18e233f490582b7032a30f461d8247188100ee029816e8067031c0e981130059005626987d10f6619c47ad86870afe0024387840907920054186950f267e05ba00ac3df1cf1004e20395908013154c4a340019bc60004286806d09ed00060368e550076357c72d8e59001211942368e571cbe00040098c610066261434f86cb09a60262009ce5b00da395400484651cae00ec20680131ca6134c01d8d5f1cb212f40368e55016e36940b880fb2522040467540019cb200ec00083ef0d4e31840098e5307ee39747d184d3003e05c403b4013824e3c3a004ce591cb6002472f80130d4e31840228015017633aa022c0091cbe396400986a718c2396c0368e5501c633ac269810a8027002472f808f1ca206fc72c8e5b00da3954043803b1abe00040098c610066037c4c2805b0d421a9415682b31fca1bc47248713012a01540e98ceb0a6637441458e57032605847f68e528027002472f808f1ca2396472d806d1caa00ec6af800117aa01140598097055a0acc72487130df2074c0eb8e111ba205c407e819300264bf47878e5d1ca6157c1c7871907621d4c36440138076357c72d80091cbe00040478e51008a02cc04b82b30e26074c6e8819301fa06fc72c8e57002a1ad467580131ca502ce72d805d0591011672d84831cb200ec6af80b717aa039c06c80e51cae33ac7248089008a3eb47c9905d03a6075c72e910902e23c4c12d8e110afe4a4472991e90abe0afc25e88b8812f396c0048e5f0906023c72881bf1cb201b472a80870076357c05b80010d6e1e547f286eb012a33ac0448097032637440e980d3058639241b681eb0a4a14cc7868e56812f06fc0368e55010e1adc7f287950dd602546758fd50ea202dc861806b1d9614947248e571eea3e4c2098e5d0166394a04ac1bf0076357c05b819d002a44ec03581e704ee39241b582e88013023c72881bf1cb201b472a80870076357c15d80091ca60254675803901b2005405c80b500b7016c04b40b98076357c04a8ceb01b2023c72882bb037e396472d806d1caa021c05c8c6100b63f5477882c881730fbc01d80091ca6396c000804b024e01da04ac0091ca6396472d8095017202ec63040b980020ffc05c8e56812b023c72882bb037e39640368e55010e00ec6af809518c2016c01980df012f3e7c4c240958012394c72d803b0027102404b4009811e394415d81bf1cb201b472a80870076357c05b839f097a025463080130012040467580e3024a10bc72b84cf081a20ca092c06d1caa0e3c01d8d5f00824a32080c43525b9004e0368e55010e39640478e51037e0aec04a8c610076357c00980e319d6036421a8bf90d6d038e1f78ff6802701b472a80871cb2023c72881bf05760254630803b1abe12f41cf801301ce03640728e5719d639240228f9320ba39742068f231c2215fc2678ae2816701b472a838f0076357c25e804107620eb42af842d05e23842009c06d1caa021c0df82bb012a31841c7803b1abe12f402080b71faa1adc8a286c50ea23f7437583ad085a10d46758045226202bc0c8827700d642fc724801323c20984723409580b60fe406f8f9f0201023e72c8e5b00da395401d8d5f0002076404784752366391c04a8e530082) (q (ReplayFast.packedGroup 6 0x98422088e084c31ca409788f1023a271c28189d90cd9097e09788f1023a271c281805b022a27743308f6f286e21e212dc9dd023a271c02d8115025e23c49f889a2825f04bc4ea8f6913ba198408e87d72956016a116c12f023a1f5c02d81150cca4ef47b74141a78e4c8c4ed412f80b6045408e89c702822654097887505f61c7c3948feb0faa3c1c4ed89f713460d1411689bd04b60d644ee425b823a271c02d811510ea27dc4d189d50d0e53145318988845b04bc43a811d138e050402d811505f61ca43ea8f0713b618bc27f822d132a3c144c4871f1fd6275412f89dc825f04744e3805b022a050409789bd278e276c09689950cca0bec38f87211fd61d1499189a3069a1ed47748f6f06de09f44c4422d82822654332805b022a1a1c4d187b51a0e3dba0a0c05b022a05044d189dd05f61c7c779932b041b14348ad4141823a08b41a0918b13b627741068a6f0282459a106c11d045a0d048c589db00b6271c0978875101e05063e687212406016e266805b13b6005c4de811d00b6276c537863b0c9e1f3439b89c71c3e23c41a289dd036205e40c487bf1329016e02d93230282016c34389dd023a04b44de89c710ea047c26e80090f6642c44e685a113a6152422487c313662ab44c4405b823a27744de89c7134609940a0805b13a616f44d189dd001208344e68b1d232e262202dc14100b600244e6405b937a277412d91971346204c4088989161e2d5c02d425b8ab6268c4d989c304c1050612d9323134626f408e89c713ba0504132cfdb11e1050612d811d138e26f408d84d913ba04744e39323134619141aa92a5132a0d843dc8cdd0a1a13dc6ff84d7093e3cf40a087b51a2652c4140898884b726f408e89c70c5e04b443a811f04b607940f089a311e21a1c4ee866104c9096e12d811a84cb3c0c131c5db1edd096e43a89bd023e047443589c683771a140dd406b837e01aa119d319197505562a78cda806b00d40aa422b882a14da08ec9dd023a23c4aa589a3046626f4a6a8121045508ce4ee954b1346133408a82fb045708ac38f89db1de61a143dd422b85f621a438f8ef30e564cac1159386823b04744ee422b8b4214342f9863f06aa3d64183822b0282160c4ac89d2823b552c4d1811d06aa0644292801713b65384286932b25562dd46e387ed037a0394390875925ea0bea112c3a3023507c68a18774823b04744de81f1265628b43f6411d823a07944e3836b029e0c3478c932713b507c6286811d03ca271c1b5863f029e150c26684cb0d0a150408a830d13b608cc789923f206e058ca97411d83e2271c08e8b3b13290476292811d137a371c286915b09f223c40bc92530a061d143708325286107c628c8225285623c208ec3550c7e12bc4e3812d03ca13748c6850d044a23c408e92530e8a1d24370879303e108968ad84f90e022652106c9dd0012270c4d989cd102619841aa822513a6174c4e387d719463c2c7eb872d0fda039410642258cc20dac00489c3136627341128261061a096c4de42618b020d5431f86610ec6279212dcf7715be23c2112c009138626cc4e693270fa21f5c2d08f6f1262487c08a839f157d08369c3932b125a3d6423781c1258d07ae0968837167107a653d89dc83af2d3c64741c7919e13845a041c5a52201f4a68863683872ce409683a7153d06ee3438920836b2e241a78ad0833f45c41db4193885a2bfa0c3d477283500262df800882fb2b348c792ba82eb545c7cc829c82c3014c6d1415d9bb21fcc6fa413b8aa215f209bc35d253d049631893a8822726344e88211146502664368098821b10cc71c410b8cf618941994109940230c2080c50712bd03f60518bcc81f30ee458240e3867e0a9422280a704d200b206fc52122b5031e948899e817b18c46cc40bb9616005a05cc33d04ce0d6c19b40b7890a3702026c04d021206a409a40b5868e02a40da8a24816732141228e8a815f067c34a409990fe084443840978132025c05789cd14d628ba057c099012e2d5c451409980e2025e1758a09044610cc1878e24812b51245b2408f987237341228dce80b74f6c39087450e3e1cac49693df23a252c49f48f5924a60ae416d81cb08de14a405e403d807a016c64e824b1c89016e128824d18b900f674c8c79049e38ba007d20d081200f4004800f062e0024007803d007705ac0b687dc801f003c2bf8f5b0e1e4a6400483b70b762dfc33c86710af6154c315803d00b601cc1f0840d0ffa023c1c38a610075023e5bf90e70075016e0048313007b003c01e84090afd00f6007870f076e00242f680af081215ec2a883e10856103401e403ba93200ea007c409241a18c4024800f0ffe0f7c9d7802d008b30d427b403b825a22bca1d86391169003e204800e806739dc6f7400f807605240148027004229d4533803307ca0024206800f00e218240a780011d7a3adc7598daf1d520ae44928469097a35ec0848df51bb2039c60b400f9b3e1e843048a670002003c75e829319523a2a007cd9f001e4ebc01ecb1b165900ee01983e5009200247d38075018603146cf81970c1a3d6c73f826d00761e840cd8d7c807701c41cd8d7a806700240198149062500ce01d84d70a1a10341f080f9005200840138a6707ca012400483ef0c12367c13b830f062654741b5814f14ea01cc0b681130066034c27a94d9054e) (ReplayFast.packedGroup 6 0x8bc5b841379ace058c69e4099a3fe006c030830b027202b434380910f6616848c483ef0c920dac0be877511220bec392871f0f3e1c147f59153013209dc0cb8137000a08cc203840b02a6232c1178c1d1ac617e46b24153800a08540ab920b02a6178c8c888ba82af001460a8c19184a309c12b8c1d037a10fc169828d02ae2e441c34137a3fe0c2c09c86870c5e0a5c0cb8137052a1ec204cc77507de088c04c8c1b1aae34ec69081bd0816355429984f12afe173a0bec68702fa02420abcc1d183e017c616890d184d04de15d823d047208ec11990a7003a337a02cc027263a08e415d401ba3fe04dc19e8061061604e4056868701221ecc8c486450c5e01640ab9527034a103c20383df07c20aec00d94d903c20cdc53b914303a654220f0c269001a1fc20d2c33d0d0e19148ff830b07c20e1ca93833d29b20a24259833682af018404886870f6602b48ff830b0272016409b833d0c5e0de491d81e1081e102c1f090e7052e03da02cd1ff026e1a1c8c487b3044601641bc81e080b347fc3439189044604dc19e87b30c8a0fbc185862f2a4e069402c8335228614ec0ab81e1881e0aea0abd1ff04460c2c1b5800d20c60af483a95cb01aa03d43ba80991aae348460d8d551a7606f42eb815680b318ac179840f080e0f7c15d936b001a01620d2d1ff0d0e46241118137067a1ecc1858337127e450ca84840f057646543ba80991f9e356209bc23d265a32f449f40ed847a4cb465e8a76815b0184056409180c20244056d1ff06160454266839a8123024411c823b005603441f640ab815602b40cb90a68123191403091ff061603b4100809081db0efc43d40918c8a47fc04880ed032e47fc343865901da1a1c91e85c281db0c2c343862f01da053406783ed026e2e52076c0291b3e0fb483182ba81231dd48ff830b00c2078443281f1099e460c34386450c5e097c19e82c707ce444417d87270dce0b2c04881a501da0aec5a5923d1f2903b619e837901d906960bc81a5130204b2165d1ff0616219408d8687051a0b2c196929f01ea260425342cb933a221c66842c78c8a0d8a146c88508b62062076c0ed066a50b4473828b0f49097e5ca836283e31a1c322865923fe0c2c3179103019e11fc0f8814d09ad07c626b810f140e4c6a0f0c64500c247fc185862f03c23c5c1c9825f03e2332212fd1ff0616534460e8d671aca09561ff811a83c301848ff830b03c2080603e807b018a1bda0f0c11b0c3a442c1df8d63183a0fe46b341b19aca359c1f88d6282cb07840b241538a0a08542f183ab0acd01860a98060826f414409b41538d0e191432c85b921620d148ff830b0c5e054c96887fd0a3a06c456d84a3086e03d407782010cf60a342f841b1a5a2147c8ff83450616353c3fe811b0d0e191432c85a10c5e0b1c78284cb04460b3c03181b105963ec40e382151645054e34386450cb216e485885a1068a47fc185862f02a6097c265839f05b6095446742db8c5e191432c85a104be046c03182cb09ce2d6458c8b6484bf046c167806304be0b2e6a782cb1e0a088c517821118b10b3e467887d04ab256c26141538d0e42c408d86450cb216e48ff830b15b6127c1e9825502a622cc91888be82a742c424f86450cb216e456d811b09ce0b3c5a08b0d22fa054a167c11b09ce0f4c9188b1f042a1d6c21c4255918e2d6459c889704be085421c406180c21a1c322865923fe0c2c12a82cf0b86371408d88d516922c9c27083a3023e141491542cf84aa1a1c32286590b4247fc1859189097e23545b88b4913c6085408f926511b9095634386450cb2168412a918916e2498c5be42558d0e191432c82550b850b2e6a78f0504462d5c62c41538c8a19642dc90b1085a0e9456d849f07a63b52030c0610b021a1c32286590b86054c12ac3450d0e33620a9d1ff0b021a1c32286590b860d14185862f180a19ec2b584c516de05348c188e713965052030d1ff0616054c92785a10b7e088c25f8061143a28bc165888284271c7c0adc6410e821622030d1ff0caa1684185862f04221604320822f287e166c392879f0e0a084ca518255119e0b4c030815b29fe1eba146c2a5156e0a6a0bec40f0f65054e8ff830b0d0e18bc92785a10b7e12fc1468f0502fa085445f8b0d0c8208bc0a9417d8b020b2c98788ef1f9e05f2165c22f0c8208542a4811f25721e9c2c4428da3fe0c2c5a088cf023e2dec5b984bb24821e9a0a9c5e323221e643d1872b0e0e1ca4184825502a60bf200dc02700363d8c9b541f1820e24f49f141b1868a47fc18587fd03620a340f842c99aa6355c1f88d54857f169408d42bb93d6220412582451a99023e0478c3d047e30ea15bcc5102390ad69608c7e85670b6451342a9950a201448b42a791962014431429985320a9c6f0824d1bcd0a9e121823f1bd90a666ee8ddb048e377a149d3e906aa4aac11f87b6851f47c45af427d969e2d2a13dcf4d05f509b62a48c0b042a169c91c413f8e6604fa132c5070242010e10a82ff0c0a010c3934261a86e0eda12fc4e709c22ce20d3cc6f023905067ad8dc4825f082408a8c98823b096c09788f1023a271c0a081e110ea4c8c0d0c9db00b70cec02d414180b6045417d825b025e016c08a811d138e06844de81410271068602d8115025e23c408e89c70a061c9c37381a102f2069c3c9825f1366))))) (q (q (q (ReplayFast.packedGroup 6 0x32ac14385091079021e09b8077101501fe03b8137101601fc2668115026501fe03b80830102211c8a9873d0dce3e2a03bc85300fe01dc8a9882280ff01dc04380850e761eb48bc85d9109e208c4268857010602142f6951904123dc203bc0b700fe214c19f80771076215c0ab8137010e02144048509266e48f442641578d0a212203bc661026e01dc41d88090bbe45ac0d140b7825620b203fc12b105a055c03f833f02560bd40c693e680ff055c2868857067e17bc9c580b7025a280403f40b7826e021c04288091092214c4ff807f03c61ba499b8797109a02dc29c415790ae0cfc2f7938b276e13dc213807f90ae04dc03f8087010a2024424885313fe140c37293370f5a21342ec8d0302c904de42b812b14a2055c09b818482af04dc40e882302ae216c4168083010a0c8439b874519e608b20abc15706aa0d644104157826e207c4128083010a4a6c40b413782ae0d1c09b817d831206ca09bc137025a05f442981d1010e02149d2417d82ae0d1c0418081010a20b40c18cc727f605f46654183905a055c0438081010a060c9d78cf506ca343c0bec85b069e208a0b2c155109d055e0ab80a92939055e0548083010a212441d85010312214c41185df22a104ce39c91528257003442b40778a0614044014033899a05940cb80131eee04cc48a8077026e04ac18a801711b60d8473b8e9d18f6058c019412b89960e4c0b2922f1516132c0958115026e004c319817d1c32083c0c380bd076e02640ab417d8c8e065c0998915025648bc01684cb002604dc5b1821b21910596265812b032e04cc48a8165034a48bc0be41a58726132a0b2ce23072605f203bc07701d606ca09bc4cb1eee133432283930256065c0998915002618cc0d2958f026e05f470c91f3144a061c0aa8140826718cc04584cd026604ac0d481b10c8a132c1c981a5005a38643388164836313340d4812b0266022c00986330362191c2aa8fb9038e0bdc0fc91f3041e2f0c2f68aeb0995071e045813307d2519a0d8c4cb099a04cc00981b123060e4c78b822907ad06c67bb91430116004c658821b0d1906960cb8a63002648f456d404d845e2d82022c3131d65004e1f28013034a013404d84cb078a01143d086090626227a026c4cd0c12069400984cb078e0f1402283ef04ee06c40c8804d05ca0b9c11d83130b82555c03a8eb71d7a320c83582731a1622dc3ec404d8362069400984cb078e0ed40228733032e0e2473c804d03860c4c1c541c3a0720a920d8c4cb00260f14399804503622de20d2ca59034906c63e48afe80670d8401941a5802e069400984cb078a0e7ca4c873316562dfc56c9557243d0696009804509960f141e383b50e6606945958ac7164223445ad81e50a02272454083251f020d2c50241a596b2233c27488888027132c0228012827f1914203830d0cb900860118021026d01162658f77027e0694006873303622bfc02283b5078a0e7c65981971d9227e4a33825904d20f946528b7f16f218243d095570b821e74739822f13ad069602283b51966065c0e189930349070e0d883b514462ee20d8c045076a0f146598197034a4cec4fc41a59eee04fa0bec02d28ce3d22022c17d078a1ccc65993af0c664864022893a82fb102420383e50e662bfc0be81a50046032431a958b046e0d9c3d98379181e20520d2c7331eee0f840be81a507ca430449d83e50e6632cc0cb84071eee2bfc20493af0c6609a448f867109ee1ecca4087a10a2a06820d2cf9d20e245048d9829a82fb1ccc57f83e107ca4304204840703b2075426b86450f4200f44ed4165a3e62f0a0abcad91edd054e2e187d0826f00b49008134821f23b408d40ad8786061204cc9a124ba0744a26403d8a2a4c7c01e4091aa2e4c7c14e4063827201867d3899e801b047400686870c8619642de806123fe0c2c048811b0132018cacd94d100fa499c03d85170b52030c00e82c9046a06c411f8d711ada0fc46b740638d0e190c32c91ff061618bc2c58063099a521caa4406381321a1c32186590b7216f408d91ff061604e40568063038e30a2056d1ff06161a1c32186590b72233a04cc6870c8619642dc91ff06160454266926e81230034030809923fe0c2c32186870cb216e42de862f01221334aad858b2a91024610a91ff061604e41cd80910eb60f4c61285171aa5024604885a102360e9c9318b4c812347fc18585a102360e6c0488139042a02b44a884e1087102b62d091ff259a085495c86d7061618bc0b282ff0e4a1c9c3cf87771dee070c6668f452a51024604888668133085434386430cb216f42d091ff0616046c0318edb11ad024645f887d0a0e010a006c0910d0e1ecc25f800c80b308541088a0c8037017ca98400d81221a1c3d9840f23fe0c2c04c8061027202b404886872312191431794ff001a088c15d9051029a009c014810f0ab1003631791ff0616191404c80ad00c204e4a7f914300361a1c0489189032e01641bc8153001a3f7c52e81571a5e356c09b831b1121055e0ab822f06b22e020abc22f1509054e8ff830b027218bc32294ff2286054c1544137826e30720a9d1ff061604e43439189032e01641bc862f0c8a53fc8a187b30b42054c10a82fb0e4a1c141698253045e2e04699896c80b30e1c02c8ffc82a7450c09c8153183a3024117896282a7450c09c82a7026e) (ReplayFast.packedGroup 6 0x1ac29a42cf8c6612f45de8b38858f0b240858621058e0b2e0b584d6858f2eac31886330622226215ec2bd058e028c5d342c9821618cc0b68138858f102408542bd8c622fdc5e084e316b10ab614a8633021618c408d81a5055a0af4abb8bf0857b18cc0d2863117ee2f041f98b39074e07aa156c2bd02150a56337854284ff09fc14a957317dd0a56207810a84ff0a5408582ad17de0af45f5827f17d90af6079847685774bbc89e92e0855b046c1548be907ee2fb2154c10b0c6218ccabb42959732042c20681fd8c6218bc2e4862f0c6207f213fc10b221e103c5f4827987e2046a085c62f034209e408586310c5e09fc1548b8d052a55b45c942a98c6218bc12882452ada2f7213fc0970c62042c13c862f17a60a54ab68be484f3042c04b86310c5e1704aab8b9317ca2f7412281a08217025c31886770c5e19d413f85c12aae08f45c98be504f2042c5e7829d04962622085c0970c6219dc33a81f5021509e631882770446025c5f28bcf04f22f7a153c11d05132d5c258427f854e09fc2c98b93023a092c1448bce854f09fc04b859317c909fe04b86310cee19d413f8097054e2e3c3178bc5049e0682153c2a904a20a9a154c0970c6219dc33a811d049a09fc5c542a78c5e068214bc0a304b90a5604b8249048e2e3a144c0970c6219dc33a827f83ea545c085ca490445025e318810b0446025c13f862f0c660a541448433013628641f28296852b0a5413f42978c6218bc08d85c908be137c5ff410b851a0a5c04b82e7241a09fc318862f0b92117c5f78313054e53640a59579094e2fec28d83e9021619d43cd42a787d609fa14bc097241a09fc038828d052e0faca6c42978c5e18c42e4811b0c6655e40d28bfe852b18c431783e508bd0a361f2827e851318c4317956d179d042e08d86310c66100434c816e812f042c1448ccf0cea19dc082903d04fe0b04ae59105213e16dc1f280968217333c13f862f061e2f9c31886230cee19bc33a80171cee042ca8b90532add0a2681e862f061e18c41118bc712fa444c089835517cd076e21692e0812f18bc318809704ee18cc08d85c908be2fbc5fd8b9d17260c5c1fa896f029e2fd455481db135509fe318862f0b8218c4317955704fe18bc30487a118050a1e5b985f516f509fe0388609180609fc31884e316e109fe318827f0bea0a0e2718b7a84ff18c42718b7284e710cc5cf41378f0a19b43f68136830717949ff40ff8cda1ca43c287ed0e5a18f42a48f01270e0bec1aa94bd1fae1cd407f85fd0bf605440c1426d842a4ab2097c8a3025e21a212fc12d0cd1096e1a3849284af0bac71241eb83d6255a08cca1d02322d020d2c4df034906c60d889e684a72a9c333826c846f4e0448c401b99e2006c54a8cfa846708bc08e410d84460432116c09509b651e20e3c1e10422071a114ca1d1206137c080421b92ea2392100c12d00e250644c141f380e60c4a0f8c96702022d020f2c4cd1d5907862f08aa083b319245b441bf839605720c3cd29189104de9c3932b08de0d543a587290d360dbc1b882f91eb203940e0818680ab3b3c2968e00800f001c02a406b837e0ab403586f1026d07561de813a83a753347df85530b3a15e20e6cf232b3e15fa0e3c9010202286a0d8c5e1151106be23481a2835b088c57f41a98c6223220d2c4e51671016e02d90cc806b016c01a41a380b6430a0c9c05b281d061e02d92c68307016c978417180b612320b2c05b24f5057602d868e82af016c35f413780b64242099c05b0d6d04ae02d8794824f016c7f140b7918629e2048d319012102d62968de880fb03cc78984a32136217a037c341271500be08f9240803733c4381827f1c49001e003824504a239ba003ca551d29000e7fb8d0b0036035407980f11d663a2405a814f00de01f40b3802f1bea36bc75b85331a16000c0ae81ad1d5e119421880070ece3caa003c7571fca10740038800800706f489387590006409203ec01b016a01bc6fa80f101e63fdc6858d7b00fa07cc89d86af0d9e02dc9778dae816f342c6bd913b0d621bc47598eb70eaa07042698eba816b006c0788e89018a030c7fb8d0b00f6145c00e801f1c720fb42c081ef046a000203ece891a1600be13b8281249640d471c401b816a3aec03c8047005e567484d807d1fee02dc0c8801a816f053c7548d7b1d6e12f46858df503e60704296928f224e10b4415819304ee11cca7e84cf12a5006e05a8079008e426c017801f00fa3fdc00d83ed03ba3adc71c8d0b0b0200040f78e891d76053c6fa8171038214b40a5912720ea387205ac079008e049c03e401b80f2011c7fb81af032201e4ace801d1fee016c23180d11d52342c23c848108fe11cc7578ebb1d6620ac1c780dd21ae1aac3a6841f262609d41978e9f039a006ca8b8000810f070c52d40839c2e12b42e3408189c2046a03bc1150169016e03b805b06d6005a02dc07700b618ec326807100ed016e416805b00ee026c426405b8f9a1c84370807701022074a1f805a810301dc041808105f20bec1048115076e07449aa88091f16210a03fc1390c66552203bc12b105a01fc03b881c80ff01fc095825a810b3e14814407f8102021416c8211050501de043807710ae04ac41780b710961a1403f40b783461b8c7b282fb29aa0454266884680ff01fc03b8825067e021c42b862f2716)) (q (ReplayFast.packedGroup 6 0x30d20f5c03b13dd079e01d88a483cb00ec10741e1807636720edc03b06ed076601d8556838b00ec7c14011807600420dfc03b26d506c601d9546834b00eca2141a3807653fa0cfc03b29b505d601d93e282cb00ec981415780760dfa097c03b1f1d049e01d927e823f00ec8f941198076473a087c03b03f5042e01d8f1a820300ec79240d9807619ea05ec03b0c59028e08d8577098e15442a7910a8063046c08e8031041216d4451409b80e204bc001403180060edc018809b033e3284a6783cc8137000c1db803103a201c408d809b025a06140d286510f9a2a2c00b8345203251540d883590c05026e01d801715d20eda018c003076e00c465686c7194101f631d864b0fa61ea4080897312da25e42a685f50b0900c600183b70236026c26f86490bd64e5c1cf807107ba0f3c018807d0ca21f343b980a3025a4834264811b0cc6137c32887cd0e6e000c2a7825f020225e429f86470dea1b4a051c07109be19443e68721002e02f408e943f0451026e08e803b000601c408d83dd0c920edc2f59397079e00c403e86630c7619343e687370e4231dc00b8b53287e287405e83430456097c29f8a6d140a0ddc1ba817518dd01f65a6807109be028a018c00300e219242e3863b08f6151c018864d0fa61ea403e809b014704044b9409b93762d1c492927c80fb19242e386090006046c26f8a6900fa00f44dd4031800600c400183b70c92171c00b83430bd602f408d81a500e24e5c3518239023a026c152959f150d026e1a18ff718a2303c1c0923c806300ec038863b0c9a1f343908663002e0edc2f581e10f0a04b437e88fa805f11bc0d14003802e046c001803101b2026c01788d31e322d12017c09b1d5a3bb43e6872102160d14017887f26b604549528071119a028c447402f81363ab4017410ba4de0bea017ceed0f9a00bc08c40d98062026c324811b111213ac0f28115021e21a2018c9b1023600c4aa581a4806318ec04d8031157a193a018cf77000600c4324845f00762aac1a28869022a06dc06c8d9d08aa1ff206cc661040100c659980038006026c06c811b0062047c08589d0823f046c08f80d9000600c408d84e51472459a08fc11b01b2000c018809b1382042e2da889a8063026c01889c10b6a07aa018c1a5013600c44dc85b503e100c604d8e1f12cd000e06c809b0236000c5ae89d11dde1f343908b11023627445ae85b509ca18ec1ab82091291000e06c809b0c9200c41ab800306264e7c28b803302360f4c24f91da80073ddc06c803107a6192408d845f093e17240018400806300ec08d80d9032209dc1b586490bde02a408f814f17b2465c0d2810b08be1724782803106fe0dec0b492572a2e0a42018cc831a1637d401887e921b9047e06c809b0c924e7c22f85c903b1045e0388b1281b301c4589803980763bea001c649021603640a78ff72a72000c0b58038821705b422f85c90005036604d811b09ca036408a816d02ce31543fe89c10b6a21a206cc11b099a137c04d8b4080730dac68d8dbd1b2a382c01c819d01b206f486e81e704ee1bb45998fe503b501f608d807d034a098428b8495000605b4266407d8c92005c33e807d0ff901ce330807281ff0d54a2340fd9c360472074c46f037d031e2118442814740443e6873720ee32bc1914097874e046a039c0ff026d01ae01d8caa80c71ef43c6815702ca017c18140618382049a01dc28d0c6218bc5d7845f03fa042c0308d9b007619dc3378675052d018608d803b0c6218bc1548baf08be2fd41f88bfa807718c43178ad50216103c3178bff0c62555c01d809717c62ffc08586230c42167c5338bcd049a047201dc10b0cea19dc13f803b0c62088c0249139012e070c7fc862109ae042c13f86750cee00ec3188223009244e40fb8a0b02da0184035403b80c6028c01d806b0216103c5ff403b80c601ac01d810b0812028c318862f179a2fc42af8b7880c701ac085840f021619dc319807300c619d404b8677018e0a9401d86310c5e09ca063c0731f4e042a039c06b007609fc08580970c6219dc337862f0cea05b45cf8ba304ba09344e7855f08122e9a035c10b012e19dc33a8073022e01aa039d58d021501ae0858ff7021609fc035816d007619dc0db8073018e03f401d86310c5e10ca063c097173e2e8c140800480e7046c08586310c5e18cc5188a1f120a0e9cabb8ba680d700ec13f810b012e18c433b862f0c6619d428b9291018e0a940cd82c904e50186085807304fe05ac04b86770cde18bc030403b807601ac13f810b012e19dc337862f241a07cc87290d8807700ec035850d0be618c408d80a301d24bdc5db40e98076028c08580970c6218bc5f18bff0b8a3fdcac685810b1e2e6c5e681ef17b500ee13f810b0c6219dc337862f0cea00ec08d80e902da2eac26f811f0b92097208fc6310c6616bc5a040e9821619d428b81c515fd00ee035850d0c6609fc2f9810b0cee19bc33a803b05922eac074807104ba1f3c20b8545070903a613f803b059201ac08580970cee19bc317816b00e6018690690e5070e1f7201dc06b04fe042c04b86770cde18bc21d83870076042c33b863300c101ae13f806b0c66042c33b806102161884165406b82160ab4206827f05920ab414a86330be6025c15e82c7059e2f8c5df8bfd17ee03a42338bc11672047c090880712c2) (q (ReplayFast.packedGroup 6 0x32201dc1690625006e26583cb07a2483408383bd005a18a48ae807f1f623ddc00d85ed0075006e01084cb079648341e883bd020e457403f8fb11eee059c305802d03fe080c05880e101a20314176801a81c3132c1e5920d07a2041c8ae807f1f6256b4a2e84fa80ff18a406081cf029601fc064c03324b1004e1f2802100261ccc13082bd1eb6000c2e095570a92008400182a7044604342b18bd11eee1e7c16f87708043008426640259c52095462940218c8a009409f8021001a556c186807b0fa206c42e1858b0b2601fc01982eb034d0096006802101920094114812902623ddc32283e901c2135c08088c102ca132a080c645001a0084064802504520fa47df8197027e06c408f84fb275e132c2f78d010545038600680210192009411483e9025204c42aa8f77027e43dc0a584d30fa20404a338c5f09f100960988f77027e008432280e1004a0d8c87b815281c304fc0108ada819304745288021044604a47bb813f022a19140068245064e074c194816d01c23144093812f15b6032408440e1801a008408a8f77064e088c12281d3065205b409f85c30656164c16c87af01c2314c12a8140865704fc08a8245001a00847bb832703a60ca4111816d0b86164c3d780e10aca05042998aba86530084111800d0fa238942d08d1f15ee132a193c97d12d2044c9f888de848b003417541d38042088c098813f001a074c0b3816d00f21f4446c85ff0ef5074e0108223025204fc32281d302820384093812f0192042459240e1827e19146288c6f02d2195c26b847f01c2132c7bb813f0042003454e844708a2036427d83270691074e010822303a61ebc2b28533144d074e32281a3024e04bc06483e91f7d050609f802118ae38fc7148119048a390470985930b8504fe09f84bf0f6504fe265801300421914111800d05d604fc65387d1034610540d3413f80260084322813f04460034175865702da0f940d182b6827f003409f84ca804300840e981408043074c32294a70b72153c1f486710ce6133493a8579004216720e9c645001a0ca4a5385b90a9e19c433984cd03a615e4082922886530ca426583bd1eee19140458bb928ae44ac46084d686533d6c8c184fa83333344604825503310b1e55285df159d083e9c080b683c30b1c10741a1852e127c6844185834207840c241a1845a0c8c0c483551c360682086c31302190606060818124b50c96190883e86470c8404d41858642061204ec0f901750226044809c8643194ca4f431d89f20c6e29184b885030c74116420fa70205120e3c26105be3ce2041cd03010503761398f6e81b7037406d8d6e822f342474282811c69037e0e38661022e037c3b0820e862f0f142d8431186060472185c65f05920c2c7878c83116e3ada185c65f05921504269894280cf0fbc033423587de08d208dc3a102350c261fa811a860f0ff408d43038b5a046a17fc5b302350bde1fd811a85e30ea408d42e987ee046a08cc403023503e626c811a81c304640f94025804a03e202dc05d00b500d6070803485c7199465c42df85c6296416f42e38176141c10042df835a140c10042dba71e02b20f5cb4b263a07ac08782f6859f164c637401b803631bc06f42cb890e046a07cc02b01f1000e0018b78846f000c11b410d80060432164c00311b506d600181b4858f000c56c42bd80062dfa049c00301250ab600194288553000c9a942978006146a14ac00316550a4600188b08337000c0cd428d80061e82143c003193d0a0e0018e7684ff000ca4c427380065132130c0032895097e00189a084bb000c42c4235800613ba116c00315a108ae0018b2c841f000c4794201800625da0e3c00313bd06b60018b6a8313000c5c4414580062a3208bc0031369037e001898a8177000c5a840b98006497204cc003013102b60018b828137000c51e40878bd60eec09d407d850e2dc2017c0e5055e00ba038c0ff0a5a4fa2018cff71e46021a00bca3505b22b2a001c003002e3d6c04d4017802e0f940184017802e04b403880ad151602e403e8d05130501f608b8017000601c403e40b9822e02b400b800300e2047405c807d83a201f205cc07114821f4c3e587a90e5602ec51b80b91a6a28fa05dca8b0c7604b403880bb1512406c6359454817704b42f08982817312ec4f440ad800602b405c81d1076e082405d40b980e2005c03eca410f9a1c8405c807100fa136c10740ad802e01c408e8a410f9a1c840c2812d00e202b43c2822d038e08aa056c7210cc202b205dc071114502e60388a410fa61ea408e8925169a1f7c5a44017802e02ec01840ad8cc650fc51d4017828a000e05681ad002e1ccc001401780e2138c05c80df002e4d3c5bd4017802e138c283896681bf138c5a040b9a83202b6141801700e240443e680ad0172138c4b284e31a6e2cfa05cc013000502b600b800300e240443e684e312ce1c849a48a470e662c7a00bc0172a96138c001801716ee02b45998733040102b62718b7309c6000c038828320221f4c3d48017023a1924906825d097629fc5b8818917c202b406f90e6815b062405c94eb139602b4a16862b1e5208d4ab7425d89c631ac361422b845a4f82114d21b1445083ea6a895c83fb0484a7a4085810a53220fdc4c3145d07de0908a1c80ef0be417d820900ed00ee01d889483e700ec79f41f18076) (ReplayFast.packedGroup 6 0xf403b812c807b010c5a0811d16a600345588355007a4f7c954823f0d0100f60068ab106aa386c50e8293108a17cc49280030bda143400485b90a9e0fa496c803d1dfe075c0e284f88087010c59c811d0006542c2d08bbb169901de528800280872d4c0068ab103c6156c78e933916990066006839b003100fe04b804280734c9c001400d801a000a019c2cb144d0086a32849e8033077c437400f8c7e0d5407f82431179000e0098189000600cc007812d007219843368729064a097400c820905520bf2001c1450176000c1008665007255a2001c1450cca003c0968021007219b4394873f00ee003c01f8003028a04b401c82ad144100fe01c8021028a003c09681d10cca0202007d54b001d0086010800f068609dc05d822b0a0a00e40c486610cda1cfc394803f064611740a2403f807200fa010c0bb0456141401c81890cc20202007c02101060b7c01c82a92702003a010c0210107020c1908032810702ec1418083045a03f404d40838506051401c8281045614149c08115121e0b8a032c22f0d0100e605c825f04e6065c01c8099247a0194007c00f0289019610080bb036a1a2c0fe8519287900e6139818900720264154836b040202ec2ed863f010e153c9248647010606a4a6a82c50e3e0e7c178872b272e1a246bc831302ae053c6b8816f185201942274087815a062401c81ad032e026410080bb0bb6182414382bd023a0244a6a822f0e3e3bcc33f80b51ce1020e04e81ac81031a547b2809b287e047203fc013025901ae08e821103f5011652481f5088900f6871951907a5006600c818b0182033418e4019801e0c8419f801901860b9413390a7053609fc05c91410c0e133c01f40198032552c0074019801e00640358045007a0b9c9d7807e80d7020400c806b007b003c13f80ad06420cfc05c803d0006020c222838712365272041c32105be09641988f5e8103003c17394d9085201fe18d84f680d700640078045084e13ec27b8331234e0c6a022c06b0bde0bd419f946701c6029ca6c82a3084a0cc427d403d864200f401fc2df05523dba01ec62b05e60bd425685ed03aa3234a334019801e0c8416f833f031219840568201035a0064001803d01721dc45d987ad0fda467409282bc807b17b419f8087247a00f40ed94d9127e4a542128269051606344459128807b0cfc15280e301420634069842509f500661908201015a19842ee801301760a1408e400f801e097c19082df000608b40398188801f00f419f923d0d16552c187803f2a96006428c8045001e452c24b80b8801f00cc03f81970bb6036412e8321002602e41cb933f001e4434040400f829205cc207800f04bd020627b842704ba00b41348a772226111410e825e80ff0f94019819700fe461c1ef85411e2251ca03fc25d006618ac17a82f3221a007c1cb808305290116019827f06420b7cacb82008033146400c8033007e0114aa5807509f213dc0a48081011611e403f408b89ee13e4045803314ee444c0cb918303b24ebc2f793aa8103022c022833108f215040408205275d02060199587032e030c59282d119f20a8c344817680ff0234133854102ee081456b4019819600fc0228c55022a00cc190803f032e004c0a495a5027a4c5400c827f00fe150c33882a31526099c847407f80660c8416f819704c6042a03ac5190fce13da022d14b0296315201fc0330642004caa5819b02720b2401f808105a900fe01983210026552c0cd8139062a35e4164803f1842058c69f403f862a2e94164803306420b7c0cb803f00ea0e5c05c94a4807f35e424e85411a7e348c0a38954807b004c05d4033864a004c010c2a905be09fc06e401b8c7e22f2009c0210036004c22f8021007e00cc01e403f8042006c148920f00060ab477a403d89960e7c16f801b05b6000a01dcc271b1e04646c8401b899a50dc265803b004200f400d80130ae615d40c2803f008a296418b4045808a499c1898c7f02323ac201fc0210026121414b87fd062a0d84141830b060e3a7201dc01b007600f40b0403b804200f4164801b00a6004c2f68033032e3d3c03f92670626049415e85c70622028c185803a807b006c010812909960ef401e825d1a0500f6010801b1eee50dc104811504fe071a00dc013004230cc010801b05be045405c827f1edd00ee24f82970075006e010809928be006c698811503c100ee6d58eb102b237c200dcf7700422d9c010801300363ddca2f82c906c20c54141926718d9006e010801b286e00ec0198f77030a06047d8403b803600ec0988107007e154c8ae808b007900fe00d803b09960ef4098803f0116135437a403f803600ec0988107007a1354a2b403d899633dc27d403b820e450c81b8fb1019a20e409a83d104de18ac2be82b10cf23d9a00dc107003600fc8a180928037008401d801b020e00f47bb81ab012743d427c403d8036024c01e920d020e19e40ea802d0c8e04bc8ae857d073e3d4c0cb81150026008489580b1069203243fe84850b9a31bc06f40c984c20c5c14b82df034208dc6eb81951be1024e00d867900260084633403d8042006c33c920d020e004c8ae8a128037483408380130042132c1e583d1077a00b400d807f1eee059c06480b1024a0af42e38311051a182468e803d012503260098021237e34642e3407f820e450c7d881350182)))) (q (q (ReplayFast.packedGroup 6 0x82405b943b1441027e062802b07da009400e807b004e0314061802b0046037c0ee860f1d45020647488fd1c36037203ac95d05962512012c0c5005600941f6406b82c6052c09b80f90f5d0096040802500d617bc06c81a50252037c33c80b10182004c03a8c5f013e03dc0db849b022a06aa03ac0130ce2027433c8027003a01d42698143027a027c9024075813a028c06084d7244201d206cc02500d617bc0d280b10446009403585ef0186020413881a50046009c00e85550b26081a040c023004e00742aa80df0056519c05e406b824e00940d280b10056008c00e806b010217c2035c0250ce2069405880df018601ac07a80ef093e150c0f881e70be101ae0158013034a02c400e83d7024e037c0128671013a176c2d088eb025a05fc10780b701b20454510866509a601ac18482790276322a035ce0300d62ce4ad7956912b903660a18115041d022611181a6804b004c015801d0046009c2aa80df017a519c087811f025e069406080c3004a055c09e8089029a086c08080d8811306540a1810c80eb009c0c784f8804b00ac00e8023004e155406f80bd28ce047c0d280b100265664087812f00ea134c08b8025018a03040618089220d0096009812d1516049c05394190fb61a547f58f65156a0094a1e8138804b049c077809f02fe00946ff82cb029104e609c8ce1033e338a09cc139063e279a03ac013018606540868143022a03640cb807503575064545812d1edd06563398101032a029c0d341a581be041c3388673025e047c08780c3032a029c15b41a1823a31c400381818302067e07c813683374fdc5b6417f819605fc76a8ebf026e03e40a5417f819604ec763817f191104ee09b80970275003600682c6832b00345704017801a005a037c00d14e5000e0378002831b351c001418b801a42620c4d4a70005061600681e8830306ec0014143801a050a0b9c00d222505560aa800282df1864001416d801a33920b4c00d1a3d059e0068b0882cb00346674163801a263a0b0c00d2079057e57c800282b300346114157801a2c1a0a9c00d14c904160068104829700344904149801a253a0a3cc010005051649a8002828325c4001413f801a2a5a09dc00d122104e600689e0826f003447b4135aa32000a098d503000504a60069500824f003446c41258952000a091c5d30005046696c8002822f5384001410da2f6000a085c00d1f8904267968002820f196400141018cae000a071c68500050386322800281bf190c00140dd801a248a06dc00d1561035e0068aa481a7003449440cb801a0d82064c00d158902fe006835e817700341b340b9801a2b3a05ac00d159502c62dc8002815b16f400140a7801a0baa051c00d061902862df8002813b196c001409b801a27d2049c00d157501a60068ad280af003452640518f66000a01dc5730245001600680570076364404c8c27000a024c00980691aaa04741258ccf1add00160098003001a00ec6c885931aca16e42c080570132309c8878d9307260f649fa83d300a235542168005048207bc9498d6f0df60bac7f282770f89026600183931e42031488185b90026185a02bc003003e00ec6c88d8f1b1205fc61385ff1aca015c6b782ab1fee001406d805f0caa026403d807902d635140618d27037a026c1cc8d8b110a02746c9858d0c2502768a2846d0d5644cc96d8277034a355204dc003003e00ec6c88d8f1b1205fc6138079018a02fc2ff8d6500ae35bc7fb80050caa0fb42c085b903de355498e819e8133015c6b7803b1b22363c6c4817f184e17fc6b280491aaa08fc08e4057801a362400f803b1b22363c0bf8c270bfe3594acd80f102d6349c17782c10602360201dc03b0132362201dc5a1013635bc01d959f184e027402b8d55049e047204ec0131fcd026e04c8d89023a09441238c271522359204cc2e91b1d00ee001800d1b220264321854f0076167c6b282c32616309c124811c8077003400490230075002600480028133000c004800d013207342f682ea813300346c88c2705ee36246678f148127363c0bf91031b11022e33087db0e560d5465b813680cf00f44a6404f807a254201bd50b0005007e01b8e35023a0854001801f008e16fc2de804f00fa3ad2027c003001a047400f80470b7a00dc71a95111d0a08fc9e28000808f1f4400140378006007c32280471d6616fc203840f1d4a31fc01b810f044d00de01b801f1d62022c02780531a1235dc06b84bd00ce471411a404795ea000a00fc003001a007c3218af90cb619c433980471fee00c465a8003001a007c57c80470c86196c3388673006238d47fb88f51d620bac4b4811701f2004c50e40318062088a023c0130006007c7968eb118fe164c000817f1d4a443c75a8af90b02022c0348fe71c6a0ad402892931a123eec34f829e803f3ac48c1801f18fe05fc752912d1e29007e023801f000645ec33880c507da3c5409d8152808f000c8c180131d624c9c8bd87d10ce23d0403484591fee4a0c58d8eb5124a03e48f88b14803f004c758959d00f23a9400f8047251235dc75a84bd124902360098122811702340458c7e811b37c40a78eb102b2057c6d590151aed022e6f881631d61021e1818b808107545c0224081a8ce09a453b4043801a07a412b4025801a088c08981e905d600940068223022607a41758e2a807b) (ReplayFast.packedGroup 6 0x169c390874705f20dbc2ae80af0015005600a80258bea02e200ac35501fa17d42fd85fd0b0204741178021029e02e41aa82932742006c396872f03821c8439b874705f20dbc104820b006a093403e82dd05a60a4c1aa801b038209ac08a8015002600940fb89e7254a240a00ac5ed00660c64076833f10a20a7415281330db605ec01c832f011e00546e9403998c60054731403390a22a243858dc28063053c010402f8a920d5431e83050e621ea42c4400182d60002016c1010001008e06d80231439002e2a4802d04320394017821706aa18fc330803100be002ca86827b0d021cb439885f50ebe1f1c3d482e10d5a162438b871d0d2615742af82bf0eae1dbc0398529096a142c84b80c680630394030802c805f0704237850f270e1fb43f787210e5e0beca5e815106d100b61aa93e926561edc5ba8dc7042e1fb411881bd01ca1c8417d900d25c6558a015c0ff27d252c49ef91d10382017401740258046009451380278526143408b4025800200941a7802310360b5c16e83190146032c0a782930a1a1444287812b00260384004869f09f2287426b80f902f205ac64595ff269900961a783190046088c1448025144e032c0388e3a804b05a460580e30f55008e16c811c8043028c000401f8596035a00bc0170239001684d92291f2a367c0248005005900660b08172802b02847fb40018002043433880470072004c00c85930b8608e401080148033000407080b70345000600c81610372033c06680470b4200e400980430cc20474000805f004602dc0a08611004a530c0c380b30572009c205801e804f039c299846916722d845ac89e502e1008e00c8161019e03040868671007210f403d801f00463fdcace802b21362a4a011c0ab0045006600c8025804a103c0234019804a050401c8013025a010c08e80190cc223fc04580c880330094013811d18de0004018810d0ce219cc0828141016e00e4070801300760104019801880834c7405492570386029413381ea807705044f6403382824c74009931502ed00c60128141004e0222012c027021a19c401c803b0062010400f802500660222012c041003e043433986710072004c0228473094e03bc0128a93044e37cc02981770031011601c8041003e0434338803382be0082018c03b004e04343398671008e00e407080131fee203400f84610056041454981c3054200c484d80490ade030c13a81bf0052051c19881b3149e0d4c03a402b821a19c40238039101a004c015822300920054110402b802600e40868671008e203400f8045059600cc0158093023a0b647414045807204343388047101a007c7fb8461008a057c08e87e500b209e47194045807204343388047101a007c7fb84610c1202ec035403b808e02640238013004e00ec0d34027821a00e40098165008a17dc00f80810082009c0af88772b320f4c02d80a7021a19cc0468a8f19a90236009947102ed02060b2808080b700e42fb801f014e0594009959b0032009c0208c3702be0f4a022c0bf023a050405b8b71016e0b4c02180b5042a4742021c11d0086011405b816102ca029c08681970ce2016c000822f1701016e7b691b4808b0474062801316a601140af8b7b042a025c71b808d1d4d011601c8b6d008617dc00f93f7021a19c40b2805a8087010c08480ad01be027407180130ce619c40af811d16f601e45a98095012e027c75340439702011c08e80bd01aa0b34022804300720342021c23d00860432022d319047a0614222810c808719cc33880a1008a010a068ce8b1d0e03445b640d5847602fa068c01301f22492062c013007201e205fc11d017b08bc00040219e2e0082021c2230226010a05dcb29165e17d459340b7815a0422055c10902be010404682ce813f530c35d8a7c812b3a1c7fb80311c6e0a945ab8168810303c47918ff702d901eea61909b0fc900862399183004101e65b680f916a501be1aa809280d73ae413c8eaa80b7460c78a84588083010413c825518f901067538309190100ae11282cb1671009e0118c8106123c54753402384f2095478a8c7c803b044405e401580560054a5f854100560054a5f801d00460104a338a8b040607e41f680d1019e02ec11d80e1230605940028079004e01ac02d807b1bfe04b4037407b83ca05ba037ca79012a19b439f831f02f213f202dc079027a063c05581991bfe0a6c040404181c2154c05e4015800a007403c8553004e008c06f80b1031246fc3388673014e165c2bc937f1d4607e400a83330341005633980cb0672042a002c005005600740119467013e03140f9400580de030406180bf013e004c01280eb01e603540f6802b004e007403d814f016e00540b580d90162185c2ff8fa301ba03d407b80051bf636cc6888041039203ec15d811b00b503de13c8db51b06344c6fe843f057503d675f8ec11afe39846868db11bee3b0c02f82b9033a06f429981ae81bb04dc09d8545029603e46db83011ccd0366062802b07d902de086806f813e004c01280eb01e203cc01586710ce6038c08081c3025a007c06c815f0c2e118450780b70cca19b43948ab50596047406b8a1100de060c58f40d9804a03cc04f8101003e004c071812d01e219cc07586710386030406180bf0b8608ec06c803b023a1f940c08a7081b30074011802722ba038c338857d08c2)) (q (ReplayFast.packedGroup 6 0xd5470d8ba1145d00460098015002200340058b7b003a325c00c401d803e007458f401f8ca6096c53f401d885a08946e5877880332dec08e800b0512474200ac07700fd004e08e8011001a00042d08097042a004c335826d0ad1004e0198ba911fd004601c8019023a002c01380010b4201fc5dd8010801f003c747401180262d32006c00d0016004c4b3806729aa1c7c3958ef3005e2dea006c0010b42002c08e8003012e099400d89788017032408e80010b42498c05c4007801a001c0648013001600441a3800701b604742c080090bda0744048822f028a007c24f801d0125004608e800700021684117801301b6034c05c94d50a9a084a003c11d002a001c4bc800f00160d1c91e8010803b03e4735401980262d0200ac11d002600042d0803d024208bca6a826b0e3e2e142a6815a802300540068b7a8017002c08e80010b421604020400b823a002c11794e70002168400885870a9a02e2008c00b045e539c04d400d8026003406d8011002b001c08e4011801a00e2007c02d0001003608e85490b4e085400a8253045e085432084b725721e9c6264007801608bca734005815a0002001c013009d00060098001001a047400e80030036036a001c0030002003408e801d003600dc04940038002003427f801d023a198400d803a8003004c08e8001014e000c01b800f000a176c00385e6800b004c01b812d00020824496801c8007000411180a7023a17ac00880190006063409280cb006a4c640028c708033004c0008209003a006406d802323a1006600082230bd6003c0538007023900460098001044617ac053811d009e00dc00780078d3a48a46cf822301c2002400280f9000e004408c9318801f04740008209003a01bc04982b321a10036009800f0002082400e8031004a064400680c9163e2d0417c91d1296203fc9f4802b0a0a1c9c390803f0a5a1ddc081400d828a000400c8013025a0004104801d0cc20be438f87290e5619b4010800c804b003c000802501be04c400c800104120074064816701fd0096009800104120be438f872b001e013c79d802101a60484000820905f21c7c3958021003a19840068f388043047400e808b274236e200cc013043e17b408c839300120f52007c013001e006402785ef000209f4104802101a60be409085070e3e3bcc395802502320634924839f012603e491540258026000410f91bf023a007405a8239001608bc69a91dd00ae0d2c19f94690c124cfc6b540218026003c0278001085a09dc08e8209003a00c4330863f05264f7c17c91d1296203fc28681c108de0abc38f8f6501ca017401281330d2a17a42e5861f0956057200cc11d0002082400e80c9052603fc286811702cd003e1a381d1015203243da817d14fd00060078001023a0bfc1f2811d0b4e007400d80b4801f00a400c802901be04c408e8021000200740648b59001e0a4c29681670a1a13e41068179019629fc71d824d010900a608e8021003a00a45b8800b00c900a60008029008602d2014c01d023a0084000800f0526143470d80250116176c2bc8627026200a4954824d27bd00a600e800b051e28d46dc81e303a225b2012c013022e04b2010c00100420094009801d0cc204740648043016a06340aa812d0051010e0048310804b004c0108001003a19842ad811d18160bfc2d38f65016a048c096813f0d2900861aa801c803331dc3388050800300dc000819100320084021801d06aa0474149850d041a032c012404380260474096801d0cc2032401dc15311fd0086009811d025a00743308021005205548df80b50c1208e4117800b1ce500a60ac947f013500860098001023a04b400e835501160a4c2ed850d026a15e42bf94c70c4e154c10681a309ee032c67b804b10b9006608e801d006201bc049802b1c3608545138b5902aa25ac02686808003004c00e8001167201bc08e809312ba048470d826b0076289c026815516b10006009804f0042047409680510ce200640008167042a2eec721802903c602e2014c01d00e2034a000c0e1026a15e40048cb101f2068c0008e748033004c08e804f003a00646ef8e0b042a03e4004835501910066009804f023a01443398ddf1c02382c10a801901f237b414c8009010605a200ecd97002600dc096801d023a2dec10a87871e11007601b8045023a0074021800901c2011400e91bf004208e402381d10bda041c339810503ae1304014404780262db40cd849f1dc639b407c806c8053004c0228e17041217b4a8d8021003a04b40d482f90e5219b401480130bda041c339810516da075c0cd849f1dc603e43f54029a96a004c7ab80291fee507a00ec5ed01be153c0c48155023219cc1c981051a0600740ba84110012004c5b68b5300d201e49a08978808b004c08e8037025a28fca2a947e80870024043404180d22e046a88a3e807f039439687ed297a3d649c3932b055603a201dc35505f609ac38f87211de61cac3a29387265652f41b78371001611bc15781cb01ca064c0318aaf0c0100e60098b52806b062c1aa939c80670bfc01f402f81c252f46ae932a803f007c049402580aa3b3200dc21527be0d540058c0b042a0a4c38f80ff23a211bc39581c1055e03947ac8063048e498c300400b8466002a00ac3e305f1002e00a85fd0cc200941aa8f59005e09ac00d872d0e5e) (q (ReplayFast.packedGroup 2 0x440058003023a006c5b8400380120006003800d000204740588003016a009c5c040038026003400080b1000e02d400680010162001c00a8017001e000a00ac35506de1d1c3a1872f1de600ba001c00312da3f6c5b04013801a00040588011800e2e02006cd97023a00340058013002a004408a8b7b0116) (ReplayFast.packedGroup 0 0x40028003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33706 : (runProg 6 (evenMask 217) (s33706,get4 s33706 0) p33706).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h26 h27 h28 h30 h56 h64 h80 h84 h90 h91 h99 h107 h108 h109 h110 h117 h120 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u105 := (R u121 (R u109 (R u107 Z2121 107) 109) 121)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s33706 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4067,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),(R Z5254 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1837,Z6702,Z1837,Z1837⟩,⟨(R Z2848 u56 56),(R Z7459 u80 80),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4779,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,Z5575,Z1088,Z1088⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R Z6844 u28 28) u108 108),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R Z3233 u64 64),(R Z7688 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4933 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u27 Z1358 27),(R (R Z5705 u56 56) u120 120),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u62 Z2362 62),Z6990,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3505⟩,⟨⟨Z628,(R Z5063 u84 84),Z628,Z628⟩,⟨Z1650,(R (R (R Z5867 u56 56) u120 120) u127 127),Z1650,Z1650⟩,⟨Z2613,Z7140,Z2613,Z2613⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4371,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5276 u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1895 u45 45),(R Z6738 u28 28),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R u121 Z2949 121),(R Z7508 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z289,Z4842,Z289,Z289⟩,⟨Z1126,Z5601,Z1126,Z1126⟩,⟨Z2078,Z6885,Z2078,Z2078⟩,⟨Z3352,(R Z7740 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u26 Z459 26),Z4981,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1471 u30 30),Z5741,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u109 (R u107 Z2438 107) 109),Z7039,(R u109 (R u107 Z2438 107) 109),(R u109 (R u107 Z2438 107) 109)⟩,Z3564⟩,⟨⟨(R Z675 u30 30),(R (R Z5123 u84 84) u117 117),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1713,Z6122,Z1713,Z1713⟩,⟨Z2666,(R Z7205 u28 28),Z2666,Z2666⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4576 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z973,Z5509,Z973,Z973⟩,⟨Z1940,Z6777,Z1940,Z1940⟩,⟨(R u57 (R u27 Z3033 27) 57),Z7559,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4866,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),Z5638,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2157 u58 58),Z6908,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3412,(R Z7772 u108 108),Z3412,Z3412⟩⟩,⟨⟨Z493,Z5006,Z493,Z493⟩,⟨(R u126 Z1536 126),(R (R Z5776 u56 56) u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),(R Z7073 u80 80),(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,Z3613⟩,⟨⟨(R u7 Z714 7),(R Z5172 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1750,(R Z6338 u80 80),Z1750,Z1750⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7294 u80 80),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3825⟩⟩,⟨⟨⟨Z141,Z4741,Z141,Z141⟩,⟨Z1046,Z5536,Z1046,Z1046⟩,⟨(R Z1976 u110 110),(R Z6808 u28 28),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7597,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4907 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1205 u56 56),Z5665,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2257,Z6950,Z2257,Z2257⟩,⟨Z3452,Z7842,Z3452,Z3452⟩⟩,⟨⟨Z561,(R Z5041 u127 127),Z561,Z561⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R Z5844 u56 56) u120 120),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R Z2581 u58 58),Z7098,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3675⟩,⟨⟨Z771,Z5222,Z771,Z771⟩,⟨(R u107 (R u99 Z1796 99) 107),Z6502,(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨(R u62 Z2781 62),(R Z7412 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4111 u56 56) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z864,Z5258,Z864,Z864⟩,⟨(R u99 Z1848 99),Z6715,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7467 u80 80),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4814,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,(R (R (R Z5581 u56 56) u117 117) u120 120),Z1103,Z1103⟩,⟨Z2052,Z6851,Z2052,Z2052⟩,⟨(R u126 Z3306 126),(R Z7695 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4967,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u27 (R Z1365 u25 25) 27) u28 28),Z5711,(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R u27 (R Z1365 u25 25) 27) u28 28)⟩,⟨(R u62 Z2368 62),(R Z6996 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3517⟩,⟨⟨(R u109 Z635 109),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R Z1657 u80 80),(R (R (R Z5872 u56 56) u120 120) u127 127),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2637 u35 35),Z7147,(R Z2637 u35 35),(R Z2637 u35 35)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4441,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5296,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u109 Z1908 109),(R Z6744 u108 108),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u121 Z2957 121),Z7517,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z293,(R Z4848 u127 127),Z293,Z293⟩,⟨(R u7 Z1132 7),Z5610,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2082 u120 120),Z6889,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3359,(R Z7746 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z470,(R (R Z4988 u56 56) u120 120),Z470,Z470⟩,⟨Z1481,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1481,Z1481⟩,⟨Z2458,(R Z7049 u108 108),Z2458,Z2458⟩,Z3570⟩,⟨⟨Z683,(R Z5131 u84 84),Z683,Z683⟩,⟨Z1727,Z6146,Z1727,Z1727⟩,⟨Z2674,(R Z7248 u28 28),Z2674,Z2674⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4663 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z980,Z5515,Z980,Z980⟩,⟨Z1953,(R (R Z6783 u28 28) u80 80),Z1953,Z1953⟩,⟨Z3071,(R Z7578 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z325 71),(R Z4888 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),(R Z5642 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2162 u58 58),(R Z6922 u28 28),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3420,Z7788,Z3420,Z3420⟩⟩,⟨⟨(R u107 Z523 107),(R Z5011 u127 127),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1547 u90 90),(R (R Z5780 u56 56) u120 120),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u57 Z2509 57),(R Z7080 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3618⟩,⟨⟨(R u7 Z722 7),(R (R Z5177 u84 84) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1754,Z6370,Z1754,Z1754⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7302 u80 80),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3854⟩⟩,⟨⟨⟨Z164,Z4749,Z164,Z164⟩,⟨Z1054,Z5544,Z1054,Z1054⟩,⟨(R u7 Z1987 7),(R Z6814 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z3182 62),Z7611,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4914 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1229 u84 84),(R Z5671 u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2261,Z6960,Z2261,Z2261⟩,Z3458⟩,⟨⟨Z575,Z5045,Z575,Z575⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5849 u117 117) u127 127),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R Z2586 u58 58),Z7105,(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3691⟩,⟨⟨Z780,(R Z5234 u127 127),Z780,Z780⟩,⟨(R u107 (R u99 Z1805 99) 107),(R Z6538 u28 28),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R Z2795 u56 56),(R Z7422 u80 80),(R Z2795 u56 56),(R Z2795 u56 56)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4177 u56 56) u84 84) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u26 Z875 26),(R (R Z5265 u56 56) u120 120),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1856,Z6722,Z1856,Z1856⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7491 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z247,(R (R Z4823 u56 56) u120 120),Z247,Z247⟩,⟨Z1113,(R Z5586 u127 127),Z1113,Z1113⟩,⟨(R Z2056 u56 56),(R Z6859 u108 108),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3323,Z7710,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z430 65),Z4973,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1443 u90 90) u91 91),(R Z5716 u127 127),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2411,Z7004,Z2411,Z2411⟩,Z3525⟩,⟨⟨Z652,(R Z5103 u84 84),Z652,Z652⟩,⟨(R u1 Z1668 1),Z5998,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u99 Z2647 99),Z7165,(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4469,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u27 Z935 27),Z5301,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1928,Z6750,Z1928,Z1928⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7522 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z298,Z4854,Z298,Z298⟩,⟨(R u7 Z1141 7),(R (R Z5614 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2140,Z6893,Z2140,Z2140⟩,⟨Z3376,(R (R Z7759 u28 28) u108 108),Z3376,Z3376⟩⟩,⟨⟨Z481,Z4992,Z481,Z481⟩,⟨Z1490,(R Z5752 u127 127),Z1490,Z1490⟩,⟨Z2467,(R Z7058 u28 28),Z2467,Z2467⟩,Z3577⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z5138 u84 84),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1736,Z6226,Z1736,Z1736⟩,⟨Z2681,Z7257,Z2681,Z2681⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4709 u56 56) u117 117) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z989,(R Z5520 u127 127),Z989,Z989⟩,⟨Z1962,Z6793,Z1962,Z1962⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7588 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4892,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1177,(R (R Z5650 u56 56) u120 120),Z1177,Z1177⟩,⟨(R u107 (R u99 Z2232 99) 107),(R Z6928 u108 108),(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨Z3427,(R Z7804 u108 108),Z3427,Z3427⟩⟩,⟨⟨Z547,(R (R Z5018 u56 56) u120 120),Z547,Z547⟩,⟨(R u27 Z1558 27),(R (R Z5786 u56 56) u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2541 121),Z7086,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3635⟩,⟨⟨(R u71 Z745 71),(R (R Z5182 u84 84) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1758,Z6395,Z1758,Z1758⟩,⟨Z2735,(R Z7322 u28 28),Z2735,Z2735⟩,Z3861⟩⟩,⟨⟨⟨Z182,(R Z4762 u84 84),Z182,Z182⟩,⟨(R Z1073 u117 117),(R Z5550 u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2007 71),Z6830,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3201 126),(R Z7629 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5692 u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2267 u43 43),(R Z6972 u28 28),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3472⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z5050 u127 127),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5854 u56 56) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2596,(R Z7124 u108 108),Z2596,Z2596⟩,Z3706⟩,⟨⟨(R u1 Z817 1),Z5241,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1829,(R Z6614 u108 108),Z1829,Z1829⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z7448 u28 28) u80 80),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4228,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u26 Z884 26),Z5271,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1870 u108 108),(R Z6733 u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u57 Z2940 57),Z7500,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z270,(R Z4834 u117 117),Z270,Z270⟩,⟨Z1121,(R (R Z5595 u56 56) u120 120),Z1121,Z1121⟩,⟨Z2069,Z6876,Z2069,Z2069⟩,⟨Z3333,Z7732,Z3333,Z3333⟩⟩,⟨⟨(R u26 Z450 26),Z4977,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1447,Z5736,Z1447,Z1447⟩,⟨(R u109 (R u107 Z2428 107) 109),(R Z7012 u108 108),(R u109 (R u107 Z2428 107) 109),(R u109 (R u107 Z2428 107) 109)⟩,Z3547⟩,⟨⟨Z657,(R (R Z5114 u84 84) u127 127),Z657,Z657⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6046,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u99 Z2656 99),Z7179,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4504 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z5308 u117 117),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1934,Z6765,Z1934,Z1934⟩,⟨(R u57 Z3020 57),(R Z7529 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4862,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),(R Z5634 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2147,Z6898,Z2147,Z2147⟩,⟨Z3385,(R (R Z7765 u28 28) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R Z489 u90 90),Z5000,(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R Z1498 u125 125),(R (R Z5771 u56 56) u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2478 u64 64),(R Z7064 u108 108),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3593⟩,⟨⟨Z705,(R Z5151 u84 84),Z705,Z705⟩,⟨Z1743,(R Z6315 u80 80),Z1743,Z1743⟩,⟨Z2694,Z7270,Z2694,Z2694⟩,Z3821⟩⟩,⟨⟨⟨Z87,(R (R Z4724 u56 56) u120 120),Z87,Z87⟩,⟨Z1023,Z5530,Z1023,Z1023⟩,⟨(R Z1971 u110 110),(R Z6802 u108 108),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z3118 u108 108),(R (R Z7593 u28 28) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4899 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1193,Z5656,Z1193,Z1193⟩,⟨Z2253,(R Z6938 u80 80),Z2253,Z2253⟩,⟨Z3441,Z7811,Z3441,Z3441⟩⟩,⟨⟨Z553,Z5037,Z553,Z553⟩,⟨(R u27 Z1566 27),(R (R Z5840 u56 56) u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2556 u117 117),Z7094,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3665⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1762,Z6418,Z1762,Z1762⟩,⟨Z2745,(R Z7360 u28 28),Z2745,Z2745⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4772,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1077,(R (R Z5569 u56 56) u120 120),Z1077,Z1077⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6838,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u126 Z3208 126),(R Z7639 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z387,Z4925,Z387,Z387⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R Z5699 u56 56) u120 120),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z6980,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,Z3498⟩,⟨⟨Z599,(R (R (R Z5055 u56 56) u120 120) u127 127),Z599,Z599⟩,⟨Z1637,(R (R Z5860 u56 56) u120 120),Z1637,Z1637⟩,⟨Z2608,(R (R Z7133 u28 28) u108 108),Z2608,Z2608⟩,Z3715⟩,⟨⟨(R u65 Z845 65),(R Z5246 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1833,Z6678,Z1833,Z1833⟩,⟨Z2840,(R Z7455 u80 80),Z2840,Z2840⟩,Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4079,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R (R Z5255 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1838,Z6710,Z1838,Z1838⟩,⟨(R Z2849 u56 56),(R (R Z7464 u80 80) u108 108),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4781 u56 56) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1097 u30 30),(R Z5576 u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2023 71),(R Z6846 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3234 u64 64),(R Z7689 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4934 u56 56) u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R u27 (R Z1362 u25 25) 27) u28 28),(R (R (R Z5706 u56 56) u120 120) u127 127),(R (R u27 (R Z1362 u25 25) 27) u28 28),(R (R u27 (R Z1362 u25 25) 27) u28 28)⟩,⟨(R u62 Z2364 62),(R Z6992 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3506⟩,⟨⟨(R u109 Z629 109),(R Z5066 u84 84),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R Z1653 u80 80),(R (R (R Z5869 u56 56) u117 117) u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2620,(R Z7141 u108 108),Z2620,Z2620⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4411 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5292,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1897 u45 45),Z6739,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u121 Z2951 121),Z7510,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z290,Z4843,Z290,Z290⟩,⟨Z1127,Z5602,Z1127,Z1127⟩,⟨(R Z2079 u120 120),(R Z6886 u80 80),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3353,(R Z7742 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u26 Z460 26),Z4984,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R Z1472 u25 25) u30 30),(R Z5742 u127 127),(R (R Z1472 u25 25) u30 30),(R (R Z1472 u25 25) u30 30)⟩,⟨(R u109 (R u107 Z2440 107) 109),(R Z7043 u28 28),(R u109 (R u107 Z2440 107) 109),(R u109 (R u107 Z2440 107) 109)⟩,Z3566⟩,⟨⟨(R Z676 u30 30),(R (R (R Z5124 u56 56) u84 84) u120 120),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1723,Z6126,Z1723,Z1723⟩,⟨Z2668,(R Z7211 u108 108),Z2668,Z2668⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4579 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z974,Z5510,Z974,Z974⟩,⟨Z1947,(R Z6779 u80 80),Z1947,Z1947⟩,⟨(R u121 Z3046 121),(R Z7562 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4867 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),(R Z5639 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2159 u58 58),Z6915,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3413,Z7775,Z3413,Z3413⟩⟩,⟨⟨(R u27 Z499 27),(R Z5008 u117 117),(R u27 Z499 27),(R u27 Z499 27)⟩,⟨(R u126 Z1541 126),Z5777,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R Z7074 u80 80),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,Z3614⟩,⟨⟨(R u7 Z716 7),(R Z5173 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1751,(R Z6342 u80 80),Z1751,Z1751⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z7297 u28 28) u80 80),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3830⟩⟩,⟨⟨⟨Z161,Z4745,Z161,Z161⟩,⟨Z1047,(R (R Z5539 u56 56) u120 120),Z1047,Z1047⟩,⟨Z1977,Z6809,Z1977,Z1977⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7603,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4908 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1207 u56 56),Z5666,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2258,(R Z6955 u108 108),Z2258,Z2258⟩,⟨Z3454,(R Z7844 u108 108),Z3454,Z3454⟩⟩,⟨⟨Z564,Z5042,Z564,Z564⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5846 u127 127),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R Z2582 u58 58),Z7099,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3677⟩,⟨⟨Z774,Z5224,Z774,Z774⟩,⟨(R u99 Z1797 99),(R Z6518 u108 108),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u62 Z2789 62),(R (R Z7413 u28 28) u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4119 u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u26 Z866 26),Z5261,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u99 Z1850 99),(R Z6716 u80 80),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z7484 u80 80) u108 108),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4815,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,(R (R Z5583 u117 117) u127 127),Z1105,Z1105⟩,⟨(R Z2053 u56 56),(R Z6852 u108 108),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7696 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z421 65),Z4968,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1439,(R Z5713 u117 117),Z1439,Z1439⟩,⟨(R Z2370 u45 45),(R Z6999 u28 28),(R Z2370 u45 45),(R Z2370 u45 45)⟩,Z3519⟩,⟨⟨(R u109 Z641 109),(R Z5071 u84 84),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R Z1658 u80 80),Z5974,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u99 Z2642 99),Z7158,(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4448,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,(R Z5297 u127 127),Z917,Z917⟩,⟨(R Z1920 u117 117),Z6746,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2962 121),(R Z7518 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z294,Z4849,Z294,Z294⟩,⟨(R u7 Z1135 7),Z5611,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2093 57),Z6890,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3372,(R Z7747 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z473,Z4989,Z473,Z473⟩,⟨Z1484,(R Z5748 u117 117),Z1484,Z1484⟩,⟨Z2459,Z7051,Z2459,Z2459⟩,Z3572⟩,⟨⟨Z684,(R Z5132 u84 84),Z684,Z684⟩,⟨Z1729,(R Z6154 u108 108),Z1729,Z1729⟩,⟨Z2675,(R Z7252 u28 28),Z2675,Z2675⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4671 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z982,Z5516,Z982,Z982⟩,⟨Z1954,(R Z6784 u80 80),Z1954,Z1954⟩,⟨(R (R Z3092 u58 58) u64 64),Z7579,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4889,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),(R (R Z5644 u56 56) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2183 u105 105) u108 108) u110 110),Z6923,(R (R (R Z2183 u105 105) u108 108) u110 110),(R (R (R Z2183 u105 105) u108 108) u110 110)⟩,⟨Z3422,(R Z7791 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u107 Z526 107),Z5014,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1553,(R Z5782 u127 127),Z1553,Z1553⟩,⟨(R u57 Z2512 57),(R Z7081 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3619⟩,⟨⟨(R u7 Z723 7),(R (R Z5179 u84 84) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1755,Z6382,Z1755,Z1755⟩,⟨Z2720,(R (R Z7303 u80 80) u108 108),Z2720,Z2720⟩,Z3858⟩⟩,⟨⟨⟨Z165,(R Z4750 u127 127),Z165,Z165⟩,⟨Z1060,Z5545,Z1060,Z1060⟩,⟨(R u7 Z1992 7),Z6816,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z3191 62),(R Z7623 u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4915 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5687,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2262,(R Z6961 u28 28),Z2262,Z2262⟩,Z3469⟩,⟨⟨Z580,(R Z5046 u127 127),Z580,Z580⟩,⟨Z1606,(R (R Z5850 u56 56) u120 120),Z1606,Z1606⟩,⟨Z2587,Z7106,Z2587,Z2587⟩,Z3692⟩,⟨⟨Z783,Z5236,Z783,Z783⟩,⟨(R u107 (R u99 Z1808 99) 107),(R Z6550 u28 28),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨(R u126 Z2815 126),(R (R Z7434 u28 28) u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z877,Z5266,Z877,Z877⟩,⟨Z1857,Z6729,Z1857,Z1857⟩,⟨(R (R Z2877 u117 117) u127 127),Z7496,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z267,(R Z4825 u127 127),Z267,Z267⟩,⟨Z1114,Z5588,Z1114,Z1114⟩,⟨Z2057,Z6860,Z2057,Z2057⟩,⟨Z3326,Z7711,Z3326,Z3326⟩⟩,⟨⟨(R Z436 u105 105),Z4974,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),Z5732,(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R (R Z2423 u43 43) u45 45),(R Z7005 u108 108),(R (R Z2423 u43 43) u45 45),(R (R Z2423 u43 43) u45 45)⟩,Z3531⟩,⟨⟨Z653,(R (R Z5111 u84 84) u117 117),Z653,Z653⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6022,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u99 Z2649 99),Z7166,(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4473,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z940,(R Z5302 u127 127),Z940,Z940⟩,⟨Z1929,(R Z6754 u28 28),Z1929,Z1929⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7523 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4856 u56 56) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),Z5615,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2141,Z6895,Z2141,Z2141⟩,⟨Z3380,(R Z7761 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z484,Z4995,Z484,Z484⟩,⟨(R Z1495 u125 125),Z5768,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2472,Z7059,Z2472,Z2472⟩,Z3579⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R (R Z5145 u56 56) u84 84) u120 120),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1738,(R Z6294 u80 80),Z1738,Z1738⟩,⟨Z2682,Z7260,Z2682,Z2682⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z992 u28 28),Z5522,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1963,Z6795,Z1963,Z1963⟩,⟨Z3102,(R Z7589 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4893 u127 127),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1182,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1182,Z1182⟩,⟨(R u107 (R u99 Z2233 99) 107),(R Z6933 u80 80),(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨Z3428,Z7807,Z3428,Z3428⟩⟩,⟨⟨Z548,Z5019,Z548,Z548⟩,⟨(R u27 Z1559 27),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2542 121),Z7087,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3641⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1759,Z6406,Z1759,Z1759⟩,⟨Z2740,Z7330,Z2740,Z2740⟩,Z3862⟩⟩,⟨⟨⟨Z185,(R (R Z4764 u84 84) u117 117),Z185,Z185⟩,⟨(R Z1074 u117 117),Z5566,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z6835 u108 108),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u126 Z3203 126),Z7632,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4919 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1279 121),(R (R Z5695 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2268,Z6973,Z2268,Z2268⟩,Z3475⟩,⟨⟨(R Z596 u108 108),(R (R (R Z5051 u56 56) u117 117) u120 120),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5857 u56 56) u117 117) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2602,Z7126,Z2602,Z2602⟩,Z3708⟩,⟨⟨(R u1 Z823 1),(R Z5243 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1830,Z6618,Z1830,Z1830⟩,⟨Z2825,(R (R (R Z7449 u28 28) u80 80) u108 108),Z2825,Z2825⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4241 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z887,(R Z5273 u117 117),Z887,Z887⟩,⟨Z1871,Z6734,Z1871,Z1871⟩,⟨(R u57 Z2943 57),(R Z7502 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z271,(R (R Z4835 u56 56) u120 120),Z271,Z271⟩,⟨Z1123,Z5596,Z1123,Z1123⟩,⟨Z2071,(R Z6879 u108 108),Z2071,Z2071⟩,⟨Z3339,(R Z7736 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u26 Z452 26),(R Z4978 u127 127),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1461,(R Z5737 u127 127),Z1461,Z1461⟩,⟨(R u109 Z2429 109),(R Z7032 u108 108),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3550⟩,⟨⟨Z659,(R Z5117 u84 84),Z659,Z659⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z6086 u108 108),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u99 Z2658 99),(R (R Z7192 u28 28) u80 80),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4543 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R (R Z5309 u117 117) u127 127),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨Z1935,Z6766,Z1935,Z1935⟩,⟨(R u57 (R u27 Z3022 27) 57),(R Z7535 u108 108),(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4863,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),(R (R Z5635 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2149,Z6899,Z2149,Z2149⟩,⟨Z3386,(R Z7766 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z490 u90 90),(R Z5001 u127 127),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1499 u125 125),Z5772,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2480 u64 64),(R Z7068 u80 80),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3594⟩,⟨⟨(R u7 Z707 7),(R (R Z5153 u84 84) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1744,(R Z6318 u80 80),Z1744,Z1744⟩,⟨Z2695,Z7271,Z2695,Z2695⟩,Z3822⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1024,(R Z5531 u127 127),Z1024,Z1024⟩,⟨(R Z1972 u110 110),Z6804,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z3120 u108 108),(R Z7594 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4901 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1196,Z5657,Z1196,Z1196⟩,⟨Z2254,(R Z6941 u80 80),Z2254,Z2254⟩,⟨Z3443,(R Z7812 u108 108),Z3443,Z3443⟩⟩,⟨⟨Z555,(R Z5038 u117 117),Z555,Z555⟩,⟨Z1581,Z5841,Z1581,Z1581⟩,⟨Z2560,Z7095,Z2560,Z2560⟩,Z3668⟩,⟨⟨Z761,(R (R (R Z5190 u56 56) u84 84) u120 120),Z761,Z761⟩,⟨Z1763,(R Z6434 u108 108),Z1763,Z1763⟩,⟨Z2772,(R Z7398 u80 80),Z2772,Z2772⟩,Z3873⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z4774,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨Z1079,Z5570,Z1079,Z1079⟩,⟨(R u71 Z2018 71),(R Z6839 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z7641,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4926,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R Z5702 u56 56) u117 117) u120 120),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R Z6982 u28 28),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,Z3500⟩,⟨⟨Z620,(R Z5056 u127 127),Z620,Z620⟩,⟨Z1639,(R (R (R Z5861 u56 56) u120 120) u127 127),Z1639,Z1639⟩,⟨Z2610,(R Z7135 u28 28),Z2610,Z2610⟩,Z3725⟩,⟨⟨(R u65 Z847 65),Z5248,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1834,Z6682,Z1834,Z1834⟩,⟨Z2842,(R Z7456 u80 80),Z2842,Z2842⟩,Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4083,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),Z5256,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 Z1845 99),Z6713,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R Z2850 u56 56),(R Z7465 u80 80),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4783 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1098 u30 30),(R (R Z5578 u56 56) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2030,(R Z6847 u28 28),Z2030,Z2030⟩,⟨(R u126 Z3302 126),(R Z7692 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4935,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R u27 (R Z1363 u25 25) 27) u28 28),(R Z5707 u127 127),(R (R u27 (R Z1363 u25 25) 27) u28 28),(R (R u27 (R Z1363 u25 25) 27) u28 28)⟩,⟨(R u62 Z2365 62),(R Z6993 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3512⟩,⟨⟨Z631,(R Z5067 u84 84),Z631,Z631⟩,⟨(R Z1655 u80 80),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2634 u35 35),Z7144,(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4419 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z913 u84 84),(R Z5294 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u109 Z1899 109),Z6740,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u121 Z2953 121),(R Z7512 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z291,(R Z4845 u117 117),Z291,Z291⟩,⟨Z1128,(R (R Z5605 u56 56) u120 120),Z1128,Z1128⟩,⟨(R Z2080 u120 120),Z6887,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3355,(R Z7743 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z462,Z4985,Z462,Z462⟩,⟨Z1475,(R Z5743 u117 117),Z1475,Z1475⟩,⟨Z2454,Z7044,Z2454,Z2454⟩,Z3568⟩,⟨⟨(R Z677 u30 30),(R (R Z5126 u84 84) u127 127),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1724,(R Z6131 u28 28),Z1724,Z1724⟩,⟨Z2669,(R Z7217 u28 28),Z2669,Z2669⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4580 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z976,Z5511,Z976,Z976⟩,⟨Z1950,(R Z6780 u80 80),Z1950,Z1950⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7566,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4883,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R (R Z5640 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2160 u58 58),Z6919,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3415,Z7782,Z3415,Z3415⟩⟩,⟨⟨(R u27 Z505 27),(R (R Z5009 u56 56) u120 120),(R u27 Z505 27),(R u27 Z505 27)⟩,⟨(R u126 Z1542 126),(R Z5778 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R Z7077 u80 80),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,Z3615⟩,⟨⟨(R u7 Z719 7),(R (R Z5174 u84 84) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1752,Z6358,Z1752,Z1752⟩,⟨(R Z2716 u84 84),(R Z7298 u80 80),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3833⟩⟩,⟨⟨⟨Z162,Z4746,Z162,Z162⟩,⟨Z1049,Z5540,Z1049,Z1049⟩,⟨(R u7 Z1981 7),Z6810,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7607,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4910 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1210,(R Z5668 u117 117),Z1210,Z1210⟩,⟨Z2259,Z6957,Z2259,Z2259⟩,⟨Z3455,Z7848,Z3455,Z3455⟩⟩,⟨⟨(R Z572 u28 28),(R Z5043 u117 117),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1603 u127 127),(R (R (R Z5847 u56 56) u117 117) u120 120),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2584 u58 58),Z7102,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3689⟩,⟨⟨Z777,(R Z5231 u117 117),Z777,Z777⟩,⟨(R u107 (R u99 Z1799 99) 107),Z6526,(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨(R u62 Z2790 62),(R Z7418 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4172 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u26 Z869 26),Z5262,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u99 Z1851 99),Z6718,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7488 u80 80),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4816,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1107,(R (R Z5584 u56 56) u120 120),Z1107,Z1107⟩,⟨(R Z2054 u56 56),Z6854,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3319,Z7703,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z424 65),Z4969,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R Z5714 u56 56) u120 120),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2401,Z7001,Z2401,Z2401⟩,Z3522⟩,⟨⟨(R u109 Z644 109),(R (R Z5072 u84 84) u127 127),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1659,Z5978,Z1659,Z1659⟩,⟨(R u99 Z2645 99),Z7162,(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3756⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4459 u56 56) u120 120),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u27 Z922 27),(R Z5299 u117 117),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨Z1924,Z6747,Z1924,Z1924⟩,⟨(R (R u121 (R Z2964 u105 105) 121) u125 125),Z7520,(R (R u121 (R Z2964 u105 105) 121) u125 125),(R (R u121 (R Z2964 u105 105) 121) u125 125)⟩⟩,⟨⟨Z295,Z4852,Z295,Z295⟩,⟨(R u7 Z1137 7),Z5612,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2105 u43 43) u45 45),(R Z6891 u28 28),(R (R Z2105 u43 43) u45 45),(R (R Z2105 u43 43) u45 45)⟩,⟨Z3373,(R Z7754 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z477,(R Z4990 u127 127),Z477,Z477⟩,⟨Z1485,(R (R Z5750 u56 56) u120 120),Z1485,Z1485⟩,⟨Z2461,Z7052,Z2461,Z2461⟩,Z3574⟩,⟨⟨Z695,(R (R (R Z5135 u56 56) u84 84) u120 120),Z695,Z695⟩,⟨Z1734,Z6162,Z1734,Z1734⟩,⟨Z2676,(R (R Z7253 u28 28) u108 108),Z2676,Z2676⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4683 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z983,(R (R Z5518 u56 56) u120 120),Z983,Z983⟩,⟨Z1957,(R (R Z6789 u80 80) u108 108),Z1957,Z1957⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7584 u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4890 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),(R Z5646 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2185 u105 105) u108 108) u110 110),Z6924,(R (R (R Z2185 u105 105) u108 108) u110 110),(R (R (R Z2185 u105 105) u108 108) u110 110)⟩,⟨Z3424,(R Z7792 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R (R Z540 u67 67) u91 91),Z5015,(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨(R u27 Z1554 27),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2518 57),Z7082,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3620⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1756,(R Z6386 u108 108),Z1756,Z1756⟩,⟨Z2723,Z7307,Z2723,Z2723⟩,Z3859⟩⟩,⟨⟨⟨Z166,(R Z4751 u84 84),Z166,Z166⟩,⟨Z1070,(R (R Z5548 u56 56) u120 120),Z1070,Z1070⟩,⟨(R u7 Z1993 7),Z6817,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7625,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4916 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5689 u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2264 u43 43),Z6962,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3470⟩,⟨⟨Z586,(R (R Z5048 u56 56) u120 120),Z586,Z586⟩,⟨Z1614,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1614,Z1614⟩,⟨Z2589,Z7120,Z2589,Z2589⟩,Z3694⟩,⟨⟨Z811,Z5237,Z811,Z811⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R Z6554 u28 28) u108 108),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u126 Z2816 126),(R Z7442 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4184 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u26 Z879 26),(R Z5267 u127 127),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1860,Z6731,Z1860,Z1860⟩,⟨(R u57 Z2938 57),(R Z7497 u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z268,Z4828,Z268,Z268⟩,⟨Z1118,Z5591,Z1118,Z1118⟩,⟨Z2058,Z6861,Z2058,Z2058⟩,⟨Z3327,(R Z7728 u108 108),Z3327,Z3327⟩⟩,⟨⟨Z440,(R Z4975 u117 117),Z440,Z440⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z5734 u117 117),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R Z2426 u43 43),Z7007,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3545⟩,⟨⟨Z654,(R (R (R Z5112 u56 56) u84 84) u120 120),Z654,Z654⟩,⟨(R u65 Z1692 65),Z6030,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u99 Z2651 99),(R Z7168 u108 108),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4485,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R Z5304 u56 56) u120 120),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z1931,(R Z6760 u108 108),Z1931,Z1931⟩,⟨Z3018,(R Z7526 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z306 7),Z4857,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),(R Z5616 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2143,Z6896,Z2143,Z2143⟩,⟨Z3382,(R Z7762 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z487 u90 90),Z4996,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R Z1496 u125 125),Z5769,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2475 u64 64),Z7060,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3589⟩,⟨⟨(R Z703 u110 110),(R Z5146 u84 84),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1740,(R (R Z6310 u28 28) u80 80),Z1740,Z1740⟩,⟨Z2686,(R Z7261 u108 108),Z2686,Z2686⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4716 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z994 u28 28),Z5525,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1966,(R Z6796 u28 28),Z1966,Z1966⟩,⟨Z3106,(R Z7591 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z334,(R (R Z4895 u56 56) u120 120),Z334,Z334⟩,⟨Z1184,(R Z5652 u127 127),Z1184,Z1184⟩,⟨(R u107 (R u99 Z2235 99) 107),(R (R Z6936 u28 28) u80 80),(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,⟨Z3430,(R Z7808 u108 108),Z3430,Z3430⟩⟩,⟨⟨Z550,(R Z5020 u127 127),Z550,Z550⟩,⟨(R u27 Z1560 27),(R Z5788 u127 127),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2547 121),Z7090,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3661⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1760,(R Z6410 u28 28),Z1760,Z1760⟩,⟨Z2741,(R Z7353 u28 28),Z2741,Z2741⟩,Z3864⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R (R (R Z4765 u56 56) u84 84) u120 120),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R Z1075 u117 117),Z5567,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2012 71),Z6836,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3204 126),(R Z7633 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4920 u84 84) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1280 121),Z5696,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u109 Z2336 109),Z6976,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3491⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R Z5053 u117 117) u127 127),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1633,(R Z5858 u117 117),Z1633,Z1633⟩,⟨Z2605,Z7127,Z2605,Z2605⟩,Z3710⟩,⟨⟨(R u65 Z840 65),(R (R Z5244 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1831,Z6622,Z1831,Z1831⟩,⟨Z2836,(R (R Z7451 u28 28) u80 80),Z2836,Z2836⟩,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4243 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,(R (R Z5274 u56 56) u120 120),Z897,Z897⟩,⟨(R Z1893 u45 45),Z6735,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u57 Z2945 57),Z7503,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z287,(R Z4837 u127 127),Z287,Z287⟩,⟨Z1124,(R Z5597 u127 127),Z1124,Z1124⟩,⟨Z2074,Z6883,Z2074,Z2074⟩,⟨Z3341,(R (R Z7737 u28 28) u108 108),Z3341,Z3341⟩⟩,⟨⟨Z453,Z4979,Z453,Z453⟩,⟨(R (R Z1469 u25 25) u30 30),(R Z5739 u117 117),(R (R Z1469 u25 25) u30 30),(R (R Z1469 u25 25) u30 30)⟩,⟨(R u107 Z2432 107),Z7036,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3551⟩,⟨⟨Z663,(R Z5120 u84 84),Z663,Z663⟩,⟨(R u65 Z1704 65),Z6094,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u99 Z2659 99),(R Z7193 u80 80),(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4551 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z969 u67 67) u91 91),(R (R Z5310 u56 56) u120 120),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1936,Z6768,Z1936,Z1936⟩,⟨(R u57 Z3029 57),Z7537,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4864 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),Z5636,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2151,Z6900,Z2151,Z2151⟩,⟨Z3388,(R Z7768 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z491 u90 90),Z5002,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u126 Z1530 126),(R Z5773 u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2488,(R Z7069 u80 80),Z2488,Z2488⟩,Z3595⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1746,(R Z6330 u80 80),Z1746,Z1746⟩,⟨Z2700,(R Z7288 u108 108),Z2700,Z2700⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4734,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,Z5532,Z1032,Z1032⟩,⟨(R Z1974 u110 110),Z6805,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z3121 u108 108),(R Z7595 u28 28),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4902 u56 56) u120 120) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1199,(R (R Z5660 u56 56) u120 120),Z1199,Z1199⟩,⟨Z2255,(R (R Z6942 u80 80) u108 108),Z2255,Z2255⟩,⟨Z3445,(R Z7813 u108 108),Z3445,Z3445⟩⟩,⟨⟨Z557,(R (R Z5039 u56 56) u120 120),Z557,Z557⟩,⟨Z1582,(R Z5842 u127 127),Z1582,Z1582⟩,⟨Z2573,Z7096,Z2573,Z2573⟩,Z3670⟩,⟨⟨Z769,(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),Z769,Z769⟩,⟨Z1764,Z6442,Z1764,Z1764⟩,⟨(R u62 Z2777 62),(R Z7400 u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z4777,(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨Z1080,(R Z5571 u127 127),Z1080,Z1080⟩,⟨(R u71 Z2019 71),(R Z6840 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3231,(R Z7643 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u1 Z392 1),Z4930,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z5703 u117 117),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z6983,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,Z3501⟩,⟨⟨(R Z621 u45 45),(R Z5060 u84 84),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1641,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1641,Z1641⟩,⟨Z2611,(R Z7136 u28 28),Z2611,Z2611⟩,Z3726⟩,⟨⟨(R u65 Z849 65),Z5251,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1835,(R Z6690 u108 108),Z1835,Z1835⟩,⟨Z2843,(R (R Z7457 u80 80) u108 108),Z2843,Z2843⟩,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4093,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z859,(R Z5257 u127 127),Z859,Z859⟩,⟨(R u99 Z1847 99),Z6714,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2851,(R Z7466 u80 80),Z2851,Z2851⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4813,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1101 u30 30),(R Z5580 u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2041,Z6848,Z2041,Z2041⟩,⟨(R u126 Z3303 126),(R (R Z7693 u28 28) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4966,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u27 (R Z1364 u25 25) 27) u28 28),Z5710,(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R u27 (R Z1364 u25 25) 27) u28 28)⟩,⟨(R u62 Z2367 62),(R Z6995 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3515⟩,⟨⟨(R u109 Z632 109),(R (R Z5069 u84 84) u117 117),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1656 u80 80),(R (R Z5871 u117 117) u127 127),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2635,Z7146,Z2635,Z2635⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4421,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5295 u56 56) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u109 Z1902 109),Z6743,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u121 Z2955 121),Z7513,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z292,(R (R Z4846 u56 56) u120 120),Z292,Z292⟩,⟨Z1129,Z5606,Z1129,Z1129⟩,⟨(R Z2081 u120 120),Z6888,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3357,(R (R Z7744 u28 28) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z467,(R Z4987 u117 117),Z467,Z467⟩,⟨Z1479,(R (R Z5744 u56 56) u120 120),Z1479,Z1479⟩,⟨Z2455,Z7048,Z2455,Z2455⟩,Z3569⟩,⟨⟨(R Z678 u30 30),(R Z5128 u84 84),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1726,Z6138,Z1726,Z1726⟩,⟨Z2670,Z7225,Z2670,Z2670⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4587 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z977,Z5514,Z977,Z977⟩,⟨Z1951,(R Z6782 u80 80),Z1951,Z1951⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7568 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4886 u56 56) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),Z5641,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2161 u58 58),Z6920,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3417,(R Z7787 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R Z515 u43 43),Z5010,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u126 Z1546 126),(R Z5779 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2507,(R (R Z7078 u80 80) u108 108),Z2507,Z2507⟩,Z3616⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1753,(R Z6362 u28 28),Z1753,Z1753⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7299 u80 80),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3835⟩⟩,⟨⟨⟨Z163,(R (R Z4748 u56 56) u120 120),Z163,Z163⟩,⟨Z1051,(R Z5541 u127 127),Z1051,Z1051⟩,⟨(R u7 Z1986 7),Z6813,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z3181 62),(R Z7608 u108 108),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4911 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1222,(R (R Z5669 u56 56) u120 120),Z1222,Z1222⟩,⟨Z2260,Z6959,Z2260,Z2260⟩,⟨Z3456,(R Z7851 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z574,(R (R Z5044 u56 56) u120 120),Z574,Z574⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5848 u117 117),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R Z2585 u58 58),(R Z7103 u108 108),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3690⟩,⟨⟨Z779,(R (R Z5232 u56 56) u120 120),Z779,Z779⟩,⟨(R u107 (R u99 Z1802 99) 107),(R Z6534 u28 28),(R u107 (R u99 Z1802 99) 107),(R u107 (R u99 Z1802 99) 107)⟩,⟨(R u62 Z2792 62),(R Z7421 u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4176 u84 84) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u26 Z873 26),(R Z5264 u117 117),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u99 Z1854 99),Z6720,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7490,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4820,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,(R (R (R Z5585 u56 56) u120 120) u127 127),Z1108,Z1108⟩,⟨(R Z2055 u56 56),Z6858,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3322,Z7707,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z427 65),Z4972,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5715,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2409,Z7003,Z2409,Z2409⟩,Z3524⟩,⟨⟨Z646,(R Z5102 u84 84),Z646,Z646⟩,⟨(R u1 Z1666 1),Z5986,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2646,(R Z7163 u108 108),Z2646,Z2646⟩,Z3757⟩⟩,⟨⟨⟨Z35,(R Z4467 u127 127),Z35,Z35⟩,⟨(R u27 Z926 27),(R (R Z5300 u56 56) u120 120),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1925,(R Z6749 u80 80),Z1925,Z1925⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7521,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z296,Z4853,Z296,Z296⟩,⟨(R u7 Z1139 7),(R Z5613 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,Z6892,Z2136,Z2136⟩,⟨Z3375,(R Z7757 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z479,Z4991,Z479,Z479⟩,⟨Z1487,(R (R (R Z5751 u56 56) u120 120) u127 127),Z1487,Z1487⟩,⟨Z2463,Z7055,Z2463,Z2463⟩,Z3575⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z5136 u84 84),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1735,Z6178,Z1735,Z1735⟩,⟨Z2680,(R Z7255 u28 28),Z2680,Z2680⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4699 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z986,Z5519,Z986,Z986⟩,⟨Z1960,(R Z6791 u80 80),Z1960,Z1960⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7586,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4891 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2187 u105 105) u110 110),Z6927,(R (R Z2187 u105 105) u110 110),(R (R Z2187 u105 105) u110 110)⟩,⟨Z3425,Z7794,Z3425,Z3425⟩⟩,⟨⟨Z546,(R Z5017 u117 117),Z546,Z546⟩,⟨Z1557,(R (R Z5785 u117 117) u127 127),Z1557,Z1557⟩,⟨(R u121 Z2535 121),Z7084,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3633⟩,⟨⟨(R u71 Z742 71),(R Z5181 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1757,Z6394,Z1757,Z1757⟩,⟨Z2726,Z7309,Z2726,Z2726⟩,Z3860⟩⟩,⟨⟨⟨Z178,(R Z4756 u84 84),Z178,Z178⟩,⟨(R Z1072 u117 117),Z5549,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1997 7),(R Z6829 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3200 126),(R Z7628 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4917 u84 84) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5690 u56 56) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2266 u43 43),Z6969,(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3471⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z5049,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5852 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2590,Z7123,Z2590,Z2590⟩,Z3696⟩,⟨⟨(R u1 Z814 1),Z5240,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,(R Z6562 u28 28),Z1818,Z1818⟩,⟨(R u126 Z2818 126),(R (R Z7444 u28 28) u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4187 u84 84) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u26 Z882 26),Z5270,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1863,Z6732,Z1863,Z1863⟩,⟨(R u57 Z2939 57),Z7499,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z269,Z4831,Z269,Z269⟩,⟨Z1119,(R Z5594 u117 117),Z1119,Z1119⟩,⟨Z2067,(R Z6874 u108 108),Z2067,Z2067⟩,⟨Z3328,(R Z7729 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u26 Z446 26),(R (R Z4976 u56 56) u120 120),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5735 u56 56) u120 120),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R (R Z2427 u43 43) u45 45),Z7011,(R (R Z2427 u43 43) u45 45),(R (R Z2427 u43 43) u45 45)⟩,Z3546⟩,⟨⟨Z656,(R Z5113 u84 84),Z656,Z656⟩,⟨(R u65 Z1695 65),Z6031,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u99 Z2655 99),(R Z7173 u80 80),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4487,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R (R Z5307 u56 56) u117 117) u120 120),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1933,(R Z6764 u80 80),Z1933,Z1933⟩,⟨(R u57 Z3019 57),(R (R Z7527 u28 28) u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4861,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1146 7),Z5632,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2145,(R Z6897 u108 108),Z2145,Z2145⟩,⟨Z3384,(R (R Z7764 u28 28) u108 108),Z3384,Z3384⟩⟩,⟨⟨Z488,(R (R Z4999 u56 56) u120 120),Z488,Z488⟩,⟨(R Z1497 u125 125),(R Z5770 u117 117),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2477 u64 64),Z7063,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3591⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z5150 u84 84),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1741,(R (R Z6311 u28 28) u80 80),Z1741,Z1741⟩,⟨(R Z2691 u56 56),(R Z7268 u108 108),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4723 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z996 u28 28),(R (R Z5529 u56 56) u120 120),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1969,Z6801,Z1969,Z1969⟩,⟨Z3115,(R Z7592 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4898 u56 56) u117 117) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1187,Z5653,Z1187,Z1187⟩,⟨(R (R u107 (R Z2238 u105 105) 107) u108 108),(R Z6937 u80 80),(R (R u107 (R Z2238 u105 105) 107) u108 108),(R (R u107 (R Z2238 u105 105) 107) u108 108)⟩,⟨Z3433,Z7810,Z3433,Z3433⟩⟩,⟨⟨Z551,Z5036,Z551,Z551⟩,⟨Z1563,Z5838,Z1563,Z1563⟩,⟨(R u121 Z2548 121),(R Z7091 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3663⟩,⟨⟨(R u71 Z749 71),(R (R Z5188 u84 84) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1761,(R Z6411 u28 28),Z1761,Z1761⟩,⟨Z2744,(R Z7357 u28 28),Z2744,Z2744⟩,Z3866⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4771,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1076,(R Z5568 u117 117),Z1076,Z1076⟩,⟨(R u71 Z2013 71),Z6837,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3206 126),Z7634,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z386 u80 80),Z4924,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5697 u127 127),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R Z6978 u108 108),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,Z3493⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z5054 u56 56) u120 120),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1634,(R (R Z5859 u117 117) u127 127),Z1634,Z1634⟩,⟨Z2607,(R Z7132 u28 28),Z2607,Z2607⟩,Z3713⟩,⟨⟨(R u65 Z843 65),Z5245,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1832,(R Z6674 u108 108),Z1832,Z1832⟩,⟨Z2839,(R Z7453 u80 80),Z2839,Z2839⟩,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4251 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z909,Z5275,Z909,Z909⟩,⟨Z1894,Z6737,Z1894,Z1894⟩,⟨(R (R u57 (R Z2948 u25 25) 57) u58 58),Z7504,(R (R u57 (R Z2948 u25 25) 57) u58 58),(R (R u57 (R Z2948 u25 25) 57) u58 58)⟩⟩,⟨⟨Z288,Z4839,Z288,Z288⟩,⟨Z1125,Z5598,Z1125,Z1125⟩,⟨(R Z2077 u120 120),Z6884,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3351,(R Z7739 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u26 Z456 26),Z4980,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R Z1470 u25 25) u30 30),(R (R Z5740 u56 56) u120 120),(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,⟨(R u107 Z2434 107),(R Z7038 u80 80),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3563⟩,⟨⟨Z665,(R Z5121 u84 84),Z665,Z665⟩,⟨Z1712,Z6114,Z1712,Z1712⟩,⟨Z2661,(R (R Z7198 u80 80) u108 108),Z2661,Z2661⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4568,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z971,(R (R (R Z5311 u56 56) u120 120) u127 127),Z971,Z971⟩,⟨Z1937,Z6770,Z1937,Z1937⟩,⟨(R u57 (R u27 Z3031 27) 57),(R Z7557 u108 108),(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4865 u56 56) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),(R Z5637 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2154,Z6904,Z2154,Z2154⟩,⟨Z3390,Z7771,Z3390,Z3390⟩⟩,⟨⟨(R Z492 u90 90),Z5005,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u126 Z1535 126),(R Z5775 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z7072 u28 28) u80 80),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3596⟩,⟨⟨(R u7 Z713 7),(R (R Z5156 u84 84) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1749,(R (R Z6334 u80 80) u108 108),Z1749,Z1749⟩,⟨Z2706,Z7292,Z2706,Z2706⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4739,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,Z5535,Z1044,Z1044⟩,⟨(R Z1975 u110 110),Z6807,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z3123 u108 108),(R Z7596 u28 28),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4904 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1203,(R Z5662 u127 127),Z1203,Z1203⟩,⟨Z2256,(R Z6949 u28 28),Z2256,Z2256⟩,⟨Z3446,(R Z7838 u108 108),Z3446,Z3446⟩⟩,⟨⟨Z559,Z5040,Z559,Z559⟩,⟨(R Z1600 u91 91),(R Z5843 u117 117),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2576,(R Z7097 u28 28),Z2576,Z2576⟩,Z3672⟩,⟨⟨Z770,(R (R Z5192 u84 84) u127 127),Z770,Z770⟩,⟨(R u107 (R u99 Z1793 99) 107),Z6486,(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨(R u62 Z2780 62),(R Z7409 u80 80),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3875⟩⟩,⟨⟨⟨Z194,Z4778,Z194,Z194⟩,⟨Z1082,(R (R Z5574 u56 56) u120 120),Z1082,Z1082⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z6843 u28 28),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R Z3232 u64 64),(R Z7650 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z396 1),Z4931,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5704 u117 117) u127 127),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2360 62),(R Z6988 u108 108),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3503⟩,⟨⟨(R Z625 u45 45),(R Z5061 u84 84),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1643,(R (R Z5866 u56 56) u120 120),Z1643,Z1643⟩,⟨Z2612,Z7137,Z2612,Z2612⟩,Z3727⟩,⟨⟨(R u65 Z851 65),Z5252,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1836,(R Z6694 u108 108),Z1836,Z1836⟩,⟨(R Z2847 u56 56),(R Z7458 u80 80),(R Z2847 u56 56),(R Z2847 u56 56)⟩,(R Z4036 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33706 ok33706)
