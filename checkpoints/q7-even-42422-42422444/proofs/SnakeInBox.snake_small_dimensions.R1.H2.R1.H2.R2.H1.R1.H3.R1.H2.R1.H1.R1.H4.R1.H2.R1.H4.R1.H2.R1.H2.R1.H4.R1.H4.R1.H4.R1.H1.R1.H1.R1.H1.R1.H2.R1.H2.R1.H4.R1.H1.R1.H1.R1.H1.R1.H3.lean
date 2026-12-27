import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s37226 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116978478555529244) (lf 936849887495585812) (lf 90117)) (node (lf 12013838499) (lf 9150593952646429409308) (lf 12013838499) (lf 12013838499)) (node (lf 15638077641) (lf 1026920779055136822) (lf 15638077641) (lf 15638077641)) (node (lf 16040902862) (lf 1130511268944838682) (lf 16040902862) (lf 16040902862))) (node (node (lf 1155211) (lf 981896874993221639) (lf 828759099599880230) (lf 1155211)) (node (lf 130304007577741) (lf 125357211287616) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436416017) (lf 9150539929242110165056) (lf 5436416017) (lf 5436416017)) (node (lf 2007229) (lf 1130525564072607792) (lf 2007229) (lf 2007229))) (node (node (lf 3422740499) (lf 7084369463003828371480) (lf 1044957166320730182) (lf 3422740499)) (node (lf 105015777091735) (lf 94565114003500) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909905947) (lf 8412697198885266473044) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211559) (lf 882782497342062600) (lf 3211559) (lf 3211559))) (node (node (lf 85232590957989897410068490) (lf 1116978477548339228) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953559217) (lf 1008918473160097844) (lf 12953559217) (lf 12953559217)) (node (lf 130307497435301) (lf 138003608223752) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277151) (lf 936856480001851400) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597573) (lf 14228185172) (lf 693636810684973078) (lf 1597573)) (node (lf 94569074278532) (lf 116559775957036) (lf 94569074278532) (lf 94569074278532)) (node (lf 981897982156300426) (lf 1035937872303685690) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 679987) (lf 137999715713060) (lf 679987) (lf 679987))) (node (node (lf 6346382602072256233604) (lf 1117012563684425818) (lf 909828291207708714) (lf 6346382602072256233604)) (node (lf 7449468971) (lf 125358016593996) (lf 7449468971) (lf 7449468971)) (node (lf 14295916739) (lf 8412634141893413404744) (lf 14295916739) (lf 14295916739)) (node (lf 3227907) (lf 138004682702958) (lf 3227907) (lf 3227907))) (node (node (lf 46732801155093) (lf 7527172385566955733016) (lf 46732801155093) (lf 46732801155093)) (node (lf 136902151184567) (lf 9150539918246993887276) (lf 136902151184567) (lf 136902151184567)) (node (lf 630813) (lf 8486511200076538052698) (lf 630813) (lf 630813)) (node (lf 3375413) (lf 1044916484389896200) (lf 3375413) (lf 3375413))) (node (node (lf 86322065875085) (lf 954848888547131420) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 123153758814260) (lf 15235375299) (lf 15235375299)) (node (lf 135805726957799) (lf 134699570216972) (lf 135805726957799) (lf 135805726957799)) (node (lf 3441009) (lf 6051198665889813790732) (lf 3441009) (lf 3441009)))) (node (node (node (lf 4630585349) (lf 954857688331354156) (lf 855766397270605846) (lf 4630585349)) (node (lf 1035923583015338118) (lf 15301640244) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323533) (lf 1008926169741606970) (lf 130306155323533) (lf 130306155323533)) (node (lf 1728691) (lf 1130511269750145062) (lf 1728691) (lf 1728691))) (node (node (lf 1187975) (lf 85772107743256) (lf 882809992917844030) (lf 1187975)) (node (lf 4362477615) (lf 125359358771296) (lf 4362477615) (lf 4362477615)) (node (lf 1827027) (lf 1008916274808094792) (lf 1827027) (lf 1827027)) (node (lf 3293449) (lf 1103512763743715396) (lf 3293449) (lf 3293449))) (node (node (lf 30238247673875) (lf 1116976278525526040) (lf 30238247673875) (lf 30238247673875)) (node (lf 1564735) (lf 1116987273641803820) (lf 1564735) (lf 1564735)) (node (lf 17248821471) (lf 1035953267077333092) (lf 17248821471) (lf 17248821471)) (node (lf 3350935) (lf 882795691481792520) (lf 3350935) (lf 3350935))) (node (node (lf 10671579287) (lf 9150449837458353291292) (lf 10671579287) (lf 10671579287)) (node (lf 125907571875973) (lf 7822284278442500816950) (lf 125907571875973) (lf 125907571875973)) (node (lf 8121032805) (lf 138001058529300) (lf 8121032805) (lf 8121032805)) (node (lf 3383707) (lf 828752500785184780) (lf 3383707) (lf 3383707)))) (node (node (node (lf 319495) (lf 100064887128118) (lf 828753601907441700) (lf 319495)) (node (lf 95668988559498) (lf 12885426234) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449731143) (lf 8412616123096857378880) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161192) (lf 138000118366250) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 3288473613) (lf 112160387203096) (lf 1071971072872398928) (lf 3288473613)) (node (lf 12282388627) (lf 94561892728876) (lf 12282388627) (lf 12282388627)) (node (lf 2039961) (lf 954875279644983372) (lf 2039961) (lf 2039961)) (node (lf 3162391) (lf 1103509466014089296) (lf 3162391) (lf 3162391))) (node (node (lf 12416393367) (lf 136349911810076) (lf 12416393367) (lf 12416393367)) (node (lf 105015575691422) (lf 136347495383092) (lf 105015575691422) (lf 105015575691422)) (node (lf 15504007331) (lf 134701314785288) (lf 15504007331) (lf 15504007331)) (node (lf 3342663) (lf 96761721257992) (lf 3342663) (lf 3342663))) (node (node (lf 864778000343957648) (lf 9150503880653881835548) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 12027736546106338197510) (lf 918834387998048310) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1630363545428901930) (lf 1130500273559961622) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 954846692946640920) (lf 8560226075896518934540) (lf 954846692946640920) (lf 954846692946640920))))) (node (node (node (node (lf 548871) (lf 11543863340) (lf 8560145015501272629268) (lf 548871)) (node (lf 15235080355) (lf 1035913683316555804) (lf 15235080355) (lf 15235080355)) (node (lf 58829979623499) (lf 900825483422728250) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407076245678) (lf 1130525562596212762) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1155085) (lf 1008918476045942860) (lf 909828290939273254) (lf 1155085)) (node (lf 8707709976289488486564) (lf 112163608428616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1008921229322191048) (lf 981890278997311552) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1720444884563640414) (lf 138001461477438) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10403094675) (lf 819738703521300504) (lf 8781695128555888640080) (lf 10403094675)) (node (lf 105015642841239) (lf 9150449846254446313516) (lf 105015642841239) (lf 105015642841239)) (node (lf 1126021967331868826) (lf 8412724220483030745172) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3326247) (lf 1044912086343319560) (lf 3326247) (lf 3326247))) (node (node (lf 8043492070650799079562) (lf 7379517370382741323804) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17248559281) (lf 112158642372660) (lf 17248559281) (lf 17248559281)) (node (lf 9003074083391570215076) (lf 138004682096648) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440993) (lf 114354578571272) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1597575) (lf 15033524320) (lf 828753600967917590) (lf 1597575)) (node (lf 1026915284114751620) (lf 126455380754476) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921925) (lf 981896874993221690) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007267) (lf 1130525563267301412) (lf 2007267) (lf 2007267))) (node (node (lf 7527046286980775231620) (lf 1035951068926492768) (lf 882798990151155754) (lf 7527046286980775231620)) (node (lf 11879702699) (lf 119860995244116) (lf 11879702699) (lf 11879702699)) (node (lf 1728659) (lf 8043735289215570313288) (lf 1728659) (lf 1728659)) (node (lf 3293443) (lf 1103496270666399806) (lf 3293443) (lf 3293443))) (node (node (lf 117108257235091) (lf 900803496814116888) (lf 117108257235091) (lf 117108257235091)) (node (lf 136351858475160) (lf 8486484153190006341676) (lf 136351858475160) (lf 136351858475160)) (node (lf 69825364451359) (lf 1035947768177016922) (lf 69825364451359) (lf 69825364451359)) (node (lf 3522869) (lf 792716001010696200) (lf 3522869) (lf 3522869))) (node (node (lf 846763051944411276) (lf 1035913683047759900) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 55530505183301) (lf 8456585268) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108016365787996386) (lf 1130517865075179532) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3391859) (lf 828743704692031500) (lf 3391859) (lf 3391859)))) (node (node (node (lf 2483200005) (lf 94567328989228) (lf 909809593067552790) (lf 2483200005)) (node (lf 1400875) (lf 1032244) (lf 1400875) (lf 1400875)) (node (lf 1062963875027697804) (lf 1026943867054456890) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007253) (lf 1130514568285077542) (lf 2007253) (lf 2007253))) (node (node (lf 1302667) (lf 7379400274593406222360) (lf 1071961177267748926) (lf 1302667)) (node (lf 106114751783085) (lf 15033417824) (lf 106114751783085) (lf 106114751783085)) (node (lf 2023575) (lf 1026930673317609544) (lf 2023575) (lf 2023575)) (node (lf 3244301) (lf 138002668585030) (lf 3244301) (lf 3244301))) (node (node (lf 10256632912558071889926) (lf 10469408796) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 69823350956087) (lf 918834384642424884) (lf 69823350956087) (lf 69823350956087)) (node (lf 17248821457) (lf 126452293779558) (lf 17248821457) (lf 17248821457)) (node (lf 3473729) (lf 91264163037192) (lf 3473729) (lf 3473729))) (node (node (lf 14966841503) (lf 8043681221830785957916) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182341) (lf 7527172402059630149686) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108608659657) (lf 137998641971220) (lf 128108608659657) (lf 128108608659657)) (node (lf 83571943604235) (lf 828753600296828940) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 40133852209157) (lf 116557561364538) (lf 8560054952304818077732) (lf 40133852209157)) (node (lf 24741897609229) (lf 14630469690) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730831) (lf 7822338327135587500096) (lf 16040730831) (lf 16040730831)) (node (lf 17249018103) (lf 1103509463463952426) (lf 17249018103) (lf 17249018103))) (node (node (lf 5436219409) (lf 125354526933016) (lf 7674728344649111994430) (lf 5436219409)) (node (lf 1387137825643986964) (lf 94566456131628) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14295834777) (lf 981896876067078220) (lf 14295834777) (lf 14295834777)) (node (lf 3293463) (lf 1130534363252768862) (lf 3293463) (lf 3293463))) (node (node (lf 12416393365) (lf 8043555121041219354652) (lf 12416393365) (lf 12416393365)) (node (lf 21475369008) (lf 1008911876090232884) (lf 21475369008) (lf 21475369008)) (node (lf 1603338648727339076) (lf 138000520839176) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3195211) (lf 107764488110088) (lf 3195211) (lf 3195211))) (node (node (lf 1008911880251703440) (lf 8412670146501176623132) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 40136939708425) (lf 954863183674900534) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906480301) (lf 137998776188950) (lf 15906480301) (lf 15906480301)) (node (lf 1116976279532273688) (lf 7674521155976508391444) (lf 1116976279532273688) (lf 1116976279532273688))))) (node (node (node (node (lf 286739) (lf 12214951990) (lf 909808493555925012) (lf 286739)) (node (lf 1351717) (lf 85770363551772) (lf 1351717) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 1008911876090232890) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7047094321) (lf 1130496975964553252) (lf 7047094321) (lf 7047094321))) (node (node (lf 81000834017446539126980612) (lf 1026937272333533268) (lf 1071957877524906022) (lf 81000834017446539126980612)) (node (lf 8707709976289488437388) (lf 125357748158536) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1008921229322158224) (lf 1008911876761583680) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17249018081) (lf 134703731900490) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013723795) (lf 1008889885857628184) (lf 12013723795) (lf 12013723795)) (node (lf 135801968320663) (lf 8265060173910305767468) (lf 135801968320663) (lf 135801968320663)) (node (lf 745557) (lf 9150611997831264501844) (lf 745557) (lf 745557)) (node (lf 3260715) (lf 792714901499052040) (lf 3260715) (lf 3260715))) (node (node (lf 1286173) (lf 8264961085922410414108) (lf 1286173) (lf 1286173)) (node (lf 5033730115) (lf 1117009263874179124) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616103) (lf 1130488178260787212) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457383) (lf 1044946171204288520) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1335443) (lf 15435874315) (lf 765694404723032086) (lf 1335443)) (node (lf 10846928735012479320070) (lf 12214255668) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388872717) (lf 1117004865827602490) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023651) (lf 1103475378334548006) (lf 2023651) (lf 2023651))) (node (node (lf 253963) (lf 1117019160485757030) (lf 882806693846089776) (lf 253963)) (node (lf 11745452199) (lf 14227947604) (lf 11745452199) (lf 11745452199)) (node (lf 5704933445) (lf 9150539933640156676168) (lf 5704933445) (lf 5704933445)) (node (lf 3449251) (lf 1130531062570352702) (lf 3449251) (lf 3449251))) (node (node (lf 117108525670533) (lf 8412670144302153367576) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638576050203) (lf 9150593961442522431532) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321435) (lf 1026943868799320160) (lf 15101321435) (lf 15101321435)) (node (lf 3391803) (lf 936831191234035720) (lf 3391803) (lf 3391803))) (node (node (lf 6375596059) (lf 7379562406379015110684) (lf 6375596059) (lf 6375596059)) (node (lf 97926681079912863791333380) (lf 954863182198292534) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108016365787996326) (lf 1103464382010146836) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3424633) (lf 7453151215494289850380) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11074117765) (lf 123154631229492) (lf 8560226081394077073430) (lf 11074117765)) (node (lf 58827831861283) (lf 112162400469046) (lf 58827831861283) (lf 58827831861283)) (node (lf 5436465227) (lf 125351439925306) (lf 5436465227) (lf 5436465227)) (node (lf 8523800679) (lf 1103509463195516966) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433735) (lf 8412417942723020161048) (lf 114361557975110) (lf 1433735)) (node (lf 97318457409680) (lf 15301853284) (lf 97318457409680) (lf 97318457409680)) (node (lf 1745097) (lf 9150620998433449492552) (lf 1745097) (lf 1745097)) (node (lf 3162383) (lf 138004682096710) (lf 3162383) (lf 3162383))) (node (node (lf 12282224791) (lf 109961632350236) (lf 12282224791) (lf 12282224791)) (node (lf 96114251527134608856825886) (lf 1116992771199516724) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1859683) (lf 137998104625160) (lf 1859683) (lf 1859683)) (node (lf 3195205) (lf 792726996127137800) (lf 3195205) (lf 3195205))) (node (node (lf 15101075615) (lf 9150485866255372320796) (lf 15101075615) (lf 15101075615)) (node (lf 8412670170696942895236) (lf 8412616117599299239990) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108541542600) (lf 1130525562193559572) (lf 128108541542600) (lf 128108541542600)) (node (lf 112159246352395) (lf 828759097855049740) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 9740205138888510980100) (lf 7114014731) (lf 101166076182564) (lf 9740205138888510980100)) (node (lf 97318390292645) (lf 868410) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071978771065200842) (lf 918839884214009920) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2056411) (lf 1130507971886301232) (lf 2056411) (lf 2056411))) (node (node (lf 1450129) (lf 10201579544) (lf 999906875724578884) (lf 1450129)) (node (lf 34638307581975) (lf 8412535047308448284716) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867118911640) (lf 9150593979034708475980) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3195163) (lf 675616911396012040) (lf 3195163) (lf 3195163))) (node (node (lf 50029725442067) (lf 85765799706652) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691389105) (lf 918844280247222324) (lf 106115691389105) (lf 106115691389105)) (node (lf 130307766132963) (lf 134703328296968) (lf 130307766132963) (lf 130307766132963)) (node (lf 3342667) (lf 122058139484168) (lf 3342667) (lf 3342667))) (node (node (lf 2885984291) (lf 8265123215508996046876) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874309) (lf 8412697182392592056374) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449960527) (lf 1130525562327777302) (lf 7449960527) (lf 7449960527)) (node (lf 85770967089180) (lf 828753600833699860) (lf 85770967089180) (lf 85770967089180))))) (node (node (node (node (lf 1106053) (lf 13690830855) (lf 7674755343157132083220) (lf 1106053)) (node (lf 10773132750418740527108) (lf 11543199788) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 120410282221763) (lf 954873077803057210) (lf 120410282221763) (lf 120410282221763)) (node (lf 202317119488048) (lf 138001058660388) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 95118293049477) (lf 116557561708628) (lf 1044926379994955814) (lf 95118293049477)) (node (lf 4228259887) (lf 13422805064) (lf 4228259887) (lf 4228259887)) (node (lf 5704933395) (lf 1116998269160849472) (lf 5704933395) (lf 5704933395)) (node (lf 3162371) (lf 134705074077790) (lf 3162371) (lf 3162371))) (node (node (lf 7748434236364146507923) (lf 7822284261949826400280) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 8043735273822407524396) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794701) (lf 1117009263874359380) (lf 794701) (lf 794701)) (node (lf 3178801) (lf 81368558239752) (lf 3178801) (lf 3178801))) (node (node (lf 1946329101) (lf 819740902544556060) (lf 1946329101) (lf 1946329101)) (node (lf 6644359235) (lf 119855223881780) (lf 6644359235) (lf 6644359235)) (node (lf 65427854647335) (lf 1103478675124649996) (lf 65427854647335) (lf 65427854647335)) (node (lf 3457387) (lf 1044957166320730120) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1089541) (lf 16644137080) (lf 882806692101259286) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 13690830900) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886871749) (lf 1026937269984591930) (lf 130305886871749) (lf 130305886871749)) (node (lf 2056403) (lf 134702523793446) (lf 2056403) (lf 2056403))) (node (node (lf 647199) (lf 136348770959466) (lf 7674728336952530599984) (lf 647199)) (node (lf 16040452263) (lf 125358956118106) (lf 16040452263) (lf 16040452263)) (node (lf 14295916741) (lf 981894677043822664) (lf 14295916741) (lf 14295916741)) (node (lf 3178761) (lf 1103496271069052996) (lf 3178761) (lf 3178761))) (node (node (lf 954846693886673028) (lf 8412724187497681911832) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1414162721943142426) (lf 9150611975841031946284) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1843297) (lf 123153758896224) (lf 1843297) (lf 1843297)) (node (lf 3162431) (lf 999883785980035080) (lf 3162431) (lf 3162431))) (node (node (lf 1302683) (lf 8265006121918684200988) (lf 1302683) (lf 1302683)) (node (lf 125908377182403) (lf 100062672142390) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500755045) (lf 1130496974890811412) (lf 66527500755045) (lf 66527500755045)) (node (lf 3187075) (lf 8781316788803793485836) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 981884783653765174) (lf 936849887898239002) (lf 13221798021)) (node (lf 90068884532267569981440010) (lf 126456051843126) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302214727) (lf 136347495776314) (lf 5302214727) (lf 5302214727)) (node (lf 2023655) (lf 1130500274902138922) (lf 2023655) (lf 2023655))) (node (node (lf 1695919) (lf 10200973336) (lf 936859785516154954) (lf 1695919)) (node (lf 3691421747) (lf 16643981418) (lf 3691421747) (lf 3691421747)) (node (lf 2040033) (lf 1117002667207360584) (lf 2040033) (lf 2040033)) (node (lf 3293455) (lf 1103509465611436106) (lf 3293455) (lf 3293455))) (node (node (lf 153933305774088) (lf 123155772080156) (lf 153933305774088) (lf 153933305774088)) (node (lf 105565935550638) (lf 116553870164020) (lf 105565935550638) (lf 105565935550638)) (node (lf 15504023779) (lf 137998775795720) (lf 15504023779) (lf 15504023779)) (node (lf 3211591) (lf 936842186350477320) (lf 3211591) (lf 3211591))) (node (node (lf 12953297041) (lf 8265060165114212745244) (lf 12953297041) (lf 12953297041)) (node (lf 12027628456416746422278) (lf 8043699250522946633782) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61030076801067) (lf 1130488178931875862) (lf 61030076801067) (lf 61030076801067)) (node (lf 83571943833624) (lf 1044936278015803404) (lf 83571943833624) (lf 83571943833624)))) (node (node (node (lf 106507) (lf 954873081225707592) (lf 7674728330355460833316) (lf 106507)) (node (lf 130303739125925) (lf 112163071557696) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436448841) (lf 8265096213702441074752) (lf 5436448841) (lf 5436448841)) (node (lf 2105589) (lf 138000521019440) (lf 2105589) (lf 2105589))) (node (node (lf 1543675923) (lf 1026904284635496472) (lf 8560226106682844512324) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 954857684640153644) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6107586635) (lf 1035940072937799756) (lf 6107586635) (lf 6107586635)) (node (lf 3326235) (lf 765688905285599240) (lf 3326235) (lf 3326235))) (node (node (lf 50031738707987) (lf 954848888547082268) (lf 50031738707987) (lf 50031738707987)) (node (lf 141300197744817) (lf 1026930672914726964) (lf 141300197744817) (lf 141300197744817)) (node (lf 125909316706469) (lf 134703730999304) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342673) (lf 936853181466918920) (lf 3342673) (lf 3342673))) (node (node (lf 6644097059) (lf 981870489130188828) (lf 6644097059) (lf 6644097059)) (node (lf 12101532530700077006856) (lf 1008906379203444790) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 69826438324327) (lf 1130496975293464602) (lf 69826438324327) (lf 69826438324327)) (node (lf 954848891969896476) (lf 792714902975676436) (lf 954848891969896476) (lf 954848891969896476)))))) (node (node (node (node (node (lf 155653) (lf 85771236130844) (lf 1044936278552674324) (lf 155653)) (node (lf 15235063971) (lf 1008892086894460956) (lf 15235063971) (lf 15235063971)) (node (lf 127557309112516) (lf 1035927978309894198) (lf 127557309112516) (lf 127557309112516)) (node (lf 16040902830) (lf 137999044624410) (lf 16040902830) (lf 16040902830))) (node (node (lf 1269899) (lf 981896878281670732) (lf 855785095410728998) (lf 1269899)) (node (lf 103915460010125) (lf 12885770304) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553310987325458780586000) (lf 954868682575216704) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1941693) (lf 1103509463866605616) (lf 1941693) (lf 1941693))) (node (node (lf 5570224147) (lf 7379517368183718068248) (lf 1071984262045827142) (lf 5570224147)) (node (lf 101717107859607) (lf 1116987273641410604) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909840411) (lf 981901274113589332) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227943) (lf 76970511663112) (lf 3227943) (lf 3227943))) (node (node (lf 120407194837147) (lf 85770363109404) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526449) (lf 1026932871938015284) (lf 12953526449) (lf 12953526449)) (node (lf 9003074085041039229124) (lf 134705744510984) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3318163) (lf 999906875724562440) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1138823) (lf 14228217940) (lf 6272631657866327261206) (lf 1138823)) (node (lf 125355869642914) (lf 119858310889516) (lf 125355869642914) (lf 125355869642914)) (node (lf 981896882577490058) (lf 109958276907066) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1666396739890462770) (lf 1130514568150859812) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7526974222789667537028) (lf 119855828156506) (lf 936849888971980842) (lf 7526974222789667537028)) (node (lf 4228243495) (lf 13691076684) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 918844282260521032) (lf 14295916691) (lf 14295916691)) (node (lf 3252619) (lf 1130511271360757822) (lf 3252619) (lf 3252619))) (node (node (lf 46732801187861) (lf 7822320290746845429784) (lf 46732801187861) (lf 46732801187861)) (node (lf 136902151184537) (lf 954857687458938924) (lf 136902151184537) (lf 136902151184537)) (node (lf 1826911) (lf 1008926170412744794) (lf 1826911) (lf 1826911)) (node (lf 3391797) (lf 1071938082556772360) (lf 3391797) (lf 3391797))) (node (node (lf 10537312397) (lf 981870486714007580) (lf 10537312397) (lf 10537312397)) (node (lf 1017928978064244931) (lf 125352782102580) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 131407277777063) (lf 137998105100300) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457393) (lf 6124985642184786214924) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1409392645) (lf 981879286095626284) (lf 882787995034877974) (lf 1409392645)) (node (lf 1035927981061849222) (lf 15435874356) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886822541) (lf 1035947767908483130) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224480056518695862450) (lf 134701315047462) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302673) (lf 702645108243398680) (lf 104465953243198) (lf 1302673)) (node (lf 4362477613) (lf 126458870415456) (lf 4362477613) (lf 4362477613)) (node (lf 1728663) (lf 9150593976835685220424) (lf 1728663) (lf 1728663)) (node (lf 3326217) (lf 1130534361507938372) (lf 3326217) (lf 3326217))) (node (node (lf 30238650343447) (lf 83571340296216) (lf 30238650343447) (lf 30238650343447)) (node (lf 35738356244535) (lf 94566456573996) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843423) (lf 1117018059967381604) (lf 1843423) (lf 1843423)) (node (lf 3375425) (lf 1044925280483049480) (lf 3375425) (lf 3375425))) (node (node (lf 12819095707) (lf 864776898818342940) (lf 12819095707) (lf 12819095707)) (node (lf 125908377247941) (lf 8043645207327418089526) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258185) (lf 1130507970007253012) (lf 7047258185) (lf 7047258185)) (node (lf 3408255) (lf 7674584201973245181964) (lf 3408255) (lf 3408255)))) (node (node (node (lf 581639) (lf 100064014286859) (lf 828755800930730020) (lf 581639)) (node (lf 1417261) (lf 13422362682) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 8486403099391829803072) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161192) (lf 1130514568553513002) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 5435957261) (lf 116558433779736) (lf 1044957171689521246) (lf 5435957261)) (node (lf 100067571941522) (lf 918828887084269612) (lf 100067571941522) (lf 100067571941522)) (node (lf 15101239497) (lf 8265123241897275113548) (lf 15101239497) (lf 15101239497)) (node (lf 3211543) (lf 1103512764549021776) (lf 3211543) (lf 3211543))) (node (node (lf 1253527) (lf 10470015004) (lf 1253527) (lf 1253527)) (node (lf 1581121) (lf 8456192052) (lf 1581121) (lf 1581121)) (node (lf 1035953273856082082) (lf 137999849668616) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408201) (lf 936845484885409800) (lf 3408201) (lf 3408201))) (node (node (lf 1008893188419813520) (lf 918820094346887196) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 1646665) (lf 8043735279319965663286) (lf 1646665) (lf 1646665)) (node (lf 1630361895557480490) (lf 138001058545686) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 981868290710913048) (lf 8781695091172493295628) (lf 981868290710913048) (lf 981868290710913048))))) (node (node (node (node (lf 155659) (lf 1105972) (lf 882786895523250196) (lf 155659)) (node (lf 12013887651) (lf 9150620974244193681436) (lf 12013887651) (lf 12013887651)) (node (lf 58829979639883) (lf 918839882200645690) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407076245678) (lf 1130534358689366042) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 42334217805837) (lf 1026932874287022156) (lf 936849888703545382) (lf 42334217805837)) (node (lf 8707655931444491223180) (lf 116561655005256) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8265082710607389065360) (lf 981890280339488832) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1720444884563640382) (lf 134703329247300) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12013707411) (lf 864774695634288664) (lf 8781695136252470034526) (lf 12013707411)) (node (lf 100617327796375) (lf 7527172396562072010796) (lf 100617327796375) (lf 100617327796375)) (node (lf 1126021967331803290) (lf 1008922871877861460) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3162411) (lf 675621309442588680) (lf 3162411) (lf 3162411))) (node (node (lf 981871590655615114) (lf 7527091322972686172188) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 9445602264933595545776) (lf 981901273039798324) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9003074085041038983332) (lf 1103463281961631756) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391845) (lf 122052099489800) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1204363) (lf 15301927012) (lf 747680006213517334) (lf 1204363)) (node (lf 125355869642884) (lf 11543593004) (lf 125355869642884) (lf 125355869642884)) (node (lf 5436448843) (lf 1008918473160097850) (lf 5436448843) (lf 5436448843)) (node (lf 2007251) (lf 1103509463061299236) (lf 2007251) (lf 2007251))) (node (node (lf 253969) (lf 1117015861950873696) (lf 7674728333653995716650) (lf 253969)) (node (lf 11879702695) (lf 123159530176596) (lf 11879702695) (lf 11879702695)) (node (lf 14698569923) (lf 8265096218100487585864) (lf 14698569923) (lf 14698569923)) (node (lf 3318163) (lf 1130517868430622782) (lf 3318163) (lf 3318163))) (node (node (lf 117108525670547) (lf 8265060162915189489688) (lf 117108525670547) (lf 117108525670547)) (node (lf 1116998273120780440) (lf 981879283881033772) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 12913153249393756454942) (lf 1035947769519194202) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3359031) (lf 101165136265224) (lf 3359031) (lf 3359031))) (node (node (lf 1302559) (lf 85769020981276) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 136347898544180) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870068535266394278) (lf 1130525561656688652) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3252619) (lf 7010429357724455305228) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630683653) (lf 1116987274916986924) (lf 936831191234428950) (lf 4630683653)) (node (lf 58827026571307) (lf 12214288438) (lf 58827026571307) (lf 58827026571307)) (node (lf 1062962225558880396) (lf 123152416636986) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523817079) (lf 1103496269055787046) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433739) (lf 7822122132363240767512) (lf 107764488126532) (lf 1433739)) (node (lf 106114751766673) (lf 126459138850916) (lf 106114751766673) (lf 106114751766673)) (node (lf 16577716375) (lf 9150611991234194735176) (lf 16577716375) (lf 16577716375)) (node (lf 3260685) (lf 138003608223814) (lf 3260685) (lf 3260685))) (node (node (lf 10256632915856606773254) (lf 100066027552796) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 69823350956063) (lf 954863182198259764) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843409) (lf 1117019159881777254) (lf 1843409) (lf 1843409)) (node (lf 3522881) (lf 936839987327189000) (lf 3522881) (lf 3522881))) (node (node (lf 10671595673) (lf 8265042150715703230492) (lf 10671595673) (lf 10671595673)) (node (lf 8412670172896167502018) (lf 7822320307239519846454) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136904835899593) (lf 1130514567077117972) (lf 136904835899593) (lf 136904835899593)) (node (lf 1105931) (lf 828755799320117260) (lf 1105931) (lf 1105931)))) (node (node (node (lf 40133852274697) (lf 119855827861562) (lf 828759099465662500) (lf 40133852274697)) (node (lf 26941055082509) (lf 15033172026) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 8043699256020504772672) (lf 14966972619) (lf 14966972619)) (node (lf 17249018041) (lf 1130531061228175402) (lf 17249018041) (lf 17249018041))) (node (node (lf 1187981) (lf 126454038577176) (lf 936853181466984510) (lf 1187981)) (node (lf 169328347742228) (lf 7527091331768779194412) (lf 169328347742228) (lf 169328347742228)) (node (lf 16711852185) (lf 981896877409255500) (lf 16711852185) (lf 16711852185)) (node (lf 3326231) (lf 1103512766159634536) (lf 3326231) (lf 3326231))) (node (node (lf 1515673) (lf 774704904928591900) (lf 1515673) (lf 1515673)) (node (lf 106115691421881) (lf 1026926274868150324) (lf 106115691421881) (lf 106115691421881)) (node (lf 1603338648727339044) (lf 16443179016) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3244363) (lf 12348604424) (lf 3244363) (lf 3244363))) (node (node (lf 1008911880117485712) (lf 954848890023739420) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 57729796874311) (lf 9150539923744552026166) (lf 57729796874311) (lf 57729796874311)) (node (lf 1957999) (lf 1130514567211335702) (lf 1957999) (lf 1957999)) (node (lf 83571944439832) (lf 693635711173345300) (lf 83571944439832) (lf 83571944439832))))) (node (node (node (node (lf 548883) (lf 1138746) (lf 936830091722801172) (lf 548883)) (node (lf 55528894275619) (lf 1116978477951549468) (lf 55528894275619) (lf 55528894275619)) (node (lf 99740291233317385855918090) (lf 105560230330426) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 202317522337872) (lf 1103478676735262756) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 95118293082253) (lf 1035944471588290644) (lf 882796791127900198) (lf 95118293082253)) (node (lf 1433647) (lf 126457259802696) (lf 1433647) (lf 1433647)) (node (lf 1008921229187940496) (lf 9150593972437638709312) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17249018049) (lf 138002266783818) (lf 17249018049) (lf 17249018049))) (node (node (lf 14161207443) (lf 83569997725720) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 8486421102795223040044) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 745549) (lf 1026937271729553492) (lf 745549) (lf 745549)) (node (lf 3309867) (lf 101165002031112) (lf 3309867) (lf 3309867))) (node (node (lf 15944730714125) (lf 8412535038512355262492) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570601027) (lf 116556688949300) (lf 5570601027) (lf 5570601027)) (node (lf 57731273252903) (lf 1130493675819008012) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359083) (lf 999913472794427400) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597587) (lf 1138794) (lf 792716002487304214) (lf 1597587)) (node (lf 10847144907794593103878) (lf 475188) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724082885) (lf 112158642372666) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023635) (lf 1130496976098770982) (lf 2023635) (lf 2023635))) (node (node (lf 385035) (lf 126452897923174) (lf 101166881488944) (lf 385035)) (node (lf 12819226795) (lf 136353669906516) (lf 12819226795) (lf 12819226795)) (node (lf 46734814781461) (lf 954873080621727816) (lf 46734814781461) (lf 46734814781461)) (node (lf 3482023) (lf 1130534361105285182) (lf 3482023) (lf 3482023))) (node (node (lf 702645114753925252) (lf 9150539907251877609496) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1414164371814629418) (lf 1008900882987483180) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14967070927) (lf 1035951066711900256) (lf 14967070927) (lf 14967070927)) (node (lf 3440955) (lf 999881586956746760) (lf 3440955) (lf 3440955))) (node (node (lf 4228112407) (lf 7527136358968959959068) (lf 4228112407) (lf 4228112407)) (node (lf 125907571876035) (lf 981884780365168694) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108016365720846502) (lf 1130485979774369812) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3449251) (lf 7674512144379207122956) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221601413) (lf 126452897726516) (lf 8560289131788860375062) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 116560447045686) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 125352782102586) (lf 5436465223) (lf 5436465223)) (node (lf 8523800631) (lf 1103512761730449446) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695879) (lf 9150287705672744402968) (lf 122058139484230) (lf 1695879)) (node (lf 105564995960976) (lf 15435907174) (lf 105564995960976) (lf 105564995960976)) (node (lf 2040021) (lf 1035937873914544200) (lf 2040021) (lf 2040021)) (node (lf 3211535) (lf 1103496271471706186) (lf 3211535) (lf 3211535))) (node (node (lf 6715326495144419672198) (lf 112160655638556) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 96114251527134608588390430) (lf 100064014286900) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6913040483) (lf 134700106678280) (lf 6913040483) (lf 6913040483)) (node (lf 3227973) (lf 101166478606344) (lf 3227973) (lf 3227973))) (node (node (lf 10537345169) (lf 900805695837372444) (lf 10537345169) (lf 10537345169)) (node (lf 8412670172895966150788) (lf 9150485880549023481910) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1117020816129425608) (lf 1103509461987557396) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 123154362793995) (lf 8560081960708442816524) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 9740205143286557491204) (lf 9329000506) (lf 936849888569327652) (lf 9740205143286557491204)) (node (lf 97318390292621) (lf 16643981370) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 9150503900445091135552) (lf 1712209) (lf 1712209)) (node (lf 2105595) (lf 1103489672657010736) (lf 2105595) (lf 2105595))) (node (node (lf 1712273) (lf 774702705905336344) (lf 1044942872669372484) (lf 1712273)) (node (lf 65424633159703) (lf 819749697295401004) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794139) (lf 1008918475173527628) (lf 1794139) (lf 1794139)) (node (lf 3244315) (lf 693631310173929480) (lf 3244315) (lf 3244315))) (node (node (lf 50031738724379) (lf 864776894657495068) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575609) (lf 954873077803057204) (lf 12953575609) (lf 12953575609)) (node (lf 128108474425541) (lf 138001863180296) (lf 128108474425541) (lf 128108474425541)) (node (lf 3178833) (lf 127555697704968) (lf 3178833) (lf 3178833))) (node (node (lf 3422855203) (lf 8412697168098940895260) (lf 3422855203) (lf 3422855203)) (node (lf 44535120437257) (lf 981884781439172662) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523735143) (lf 1103509462121775126) (lf 8523735143) (lf 8523735143)) (node (lf 819740903416971292) (lf 747678906701889556) (lf 819740903416971292) (lf 819740903416971292))))) (node (node (node (node (lf 1138821) (lf 13691314252) (lf 8191291198819703324692) (lf 1138821)) (node (lf 10773348923200854310916) (lf 105564659515436) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 981897982156300482) (lf 981894675969933370) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 974947) (lf 1130507971080994852) (lf 974947) (lf 974947))) (node (node (lf 112710479093893) (lf 1008926172627337306) (lf 8560226090190170095654) (lf 112710479093893)) (node (lf 7449485359) (lf 116561923440716) (lf 7449485359) (lf 7449485359)) (node (lf 12470404363979179180050) (lf 7822338331533634011208) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 3187075) (lf 138003608961118) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 8265006119719660945432) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 8412670155297269645356) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794653) (lf 116556689129556) (lf 794653) (lf 794653)) (node (lf 3211569) (lf 909808493555515400) (lf 3211569) (lf 3211569))) (node (node (lf 10537361557) (lf 864776894657544220) (lf 10537361557) (lf 10537361557)) (node (lf 13624713411) (lf 1026943867054456884) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 1130500272888872972) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3285391) (lf 1071984262045827080) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 1032203) (lf 101165136658454) (lf 872488965)) (node (lf 127005875298467) (lf 14227767348) (lf 127005875298467) (lf 127005875298467)) (node (lf 112713566560397) (lf 116555346772026) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056371) (lf 138001058676774) (lf 2056371) (lf 2056371))) (node (node (lf 647215) (lf 9329164394) (lf 936845484885590064) (lf 647215)) (node (lf 16040583343) (lf 14630600794) (lf 16040583343) (lf 16040583343)) (node (lf 14295916693) (lf 9150566955237920948296) (lf 14295916693) (lf 14295916693)) (node (lf 3211529) (lf 1130517868833275972) (lf 3211529) (lf 3211529))) (node (node (lf 954848892909928580) (lf 9150593950447406153752) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953559213) (lf 1026915281496997932) (lf 12953559213) (lf 12953559213)) (node (lf 6510338129) (lf 1117015861346893920) (lf 6510338129) (lf 6510338129)) (node (lf 3244351) (lf 765702099425329160) (lf 3244351) (lf 3244351))) (node (node (lf 1302679) (lf 8412580074508629049372) (lf 1302679) (lf 1302679)) (node (lf 117111747322053) (lf 1116992771199549494) (lf 117111747322053) (lf 117111747322053)) (node (lf 8121032807) (lf 1103478675661520916) (lf 8121032807) (lf 8121032807)) (node (lf 3219847) (lf 6272568601973985820684) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 1008906381149601846) (lf 1044936278955327514) (lf 1105927)) (node (lf 783720904639398026) (lf 12214681654) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989323) (lf 8456585274) (lf 6375989323) (lf 6375989323)) (node (lf 16577781943) (lf 138001058709546) (lf 16577781943) (lf 16577781943))) (node (node (lf 7600842271574581133446) (lf 100065759117336) (lf 1044946176573243466) (lf 7600842271574581133446)) (node (lf 3959857203) (lf 1032298) (lf 3959857203) (lf 3959857203)) (node (lf 1843353) (lf 8043735291414593568844) (lf 1843353) (lf 1843353)) (node (lf 3326223) (lf 1103512764146368586) (lf 3326223) (lf 3326223))) (node (node (lf 10268893333) (lf 125354795368476) (lf 10268893333) (lf 10268893333)) (node (lf 105565935550622) (lf 119852807700532) (lf 105565935550622) (lf 105565935550622)) (node (lf 15369789635) (lf 137999044263944) (lf 15369789635) (lf 15369789635)) (node (lf 3227975) (lf 1044928579017981960) (lf 3227975) (lf 3227975))) (node (node (lf 15100780689) (lf 8412634117704157593628) (lf 15100780689) (lf 15100780689)) (node (lf 98531217785703672605851654) (lf 8265060179407863906358) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076604459) (lf 1130493676490096662) (lf 61030076604459) (lf 61030076604459)) (node (lf 83571943882776) (lf 882782497476739084) (lf 83571943882776) (lf 83571943882776)))) (node (node (node (lf 221195) (lf 1008916276754251848) (lf 936838887815823396) (lf 221195)) (node (lf 130303739125901) (lf 116561118134336) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510223437) (lf 8412670166292385923136) (lf 6510223437) (lf 6510223437)) (node (lf 2105581) (lf 1130514568956166192) (lf 2105581) (lf 2105581))) (node (node (lf 1812111379) (lf 1116976278525083672) (lf 8781695121958818873412) (lf 1812111379)) (node (lf 101717107957927) (lf 981879282807029804) (lf 101717107957927) (lf 101717107957927)) (node (lf 6107586587) (lf 112158642618444) (lf 6107586587) (lf 6107586587)) (node (lf 3195173) (lf 792710503452475400) (lf 3195173) (lf 3195173))) (node (node (lf 85231410240267290920763402) (lf 981870486713958428) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 17248559295) (lf 1117002666804314164) (lf 17248559295) (lf 17248559295)) (node (lf 130307766132933) (lf 138002265882632) (lf 130307766132933) (lf 130307766132933)) (node (lf 3277139) (lf 999903577189629960) (lf 3277139) (lf 3277139))) (node (node (lf 3422904355) (lf 8412724189696705167388) (lf 3422904355) (lf 3422904355)) (node (lf 14027399365) (lf 9150593966940080570422) (lf 14027399365) (lf 14027399365)) (node (lf 61030076833839) (lf 1130500273828397082) (lf 61030076833839) (lf 61030076833839)) (node (lf 981870490002604060) (lf 7674638249566820237332) (lf 981870490002604060) (lf 981870490002604060)))))) (node (node (node (node (node (lf 286725) (lf 11543085063) (lf 855765297758978068) (lf 286725)) (node (lf 11476983971) (lf 1026906484061798428) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 100064014712886) (lf 1663051) (lf 1663051)) (node (lf 131407076245678) (lf 1130514567479771162) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1400971) (lf 1008918473160097799) (lf 882806693175001126) (lf 1400971)) (node (lf 130303739076749) (lf 136352327729216) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573325) (lf 8265123235300205346880) (lf 123709085573325) (lf 123709085573325)) (node (lf 1153058959936815292) (lf 1130534360165761072) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 3422773267) (lf 8412535036313332006936) (lf 8560226109981379395658) (lf 3422773267)) (node (lf 135802102669479) (lf 7822284272944942678060) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245001371) (lf 9150566961834990714964) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260711) (lf 909804095508938760) (lf 3260711) (lf 3260711))) (node (node (lf 120407060603027) (lf 819740897981153308) (lf 120407060603027) (lf 120407060603027)) (node (lf 141300197695665) (lf 1035940071326974004) (lf 141300197695665) (lf 141300197695665)) (node (lf 9003074085041039229092) (lf 138004279394312) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3342687) (lf 1044942872669356040) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1204359) (lf 14630871130) (lf 738672806958759958) (lf 1204359)) (node (lf 1026915284114751620) (lf 123156845821996) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981897982089117834) (lf 1117002666804314170) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023669) (lf 1103496268921569316) (lf 2023669) (lf 2023669))) (node (node (lf 7527046280383705464964) (lf 119856096591962) (lf 1044936280029069354) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 136353133035596) (lf 7449468967) (lf 7449468967)) (node (lf 1794259) (lf 9150503904843137646664) (lf 1794259) (lf 1794259)) (node (lf 3260675) (lf 138001460543550) (lf 3260675) (lf 3260675))) (node (node (lf 83418980732527781374738436) (lf 8265042148516679974936) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 136352328261814) (lf 8265123224305089069100) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701915) (lf 9150593986731289870426) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424565) (lf 738672804676943880) (lf 3424565) (lf 3424565))) (node (node (lf 12684861589) (lf 1008892084880883740) (lf 12684861589) (lf 12684861589)) (node (lf 1613893) (lf 126450951569460) (lf 1613893) (lf 1613893)) (node (lf 131407143526567) (lf 1130514566540247052) (lf 131407143526567) (lf 131407143526567)) (node (lf 3482023) (lf 6272559594774731063308) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483134469) (lf 1008900883859898412) (lf 7674728322658879438870) (lf 2483134469)) (node (lf 1035927981531652230) (lf 868404) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1062963875027697860) (lf 119853881704506) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2040053) (lf 137999849930790) (lf 2040053) (lf 2040053))) (node (node (lf 1433745) (lf 702645108646051864) (lf 936853188446388286) (lf 1433745)) (node (lf 4362477585) (lf 15033253984) (lf 4362477585) (lf 4362477585)) (node (lf 2023647) (lf 1008916276150272072) (lf 2023647) (lf 2023647)) (node (lf 3178765) (lf 138002265882694) (lf 3178765) (lf 3178765))) (node (node (lf 84022336846697872777953286) (lf 1116976278928293912) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738356244511) (lf 1116987274044571692) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101321425) (lf 125352782151780) (lf 15101321425) (lf 15101321425)) (node (lf 3408193) (lf 101166210138120) (lf 3408193) (lf 3408193))) (node (node (lf 14966579355) (lf 7527172387765978988572) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289221) (lf 8265006136212335362102) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500738633) (lf 1103489670777962516) (lf 66527500738633) (lf 66527500738633)) (node (lf 3441023) (lf 8560027917512914272268) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1237127) (lf 112155286781959) (lf 7010528450110397169700) (lf 1237127)) (node (lf 26941055131685) (lf 13690830906) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 9150485886046581620800) (lf 14027448523) (lf 14027448523)) (node (lf 25233924214) (lf 1130517867088445482) (lf 25233924214) (lf 25233924214))) (node (node (lf 3288473609) (lf 119856968712216) (lf 1071984267011932264) (lf 3288473609)) (node (lf 169328347856932) (lf 1035922479140732972) (lf 169328347856932) (lf 169328347856932)) (node (lf 16711950549) (lf 8412697194487219961932) (lf 16711950549) (lf 16711950549)) (node (lf 3227927) (lf 1130534362313244752) (lf 3227927) (lf 3227927))) (node (node (lf 12416393365) (lf 6715389547731715719196) (lf 12416393365) (lf 12416393365)) (node (lf 175926223028272) (lf 918839882200645684) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 138000118136840) (lf 1876069) (lf 1876069)) (node (lf 3457353) (lf 1044931877552914440) (lf 3457353) (lf 3457353))) (node (node (lf 1008911880251736216) (lf 8043735265026314502172) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 44535120453701) (lf 8265096208204882935862) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676941) (lf 1130507970141470742) (lf 15906676941) (lf 15906676941)) (node (lf 1008889888475185176) (lf 7231799298206673846292) (lf 1008889888475185176) (lf 1008889888475185176))))) (node (node (node (node (lf 286731) (lf 1138740) (lf 7674728321559367811092) (lf 286731)) (node (lf 15235113123) (lf 1035913684658733084) (lf 15235113123) (lf 15235113123)) (node (lf 58829979607107) (lf 954868679756480570) (lf 58829979607107) (lf 58829979607107)) (node (lf 7449944113) (lf 1103473179177041956) (lf 7449944113) (lf 7449944113))) (node (node (lf 80999653353768227677749252) (lf 981901276328181844) (lf 999900283486847014) (lf 80999653353768227677749252)) (node (lf 8707709976289488486540) (lf 119860189937736) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 941365585509941392) (lf 8412724209487914467392) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1720444884563509310) (lf 16443179078) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14161191059) (lf 900803493190123544) (lf 14161191059) (lf 14161191059)) (node (lf 105015642742935) (lf 8412616112101741101100) (lf 105015642742935) (lf 105015642742935)) (node (lf 1126020317460381850) (lf 9150593983432754987092) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195179) (lf 738671705165299720) (lf 3195179) (lf 3195179))) (node (node (lf 981870491076804746) (lf 7822239228152575868956) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1597507) (lf 1008922871206674484) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 1130484879725854732) (lf 1892455) (lf 1892455)) (node (lf 3424613) (lf 127550328717320) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1335435) (lf 15301959780) (lf 7674593214670058078230) (lf 1335435)) (node (lf 1368103) (lf 136350985551916) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 1035940071326974010) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007219) (lf 1103512761596231716) (lf 2007219) (lf 2007219))) (node (node (lf 385041) (lf 1117015862219309152) (lf 8560172049193664806954) (lf 385041)) (node (lf 12819243183) (lf 125358553464916) (lf 12819243183) (lf 12819243183)) (node (lf 14698569875) (lf 8412670170690432434248) (lf 14698569875) (lf 14698569875)) (node (lf 3350935) (lf 1130525565012131902) (lf 3350935) (lf 3350935))) (node (node (lf 117108525703317) (lf 8043735262827291246616) (lf 117108525703317) (lf 117108525703317)) (node (lf 136352328261784) (lf 8412724198492798189612) (lf 136352328261784) (lf 136352328261784)) (node (lf 12913288357932668928030) (lf 119855224012890) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3522871) (lf 882787994900283400) (lf 3522871) (lf 3522871))) (node (node (lf 2080595991) (lf 1116978477548388380) (lf 2080595991) (lf 2080595991)) (node (lf 55531042086981) (lf 900819985864540214) (lf 55531042086981) (lf 55531042086981)) (node (lf 1071984270166999206) (lf 1103509461450686476) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3375481) (lf 7231790286609372577804) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630814725) (lf 116557292929076) (lf 999881586957139990) (lf 4630814725)) (node (lf 58827831877675) (lf 105565330604086) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062963875027648652) (lf 1117015860944044090) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8121147495) (lf 1130517866820010022) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695883) (lf 8043483061248158040088) (lf 936856486981271620) (lf 1695883)) (node (lf 864788446912544912) (lf 15301689444) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 135254830104726) (lf 1026930674659786824) (lf 135254830104726) (lf 135254830104726)) (node (lf 3293453) (lf 134705744511046) (lf 3293453) (lf 3293453))) (node (node (lf 12282175639) (lf 10469457948) (lf 12282175639) (lf 12282175639)) (node (lf 69823216705591) (lf 981884780365135924) (lf 69823216705591) (lf 69823216705591)) (node (lf 2105569) (lf 136347898544234) (lf 2105569) (lf 2105569)) (node (lf 3547567) (lf 999890383049900040) (lf 3547567) (lf 3547567))) (node (node (lf 12953313437) (lf 8412616103305648078876) (lf 12953313437) (lf 12953313437)) (node (lf 7822338331541218279556) (lf 8043681236124437119030) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1117020816129425608) (lf 1103496267847827476) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 94567060045835) (lf 7010528436916257636364) (lf 94567060045835) (lf 94567060045835)))) (node (node (node (lf 9739988966106397196292) (lf 119856096297018) (lf 7674638258362913259556) (lf 9739988966106397196292)) (node (lf 1351106279510458404) (lf 15301640250) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040714443) (lf 8265060184905422045248) (lf 16040714443) (lf 16040714443)) (node (lf 16712016057) (lf 1130534359763107882) (lf 16712016057) (lf 16712016057))) (node (node (lf 11879456909) (lf 10201415704) (lf 1044939574134489150) (lf 11879456909)) (node (lf 1499191) (lf 7822239236948668891180) (lf 1499191) (lf 1499191)) (node (lf 15101141145) (lf 8486511192379956658252) (lf 15101141145) (lf 15101141145)) (node (lf 3424537) (lf 1130534363923857512) (lf 3424537) (lf 3424537))) (node (node (lf 1269787) (lf 9150359765465805717532) (lf 1269787) (lf 1269787)) (node (lf 106115691421873) (lf 1116998268757737524) (lf 106115691421873) (lf 106115691421873)) (node (lf 1603336999258325028) (lf 16845832200) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260747) (lf 111063023042568) (lf 3260747) (lf 3260747))) (node (node (lf 1335331) (lf 9150539909450900865052) (lf 1335331) (lf 1335331)) (node (lf 44535120453641) (lf 954863185017077814) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449960551) (lf 1103496267982045206) (lf 7449960551) (lf 7449960551)) (node (lf 10470121500) (lf 738671707447132180) (lf 10470121500) (lf 10470121500))))) (node (node (node (node (lf 548899) (lf 13422878792) (lf 999880487445512212) (lf 548899)) (node (lf 29140078338053) (lf 11543150636) (lf 29140078338053) (lf 29140078338053)) (node (lf 99740291233317385788735498) (lf 1116998268757737530) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 202317522337840) (lf 1130500274499485732) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 112710479126669) (lf 116557561544788) (lf 7674728331454972461094) (lf 112710479126669)) (node (lf 3288719403) (lf 13422641224) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 1008911878103760960) (lf 1728595) (lf 1728595)) (node (lf 17248821441) (lf 134704134553680) (lf 17248821441) (lf 17248821441))) (node (node (lf 12013756563) (lf 1116976278525132824) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 9150503889449974857772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 745501) (lf 1035944469642133588) (lf 745501) (lf 745501)) (node (lf 3391789) (lf 855765297221763080) (lf 3391789) (lf 3391789))) (node (node (lf 1946378261) (lf 819740901202378780) (lf 1946378261) (lf 1946378261)) (node (lf 5033746499) (lf 1008926169741606964) (lf 5033746499) (lf 5033746499)) (node (lf 56631493189671) (lf 1130494775330652172) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391851) (lf 1044949469739221000) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1597603) (lf 16644104312) (lf 7674638250666331865110) (lf 1597603)) (node (lf 10847144912192639614982) (lf 12885426228) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130306155323595) (lf 981901273039798330) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023603) (lf 1103478676869480486) (lf 2023603) (lf 2023603))) (node (node (lf 253959) (lf 126452293746699) (lf 936849889374634032) (lf 253959)) (node (lf 16040452267) (lf 14228111444) (lf 16040452267) (lf 16040452267)) (node (lf 5704818709) (lf 8265123239698251857992) (lf 5704818709) (lf 5704818709)) (node (lf 3547567) (lf 134703328313412) (lf 3547567) (lf 3547567))) (node (node (lf 7822122132367603810436) (lf 954846692342661144) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1414164371814629402) (lf 8486529189186280128556) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14967070879) (lf 1035951068054077536) (lf 14967070879) (lf 14967070879)) (node (lf 3473723) (lf 1044917583901540360) (lf 3473723) (lf 3473723))) (node (node (lf 6375596055) (lf 7822284264148849655836) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289283) (lf 1008906378532044854) (lf 117111747289283) (lf 117111747289283)) (node (lf 1908841) (lf 1103473178103300116) (lf 1908841) (lf 1908841)) (node (lf 3473785) (lf 8191020978444014092300) (lf 3473785) (lf 3473785)))) (node (node (node (lf 11074183301) (lf 136347495333899) (lf 828753601236353050) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 123157516910646) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6376005711) (lf 126450951569466) (lf 6376005711) (lf 6376005711)) (node (lf 2040055) (lf 1130534359494672422) (lf 2040055) (lf 2040055))) (node (node (lf 1433759) (lf 702645113209454616) (lf 127555697705030) (lf 1433759)) (node (lf 105564995944592) (lf 136354877866086) (lf 105564995944592) (lf 105564995944592)) (node (lf 1745049) (lf 1117002666804592712) (lf 1745049) (lf 1745049)) (node (lf 3244303) (lf 1130517869235929162) (lf 3244303) (lf 3244303))) (node (node (lf 1253401) (lf 116558702215196) (lf 1253401) (lf 1253401)) (node (lf 96114251522628260181950494) (lf 105557411708980) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 7181475939) (lf 137998641561608) (lf 7181475939) (lf 7181475939)) (node (lf 3342661) (lf 882798990016725000) (lf 3342661) (lf 3342661))) (node (node (lf 12953297049) (lf 7822338307344378200092) (lf 12953297049) (lf 12953297049)) (node (lf 8412670172896167501956) (lf 900819989488533558) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 136355080093896) (lf 1130531059751780372) (lf 136355080093896) (lf 136355080093896)) (node (lf 702645113813434392) (lf 855785093665898508) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 9740205143287027277830) (lf 136347495383051) (lf 1044936279626416164) (lf 9740205143287027277830)) (node (lf 130304007577771) (lf 1032250) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436465225) (lf 918839885556187200) (lf 5436465225) (lf 5436465225)) (node (lf 2056429) (lf 1130511270421233712) (lf 2056429) (lf 2056429))) (node (node (lf 14027202705) (lf 900803493190074392) (lf 8560199085085080240196) (lf 14027202705)) (node (lf 11437512784544503578662) (lf 819749698637578284) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6376087627) (lf 1026932872340865100) (lf 6376087627) (lf 6376087627)) (node (lf 3277083) (lf 738667307118723080) (lf 3277083) (lf 3277083))) (node (node (lf 50029859659795) (lf 900805692213329948) (lf 50029859659795) (lf 50029859659795)) (node (lf 141300197744825) (lf 981894675969933364) (lf 141300197744825) (lf 141300197744825)) (node (lf 128108474425509) (lf 16442245128) (lf 128108474425509) (lf 128108474425509)) (node (lf 3211601) (lf 882809985133166600) (lf 3211601) (lf 3211601))) (node (node (lf 2886000675) (lf 981870487788011548) (lf 2886000675) (lf 2886000675)) (node (lf 57729259970569) (lf 981884782781349942) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927727) (lf 1130534358420930582) (lf 7449927727) (lf 7449927727)) (node (lf 85771235573788) (lf 7674593213570546450452) (lf 85771235573788) (lf 85771235573788))))) (node (node (node (node (lf 1204357) (lf 13690830859) (lf 8560226080294565445652) (lf 1204357)) (node (lf 125905692565667) (lf 109962706092076) (lf 125905692565667) (lf 125905692565667)) (node (lf 8043708269824413548682) (lf 1008916274136809530) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974899) (lf 1103489671851704356) (lf 974899) (lf 974899))) (node (node (lf 112711552835717) (lf 1035947770391609434) (lf 828759099868315690) (lf 112711552835717)) (node (lf 3154468903) (lf 119860458373196) (lf 3154468903) (lf 3154468903)) (node (lf 1745107) (lf 8043699260418551283784) (lf 1745107) (lf 1745107)) (node (lf 3195139) (lf 134705745166440) (lf 3195139) (lf 3195139))) (node (node (lf 29139004497941) (lf 8412580072309605793816) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653868811560468630) (lf 8486457131592242069548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 696397) (lf 1117009264277127252) (lf 696397) (lf 696397)) (node (lf 3244337) (lf 936830091722391560) (lf 3244337) (lf 3244337))) (node (node (lf 10537361549) (lf 900805692213379100) (lf 10537361549) (lf 10537361549)) (node (lf 14161584323) (lf 1035951066443415604) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777123) (lf 138001058463756) (lf 131407277777123) (lf 131407277777123)) (node (lf 3375473) (lf 5534689831825006821388) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1409359877) (lf 1138814) (lf 936849887629803542) (lf 1409359877)) (node (lf 127005875364007) (lf 14630469684) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306155323589) (lf 1117009263874179130) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859795) (lf 1130507971215212582) (lf 1859795) (lf 1859795))) (node (node (lf 81605370723245044590002182) (lf 136347898544139) (lf 1044931877553094704) (lf 81605370723245044590002182)) (node (lf 8781505959783715651750) (lf 136354072559706) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295802005) (lf 981894678385999944) (lf 14295802005) (lf 14295802005)) (node (lf 3227913) (lf 1130525565414785092) (lf 3227913) (lf 3227913))) (node (node (lf 954848893111279748) (lf 1026904285038542872) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12953559197) (lf 1035922479409578028) (lf 12953559197) (lf 12953559197)) (node (lf 193520556818512) (lf 1035953265735155812) (lf 193520556818512) (lf 193520556818512)) (node (lf 3277119) (lf 792723697592205320) (lf 3277119) (lf 3277119))) (node (node (lf 1564831) (lf 8486367050803601473564) (lf 1564831) (lf 1564831)) (node (lf 125907840344261) (lf 7379562420672666271798) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274569) (lf 1130500273425743892) (lf 7047274569) (lf 7047274569)) (node (lf 3416479) (lf 675616914617319436) (lf 3416479) (lf 3416479)))) (node (node (node (lf 73735) (lf 1008906381418037302) (lf 882790194058133530) (lf 73735)) (node (lf 95669055742090) (lf 136351656640566) (lf 95669055742090) (lf 95669055742090)) (node (lf 7449731147) (lf 136347898544186) (lf 7449731147) (lf 7449731147)) (node (lf 2023607) (lf 1130507971483648042) (lf 2023607) (lf 2023607))) (node (node (lf 1187857) (lf 10201022488) (lf 999913478834339920) (lf 1187857)) (node (lf 3959873587) (lf 16644030584) (lf 3959873587) (lf 3959873587)) (node (lf 2040009) (lf 8265096220299510841420) (lf 2040009) (lf 2040009)) (node (lf 3178773) (lf 1130534361910591562) (lf 3178773) (lf 3178773))) (node (node (lf 101715094462613) (lf 126454307012636) (lf 101715094462613) (lf 101715094462613)) (node (lf 105565935485086) (lf 123151745237044) (lf 105565935485086) (lf 105565935485086)) (node (lf 15369789603) (lf 134701180551176) (lf 15369789603) (lf 15369789603)) (node (lf 3260743) (lf 101166881308680) (lf 3260743) (lf 3260743))) (node (node (lf 15101075613) (lf 8486421093999130017820) (lf 15101075613) (lf 15101075613)) (node (lf 12027736542807803314182) (lf 918834386655871030) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1630363545429098570) (lf 1130494776001740822) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 900803497418096664) (lf 7674728317161321299980) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 352267) (lf 1026930675263766600) (lf 8560226089090658467876) (lf 352267)) (node (lf 97318390243469) (lf 119859653066816) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223433) (lf 8486457142587358347328) (lf 6510223433) (lf 6510223433)) (node (lf 2105533) (lf 1103496269726875696) (lf 2105533) (lf 2105533))) (node (node (lf 5570207763) (lf 83571339853848) (lf 999913472794427462) (lf 5570207763)) (node (lf 101717107957911) (lf 1008900880973905964) (lf 101717107957911) (lf 101717107957911)) (node (lf 6107521051) (lf 1117004866230616140) (lf 6107521051) (lf 6107521051)) (node (lf 3227941) (lf 101164465094664) (lf 3227941) (lf 3227941))) (node (node (lf 85232590831888008332066826) (lf 1008892084880834588) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115557171377) (lf 109959619084340) (lf 106115557171377) (lf 106115557171377)) (node (lf 130307766132901) (lf 134704133701640) (lf 130307766132901) (lf 130307766132901)) (node (lf 3391829) (lf 107756837699592) (lf 3391829) (lf 3391829))) (node (node (lf 11208532131) (lf 8486511165991677591580) (lf 11208532131) (lf 11208532131)) (node (lf 128107132035269) (lf 1008906380545622070) (lf 128107132035269) (lf 128107132035269)) (node (lf 69826438324303) (lf 138001058578458) (lf 69826438324303) (lf 69826438324303)) (node (lf 1008892087766876188) (lf 855785094202769428) (lf 1008892087766876188) (lf 1008892087766876188)))))) (node (node (node (node (node (lf 548869) (lf 11543085067) (lf 8191210134026410508308) (lf 548869)) (node (lf 12013854883) (lf 1026906485403975708) (lf 12013854883) (lf 12013854883)) (node (lf 50032947060803) (lf 1116992771602710582) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040706222) (lf 1130517866014703642) (lf 16040706222) (lf 16040706222))) (node (node (lf 1663115) (lf 1008918473160097803) (lf 101166210400294) (lf 1663115)) (node (lf 6936768500368374268044) (lf 12885934144) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085556937) (lf 8412697187890150195264) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826438225983) (lf 134702926594110) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10134659219) (lf 9150404799263056248856) (lf 8781695125257353756746) (lf 10134659219)) (node (lf 105015642841255) (lf 8265006130714777223212) (lf 105015642841255) (lf 105015642841255)) (node (lf 1126021967331868874) (lf 981901275455766612) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3309863) (lf 936825693675814920) (lf 3309863) (lf 3309863))) (node (node (lf 711654513434574986) (lf 7084369465202851627036) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 17248559289) (lf 1117004865827602484) (lf 17248559289) (lf 17248559289)) (node (lf 9003056068993060733092) (lf 134706147213320) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3408225) (lf 1071964470836232200) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1335431) (lf 15033491552) (lf 7674584207470803320854) (lf 1335431)) (node (lf 125355399856260) (lf 125355869110316) (lf 125355399856260) (lf 125355399856260)) (node (lf 1679437) (lf 109959619084346) (lf 1679437) (lf 1679437)) (node (lf 2056437) (lf 1130517866685792292) (lf 2056437) (lf 2056437))) (node (node (lf 7527046286980976582794) (lf 1035951068658057312) (lf 8781505956480817807402) (lf 7527046286980976582794)) (node (lf 7449600047) (lf 13691240524) (lf 7449600047) (lf 7449600047)) (node (lf 1728707) (lf 918844283602698312) (lf 1728707) (lf 1728707)) (node (lf 3285391) (lf 1130514569895690302) (lf 3285391) (lf 3285391))) (node (node (lf 86321931657363) (lf 8412616101106624823320) (lf 86321931657363) (lf 86321931657363)) (node (lf 1116998273120780440) (lf 8412697176895033917484) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 69825364451407) (lf 1008926171754922074) (lf 69825364451407) (lf 69825364451407)) (node (lf 3473717) (lf 747680004065902600) (lf 3473717) (lf 3473717))) (node (node (lf 12684861581) (lf 1026906483658801180) (lf 12684861581) (lf 12684861581)) (node (lf 46734412161093) (lf 126452293746740) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805726941351) (lf 1103496267310956556) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359091) (lf 6493920523659648335884) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630618117) (lf 1035922481624170540) (lf 8560172038198548529174) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 16643981364) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 936861435992506508) (lf 119855223881786) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007269) (lf 1103492970520854566) (lf 2007269) (lf 2007269))) (node (node (lf 1695889) (lf 7084252369413516525592) (lf 1044939579503476798) (lf 1695889)) (node (lf 11215908654132681342992) (lf 136354475212896) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1826967) (lf 8486529204579442917448) (lf 1826967) (lf 1826967)) (node (lf 3195149) (lf 134704133701702) (lf 3195149) (lf 3195149))) (node (node (lf 10256524826167014998022) (lf 94568469331996) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 69823350956091) (lf 900819985864507444) (lf 69823350956091) (lf 69823350956091)) (node (lf 17248821471) (lf 1117019159479009382) (lf 17248821471) (lf 17248821471)) (node (lf 3440961) (lf 882796790993436680) (lf 3440961) (lf 3440961))) (node (node (lf 12819095703) (lf 7822320292945868685340) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311429) (lf 9150449851752004452406) (lf 125907840311429) (lf 125907840311429)) (node (lf 8121032777) (lf 134700107087892) (lf 8121032777) (lf 8121032777)) (node (lf 3539327) (lf 6272640659568023879692) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1368199) (lf 112159514787898) (lf 7674611236765148987428) (lf 1368199)) (node (lf 26941055131661) (lf 14227767354) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 900825487046672448) (lf 14966989007) (lf 14966989007)) (node (lf 25233924200) (lf 1130525563669954602) (lf 25233924200) (lf 25233924200))) (node (node (lf 5435957257) (lf 123155503644696) (lf 882809985267433534) (lf 5435957257)) (node (lf 169328347856916) (lf 1116987273641361452) (lf 169328347856916) (lf 169328347856916)) (node (lf 15101239449) (lf 8486484170782192386124) (lf 15101239449) (lf 15101239449)) (node (lf 3277079) (lf 1103509466953613406) (lf 3277079) (lf 3277079))) (node (node (lf 1253525) (lf 7822194192156302082076) (lf 1253525) (lf 1253525)) (node (lf 21475369022) (lf 954868679756480564) (lf 21475369022) (lf 21475369022)) (node (lf 57731139018789) (lf 134701985955848) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162443) (lf 104465953177608) (lf 3162443) (lf 3162443))) (node (node (lf 1008911880251736208) (lf 8265096193911231774748) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 57729259987013) (lf 8412670160794827784246) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676909) (lf 1103489670912180246) (lf 15906676909) (lf 15906676909)) (node (lf 1026904286984699928) (lf 675621312663830548) (lf 1026904286984699928) (lf 1026904286984699928))))) (node (node (node (node (lf 548875) (lf 12214919222) (lf 8560172037099036901396) (lf 548875)) (node (lf 8338730055520019054755) (lf 1116978477548781596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99739700883462732043010058) (lf 981890277923356730) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449747505) (lf 1130494776941264932) (lf 7449747505) (lf 7449747505))) (node (node (lf 81000833945388945089052676) (lf 1008922874092453972) (lf 1044936279760633894) (lf 81000833945388945089052676)) (node (lf 8707709974640019669132) (lf 123158724870216) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1008921229322190992) (lf 8486511185782886891584) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1720444884026638398) (lf 16845832262) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10403111059) (lf 954846689523875864) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322647) (lf 8486403088396713525292) (lf 135802505322647) (lf 135802505322647)) (node (lf 794715) (lf 1008922873220038740) (lf 794715) (lf 794715)) (node (lf 3244331) (lf 747678904554258440) (lf 3244331) (lf 3244331))) (node (node (lf 981871590588432522) (lf 8043600157037493141532) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4765294659) (lf 1026937269984591924) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616135) (lf 1130485979237498892) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457381) (lf 936859778536783880) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597579) (lf 15436144742) (lf 8191102048734865047574) (lf 1597579)) (node (lf 56628540137507) (lf 11543756844) (lf 56628540137507) (lf 56628540137507)) (node (lf 5436448837) (lf 112157300195386) (lf 5436448837) (lf 5436448837)) (node (lf 2056439) (lf 1130534359360454692) (lf 2056439) (lf 2056439))) (node (node (lf 647185) (lf 123154363039840) (lf 936842186350706730) (lf 647185)) (node (lf 16040468655) (lf 126458065109076) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 954873079279550536) (lf 1744981) (lf 1744981)) (node (lf 3416479) (lf 1103509464806129726) (lf 3416479) (lf 3416479))) (node (node (lf 117108257235077) (lf 8265096191712208519192) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638576115755) (lf 1008900881645305900) (lf 34638576115755) (lf 34638576115755)) (node (lf 12913288357382577569822) (lf 9150612004428334268512) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3359035) (lf 82468069883912) (lf 3359035) (lf 3359035))) (node (node (lf 4228112411) (lf 85770363158556) (lf 4228112411) (lf 4228112411)) (node (lf 97926090784102505085681668) (lf 918834384642457654) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108013067185963174) (lf 1130534357749841932) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3408249) (lf 666609715362562060) (lf 3408249) (lf 3408249)))) (node (node (node (lf 10000375941) (lf 119856096297012) (lf 1044917583901933590) (lf 10000375941)) (node (lf 58827831894059) (lf 109963377180726) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695823) (lf 123153758814266) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 1130525563401519142) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302663) (lf 8264843990133075312664) (lf 1044942878038360132) (lf 1302663)) (node (lf 105564995961004) (lf 136354743648356) (lf 105564995961004) (lf 105564995961004)) (node (lf 1843413) (lf 1035937872572366920) (lf 1843413) (lf 1843413)) (node (lf 3326221) (lf 134706147213382) (lf 3326221) (lf 3326221))) (node (node (lf 12282159251) (lf 105563585773596) (lf 12282159251) (lf 12282159251)) (node (lf 96111964126363120197550110) (lf 1008906378532012084) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 17248821457) (lf 134699569741832) (lf 17248821457) (lf 17248821457)) (node (lf 3178821) (lf 1044926379994693640) (lf 3178821) (lf 3178821))) (node (node (lf 15100797085) (lf 900805694495195164) (lf 15100797085) (lf 15100797085)) (node (lf 8412634141899923931268) (lf 8265042165009354391606) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136355080093924) (lf 1130517865612050452) (lf 136355080093924) (lf 136355080093924)) (node (lf 100064618266635) (lf 8560054939110678544396) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 79791760533807327459983364) (lf 123154631229498) (lf 8560081973902582349860) (lf 79791760533807327459983364)) (node (lf 1351106279510458380) (lf 15435874362) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16040845519) (lf 8486421113790339317824) (lf 16040845519) (lf 16040845519)) (node (lf 9445854497302812360888) (lf 138001058758704) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14026940557) (lf 136349643374616) (lf 936856480001867844) (lf 14026940557)) (node (lf 30239992635415) (lf 8264961094718503436332) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711753881) (lf 1008918473831350348) (lf 16711753881) (lf 16711753881)) (node (lf 3162395) (lf 666609712007053320) (lf 3162395) (lf 3162395))) (node (node (lf 32437673631771) (lf 819740897712701468) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953575613) (lf 105561572507700) (lf 12953575613) (lf 12953575613)) (node (lf 1603338648727093284) (lf 138001460477960) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3293515) (lf 114361557975048) (lf 3293515) (lf 3293515))) (node (node (lf 2617548835) (lf 954848891365916700) (lf 2617548835) (lf 2617548835)) (node (lf 57729259986953) (lf 8265123229802647207990) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523735147) (lf 1130517865746268182) (lf 8523735147) (lf 8523735147)) (node (lf 774704907143184412) (lf 7674584206371291693076) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13422911560) (lf 1044916484390305812) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 100067101294636) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410416455883) (lf 918844280247222330) (lf 120410416455883) (lf 120410416455883)) (node (lf 202317522141232) (lf 134702523777060) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 112711552868493) (lf 1117009265149542484) (lf 936839987327451174) (lf 112711552868493)) (node (lf 3288719399) (lf 136352864600136) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 1035933474525855808) (lf 6107603027) (lf 6107603027)) (node (lf 141303889002688) (lf 138002669437008) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 14161240211) (lf 83571339903000) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 918828890439909420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794709) (lf 1035944470984310868) (lf 794709) (lf 794709)) (node (lf 3457325) (lf 882786895388639240) (lf 3457325) (lf 3457325))) (node (node (lf 1946378253) (lf 9150404801462079504412) (lf 1946378253) (lf 1946378253)) (node (lf 5570617411) (lf 1117012562409111604) (lf 5570617411) (lf 5570617411)) (node (lf 61029808136231) (lf 1130496974353940492) (lf 61029808136231) (lf 61029808136231)) (node (lf 3441003) (lf 1071971067906097160) (lf 3441003) (lf 3441003)))) (node (node (node (lf 7158066364012550996100) (lf 16643981323) (lf 855785094336987158) (lf 7158066364012550996100)) (node (lf 10847144912193109417990) (lf 13422362676) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912724082829) (lf 1008922871206674490) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056419) (lf 1130500274633703462) (lf 2056419) (lf 2056419))) (node (node (lf 385055) (lf 136347495776267) (lf 882802288686039088) (lf 385055)) (node (lf 12819226791) (lf 123159932829786) (lf 12819226791) (lf 12819226791)) (node (lf 1531270608053633044) (lf 8412697192288196706376) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3383707) (lf 138001863196740) (lf 3383707) (lf 3383707))) (node (node (lf 954848893111279762) (lf 8265123213309972791320) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1414164371814563866) (lf 1026915280154820652) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1008928926708908190) (lf 1117015860944126048) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522875) (lf 84667093172232) (lf 3522875) (lf 3522875))) (node (node (lf 6375858207) (lf 8043645193033766928412) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311491) (lf 1026920777309962294) (lf 125907840311491) (lf 125907840311491)) (node (lf 7047274597) (lf 1130494775867523092) (lf 7047274597) (lf 7047274597)) (node (lf 3539321) (lf 8559955859918876213260) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221666949) (lf 954863185889493046) (lf 828755800259641370) (lf 13221666949)) (node (lf 90068884532267570048622602) (lf 125356540198966) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449747535) (lf 126452293746746) (lf 7449747535) (lf 7449747535)) (node (lf 16712130743) (lf 1103478677137915946) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695903) (lf 94568200896536) (lf 130854232637510) (lf 1695903)) (node (lf 1466419) (lf 15436071014) (lf 1466419) (lf 1466419)) (node (lf 1843401) (lf 109959619362888) (lf 1843401) (lf 1843401)) (node (lf 3260687) (lf 1130525565817438282) (lf 3260687) (lf 3260687))) (node (node (lf 13745439023113) (lf 119857237147676) (lf 13745439023113) (lf 13745439023113)) (node (lf 864796144030826654) (lf 109955995090996) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7181492323) (lf 134700240912392) (lf 7181492323) (lf 7181492323)) (node (lf 3162439) (lf 93463186325512) (lf 3162439) (lf 3162439))) (node (node (lf 15100780697) (lf 8043699236229295472668) (lf 15100780697) (lf 15100780697)) (node (lf 56630151028807) (lf 7822338321638029361206) (lf 56630151028807) (lf 56630151028807)) (node (lf 136355080077512) (lf 1130534358286712852) (lf 136355080077512) (lf 136355080077512)) (node (lf 10201653272) (lf 936849886958714892) (lf 10201653272) (lf 10201653272)))) (node (node (node (lf 1138699) (lf 918844284206678088) (lf 882795691616272420) (lf 1138699)) (node (lf 95119232770189) (lf 109964048269376) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395977) (lf 8043735284817523802176) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056381) (lf 134701986136112) (lf 2056381) (lf 2056381))) (node (node (lf 1204243) (lf 954846689523826712) (lf 8191291225207982391364) (lf 1204243)) (node (lf 11437512784544503578646) (lf 918828887084318764) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6376087579) (lf 1035940071595622476) (lf 6376087579) (lf 6376087579)) (node (lf 3293467) (lf 747674506507681800) (lf 3293467) (lf 3293467))) (node (node (lf 50031738740763) (lf 918820090991247388) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953575601) (lf 1008916274136809524) (lf 12953575601) (lf 12953575601)) (node (lf 130307497681093) (lf 16844898312) (lf 130307497681093) (lf 130307497681093)) (node (lf 3244369) (lf 104458302767112) (lf 3244369) (lf 3244369))) (node (node (lf 3422871587) (lf 9150566931048665137180) (lf 3422871587) (lf 3422871587)) (node (lf 57729796874249) (lf 8412724203990356328502) (lf 57729796874249) (lf 57729796874249)) (node (lf 8523735087) (lf 1130494776270176282) (lf 8523735087) (lf 8523735087)) (node (lf 900805696441352220) (lf 8191102047635353419796) (lf 900805696441352220) (lf 900805696441352220))))) (node (node (node (node (lf 1335429) (lf 13691347020) (lf 8560289130689348747284) (lf 1335429)) (node (lf 125905692565637) (lf 112161729380396) (lf 125905692565637) (lf 125905692565637)) (node (lf 927853687049044106) (lf 1026930672914726970) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811059) (lf 134701180829732) (lf 811059) (lf 811059))) (node (node (lf 112711552966797) (lf 119856096428122) (lf 8560081977201117233194) (lf 112711552966797)) (node (lf 4228243499) (lf 123158993305676) (lf 4228243499) (lf 4228243499)) (node (lf 14698586323) (lf 8265060189303468556360) (lf 14698586323) (lf 14698586323)) (node (lf 3219847) (lf 134706147819630) (lf 3219847) (lf 3219847))) (node (node (lf 46731190542357) (lf 864774699795087384) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115288719513) (lf 954857686116761644) (lf 106115288719513) (lf 106115288719513)) (node (lf 696349) (lf 8412724223781565628506) (lf 696349) (lf 696349)) (node (lf 3309873) (lf 999880487445102600) (lf 3309873) (lf 3309873))) (node (node (lf 12684861595) (lf 918820090991296540) (lf 12684861595) (lf 12684861595)) (node (lf 15235326147) (lf 1117015860944044084) (lf 15235326147) (lf 15235326147)) (node (lf 128108608643239) (lf 1130507969470382092) (lf 128108608643239) (lf 128108608643239)) (node (lf 3408241) (lf 5682263784414951669772) (lf 3408241) (lf 3408241)))) (node (node (node (lf 2483101701) (lf 819749699509993516) (lf 1044936278686892054) (lf 2483101701)) (node (lf 819750800901554310) (lf 15033172020) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912724033677) (lf 116556688949306) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859763) (lf 1103489671985922086) (lf 1859763) (lf 1859763))) (node (node (lf 1187979) (lf 136348771008632) (lf 8560226095687728234544) (lf 1187979)) (node (lf 1450033) (lf 14630764634) (lf 1450033) (lf 1450033)) (node (lf 1098995421161226388) (lf 8412724213885960978504) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260681) (lf 1103509465208782916) (lf 3260681) (lf 3260681))) (node (node (lf 1237015) (lf 1026904286380720152) (lf 1237015) (lf 1237015)) (node (lf 12684992669) (lf 1035922480751755308) (lf 12684992669) (lf 12684992669)) (node (lf 15101321425) (lf 9150621013826612281444) (lf 15101321425) (lf 15101321425)) (node (lf 3309887) (lf 101166075904008) (lf 3309887) (lf 3309887))) (node (node (lf 1826975) (lf 864776897476165660) (lf 1826975) (lf 1826975)) (node (lf 125908377215173) (lf 7527136373262611120182) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500755017) (lf 134702523645972) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359103) (lf 7674521151578461880332) (lf 3359103) (lf 3359103)))) (node (node (node (lf 188423) (lf 1035927978913873974) (lf 6272640672762163413028) (lf 188423)) (node (lf 94569476931722) (lf 12214845494) (lf 94569476931722) (lf 94569476931722)) (node (lf 6375989319) (lf 7527172407557188288576) (lf 6375989319) (lf 6375989319)) (node (lf 2039929) (lf 1130511270018580522) (lf 2039929) (lf 2039929))) (node (node (lf 1140957193) (lf 105563317338136) (lf 1044949475108126800) (lf 1140957193)) (node (lf 12282388643) (lf 819749693805723692) (lf 12282388643) (lf 12282388643)) (node (lf 1646745) (lf 954875278302806092) (lf 1646745) (lf 1646745)) (node (lf 3195157) (lf 1130525566220091472) (lf 3195157) (lf 3195157))) (node (node (lf 10268893333) (lf 10469851164) (lf 10268893333) (lf 10268893333)) (node (lf 864796144030826654) (lf 126450682773556) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504007363) (lf 137999715434504) (lf 15504007363) (lf 15504007363)) (node (lf 3293511) (lf 882802288551657480) (lf 3293511) (lf 3293511))) (node (node (lf 15101075609) (lf 918820093004709916) (lf 15101075609) (lf 15101075609)) (node (lf 12027736546106405347334) (lf 9150503894947532996662) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1630363545429098538) (lf 1130496975025029142) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 918817895927611416) (lf 936825693676290060) (lf 918817895927611416) (lf 918817895927611416)))) (node (node (node (lf 614411) (lf 954875280248963148) (lf 828755801064947750) (lf 614411)) (node (lf 103915728511117) (lf 123158187999296) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750363153) (lf 954868681233039424) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007277) (lf 1130517867491098672) (lf 2007277) (lf 2007277))) (node (node (lf 1812127763) (lf 819738698957897752) (lf 1044949469739221062) (lf 1812127763)) (node (lf 105015777091751) (lf 1026915279751823404) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909905995) (lf 8265123246295321624660) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162407) (lf 855760899175186440) (lf 3162407) (lf 3162407))) (node (node (lf 85232590957989897477251082) (lf 1026906483658752028) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953559225) (lf 981896874993221684) (lf 12953559225) (lf 12953559225)) (node (lf 128108474179749) (lf 138002668584968) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211615) (lf 909834881834975240) (lf 3211615) (lf 3211615))) (node (node (lf 11476967587) (lf 1008892085552283676) (lf 11476967587) (lf 11476967587)) (node (lf 15638012101) (lf 1026920777712959542) (lf 15638012101) (lf 15638012101)) (node (lf 69826438291535) (lf 1130507970409906202) (lf 69826438291535) (lf 69826438291535)) (node (lf 85771235967004) (lf 101165002440724) (lf 85771235967004) (lf 85771235967004)))))))
set_option maxRecDepth 524288 in
private def p37226 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a8c372814aa3bb183c6bf471f8d561c7a8edc60f1bdd47663078e06a3af475470481b51bb147560d681b11be1474e00383daa3a3176c55d51cf80f601f46fc51cd81d203946bf51cb83fa014411051c7856e02048d58067016206f41ae836106c60bfc18680eb01b646f48e391c99cb6378c7378dfd054206b403d844f00be45ac0728d6ca38f39bc8e38e18967302040d18b38a38f099472d51c58f721b828e1c06d017a447688e86b8a3830adc03391bf85fe08fa8ddc79b0de946e62f98adaa36b093453a85f914dd46ae10282609d430dc417f835886b70bb41b19154816302c48cf8e8481630d6c05886770cea0afc14482b323323a828c8c29700c202f48b586d506c61a8c1ac870305da08c21adc1bd06b5201e40386fe86b746440aa91b5237a382c8dd82ed1b120174058827d1d0a09dc736829523561a6c37086ff230a39541868df506b606b40a251aba32205548dd91b5016209f47428d8901ca017413b8e6d052a098c31d862f0d721c6403691b9058e00f41b18dd706ba059415b8318a32346ec17691b5016209f47428d8901ca017413b8e6d052a46ac8c8835d03c20adc0d18e551bae461401e86ff0d361ae40368ea102ae0c046fa51bd833a46728ddd19106b146e602e815502b601b401e8dd6a2ab0b1c8aa8230a36f1ee437f51b5816246ce8cf91aea3631eec37851af8cee19d48d6c28d0522021415991a6a35702c433b8675017e030c062835d059603ac14691a98522469e0ff8260a34b1ee43ab51a388a6018c0d891a1817a1b543b6c6a30eb60f62353c6f10d3f1eec369400982fa1bc437a869f0d4e1b4c3b680bd0012103a8cfc1bd055a0ddc1ae40b181623a828cec6712337020c0c548478c7618bc03280670632211a058c0b1233306f41b9835ca32f02f436a86a30dca051a8c0c1c30e5902c60589180a28b041c0a940b1818a032c3d18e6d01620ab474282651c5e099c6d7805101420adc72a80d505da0c046fa8051044200c439681a322894636373879b0e09451670580ff035a01846eb8d8902ae00f40728b27828a01b437088078f721ae236fc7bb0dbd1e8e042918c8d1f10dc210435b81ee03fc5934251810e4512115c6ab0e0d02c631c862f045602c4127c1c9099902c65158a1910124634736824f04a21e8c1ad8555100a201c3388a23145e02c41a0919106b20d7417682b7055a395474282310e061a8c36a868f017a03946c4468f966e102c34785dd232b1f0c8c9c7bd0f2946461b98ea0a31f1c1c05e86ab0db145fe338917ea31b0acc12e518ba25e3ba2058c0b11c1606b46fa822ba3123a82111c223003e08aa8c4c30123030dcc1ac40b1835602c405586710106062c0cd8191033a375c6d78043011a1b1c34f871b035602dc055918106ba0d8c1bb82c71d09461e041917e816b02dc05a918583ea08c28c0c1ab0ce2032c06c91811dd2460e2a18536a30319c40da81b11bea382c8bfc10f031d45ae16380bd0e3244763dc86d09673013c0504b3788be3b42423c0cf01a20d823d1c7a3108d2cd606180c506c12ca60fe823e8f471e8c33a86370c5e189c2c285831dda016411081fd1caa16ac51485931da12c6e25e81388f4719b475046b38d661e8a423c847145a16d41a086af145d2c3e88c8660908f28b459a8eed0c4e19d431b85830c5e16ec2d48671161e211c59e8b29077a0ecc58d8b12966b171c7764b2d804200d41104b278e5a382a58dc42308123b72396c6710d6f020c0c746af8c9644721adc34116761abc1ad8b390c961a2c3df86b70f5a1cb417f8ea08e5b2cec32586370c5e198c2da85ab0b762cd21adc4d906b51abe1ad86af09b22ce21adc671164e2cec596852522d63ba21acc35b01aa0d62357c671164e2bc459d83410ca61a2c3df86b70e5a0adc3d686370c5e1abc59a85ab0b6a198a396c3610392070c77484f71c151abe59d834115e2194c34587c30d5e1ea457f82dd0ce22c9c59b85570c46125c2678b1a8d6b1ad43965167a2ce1cba103c2070412190a8bed16922eb45d43df516ba2d62ce48be91711675025604a844ca2fb0d0429187ad0d6e1efc59d917b8c961a328b1d1630e5d45e63d791778f7a1c8a8bac6b70f5a19928b9c11b05cd45ae59684d322d545c63258664a2df452401b516d8d6e1d0a8b5c517163545a6329868c8e571adc3a183668e4b1f0439546b18e4a0d9c3588746a2cf1f04390516585b20b9a8b1c7c10f5945863d98724a2bf18dc3149126a2bb17941e184448f3b1a2430987bf0f821e72249c7b10f661e22244c489018e124a8adc01d00660f328acc10b0265455e0ad81070265455637f87b90e311ce63dc8738a2a70cec3425151818e035c0f1514f8eba45363cd86e6a29703340698036a29308041018642a28f021c6c0914588d610928a1c66d228305ac278513f88de036a0f5c0c1019e079a0f2c1eb0186079289ec54508ce124289dc0f122730e0c1695137855e18222a7c54f0d0944d66bd85031b0144ce0df81e103c644c634a8684a257021c1cd912aa25f06fc896c54508ce14da895c43308ca1072894c33f0d09449e19e8684a24b0ad412e51238cc615ac890c7af0f171ef43c5511f8bd21a1288ec66322371a2c88cc7ad222f1f043df51158c9e1992889c4a1094600da888c2c30c31443e16e83430665443623c847d19e1) (ReplayFast.packedGroup 6 0xd3c0bd873f0f061bda905d20b01794b360288277259707fc11052c98da602f2353c331017a1a9c0bd52c79cb20cc473852c5810a4a6a961c08504e2097a8e0c1fd2381495e02a9256a57f017406f92bea583055c6e052bf811a01bc95ec6bd0d914aee1988252a56b03c495a4b2980ce2ca295cc1c3256f0ab41ae52b59cde18ec317919f25420c72959c07d04a5489e3de9226a5630d1c1b252af85520982956c3690e96199c3a687b6a5571f0c398c7bd0e614aa63cd8710a54f030c16952a581e20b4a951c7410d9d1b3638987830d994a8615582d2a42b0204076827d24294a7e8cf8dfaa53b1ec43a3529b840a0ac4130529987d2380294bc7b70e5d49be155823ea23b02f488e806e9bb30abc8dc4b2985562ca2397c64b0cc51cae0de919f230246f4018801d235e088203bc0771c6d1c8e395872e831729c40c58a8315b60d1c1b3926f0e89062e391818b1bfe0dcc6fe418b8ce22aec419818a8e47376409f8a710ce22aec56d88330c7618bc1a0834d14b60c5c190838315b22914391818b8372062c0ee850f15891ec63d987b08e4729c416d8adb0c9619dc33a8dfb0cca1ebc3de87230e620b9419c821104ca09241448a2aa5131b6405e4dd99bb229128c4cdff1cde37926ecca710ce22aec56d82db2512378c1738dd91cde05848c488ed1bfe04741a3895f150607745628525098e38226ecca7105b64a246f182e705ca084433b86751bb206e48de8d8f02d623b40908ab1252a0e0c6f0829104d628aa94ac4d306594a266f18adb14e20b6c39087c10e5e0cd41a38a8324e2296c394874d0f6e4a22949c2e725231ca43a687b70cc9378e6f1928f9cde37f23bec7bd0ef949be3de873124dd4a3616d82e6a5170b6c19a5289864245c456c526fa4de29c2943d12f23b14a161b88dfca5070d948b6d16d0e5d4a0612c870f0f561c0c93fd1f324fb1634300527b85b60b9293bc08324ed49e60e18360a4ef097c12e803101aa1cb2737c1c11cdd49ce041867124e549d60418671007600f46cf8dc324e704240d0818ca4e30b741a68334967303ac59c526f866a0b6c522522b857646e623486068f7f1f043df917a849f093c8dc513585b60cd439787c10f5a198a402cdf90bb63812294d1351ab5093e3d1824f0c5e18ec15d8361245649bc18c8e6f239e499c1ae83630ce228bc50c8a23100a181c227846d08d211bc294916b01d23b7c76a85031c0d14a60bb85291c1149be15d824f06c20c34936c62f0c721334935c46f0c0d093e3178639038e093a934c46901b5499e14a82971c6549962378536a4c70e5400b5261857649541b0525f88be391292ec1c706020d8292dc2bb0c0d49660849180a4af07f411051c980ca071c8e4525581ae181a915d1b905764662914c44f0c0d472618081528bff472403086d70e0a02f42ff8238a37328bc91480b08e171ee43854e119c2248ac6cb51918a7e14da351c061053602f436a86a30e0607d48f991910b1a46d48dc52538b2e2b4c2f78ad6a4a30214159825d04c2098c0f69190a49f07d42cb8238a49b01848c282370b2e3982925c0bd249347848c252478f561c0a922cddf1b72359491ec157028948ce07280e11aa148a62f78a2a9c2309ac1338e108d7b1eac35e51eb80c248a203bd189109201dc91e80b10ce2377491981b51c9e44bc3078e4c80ef01dc03d807d1bee38cc0e191eaa47b03946b152339092377491980b1247a0a6c1b9835924870bb48ef524180be051a91fc5db1c9148f62308e44a3bf017c8ef523381ee03fc919523b81d202f291cc7c10e5d48de07992358a9607a2919d1811bed48c606b8360a45f19c404384211b4610dc764522da2f2198a915c2651b2548a601e806ca44f1c8c17252258c7618bc0de919906320d82911ce490b2e3b12910c7bb0d8d487e1769184a43b37dc2cb8e02a43717cc90cc5ed1a59485e077921580a20282909c07d00c207d48f9825524231c04907c7bb0e1947868f08702a41b01848f9520b8da21ee43624a0d8bde283262bcc570bde315234dc03b0d5601c411986b9002a1a6c3ab83da967f17bc59f468f88ca1a3a8e9c45d08c23b12356c761017a1ab436d46ab8dfe1c1c34d86ab0d721d7c8e952098d46481e36a80bca40b183c7325203817a1b4436a869b0d461ae43ad91d3a3a601c2900c0bd07b61b548ffc7ab0eb547f638387830ebd47ee03080631c8947e614d860f1c9a3b248f984610e0e1aac3af83dea3ef07b413051f5a3123a6a8f9c1f5046547c62cb91ec8d1f0204338868ea3df068c0f051ed872a0f828f5c72d056646fe0188260a3570184118918503da39648bfc2b304c139be041917e909346ac8d787a3237e212472d4d9d8dca0512424ce6f016246ac8df91af056e06f41ae836105da0c344248d9c9c3301b400181449093378c13382a100fa019c70c81ad01fe017c0708267054201f442491eb01b6113c8ef51eb81e6183c74b4849810e21242ed8e929c330d8c6fe872d233a0074018819104423864070804523d3023416386c723cf1eec38d4e6fa37e39ba8e3c08708ca036a8dfc2b7233146ae15b8067238e07f48df81bd2355472e8e580bca3cb1eac37251e38dca47863d586d4a3971b5c8e4d14d028946ae15b80eb238e02048d5806701620d741b080db06c60c348de91cb04c647228efc0bd0daa)) (q (ReplayFast.packedGroup 6 0x2f436a87ab0eb648261ed85278b1a180a292c05d2536098472781ff05464d3c714417980f619c40d885030a4a032c06c8293055e0ae415d82b502f2149c72e8ea51d4e39c42108433084a03941c6927d2411149e0bc84730a4a0ad415c82af0526036406585030362008c03d8671261a10843478433084a0e34989935300ba18042c692091c8a149c73c520980ba117c904934ca6a7039406f8d9aa69b01743ad870307b60fa48f98e40a62706c403d805d2686398472f80df0076117c9a6530d856a0ae4157829301b201747318e7b1c920394293473b81ca117c2c9931c8a4f07d4300858d0466463c38185270f561c3c39d825305860d420bcc52505760a4c06c80cb0a0619c40bc8ea51d4e3aac212838d26a905e629282b9055e0a4c06c80cb0a0606c403d867102f24c4c212838d073649f4986534d87d24cee9a680bca61b06c403d930d1cfe3b2475d80e508be0fa4901530d836201ec02e80e708aa4d549868e44a627017476a8e4901ce11540fa92eba4fa463a292c6070a4a140c317863908da4d942664525a372149274dc08504c2009c9a94525a6d205e414f92eb0a0606c4011807b00ba4cec76a80ff01ce115405e86d10da61b543dc87bb0f561dcc378870d0eb605ec9898ed508aa039c06680d3018e3b141f691a30a4a094a0bcc503036201ec33881791d36021c236802908494bae8dc92eaa6a719dc33a808504ba098406d81ff26c54bae03280231d360a7c9b48503036201ec02e8ed501ce115405e86d50f561d6c97593138c1616347628455261701741f683dea5d701ec2818ed501ce06c402e8455017a1b543d5875b0da61eec38686f10da21ee43b98065019a031c76283ed2346094c292817b24c7004c1ec51a380ba07b400a81f507b64bac7244525832219d413185250142029c02984448a4b3b5422a8675089236940458c330a4a120a74dc503036201ec0bc936126a639820bcced508aa4d44762402382ee05e40118e9b0576498c7564e9ba4c63ab48cc8e9a804705cc0bb807b00ba008c8d1847326da0a4c15782bb056a4c4c72e930b1ce2037c01d826724160232991c02901b5468e011807b0ce219d4991808708da1084212838d07361134044936d05260aec98991a31d494db69b49322a6bb099412753238046140c75382bb23323a4a011c5030ce20cc49ae8027004600a406880d304c24c8a92ed25d1d35492e76f807b08a24db4733829d24954db676f845100f649449b5d19f1d01498e03d83311cce021494d82b526c209847278ed703da07fc1518e29007e498c8dc8edea4c701740738451017a1b4c3dd869d24c63b2a9b4c46d0c0d4d9675382bb26c94d9e07580daa6cb4974749535d8a060cc49ae8e6126c23b129b1c0ef05214d8604282b504c200d4338846d08494d7e2c6918ea6bb0cc4281817302ee01ec98b805d0ce2117c9a9847301e611a49ac8e632686021c21080df0076036c213808f0526482a9a9c45f0a0601ec98b86710cea4d44043846d0842109401a838d073611349a980eb26aa036c15a8e64a6a301747318ed5010a4a6c15a80e726a14d6e1498606a6b311a49abc2b50c0d4d5603d91a381ce0fb48d1535385260a6406d826101da39629a8c26107da39240ff82a31c464d3e05e803f269b1b5435e8070a697152c24853499b561a3c76f53479b5e1a3c7725345a6523b5a989cead1d56367c2819312a687399c6cb8e650a061a3c73153419bea3acc07f933f8662060299ecea11cb51b6e36d80bca67737c42818dea8d431eac3505327a5da39741508eb29d471094993839b1d4514be343852ea673109c210533782ae051a99ac3e900e14cce061933181aa0b42997c245059a0bb41b1834ea5c7017405e86d70f361cf436a87ab0eb61b4c3dd870d07d20e3c1ed858d048209140f682ed04a64b8c1a7532d83162014705532b8bb61052976c29f25d94ca629192eea64f1b543d5875b071a00d402e83e925d60f6a992c2ed047d4c8e2128e62a6433a8474d531f853e0cc400980150302103412c53178c5e18e498b531d87de480e02e9202a6371ab41ef5299871a0e6c94c83d8a63314540bd5317837606fc2664d9d8f5636728e9d1d31da2116476e53158da202f2989c68f1d4d4c4697982991cb94c3e8e78df9261b07d48c7530b88be3a92984d309054a0a9c71e53099caa0a8c75953078ce2397473186870a0634aa982c59723e5463e8c78232a607176c72e53018cda0c9a3d4c7bd0f52188a97fc3471495322e0fa833104c6094a5fac67117ea0d0c1a48c46978719c45e18c8b069a303a97cc05d25f14bf606b80d50c0d4bee35e871c80eb017403a52f9807e01b297bc58d0c154bd673692c31c5d4bce14f82951ce14bc673792ef8c5e18e42665273807600f46ca92731b6d4bb61538e6ca5d7163412052e986c60b4a593c05d1c321e0c3838231002200145934e1980ba1b043748e18966f118c59b51e1a3c208da5fac67117ea0d1c5d943538d0e0d4a973c79b0e794b9606180d505a54b8e1b192e184c60b3296fc2ad24f11a7e00b80bd0d3e1a72389c7830e25385670a8e59234f02148d352dda5ba382a961c1ff25854b761988e6c8e7f06bc03d873e8ea71eac3a952db844e4b660ff828ca5af0aa471952d58e821d82969c37105a54b46040827304b94b3e15786068e7f) (q (ReplayFast.packedGroup 6 0x390414f807b035e017405e86d50f561c0c36987bb0e1a0cc40118523057a39240fa825923e6155c2ee85990f2a1ef43e1868914e90af6720829f00f606bc02e80bd0daa1eac3ad86d30f761c3437882490682008c98f8ebd23e24df415e927d07c14e16720829f00f606bc02e80bd0daa1eac3ad86d30f761c343788023263e3af49be537f80464dfc9408edca6ff390414f807b035e017405e86d50f561d6c36987bb0e1a1bc401193170ce24c7c75e91f126fa14dc1579346a6fb4c5c02e867123e214dc1f0858d0c164d1e29f8ee4a3e3119c2378ee49d7b01748f84e41835e008c03d86711d7a021c2358421084a109c01a839b1c824dac9b0826104be0aa4131934726fe3b429a3c46108a63b0c9a392e900824af4048536b8ce23984229912f1cc93906338846b010e10941cd838d006a0d0402e936b25364d841309309055202f436886d50f721eac35c875b25d24dfc02e83d907c20fa42cb8e40a6d719c42358087084a0e3402e8e61270a1d6c3d586d5017a0a4c9b492ec9d7b008c9b591d326fa0a9c0d7802300f6017405e86d50f561d6c75e92c51cc639849c1d2c500ba0e549c19385a62e0174338853707b20fb49a8538388ce39948f8c3ed07b13af69be802323e23af49c0c4fd1d894dfe73c86710c1e4db68978ec89d7b0a9c03d81af00ba02f436a87ab0e061d6c7108e49244608cc00a83e09c4301ec02e80bd0daa1eac3ad93170ce20e542038b1b01b214dc1ec83ed1b2714fc7264b1b810a1b4c3dd869d0da21ee435c807b00ba098400f803103da07fc707803f002e01b403880fb02aa0fa46db8b1b1c81101e1ca805d017a1b543d5875b26d905c6042807b00ba02f415492c325a20974130826303da05c476286d30f761a7436887b90d8a01ec02e8e211b4600fc203417180f6017405e86d30f761a7436887b90d8a364c01f8e231c9236541ca81709c47017475e4d938da61eec34e86d10f721b1403d805d1c46364c1ca803b02e305c404651f1854e01ec0d7805d017a1b543d5875b1cc638cc730805d23e14df6011936b1dba474c736808525360d0498481af00f6017405e86d50f561d6c768937ba62e19c41ca937b07da44b4772537b80ba0f6297ac6d50f561c0c36887b90d7239b4042929b1caa0d04984931700ba4bd415481ef25f209841188155004e00c417682f102a637d29b5c46f26d64de615c8606a6d74a049b9937526d54dde1788b26a6eb4dd47628e6108a24d64764537588b2114c73193591da94dce14c82a31c6d4dae23781af00f6017405e86d50f561d6c381936b1cc24dbc15a92f6a6df01747228e61010a0ad413081ed04654dae338931708de14dc02e9349072a0f841ec858d07da182c15a93518a7e39929a4ce6326b24d42940c46f259d47d607f835585e2477a011c02309ee4dbc765928106aa0d44756932123ea4752990cee926420a84230807b00ba07d475ec597231d0d461aa807b035e0cc41a8435581be039c9a443519dd20a843388ecb08c2021c02e80bd0da21ee436283511d02183c76f868f08ca4ce46d543519d7a3ba476584610542017405e86d50f561d6c9b580670dae1e6c39e86d30f761c3498b82ab26463b7c1a88e290b1a090412281ed05da09642fc835486a30aac15080870ce20e3400a842504b2031c2f78350a6d73ba4765846100ba393c2cb83dea503008c27b8ee926de3b2c230808700f6399c94d8e4f054a165c940936b1d5a06bc9b9528189ee399c9b780e525020aa474053739d7a480c7654ebd8ce23b2c1f483ed1d7a44ac76f53718b2e3152968c2a925a14dbe27b84fd1dad4c86727932110914dae98b805d010a4a6c15987a31c9e09841b0835d04c60a940f682ed06c608c437f87b90e320b1c9b5536d8b2e0f82203d25d011a101c0b8c171002d4ce61339338a6cb17b49855339a672497203bc0771c754d8e752835d06e23a3a9aad317262738f4989835ca69b0bb41b05323810e19c4991534587364d0e076844ca647119407a932308494cd61b0830d09994c4e1b88e3a9d6702c475952e980ba3b44761804126690d4696292ed25d20d42940c087262e037407280df01ce4d0c130802701b6119473f92d11b51497601d8090a46b1b5c3cd873d018e3b7415081b106621a1c1a8934506c63a4c0b092348817031c16941798c1e39ea0bac05d2309008e03d805d0ce2008c0bc8175010e11b49b084251d96399c1cd8ebd00820fa42058edf0d1e36ac06f936905260abc15c8e811c9e099c0fa825300e21af4387440b80f6017407384530c0e0a4c15d8ead035e4cea0bac179004601ec02e8ed702ea11a492e8293055e0ae415d82b51d02393c7568e6701ca07d40d7931308164a02989c469261b0174975525da37205d2925c0e508b24c720bac1791dae01ec02e8edf01ce11440ba80d905260ae415d82b51c9e3ab473381f5035e4baa0bac1750c0d1496228805d072a1492714c05d0a4b0fb41ed417582f23b5c76f80cd1d960e541f685251d5a05d47338e2924ba4752904d1850a4e1aaa714c3ed02f23b5c1ca845100ba482476b845101ce01ec02e875b0f561b5405e829526d505d698b836105da3b7c073807b00ba4a6c1308e4f03da07fc714803f00e21ae43dc8699002e05d4925452582f23b2c1f68395019a1144073807b00ba06bc2928e67053e) (ReplayFast.packedGroup 6 0x494e29b853f1d9147e692d8eb2883705c48fc937924a6212420d5253a33e106a8fcc25700464c5c15e91f91d66106c929863b0c5e0ab41ae836106e2131c18c51f982e2496c20dc257057a3a9212bc0230ce24c5c0b88537057a095c20d939d26f221248fc539f800e0f629cec41b04ae05c415e802300f60174338939d1d6611846c9933d0eb61eac36a80bd02ee44bc31786370b6639342cb8c569c4319c4710539d8836008c338931702e214dc15e925b23f314fc7554e21a25e3aaa20dc25702e20af420d937923f23aca20dc3ed08a6095c3388023262e05c429b8539057a01ec02e93631d664cf47108177017a1db420d4e218c5e18dc2d98e20a6c70fb4229805d0c0e0a4c15d82b51cba38f40fa936307b20e341ca93131d4d4d8e3af87830e0e49f4119425780460af412b9354a6a30c341b048bba58a19c49a8853684af095c98b817126860af49cf82bd00ba05c40118671262e14dc29c825705560fb43038eb308a601ec1ca83d90eae1d6c3dc87ab0ee61b54241842d081222ec05e817709ae308a45dd2c5054217dc6cb88bb01da4e4a12bc2bd0046095c9aac671225e467c7554d9388c219c498b853700ba364c1c683952626488c9c283dea62719c4750c0870849211e42380da9b27118433893170a6e01741f085971b25095e15e8171259e3acc12b8597233e38f212bc05d02e2008c33893170a6e14e415e92cf1d660fb4750841b08c218bc31b85b300f6095c62b441b88c219c436886d50f721eac3b9875b09060f641ef8427071a106c9114ea187da0af40b892cf1d66118431786370b6619c401193170a6e14e403d805d072a0f643ab875b0f721eac3b986d509061024750825782ee02f414982a526a905c615e802308de3acc0b8939504ae494e3078e7884af4c5c06c82bd26c605c615e802308de3acc23386370c5e05c47558257109239342d9925284af4c5c06c82bd0046119c0b88eab06ba0dc474b4171857a008c2378eb304ae05c48fcc8491d27183c7384171804611bc2338257057a3acc0b882a107da11ac227807b00ba18dc31785b31d26176c3b680bd02ee3a8662b85f318b53a4e02e8e7b244647e23b6c6d50f561d6c387c3ed00ba4e6212bc2bd004611ac98982571d4e3a847494257a73a4c4c15e802308de3acc0b882a107da113c06380d901a601ec02e83950bb6095c12081ed04b21db438742578b1a14943ac82d10f76098c3868256a73b008c23582bd273a4e7e8cf8ea6a73b113c03d82bd004611bc7598171054201740bb939b817a1b543d5875b07da4e661ca83d8a6270af4011817108d6036498b939926263a9c1ae83711d254c4e011846f0c5e18dc2d982bd1d66036498b85db18aa165c9895399857a008c2378eb302e20a84235844f01b201ec98b805d02ee02f436a87ab0eb61c0c9aa81f50b2e149411c934d1d4d05c6011846f057a05c49cc92c5109239729ccc02308de119c0b882bd1d6611ac22786370c5e16cc902817902ee388662b85970c1e38da0bcd33d1c4205e299ec29b054a38da902d2051cb105c615e8171258a4cf472e4171857a008c2378eb308d6119c31b862f0b6605c43ca939927364b448cf8e5ca7370af48cf8d9ea73319d4044842d08924e5e6178c330bf230b20b8c2bd089e036403d931702ee05cc9cb8ebd02e24b4472e835d06e2396a0b8c2bd004611bc759846b089e365c0b88d94a72f0af4011846f1d6611ac2278e631c9205c615281709d7b00ec1ca842d011e1b243d5875b1d794e562338ec8857b008c98b8671057a460a9c9c0670556036a15ec02308d60af29c7c671225e39fa9c0c671225e4db66d492d11cc9390673692d11b5d0af615e80e70046119c27e8ed4857b0af472080870ce2008c235842507363adc1c68421084e4db4020805d07e601c435d87bb0ea214441d74e41a702008c15e846b1c821184229938f26f23aee043867108d610941cd838d006600a498b85370a7e0a7c03d931700ba393475d81f500820fa403886b90f721a6437f8017230a03ec07f82ed1b9e37bc0a9815d1d2d4e3e3388023225e3b929c0c67100464c5c15e846b0a6e14e4043842507360e3421084271c820a7c0d7807b00ba02f436886d50f721eac36287730eb64e0475b8041271e39149a18e79272248bc1338090a7230fcc2415343810e19c4212839b0052108433a82ab26464d0c06d538f857a021c338802308d610941cd93170a6e0e34720829f00f606bc02e80bd0daa1eac3ad9381271b47d42638de8a703017475e83d907d214fc75d42bd80460af498c8ec500460af498c845127014e2e96791d2a70319c49b653198ce24c5c227853708b2114c98c42bd857a4e029c4c2ab0c0d4d7e02e935ea3eb06bc03d91f4a34711bc76842bd9c820a7c03d81af00ba02f436a87ab0eb61b4c3dd833100464c5c33884fd057a14dc9c291a307b14e161f693198a7e3b528d1c6f100f6004c98c42bd9c820a7c03d81af00ba02f436987bb0e1a0af427e938500ce1b543d5875b0662008c06c84671daa0fb48d1825304c605e49c3c0c701b20b429c2c2bd0bd6390419886370c5e16cc27e8795a446315a15ec023057a1e5476e937f88de4de23cace41053e01ec0d7805d017a1b543d5875b0da61eec38686f100464c5c338931f270a036415c853707b20fb49a342bda6fe)))) (q (q (ReplayFast.packedGroup 6 0x1d6c36987bb0ed21bc40cb92c5004601ec98b805d06a24d0c1ec938300264cfa1a8c02300f63ba4733835126423b5a452c3bb032e0aac9628067004601ec02e8671265e4c9c05e86d30f761da44528e5d1d664c8475380871d4522961dd819705564b14033802302da4c5c33880f101b621b4452868725b94cbe1dd932ba712065a1ddd19f07754c861ca932a9cb74c847334de588de13323b5c1af1d490eee1dd8ea5032e4b1472d83bb004619c47688e6106621cf662285ef188d0eee72d8197004601ec02e83ed077606bc0d693a31d6637942358ea7072a4e943b587ab0eb64eb21ddc197258a396c993802300f6017405e83bb0da61eec3b4873d1d5a3acc2358ea7072a4e9239ec197258a396c993807b00ba02f436b879b0e7a1b543d5875b0da61eec38686f10776031c155806700464ebc19881810026004471482530b1a098c99753afa58a399c23593838daa1eac3ad92c52706398a1ddc3ed1cb6065c03d805d017a1b543d5875b07764ca49d6d3ad1d110eee03d805d017a1b4c3dd86f10da21ee435c84730a4611c41f680c7019a065c1558067004619c497a8331188e4b8c60d817f03021a1c761819101ee000c07d839b00de375c211815500ae0eec09a52f58dae1e6c3c080230a5e4bd29d6c2ab00ce0c0c122858d07bd396e0cb92c5004601ec02e846f08da4e8c72d8ea51cc23b14198829f017a1b4c3dd86f10e1a1da49d953a3835e06c47564e5b80f601749d680bd2746396c14f8e889cb7065c96293a31cb54eb69d1846d07da095c74453a3818e065c1559138a68f149c981c6d50f561d6c36987bb0de2149471481711d4d486633891f6832f467c0cb51e1a3c202f215ec29d2309065e0cb8023057a4b3c90c8ea4a5af19c40429303113d486675993b11c790af615e81971d5638f401186710c6e18bc2348ea50b66104e8fb8eb2832f0af40118197089e104c967921924a719c4227931724a54866338844f262e14dc23093468827104c59b8ee908c24862209c44f259d065e0cb82bd082606bc03d805d262e4b3c98480bd0daa1eac3ad88a31b2619c492948a38ce24c5c9a385368827008c33886370c5e119c23791f1272a4ebc7264197857a008c98b867108264b3c0cb8e4f1c9a395434380f5188e228c45280db06624b5a0cbc1af00f6017420992cf261202f498480230ce218dc31785b32432065c8fbc5972759065e36987bb0e1a1bc40d7802300f64bd419881f502fe060412980fb04c6375c0cb8b391b5d104e15e841326124e840d7807b00ba02f436b879b0f02008c31b862f0b664e8c0d7807b00ba02f436a87ab0e06036406680230ce24edc2cb8c431a560cc41a686871cce47dc11c53b7835e01ec02e80bd0da61eec3b4870d0de2008c98b8ee91dca4bd42329235276b0cc49d9d31f271b05fc645c521081d104e06c81af057a01ec02e846d08d23b547268ec9072a0a8c05e86d50f561d6c29383e0857b322c2098e3d057a008c9c692cf1d663a949d8c6710c6e18bc9d7c5970b664eb669585ef1a514e36011807b08de11ac7528eb31d4e165c1ca8525274a4c6e3ac8eb78f761da2209c4131917113c2298457259e3b42209c2bd08264b3c9848c8a9b47021415480da99174b3c03d81af00ba02f436a87ab0eb61c3c9c68e448ec3021c210470f80ba0fb43b04413835e0af403d805d08de11ac98480bd0daa1eac3ad84131c8a1c3c724441380f606bc02e80bd0da61eec3b4870d0da21ee4362846b01b203340118eb707da468c7628c8b0826103c2ed80071b453ade03d81af00ba02f436987bb0ed21c3436887b90d7211bc23580231d6e3b14645931b081d3ade03d81af00ba02f436a87ab0eb61b4c3dd86f100463adc1989263a4c6060275bc07b035e017405e92f50b2e480a15ec2bd1d6e3a929d5c4551d953ade75b82bd00464b3c90cc6710c6e18bc7658ed10b661a1c90c8d2aa753017405e86d10f721ae40388005231d4e9e07881e29d6f0af475b8ea4a74b4cac2078e5d085a4b446cf4eb7857a01740118eb727414e8e727852f1ca94e8601186711d963b449cec687157d3ade0d7844f01b2033403d846d1d8a391415180bd0da21b4c3dc87bb0d8a1bc438687691916103c003931f1b473984968825d1b46098c0484c8b8546031c066807b084e10a42168eb71b464b440298e611916029298dc05d000e01c215ec07b00ba114c1f682bd259e4c249ce8ead03624c6a9cec2bd259e4c241f6845300f601740d7931b817a1b543d5875b0ec1488e71992d11b291d861ec83df071a0e5498992231db90af61f6845300f6017415e8ead1c7a06c43b08eb32612165c98d476181b2114c011807b00ba11b475383950ec24a8e29385248ec31d643ad87bb0f561da436a840f017a10b414e841b9b3e4b4472e42bd88a611cc03d805d035e0af49848471017a1b543d5875b0da61eec37886d10f721dcc35c81af018e03341f68453004601ec98b805d0ce20f641c680070026108c037817d084e05540c884830a72078a15ec46d035e036406683ed08a601ec02e8257017a0a7c15193491c660e54968825d07b236541318761085a4a8c92e425780ba1b4c36a87bb0f561bc43ad83d902e306bc011807b00260e540c083312691008e01182bd02e203940738e21233e4e3a0b8c41b04ae19c4011931702e2) (ReplayFast.packedGroup 6 0x1dc98b817905760d8412b82ff1d1d095e0b78e7924b64c5c15d836105da01ec02e846f1c8a3b2c14b81b124a202f49248e6082f301dc0b7802300f601740bc8257258a4de4988846f08da4e8c7628ea51cc202f436987bb0de21c343b4931f0856103a12bc0770ed601dc0bc825700f611c471e9357052e05d472e447180f6017403b8179053202f436987bb0de2095c011860108e20cc40c0801126be3912238c07704ae18042c6807b00ba02f436a87ab0e064dba12bc07b00ba036423793a31c8a3a9415180bd0daa1eac38185271c8a01748f9936e82f305bc73c417583ea4c3203bc16f004619c431b862f02ea01dc42480b10b66183c8fb8e3680ef05bc0ba802300ee4b1412b847102ea01dc962802302de05e203bc16f02ea01dc03d805d26121c3c05e81af1d263aca387c6d50f561d6c38747958c5e18dc2d986711ce238dc7428e810edb1a1c2cb8d2a82eb01dc92d807726f205d40d7936282eb0fb40b7807b00ba05d4979873d817a1b4436a87b90f561ae43ad939f00e10eee03d805d02de4bcc05e86d50f561d6c36987bb0de2092401192c724c505d60b7817507764dcc14b8e3c877701dc1f6807b00ba02f40cb9361056a4bdc981419780f638cc93e93a882eb05bc7388e5926c2065a03bc16f004601dc96281751092095c1dd8471835e11c21ddc02302de01dc9628175109205e612b932707da01ec02e80bd0da21b4c3dc87bb0d721bc40bc83bb066211c63078eb28777008c03d805d0302000c03842578ce24b1c39e8e8482f339643078e6c82eb01dc06c931708de05d49d1935123a905d6237807701b24c5c3178639266a11b40b7807b00ba05d497980bd0daa1eac3ad83ed00ba095c9cc8ea682eb11b403b92c507da0eea03bc3ed02de05d42388077035e3acc3078e7100ba38dc8d585970d5501de0b7817508e2036403d931700ba02f40bc86d50f561c0c3b6836101620bb492780768edb05bc0ba847102f2092403d805d017a18bc31b85b307da481470d8e4f1c7a395423583310eda1e52902c24902de11c40118e1b1c7a396c72a4e1b80f6017405e86d30f761bc436887b90d72008c0b693a900e2165c0018eb325ba060270ace711cb63a12238d309267a02c20bcc6750cee05bc06c80cd08e605d470d825d04c207fc148803500f6017405e86d10daa1ee43d586b90eb63854902847102f24dec76e52058ce2108c21d860f25d1386e9028e6c9c2b38dc70a8e8503de388a0bac0d907da05bc98b805d08de05d405b81b12746393c740835d06c20d8c17687572412399a3abc0d9019a098412e81ed04c645520bac16f0eae09240ba9267053a38da0bac757262e036470d836105da11b403d805d017a1b543d58703254605d472452a380f601749cd475781b2386c23680cd07da05bc03d805d25ae09840ff92e326520a5c7248e0f007e01c435c87b90eae4a8a994c0d902de017473d8e15072a00fc03892f58d721ee43ab83d8a5c7036406683ed262e0d741b192d704ba098c02e80bd0daa1eac381916b23574c5c06c836105da03348d58e36a5af396471982970a4e4ea2761c33114d1386e23680d9019a0fb40b7807b00ba4b5c761826103fe065c71e8e711c360a5c9a7419787da05bc03d805d26e6065a96bc46d01b205bc03d805d25e64d1c05e4ec388da0eee0b7807b00ba396472e8299032f095c05e416fa62e065c155816f089e0eec7618607166e48d69298eca9d870eec22782ab08b23af4991938a9d7b4d0c76a43bb889e114c22893431d8905be0b783bb035e467c9aa93a28777467c1dd816f032e0aac962806700464c5c7518607265e3aac75980f526464b5c06d4ea3a72a39846458ea51d96396e33883310d0e311a645ced1117711a476443bb82de065c15592c500f64c5c1dd836105da0c3464592cf01623af407f93291cb622ec15091de99170eec0cb931705560d84186816f258a008c03d805d191602c49948e5b08ce11ac7328ed505423a8a6f2cde501793af61dd8197262e0aac1b0830d02de4b14011807b00ba37bc6ef9323054237ac751c0bd2642379675b86d2991718bc31c8de4877705bc0cb82ab258a008c03d931700ba19c41dd8607264e02f436986d50f761eac3b4875b19163af475183510a6e4d0c9c19385072a4c849be4ebd80f601740cb92c5055605bc1dd8607264e02f40338023262e19c497a8331188e21b434380db01ea3b921ddc16f032e4b1403d805d0776229499380bd1d7a3aac2338eac9d7b1b4c3dd876902de22940cb92c5004601ec9d7835108ce11ac8f893211da9229623784691dbd0eee0b7819705564b14011807b262e01741dd9327017a1b4c3dd8769114a322e72e8eab1d664c8c9908ea6914b01ec02e80bd0da61eec3b486f10a46031c0b781970556019c01193170ce24bd41988c4725c606040bf86871d86004c772912b191648d21ddc07b08da11a476a8eab1cca0e5414f8331017a1b4c3dd86f10ed24e320b7c1970556019c011807b262e19c41dd88a5035e467c07880db0102021c4368ea51b3e3a9c0b78ebc914b467c1dd8197114a4de49978ea4a5af4b5c753532fa58a008c98b86711da24d0c7308331188a4cae2ed8ec4914b0eec0cb92c5004601ec98b805d07da22949959327017a1b4c3dd87691d463974759932126863a9a751c6d50f56)) (q (ReplayFast.packedGroup 6 0x57c227925a80ef057c011867108e205bc59b875700ee0cc46228c470bfa462a03bc15f02de2cdc03b8eb30db23ab20b7c15f02de0ae4914416f82de3a94238833100461e563388a6882df228c3ca847102be113c98b867108be05bc8c88eac82df057c22f845900ee05bc0118331114a3aec98c48a5849219dc33886751dae1a3c1468dab04ce2bea451c47100ee3aac764815f089e4de403b845908be3b5475d8ede8f2b057c227937902de39c423887951cf121ae5fa8bc28f2b057c03b816f08b2117c73d8ebb1d0111c60af807708e22cdc3ab876b08c248d23b5c67123151d5e0af8b3700ee3b9476f86d988c2494a238c15f0856398422f936b1ccd10ae227935682e339fc72c82b51d35057e011817102be0d460588671157e17bc55d417f80ba1d5a0bace65056605d20afc171057601dc98b836102be05fc14a835123720bb403d8e4d061a37bc209c0ff035a477a1a8c15f02fe0a5498b817105760d84176807700f601748c287070f061b6405e81b1114a181a0bfc15f00ee05c415d922b02eb4c5c1b082ed06ba0d8c02e8e65010a4a6c3d182611c9a098c0f6829722a905c60af807702de008c03d805d032e05c49629311017a1b4c3dd86f10e1a05d41a884711d4a3a8c988819700f619c41988c4510da06040bf842b002203ec0c8825304c6099c132922f2656104a238c35102ea01dc0cb807b00ba057c0b78171258a4c4405e86d30f761da436887b90d8a008c33884711d563acc9908ea7010e1a3c23293391b3d11c61a8817500ee065c03d805d02be05bc0b892c5262202f436a87ab0eb61b4c3dd870d0de2008c3388331188a311c436818102fe004c00880fb0322094c131826704ca10ac20985f907c1104e6eb8daf1c5e0154209442b8ce2311c62285ef1dc90d460b892c51cc205c496280771cca39740ba8e6d032e01ec02e815f02de4c4405e86d70f361e0436987bb0ed2008c338912f0a5e0d420bac077032e01ec02e815f02de05c49629311017a1b4c3dd870d0de20ae40ba842b1d5611a4305858d0b463a9498e8eb088570ae403b802300f619c4198886d030205fc00880fb0322094c131826704ca46e46e78da91c4e4de402a80c7014105d615c92c51cca11a4305858d0b46398498e8e6a82e301dc0cb815f00f601740b89309017a1b4436986d50f721eec3d586b90de21c34381817508563a94011807704923a8c984819700f619c41988c45030200441298267245e11c438cd23f1ca911c603b819700f6008c1988181000603dc338886b188e4c5c02e918523e601b417685f302aa054c9a0442b82ea3a940ba8e4502ea01dc0cb807b00ba05c4984815f004619c4215817924363b42215c1751cc105e604280bd0da21ee438c91e1231e0bb40f68bf504be098c163417580ee065c03d805d02e24c2405e86d50f561c0c36987bb0e1a1bc436887b90d72057c011817502f210ac1988e3d260a3aca215c62f0c6e16cc011807b0ce23114623886d030205fc621801101f606442fc82531bae4ba4131826700ae36bc209c0ef014105e631781710c6e16cc011867102f2104c71e4179804601dc0b88175032e01ec02e9309017a1b5c3cd87810daa1eac3ad81791caa38cc2158d930a5e393a215c0d908ca2c6c1ca8e4882f3008c0b7807702e205d431786370b66065c03d805d261202f436a87ab0e064c5c0bc842b1d36031431786370b66008c33891f7004601dc0ba807b00ba02f436987bb0ed21b443dc86b902be19c445192e91dd244ac39d8edd1dda0e541fe8470885719c4736924d0b2e310c1a68d2a82f3008c03b817102ea18bc31b85b3032e01ec02e9309017a1b4c3dd876902be033406c846708ca10ac130817904b910ae73683510b2e4c1a0bac62f0c6e16cc3388e4d23ee3b920b8c077032e05bc03d8171117610ac97987950ed605d471e476b80f6017405e86d30f761c3437880771176057c0118671066221b40c0817f00220644129826304ce0994986876a8f2b01dc0cb807b02de10ac9798171117605d4726442b80ee065c0b888bb26ae39820cbc1af1c424e8a0b8c171032e05bc979815f004601ec02e8671017a1b4c3dd86f10e1a10ac71e833110da06040bf80110322094c131826704ca1dae6ca92171c1d10ae36a87ab0e0611a402e927e832f01dc01186711d863aaa0b8c02300f60174338842b08d24d649ad8e5d035e02f40cb86d307c60fa43dd8e5f0de21da489581710c0e4d240628471881e109c246442b82be01dc7268e651d560a8c04282b504c209740d7817983da098c238415f82de008c0af817904af095c73c43bb8c9648b212bc8491c6e4ec4742417982be0d0403b816f1cfe17ac23491f882bf05bc73c816f1ce206bc03d805d02be3a1415380bd0daa1eac3ad86d30f761da403b8e7f00464c5c3388179258a396470a912d06a105e67428e7f0f2a119c6c9415f82de01dc73f846926f205bc73881af00f601749b980bd0da61eec3788e7902de39c40d780771cfe008c03d93591cb24b1c1dd818102fe0fa407b80fb01fe064473a8dbd1bc2057c02b84bd026901de03b844f08a6115c768925b08ae114c2288ed12756008c3388ea51d8a4d84761936a80ef05e403b842b04ad11c603d805d017a1b543d58703004645ac11882ed17e910ae3078ed084af05bc03b8e7882f3) (q (ReplayFast.packedGroup 6 0x21c2108425268a4e4a1c6c47100464c5c338838d0e1e021c2128e030066063a387c38d02be4c24238802303164c5c69488bb05523b449958e6f1cc6377c0d986d98ce2020c98b818f021203dc73780230316017403f845d0bb638cc6dc8ddf02ae0bc40a286e70f361b5c05e80df237a365a1c6c4710ce24c5c8c1862f02be18dc2d9930908e2008c98b805d0ce205bc36c8087084a00cc1c6839b0e5a38047058e09243a0fa4230868707b622d43ad87ab0daa02f406f88a30d1e364236cc62f02be11c431c870f0db218bc31b85b300464c5c7038e0b1bee382434d80f50d0e165c04282a91166036a387c15f23a6008c0b7930908e24c5c02e863b0c5e039c5e18e6f11760c741548b1b00fa1c3c05e4bc381ce474c0118e0b1bee38142cb8076917719c445d469b80464cb2238c4710d360364069815f258a20147378671019a4c5c0c780310c7618bc9378bc3062d310e03e91de9787036489d48058046062c98b8e071c164c8c402469b804611c457d80d9019a062c98b86710d36322c701818f0062098473085db1d8a4c8c7644afb81b20334011818b262e19c423391f108d6381c76a818f0bb600c41308e648d3718bc23880d900464c5c31c869b26462bea34dc02302de057c98480d9019a062c98b86710c7618bc34d8e6f031e0c7401880f70212098469580df1636310c2ed91bd1b492c6e31786370b66399c5e18b1a8d37113c06c80cd0046062c7058df71c0a201403f92d104c236440f680df1c4511c622780d3019a057c011931700ba19c4073869b08e205bc6ca92c525da34a4737818f006203dc0848e611bd2372403e8157017a49bc36a82ed1b393656011869b08e205bc0af93091b2911c606c80cd0046062c8d1846b265611c26cac0e7089e0364066931700ba19c46948e6f031e00c407b810904c239847228de91b9201f41788157239534ae227802303160174695807d017a1b543d586e51b26176c7248deb188a372a6c9c05d1bea375c6228e549a57113c06c80cd00ba0d447198ddf00fe0bc405e91e3248934a60118e028d37036406980cd02be008c0c593170ce21a6c737818f0062042413092ed0bfe09042c68d2908d6311c1f680e7089e0364066805d00ee0d446f58dcb00fa00f40ab911c9a53057c978869a8bff03640668671262e063c0188261021203dc7378023031618ec317831d25e211ac2ff8c47836637d46f587198bb6377a2ffd2ed01ce113c011818b00ba17fc5e1807d017a1b543d586e50e3201742cb8df51bae3116178923c8bff18bc31b85b301ce113c06c80cd00ba01dc76e8e4906a237ac6e581f500fa17fa621d1bd1b5d17fe17881570bfe300a5e1ce6d0b2e38ca58dce6d1c66377c34382f118051a6e073844f0046062c02e8e0b054e1a6c96291cf100a11ac0b780bd0daa1eac3ad93648d37008c70582a707da039c227818b1bee165c34d880508d61d5a34dc02300ba4b4434d8d908eaf008c7058df70b2e18bc31b85b3054e039c227805d02de382434388b50d5b02f436a87ab0eb64c2a0afc023262e19c41578dd91146057c6ff8eab0106063c01288a5004646246ff867101064c5c0c781091b86055c93a805d089e11b47538ea5072a1ab20afc2af0c0e3764011862f0c7211bc3ab815f15f71b647034757804611bc0b7844f01a603346ec88a3055e4c5c02e867108e2380c03e829f1cde063c05e8de901ee042436a8dc90f56055c37281450eae0bc4722415f804611bc236862f0c72057c70286d99cde13320afc6d9258a008c237816f089e034c0668dd911460abc98b805d0ce2057c737818f006203dc08482410b1a149403b875d053e1e6c6ef8db90dce4cda0afc6d9258a008c237816f089e376445182af1bf20a7c0af46d9804611bc0b7846d089e03346ec88a3055e4c5c3388afb1c920d4470282a300fa1b6257dc02308de05bc22780cd055e4c5c3388afb031e00c41308b1b053e2cde1518e3296370e5403f83ed1bb2228c02e91a095f7008c237816f089e376445182af1bee0a8c0af48bb8106063c01288a581e2036a451c023262e037c0738da9237a381a423d3371b9d1d5e011931700ba19c47018e6f031e37a401880f7021237240ab814505da49ba36cce6f031e37ac07b8354881b008c6fc8e6f1bbe19c40419317031e04246dc8157007a062c02e846d06a211c420686ad87da4bd403745fda34a1ae212bc023262e19c46ff8e5d0106095a238c023262e19c470182571cc10d4601193170ce238147318257a37e063a0b7c1b3036e37c47378e0882bf149c03bc05d00fe1ab42924023a62e008c03b80dd01ca039c0af816f26a639fc040825702e30aec2349199108d05be8cf815f82e24c5c011807701ca037c073815f02de19c41a88d9f1d661a3c8e88ea6883738f475986710c6e18bc2d98ea50b2e34a21a8c67100463b0c0b8c02300ee0394073815f0ce205c49c78e711d0a4e747404171804601dc06f80e702be19c47209381083605c4962939d1ccd05c603b80df2446039c9c0815f1c82008c0af86370c5e16cc90c93a082df19c431b862f1cfe3aac772936d0662396c6228c471dbe176c2fc8ed5188611ac75e85b282bf057c23492cf00ee039498b86710046039c0b88ec31ce1057e03b80e701be039401186711cfe3aac761936c80ef008c03b835100ee) (ReplayFast.packedGroup 6 0x37f212bc1470c7618bc12b84711cde22d495c92df06e20c62238c0e5028e008c94f4257828e095c14984711cde4892238c147262e0a4c1ae80231bee0a5c9428dfa84af095c0a38023031611c42f880b088e3095c227925b028d095e12b8147080e0acc238807d00fe398a238c0230316057c0a38257080e0acc15d85ff0162017405e86d10f721ae423885db0d463922203ce6f244a051a12bc15f028e0d040118dfb1c0a37dc12b844f08ba47e212bc0231c0a01fc0a3931700ba02f492886d50d3637e43d582bb0e06487c1b0415f828e008c98b863b0c5e0ab41ae836106e24a3c18c414780464c5c02e867102be101c6ff8e712312020c737818f116a00c401980f70212051c753842501b2113c236846508d6095c13093271d663ab403e81b5108e02f20a3c023080e46246ff867101064c5c0c781091b86055c07b80250062057c45a818b00fe051c71e92c51cba20142ed8eb305721b8436c81b526fe3ab236cc05d0db202f2370c4591d491b6602e86d50f561b949928144828f01fc0118407231237fc3388083262e063c0848dc302ae46740c8815f116a49d48f586bb0f761b1c0a381b51d5a38848de8d9f085a023a0a3c15f080e008c8c48dff0ce2020c98b818f0212370c0ab88b523d61ae43dc86e101ee01740a3440782be008c20386d9258a20143ab87190ce2021c01193170c5e18e437f870f1c051bfe3388087262e18bc31c876b0dfe1d6a423c05d0daa1eac372860f108e37ba3adc02300ba1d6a3b5c02300ba39bc3adcdfb239e382c0728461017a1b543d5875b0ed64a64989476b8046382c6fd846523b11d5e23693788db3101c01186d90e3305bc23588ba8db3057c9b98671080e021c01193170db239e47018e4501ca39bc0c7810916351b660af84070ce2021c98b862f0c721b64387ce6f0dff063c019842508d6133236cd3730842008c02e8e0b1bf637dc90e846101ca1b64989839b1c020fa49d486ab001a08ca36cc02308ca11ac3ab8e068843008c98b805d08da4d84989803307361cb47008dfb1c0637dc6fc804107d2039403886b90f721bfc93f44078046062c21086d9258a1a6c7378c47080e3b1421086d9258a1a6c3388083262e063c08480f702be22d473792ed00ba01fc38791d301791c3e011818b258a1c6402e86d50f561b9438785db11451c3e36a87ab0dca017457d46d9880e10840af80230ce234a473786d9036605bc6f08df5225e476a36cc15f0842101c9848d290ce2020c98b818f021222d47378bc308424c240af84071a5239bc31d862f063a1b64387845b08ba11443b58ee48e1f49dc03f867101064c5c0c7810901ee22d4737805d017a1b4436a87b90f561ae43728d930e1e22cc9398ddd1b6e055c03648b380fe017405e86d50f561c0c36887b90d8a098c011818b22d617b45fa918f046e102400281ef05e202446ed82771b1d1c3e02e8de11b7a311471b46d98db23b42203c42102be008c0c58407258a1a6c73788b5188e4bb434d867101064c5c0c7810901ee39bc8e9802303160174387807f017a1b543d586e50e3222cc2ed8afba66e375a459c05d11474cdc6dc47198e3237d2387c05d1cc637ac6e5807d02ae465a2ffce7b1cb2176c74244078842057c0119309080e1c3c0b788bb0bfe2bea387c15f08424c24203867101064c5c0c7810901ee00c473788b50e1e460c210815f26124bc4203470f81b209846954407a3a6008c3388e0b1bf638146fb8407250e05ba203c07f004637ec07284068dcf1a1c56b442188424de421088bb02be10844518d29010639bc98b88b50ce2063c0848607056a03dc9b9805d164e22cc7198ddd1b6e392403e8157028e1b8437387b90f361ae436b870f017922ce2108601084219c498b8b2702be228c69480831cde22d40c781090c0e0ad407b937300ba163445991f300fa07d4383935f0f061b04374870f1bd60bc40a5470f8ce21144897870e964f057c21088a31a52020c7379317116a19c40c781090c0e0ad49b9805d164e38cc9398ddd1b6e393c03e815724be470a593c15f0842228c69480831cde4c5c45a8671031e042430382b526e622cc3008c8b164d2c6e6f48b1b1b91322e0fa807d00ba16349af91f308b61c1c6f88dd10f060bc40ab8e18916736e458d8dde914710849bc8421114639bc45d815f116a19c40419317031e04249b98607056a22cc5e1ce49164f37ac6e58b1b85e2055c59348bb80464c5c338918302dd22d698b91bd26a522ce1ca845900fe4dcc3388083262e063c08480f71cde017405e86d10da61b543dc87bb0f561ae434e86e50e0611c44598ddd266e36da459c67101064c5c0c7810901ee39bc02e81f5002e00f46d982f1230911c63388083262e063c0848e6f1b72377c2388e32914710840118e0526f2057c0118dfb262e19c48c180231bee181c15a8df903ea116403f829901ca01740b792ea900b4bcc9888e588e1f228c7268def1b9e11c60ab91ea8843057c23792f1004611bc0b784691146113c02e8dfb1c0a381c701829900fe4e6a1c6c3952341057e011818b262e0174338815f071a37fc8c48eb30106063c93a80330212370c0ab842100fa0a842ed8ea7084a3a94227846508d6228c7558ead07da06d488e4421871a095c1548e5c871b057c98b86710cea11c41c692c5055622ec402869b08e6))))) (q (q (q (ReplayFast.packedGroup 6 0x28e04080a28143020405040a78102029a2c1c6470b05162e323858a8b0f191c2c345898c8e162225fc649097d19be322866e8313020c0c441878106061a0c6c08303191dfe04292ae8ee3008c6c0476d804635fa3b5c0231aed1da60118d728eb7008c6b1472b8046357a38cc0231ab11c5e0118d548e1f008c6a8470d80463612383c2bb24d11c0e2f286848dff01940dd816102a5056e0dd806502b6451237ac43f09191bc639386ef8f4a1c5a372c0e523d51b86220854e8db30e1c34285e504491b5e0758081014602840f086d70bd20cec14446d781d6020405180a103c607842f4828322611b562f482888da7479c38646d18d2a0cec88f46c7837e150c0f146a38a6e129428646a1a5521bd234dc0f3091914a63a0877086a3109405a82ad04a70dc4953835c831f1ee437740bd80f203841358045011902d60c780b5004635ec6b7807f037246740cd8191237a39bc01186711ad235649198d511aaa0a6402f81b300860d4404686c70f761b4c12980bd1afe116c8978d8086a3008c131826724ee35920c7c35100ce02d473780830ce218ec31781b9031e00c4937831707064ad2293c0ed05a50d4605a80830ce206e40c78031255e02d4737863b0c5e0c740118d6f037246f40b6818b1cde0d44212c0231ad90d461c1886b004619d46b18d7b1ab2359417884090bb60d446c48dd908910d461a88bbe816b103405a81708837019c0dd830302a502d634d83310a4e02d49628671083629a4011937f0a51106e0118d690ce23624212841a8d3702d496280ba8a4f02d407882ab0a4e0b4a2ffc1bb01b5149e01183831ad911fe0fe822688e302f436b879b0f0214aa215c085224902d605a840d8046356a05ac0b502e105e615a860a816b02d40bc8671081a44bc210815e86a30d441a38be0884310842034425a25e108601191dc8837008c6b285291cb63602206c17902be008c2948d810d0e19c455f417f810a19dc33a91a904b905e60bc817f056a49520bcc6750cee02d40bf8085056a097413081ff052203ac0139373035e01ec21580db08d211bc8fd8407056a008c6b18529239a149c0bc417f804635ec0bf80bb0ce244bc011852906621e52203c0231ad10d6e36b80bc82ff02d40bf425388a248ea0bfd373035e01ec0118d631afe35946b4806101d2114419881f5017a1b4c3dd86f10e1a094c131826704ca35446af808100a22ce40758d55014203ec0c8817a816b008c6b780b5037e05fa1a8c67117722ecc2048bae82e3008c6b7415f8046362205ac0231ab6008c6b7807b035e057c8e991fb016a02141548261004e097413192d1258605fc0b8825781ea092e23380da82ff057c31786370b66008c3388d631b1235dc294876d1b01057e0118d5b004635bc03d815f1bb202d404282a904ba098c96892c3049247ec9ba817082eb005c35086c882e3008c6bd80231ac635fc6af8d510546011421680e302df482c04840b58c6e18bc05a815f265a06bc7538e3d1cba3acc2ed85b31d4a106c2cb817718a9057e0af8dff250205ba0afd281274502d605d80b5265a008c31b862f1ac635bc6bd8d890662176c2d993711aed02d696780231ab611bc0118147016a36020a3c0231af502d68fd844f017602d48e7815f0f761b4c3ac877f017a140c8fd844f1bb2008c6bf8d77072a051c295415f889e1da438686f10a06008c9da8d6e828f11fc1ec40bb8046359205ac0b5053e0a7471e40b5966e3972059c2af05a5008e0a3919f0166008c0ba81468167051c0119317258a02d436891bd235e02cc127872b1c2102ce01181470da2212498b80b501060adc033919d06ba0d840ec80db08de0c340598de1036a3a0205ac14700464c5c15b8361061a4b1405991d726fe1a6a011c147262e19c405a8087004639bc0c78033084a03649124023816a021c0af80b3015602dc0a38023262e19c46fb8dfb017637e4159835d06c209841b182ed006a05fc21240bb82be008c6fb80b51c0602cc05c80ab016e051c0c5805d0c6e18bc05d80b10b6648748da8a2923e646bc355868f07da381a05dc14705764da205ac147262e19c405a8083031e00c48bf8671016a020c98b818f003a00c40af81470046062c05d85ff237a46bc12782211c2102ee0a38e6f0576489205ac15f016602ac05b814700464c5c02e8df71bf602d404287a305660984131835d06c207b41ad40b5804638140598147262e1a6c6fc82bb06c20bb405a87070c0e180c3c184690b1a1d7c70385251c0502ce0a380b3017605c436881758eae212205dc0bb028d05c60598087262e19c40b8818f0066109406c840682e302cc0af81470046017431b862f1bee380c6fd8297084202c42d984610b2e4c3c41892508167051c05980bb88e2467c45a40b3828e095c98b82b706c20c341ae92c500ce19c41a880bb0d46020c8ce925903221b4442491bd03b2075406d81710daa02cc14a8db902ea10340ab88e4816702cc011818b1b7a39646cd8e791cfe00f40ab824b07da4afa36acde1052a377a351d26d0d350d460a38257262e0adc1ae806700ba19c43518083233a063c92c80f703b2036c22786d5017a01f403f83508dab051c98b82b706c20bfc176805d0daa1eac37286d92582051236cc147262e0adc1b082ff0046378a368d19f028d1a8e0a38257262e0adc1b082ff0046) (ReplayFast.packedGroup 6 0x105622c839507c24c6c20a469980c207bc34c518b81e20e0c166518988ba0e542cb83e0a30b165c1ef51839c9e3a828bfc2a3036e481a8bec1ef04314586328868aa2b303c48aac1bd01b5451e21c8684a28b03c489fc1bf01b542ce85990c3037a0ab489ac37706ad1efe3df87ac911717042b7887da242198a2b6c5550ad921de43e88770756222a43ec3ad074e21f2892d125065544c630a912d8d661ed2892c1bd09b207a288fc0f301d63eca88ec45307da429e70783de9ddb00ec216808e9dd3140c207417b81f6055c0bd4ee580aa04e276fc6c501193b7695e808c9daf03e407f8f9e9dab1a7435d4ed180be465a765c05917eb15fc113417b835a2fd4379817a9d93016401b4ec58abe196c32146d3852a0b1c36992b2815316242f285e701513b0e14a81f104ca095275ec4610b1e0f6a75dc61b0d113ace26784d707990b5614080ed01490b3e16a80c5059d1d1e8b087469d6309342f790a69d5b0d348be4eab948e17045204ea78aa615aa752c6930d093a8e0848186826f04f400e81369d3717bc3454e938f1e398a747c0ef091d0f562b4878d0f2d0f2e1e5802107a93a1635986189d0303bc0524e7f80a610ec1cd83cc9cf7127c25f4337868e0cda73cc49f1ceb0f0c25f4e71829a39be32e84cc9cdb197418b4e6b87861622733c5310a11399629185089cc717bc2f0449389261992730c55d006d397e159835c9cbb1ebc3324e5b8c8e1c0a72cc131097d39562ae855b006d393e25285089c9b4a741b3426f858609ba724c2db067139160ff825a9c8301fc03e8e369c7b1ec43324e378aaa178a719c2b324f138be030875f23fe08ac903800d046538a604093669c4f00741104e2380a6028a710c7611d420e6c2264e1b80aa089a70cd2210eb138561ca83ef1c230f6c707c5fd00e1092e0df80f304951e9e02f87a7229e052a704c647044d381e02080e507ea01c2700c04107d20f6c2fe806e9bff14cc6fec4a50a0d37ee0e0810f030d37d62f4844a9be3031c06286069bdf06cc17881449bd712946f4c5310a0d378e08481b90336061a6f0c0e3008e10c40484ddf8d7201c26eec0f11b9247ba6edc1bb06ee07a213fcdc91672068c027828104fe079409e86490a9d375e2a686849ba303d41684dcf807e01c26e5c5630c85372659c81a3009e0a0409e86491b71370e96a83d88d4f01f414f86a69b7b152c2444db987120e043424db7a48e08c26c0cd81046936ce07a82d29b5f1ae422a87669b5701940e380da9b5315140f4437d86fa1a126d2c03b07e610c40378d9fa57a023a0aec055020e05740994d9d83760e0c0b081e08bff01942ff4d9b855a4a926cbc2810d0936561bc86849b270cc40d7817a9b230ab40e482569b0b07246c24d8f871e0f62383c1c700ca1c1a6c4c46f1ab50c3e18783090c85361615d913e9b0347f41ef418f831e05f2366c2690d9935fe2ba86429af70b6c1994d77a4f6459c1994d738862023a6b7c2e522ee1d141b24d6da482453435246e181d61b826b4c66d0bad0a0e14282830d090dd61ba832c9acb16342ea4d6386ea1a126afc035079d356e15d86089ab301c440382bc9aab1af40384d51871e0f6a695c1c71a53041c0a9428b835a03fc920428785161a0c1434c8b80a203ac14181a70141315615d835e988f00c41144c458afe0f42366c04503e20234366825497eb4794920439f873e0e743214be180a20a1422180a49787059436b4bbf8d722ee68e29240966f0a5c451c0e1008a09ac4514b2781e6122a58dc70515f745340a546e189221b8424646d7809e068c36b48bb8cba0c7218dc65d06290c4e1898635063522d611b88b3a3fa0f6a388c0ff02950d3e38892e7069d002603f8008914701e48f4416f80f205ba435c061231d211e03091e08f83193c89a47bd80fe492a39dc2970e7501de22c80768d57018c35547bb80fa4aea3dcc0e727211ece03f93208a5f118c29747ab854647d23d3c45b23d91e962298e288f3701e492e4799853a484a3c9c05504411e46338914680e30174038406d80ba01b2039c05d00e501be02e806e82f701ec0bd423180c208c2048c0790121095603e825482fb01ec0be418180f606021eec06307b90f6e03183da811b01e4046441180fe10421ecc06307b10f8603183e087bf018c1ef423580c208d211cc061047108ce0308232846f018411b414b80be052a0a4c05f0291051602f8144881f01fc207408f80f2023a12cc07d04b1105603f84148837058420d46ed8f661bb23c6c7b30f191c563de87148dfb1eac37e47678f724c5234cc7b90d311d363dc87668e971d343a547378e9a1cda394c74d0e511e3e3d287988f0b1e943c847658f4a1d923c0c7a50f1d188e3e086228ef71f043c947418e821e123bcc7410ef11d563a0875489371e6c24d47518f361e0234ec7bb0d391bee3dd87508d531eec37d46238f4e188a24dc77b0935005e35480168d4b1a9400b469d8d3a005a34cc699002d0af603082bc900b019c937479580aa45623c1c0f322791076043841c8153020405440a5810202922c2c6470b0908fe033823e883f021c20f4423810e108a123c067048d090e03382428483019c120424580ce0912130c08504c1096e042825a84bb021412e425f810a097a284c6710a11142e338850a8a1b19c428645078ce2141a0a9c06502a5)) (q (ReplayFast.packedGroup 6 0xfb41f9900a8feb3c641f28f168d3f134c3fa869f09ba00a400c885f1c320f443368815104220ac1d58f688d3f217c3fa8e190cda00a400c84dd07a2402443d851710f105060a181410d3d40261f683f3219538668298826901f1ae48d283d89017386404747f589ba202a32bc65706421fd2405c1550d26217c0128019102a437440783ed07d6202c269813920122082407c80f02aa009400c880b09a604e441081211e31203e0aa806700ca0fdc84c880f209d437632a866e9f330fb41f58f988fcb11f43f250538b9611f440a4d6f85b235ba700c38f1c0140be28b8820a03f3eec1724f7b90160484410485fa3d613747bd885e96372c6c11c5007804a006409c4f7b89a613140aa8025003242847bd900702724002803c0651ede3fde0ab903c9ef7055433691f523ee205242fc4d310bd3d3606780c11e6707a419e81e290bf137442f90a121b9217e26e91eb0caa0194266863d00ce19b42d78f4d02aa033c0608025003207a41b9832102723dec7c58f991e66217a7bdcf7b02ae401c80f901505e2217e2c9885e9ef70194829904d07de2052799c0651e660bc47bd4f4d82aa019c032802500323d34817815702723fda8f5c4e10fca134c8f552198be61a2290bd2090d09484e1b2874b0f8d482600c80270bca48162f48228a3f345dc17351f790161f5c0128019104204e4090901307de40728fac81500ce00a400c8f891f2a3d2c1f385931f02134c41791d507a140260908f20901f0c8440787d70cda009400c815705e2134c09c8373201147ce06880c105a51fc63ec927b0fb51f563f887d4a3df21ac8f6c01507c147ae28b87e0a3ab019c8a9c5590b5d432600c8027044d428606980c109211afe35f875d07da0f64003806ea0af0a5c43546ab8d5608ca7e5c1ef1d630a941194d55890635543bb48f9856e4d4245fc43b0736107245cc0fb032605f2456c50303011c460d68710914303ac0ce80a09133129c1d08642912f0a7411c488f80ae12f41e9488d83423a8a437c1b3029521a620b8dfe90c33934333484d82da1014285477b8ef61c823fcc7f9109a234409089e8909b047409189308ff323e44bf811f171d1f563ea87e102461f623f8c84d0fe204843fc484d823e0474426402d80ce090401680da90bb1ebc3c5856890b31274428c65d0c85213e34a9152908b0eac421c5550ad120fe25284cc907b0ea42e28568901b156440645498cf6152422643d58bde15541ea85dc90230cfc2f4809f05191ffe1d983c1006d1fbe7a2908507d2421a3d0d07f2112176c848478d8f1a1e82045c7ef0116032c0648361019a032c408883d069a20cc30385ef21911fd6349866e8fdb1fb43f7c7ff10de07743fa85150a3e1fba3ffc5170a1e1fbe43491e910d91fb63ff84d90fde1fb406680cb019202144258361117e181c42288b88fff1fb43ff883f115a47a428788a0907f1fb43ff88ad0a2e225a406c5c90b05200e1358fca8fff134c8e787ff111e144444d47ff89a620323fec4790c251fee04380830a151fce14e87668fdf1ff404587ef03ba1fcc0b987ff107d1fbe04391ea8fdb022c3f787ed10861fec3f991ed23d221640b987ff810a020c82b824d10c11fee3f787ed1086200c3fd85150fda200c8f484cf11351fee8f487fb0116021c04280830ffe093482b84fd2141200e3f787ed1086200c06580c9109e147c1b08899069a226406680cb010a181c758484f912a1fbc3f688430a3e200e3ff80cd0196032404283611006181c422c34d1d61210e0ee885d0c9e077419e8081010606a408d885110834a4494647ed8a361fb440691e91082143c3fd4841a3d20204041833d0352046c287884f06464452406c5170a1e473c44647ef901a2104421851f0fdd210e0ee8517108920368f488430a2a143c3f781dd10890c8e3d791772519022e191808b1019408e0909292901b408c40687ef0a3e4754420480d867a20328ead1e90a2a210a406c1dd101a211428b8840a0470e0c81151bf8102006c042802d044e0a3a832c6470bce1a12811c33b1f9b0204042828d050e179c8ea4fc78ad63eee3c0872690af0b6408e82e69027020404181a88117022c409480d8102020c0d4812d06511ff642e87ed8a2e47bc42b41df869a1aba045d1bf06461ff48f3808b03be0ca2045c37f070e0dcc065802d047e1fb440690650115203628d885c8117098c00d802d044202040429023101a191c34285e5103e022c7e38fbb05e23f32832c24d1065417e3d7917724f520364068217105920a62aa856a8ffb032c064808706c202d2191c7fd06460cf40ee91f123d220a44125023a0ca408c178905e9053143c41451f1810200ac00d8083027206a28f7d1e90a1e21623fec4d30ff947a6043808323d147b628f8856a3d737ac42c47fd810e208c28f85110a2e1fec6f587fca3d3127c28651e783aa0ca28f1c01b005a08828f0c03b00d9477616982868b3b167432151db8f1e1cd28ecc28d019602fc1694e1588b238528ebc5590c85475600d802d044d474e2aa85c10ad51ad617b86b50f6d47462488448a39f021c04191c3894a14328dfc02b019246f60b18152a36b032c05f82d0a3570ac41028240a3530aac8c751a380a602928cecaad15360ea454551978cf219cc105c20b041a190a8c8c07d052a4a228c7c1fd04813a06740833f0145) (q (ReplayFast.packedGroup 6 0xfbc02d924f240e055403491ff02020f84008822f23bd3c2e38b83e31e3e42843368427098a3fec296c103070b47cc1bec38506f9131606f803b00ce3fd402d8019004e0a5c83d816f1fde098c2bf82248983034c06092548903034c06084c083f3056478a845f02ce0f8c1f683eb1e4213141e181f90a72450a0fcc52d0afe3c3424081f88a5b01e403f8eef08763c6a0fcc0671e1e07bc0fc80651e1606d402d86db0e8214b443580d301a216342f986091e45131678a83ed02ce0fac790866d09893c560b381591ffe3c54809847d1e320fdc80b8ff90cda01947f381b508aa039c0338ff307c6016c7f5926d240e1af492385d70afe3fb40f792f90462055417682f1064e0dcc8024feb89e63c647fc80651fce06d422a80e700b63fac238501186fe067c0f04feb8182006403c807f00f63ebc8088feb033a10ec0514ff980ce3fcc14b82a31ff240141b891f2a4db034c03c807f1f5e22fc8084f159e2a059a933c24d221d498e032925f8c7a18c4266416782ce3ffe1f18f138a9642820b3cf1302ce4002789cfff07da059c7894fff82ce3ffa92ec6410c6a13328bcc66322f20b9a927c0e5052e1d9c76886b9000601b28ccc0d301a200a49899199016948a60fa886a8adf3eec2b7520d853a48321cbc0d301820e5a90dc1b326ed43de3df872e82cb05940128019034a04ca878c1871e6d1c6e354871aa0f70a5c0f7826b02de02441eb86c9248e08ca80ac0d1004e098c12d90151dea099477c501584ce09ac79d4f1f80520064324864707a10e5e21e848c82b305642a58f1f072e41ec8788f931ee20f940b490151f0543c62a181589eff4d7405d489188a6016c4488f5500fa0a743b386c50bae034c0608029003217942f3857d014a107c7a08f011efe09a4216809091230344013825b0bce175a43fc0250032192409c487790ee21fc1d48890a0f73c7c0ac83971ed640be0b490069e3f05641cb8f1f099e0fa41f983a5205e14fc40090d2a05f009400c88a724913c7e0ac83970a863c7a803c4cf200d406e014801907a217941e64f1f9e3e0fb47ef816782ce405625e90069fbf152c87b4f1fa1e2434c78ac4bd10013c4625e88a782d204e2400c169200d1f4e2f285d68b630f8c2ea44c587c6175a1ccc7af22ee45920acc159104d0e5e0ac8827072e150c80a439782b2209c1cb83ed0a86152c80d4397872e136434f43979e3e05641f180d301820e5c26d839910f613062488f1c8733056478f839709b63c4c1f184d522850e5e26084c50a863c4c1f188ab247e3c7443d845307d60e642d88d650fa60e5c45345b1819e03040748f11070607a21ccc0651e16033c06081b3245a3c521cbcf1303f2019c78780651e16354c38b805b10020bcc79182d70b3907e60338f0f01a2030415182971e2a4b4c78841f783f207dc31142f3a40e47fc1f0801307320e5c8ef82f30b6120062cb82a5240e47fc1f0801307320e5c8ef82f305de16c633086230f59056629c847d0b62056491f8f1c82b314e40ac478987ce3e020acc5b108fa0562376c51b1001056629e87890dda05640b387d68b3315642c245958c123e5a0a0c5d70baa15642c4410381a203042eb85e705a1040614b805b25924a2482b869d045616642ca8101020608c431181410f5a19843f4481b8a0a1ada2d8c47d07c6493c2d8881b1fbe0fa434f9229205d3f760b480cf0182019c84a922303c60e0c7ee502f82d2034c06880cf0182019c24890952276488c0f18fdd834642e41b18191166e3f727efc16901a6034406780c100ce124484b913b2446078c0d190bb06c6064459b8fde903716c41f1869f249e05a42788649205e11f490d802710360fa483d8e1b0f260cb42be833b070e1a1283dc0d30182124483d481b8b620f8c34f924f245211f406980c124ba16c41f1869f249e05a4914881aa4bb124483c481b81a603040128019004e1e4c09984910a3248bc40d525985464dda817c5b1249e11f41f1902f24b20fd434f80d3018248a424890eea4b30f8c06980c1092243fa817c47d07c6034c06083e907de40bc24890f8a05f16c492783e30d3e48a22d8c47d07c6034c060902f0b620fbc92ac4912039494e8bb82ea8b6311f41f180d30182494a2d6c5b10c6216b2817c47d07c6034c060902f24a71244809502f88fa0f8c1f490a1201a40bc929869f0bad488e06780c12445494e1e18519103549460b58f4ca49f11f41f180d30182493c2489000a49f11f40b383e30d3e13c425e924da1424922925d24b07ea0fa486a524ba1960fbc8675249a1a249161f490cca47f0f8c8504c458052006462250c98afe432213ec57f04fa089282ed0e70f56417291ec57b0d0948ee42e8666a46b1f2c3b34e75893a39d28eac65923a948ce3258688a45f17a404f844ca45b0dcc0f4522982d212f4278522382d607a28bdc34722f5487e1ca840ea43b033c01286b6a437034c06786710a6e1dc28fbd2270f5d47d626a832c86470c8c33351eb842e15ba3e8c07900fe1f4477e843b1ed9437676884d50f91414e8048f6a9e6b11f442d47dd8d624a3234fc69f1c221f7270ccf6b07d63dca708c0cf018205540f4487b9e420fac78c485f802a0014708482b80ca3cd41f58f2e8fbb217c41584e109ba1f7243cc3f320851a7e270869f10be13743f287dc905713843f247f58fea) (ReplayFast.packedGroup 6 0x3ef47808d93033a03ec81046fd80ca019c0ab902b02d600f4060805b00f209ac4518191023a1b1c8be904d0dfa11548bf48a383de0a5c4518dd706c61b24923823105da0c9a6c9c06500ce40ac14b83e30ed63c7c789904b02d6016c780819d1b2640848dd807b035e11d41ad4f01819e030400c81e103c602840518443109d364e032806720560a5c3b580d301a2016c0138191033a408403d81af1b2605f481884f3117e096c824826304f611448b5836310fd36be032806720561dac864902503de0a5c336816b1e3e033c060802900320dcc6d781e105da064411887012442375c7de887f0af6377622183ce9baf09ac0464daf86e60c9a5dfc16b0fad1b960b5889100ce375c0ab80f90f9237741b992230a8636bc1fb9097217643f437281b5177d36be0ab806700b6426487f90bd22020a5c07386e5036a36ba6eecdd700ce377484c90ff217a43b414b80e72435377603383f7212e42ec875829701ca486a6ebc06520960fdc82748798f2601a47ff816b10f235960ab87d696730b0c1b4487980ca21e482548a7914e0fcc1fa90fe914f43bc1fb90f291230e0c8f9487f819e03040b5922303c215340d3868490f70fd475a4877895e0492400c47d104d1e4e03487931ed51fd6060801904ee02823edc07d03ea1a723c9c0651e5e03e41f187930fb642847c447dba446019479783731eee06cc0338f4907063d8414b82f10fb603a423a91df0f5601e479b819d1e051e4e0b5854b00ca3cbc2a18f8b036a1e4c3ed81dd06591f6e0b580671e92019479780cf0182009436381e103c63e2c1c183730a963d847bb8f8901d211543d590f08fb3010c0c981248f273e242a18f8b08aa15340338f491aea1dac1f180d1019e030402d80290032009c33684e5096e406c1e68685084e0dfc0f08191034e0cfc781825b00f2010c071808f1eae1b5e3f986c48b2b160c0b2c63d097d01a61f180d301820594248806882b313c4081c49d097d01a6081806902b23dac7b483e51edd0566034810302b212de0fc8f7d1f120fc47c641f98b623e141f28f9482b305642918065020601a425b816902ca0f8c3369143097607e22bec3e51e95126678383e51e01125e7af83e51ec5059e03c805b052e038480a916a82cb040c034815901a2033c032805b004e059c3c9849709321dac7be8f2f1e3205ac2a58165036a3e2436b84551e06011c071843122763d8414b816f04c6099c12d8f568933125c1f180cf00ca12642ca8f171e5a05a40da854b02ca16c47c086d709b23e1478080e3112201147a0857d0bad16562a5838f07ca126422f849701a60344067805b096e1df40b481b502ca1b5c783913b1ec61f6496a83e10b1a165c2ca47d980f20a5c07086da8daf377459c827b0dad1e4e08180691ed63da41f2854b1edd1e2603386590b5d1df60328f2d0e2f0f9479845b187d61e22262c3e310ed12de3fa8f1c8933148c03292ee892f009400c8649114e354a240d12d0c25059e08180671e8a40bc78741038206152c91f810382060fd41f9816702b2148c1f190d12026120487f416582ca375a240c66d02d201940128019027212ec2ea83858cb2133213cc26b0121040e0b3802300d205641f180652196402c75a9043036a3ffc87780e708aa0fdc879866d070a05942a6868504f2019c8498103216e0a5c2408d65046509e60339093004e07d40f790a920ee09e43c9448180ce424c14b805b248e08ac903919100f242a47ed827b16710e16877845501ce05a4033909300ca410c06780c103d2078c1b9819b20b908be3da866682cf059c117815507da0fa403484990a96059e117815502ce0fb41f4802300d20f8c1c2848110fe033c06090a11fba41e40b281e9070e485a1c2c3e3249908be1f783ed07d2056403483e301a6030411783852492124422f84db092d0e161f1806907d20fb41c2816909b6120224cd00720191206850900c870b05641f1806907d20fb41f7822f08be034c06084970922403403483e907da0fbc06980c107c6056422f822f092e124487c852309020e1224bc1b50a72136426787e90fc2199c3d7877d096e126424b84c1a48214ac3a086ea8903019432c84cd09762002117c06520723f94823866d02d21fa433387af22ee1f6494687da82cf0fb41f4806907c6034c060822f02ce05a426d848b249108be06980c1091a40320b3c1590a4608bc1f683e900d20f8c0328167219a19b480384f10976133432c83858cda16c20b3c0d30182059a117c3ef07da0fa403483e301a60304925900f21f205a40b3d007091501a61f180d3018200a400c8f1500d20f3425e8167070a0fb41f7822f20390e161f1802900320f3425e80d3018221ec78e822f9d66122a0b3c3e30052006403483cd09aa00641f1802900d2059c33683cd09720564291806503f3133432e832880d3059c01280191e223c540fc822f00d20e141f7854b203901a60fc822f00d20e162a58f1c80d3059c33681591e2a07e41178385036a117c1f18f1f00ce120426084c5087e10ec7fa8ffb203201fc1ca8068898b152c7d944c187c63c7c22f8427070a06d433684810a9613147fd44818e2e14b21c2c0650a963fa2117c1f90e2e056478a845f02ce0f8c78f806700ca12041f784c10cda42847f48ff5036a3c2c7d9843b088640641ca83851ff601fc034c29701ca)))) (q (q (ReplayFast.packedGroup 6 0x21fc19f819f1dee3bec19390151de603a414b82ed0f9a104a024c5430a9a00041f1806b07d60fb478f809100d200a400c83cd079e139420e8f09219204040248ef4883b466406080191e0202940ee85e710fd04061f1802900320f3425c83cf0002466403583eb08a60fb478f809100ce43242bd841d0d0a141c34e837f243a21fc7798f051dee3bd477d807b035a0e540f780e90201050e035809100d20004021857d0dae133c1f18f1f00520064013919924463d3437083830d0a1f9437a83cf084e17a436c8d6901c60fac1f6806700b63d3c7b281431e851bd607183eb07da019c02d857b0b023d3c7c88f651e8610b40a146d787c61b7c36b802901a64c4c00080911e3e3d34372c6850dc30e1c91146df81a600a421c841e8daf01a403580010122133c2be441d8052034c9898f1f019e030400c83cf083a15ec28490110d091a761be832c828707bc14b827920f61b240a18db68afb038c021808907da0f8c78f80f901a600a400c83cd203615f4989869d0dae19b401480d32626109c06780c10a9a150c8a3837f03c206440cf808f064e1b2417691e50e22052c0da8f388daf0f8c78f83ed203600a406980890afa4c4c00c83cd0d3a109c071807907d6114c06880cf0182019c02d80271e9e15342a191471f320dfc0da81e103220cfc047825b0d8a1fcc7ad469d87c613c43358f4d0d0915f61f18473005200641e6901b089109f626a83cc831314140c441eb8c5618942664175a5661c4c8c841679f2e0f947c3414580ce15f47a3409182d60006034800100d60f8c03280911e560fb47898ff6812301a40008157012201ac1f18f6907ca3c4c7b74091828a000403481571ad60554212806b07c6033c0608f131ede114c70c80911c2207842a685431ee206d40b384270fa205d4342901b0af613942eb41758322019c7a280d100b6009c0d3833f1dfa096c071808f0dae3d4a0b3c02900323aca048c067000201a40ab8f4507c63c4c7b781eb1e7e07bc70c8145005200640b38175079e15ec048416786c60004034815707c610940aa8d6b1e263dbc0f5806b08a6019c7a2854303ba3dc478081b51dfa09f46dc81671eb909f6267901a82eb00040348157084e1f4407c815500d6033c060805b03c60644048844308723bf47b680e3011e0e540ba41eb800201a40ab83e31c3231140f584cf1c2107ae00c83e30052000403481571c3215fc1e78027240a000403481571ad610940488019004e213c114409180ce000403481571e8a35ac0aa842500ca3d340488684828b019c000806902ae3d146b58155084a0f8c06780c100ca010c02580491dfa3da479f8c8b0dc22f843428f6f0a9a07a4048c37b06263d9c1788f34800301ac03483e300ca006401381451e5603e47ff8f6f07ca114c70c8f690dea06d43fa8f5d0002010c0248efd04fa3cfa000c1eb084e00040a283e300d2019479580f91ffe3dbc035845307ca3da437a81b50fea3d743ec86e30dbe488470c80671e8a35ac21280d10182016c372901b188a3cfc0f7869d072a3db421d8db91dfa038c97080908dcb019479580f9019e030425781250322133c26a81e283d705141f1806900ca3cac07c8fff1ede01ac22983e51ed21bd40da87f51eba1f6437186df1c3235ac21280cf018200a400c83cd079e12bc2bd857f1b723cfc0248125032207ac27381e080031f6437186df028a01ac7ff8f6f07ca3da403480651e5603e41f1807900021f4477e84270dc91fd60328f2b00ce3d140148019052e03a476890dd0fa2109c1e646f5828a01ac7ff8f6f07d6019c0328f710a8611f434f88ab0fea216c18983410de91fd634f88ab00ca3cac0338f4505e21bd23ecc14500d63ffc7b783eb00d2019479580f900ce3d146f787931ee2150c23e869f11561bd687b88ae8dc3034c06086f4828b051407280df00d60fb41f4842507c61f6485a90b10dc23f423ecc3e301a603049a5806b07da051406f8fd71d2a109406880c105a60b441c483811b2d0516034803d00da01ac1f783ed00d200f41f180d301a20304033806500b6009c35d9221028a492c847903f21be152c07c848b084e10cc21f90db1fb20e5404887db04c6096c85241458d7605147ff87f500d201ac1f68065207a03e41f186df244200f40678029004a006443b83cd0dca12bc7eb81250fb206444004877819e0094213843b1fae023c0c881931003061c82c47f580d201ac1f68065207a03e4033908b0d761b7c35c803d07c6016c014801921b201fc1ca86990fb641cc8518c450afe12bc1e7812503221fd490484488f9f03e49204793836a49020a2c06b07da0fa4866854b00d60fa41f6923f219901ae1f180d301821e4c035814520121f3a0a2c79300d60f8c06980c1028a43541fb87cfa69643420a2c06900ca01ac81d879302ae0f8c00c80271e26434407381450d724be45fa9070828b01ac3c9806900ca40ec0ab80f907c63c4c86880e71002150c86981b508aa1f3c1a091c5028a0bb48598067210e016c14b92348f9f019481d8067210e016c18990c305460bc43e791ca900301ac1f18f131002434237ec4f702f91b9606080290032028c1e6819110ed1b8678f80d301820064370843f1d0101ae1f188791e3e01a43c98891007a1dac032816b1e261b9433690c9177e055c035904b206640946d790410dfa) (q (ReplayFast.packedGroup 6 0x48446a4b3782a61332587d2530f5d2bee2548642952712a40a78e6e922717e435748f9829e22c62548118915f1d1c1b448ad8042089a455c6250d09228e0908912912f009c068826091271914752489181aa07a243fce4922ce49ea43cc5ed1a2d1efe3df866490ef17bc2e080ce90bb17bc357485b80b211321ccc39922292166726911490a70f1c423c21f0b1120d62f99160905f0f1c226482b8242048c467480185520b4a3fbd1a705211fd600087f68fe710042d647f18b66173a3f5c0e71aa91fa63298eac8d4f06bc35347e788da460a024c5b900911afe07386be8fcb01848bf47e381ce44723d3c1b50f4d01de0738076896711cc25947e181e2376a13cc04504f11f6e03087da8b630fbc2d847df836222b23ecc64910b11f5e23091848fab038c6b947d3855a45623e8c0e31b491eee14f87ba8f6711643d9452f836e14ba0c4c1c50311071e0e388f88f9b16dc753479b869245a20e4c1c918a91e460788d9c8deb037c3cd41c380461e420c6c07b00fe3814701807d1bf24b146fb93611c1618dc31786f481a719c40c680332336035c75081c3016900a60688065005219c40698ea100ce489405a47c9a15e42ac1f48f588f131d8420f849f0efb0e6c25f47658b2e14aa3a0c07b00fa392238cc46f056a036a37ac5970b6620c2372c11b05d51b863d886628dbf07f411f46d98556091236bc031003a089a355c1fd04851a7e42f82348d1b18fc2d746038c3244b4333460181ca14aa2bec373224915ee1c783dc8a5b11b40bc452b90be1aaa272c1c90a6d13160fa88968983144428f851d13ad0dfe2e1837e896f170c2de85c71a7d12ce1f688a68933126466985ed19ad12662f985ef199d125e32d85590b5110e654b84138b762a4a1d5cb79195a048c4e6439795220dfe2e38ace85e70eb41d58a8885df16dc2e185c119a10a1666585bb198d01b601d806c83f3127c28441f7838a3a8a0cfc0e308ae05ba0b3c643073e05162b08036819f192c587868880db037c76e806c8183251c4ad82171291024632c85a880d7180406c860280d30aac120405b83c6213c0f040498c9a154c42e86628033165c758400180ca012438c800100d60f8c06780c100ce00a400c8069028a02446ab8f2702d63c4c370922303c6016c7988363070606444158f2921923c943428b370af63774778409180ca1c641f180d3018200a400c83e907da0fbc04881670916016c82883cf0dc248f20b3c3e301a6030424883e307d2059c04880650e32016c22186e482cf0f8c06980c109220f8c1f4809107de0fb40328719019e0304033805b205a41447df816b2192488c0f1866d0a5a409c1b18191166e40d20a2c00100d24942048c0651e3e379a034c06909b61f5c2678f7a80b701943be83e907da4112024c06b0092016c1f483ed0122150c7ef81b502890246000806b00b60fa41f683ef00923ffc87c866d00d2024408d83e302b1051629c806900b6055c035809101f2117c3c984cf0dd61f843a0819e80b701240488069000201ac0fb83970a9601a40358001012201240fb839700ca150c0f5806b009201a4000809103ee0e5c2a1805b1f060f947c9405b80d201ac0008091009207dc20983970a9a12dc07c84cf03f246640a2805b0cba1f540ee9300828b117c0da81450d0a1a741bf849710fe0a5c24c832700f20384921405b80d6117c0da806903ee01240a2800101220e5c26781f901a244ec24b8297050a126403c80e1087201ac0248145036a01a407c845f000202440fb839723be0bbc2a192630b6207e4033805b02ce16cc2cb82f3116110e606980d10c0d0a1625b83e30182006405285e704f60a1426285cd1f023d547a0858d01d201f40804413872e12dc0fc9199082510760ce80a288270f8c3e9854d0d0a11341bf887e83f30f8c3368f1303f10e5e08d83e302b20f8c33684d30d3e07e4291847324c61e2427241f780920244000806b00d20f8c0fb8413072e13c2209c11b02050e5e1f1866d214207e20fbc09103ee13643f441f78122012403480f900d6133c3f081f707ca114c28885390fc614c47c181b5098107de04880490b8e199c3da87650f5e45dc3d68069099e1f843e480f900d6019c02d83f9071e012c1d384b307561f7c3f385e50fd6192c0fb8f4b0a7e0e5a0fbd11703ee1a948a687931bde1a321cbd26308261622024c09100d2359400083970cda16d402483a507f21d943da866710690e5e02483e3012200040358069083a055c21c839707c6019c7898f4b0b2620ba1cbc15707c614ac07c858d0dae15f41cb86df1f1e11641ca84cf00ce3d2c911837307c23de43ae81b305e22bea36bc54d0dc115f61f18f1f02ae14ac8cc8685099e3d32295c02900320f448ea84e580ce10e427285931e263d2a272c8930242214a21ccf131f29107604887d6882708443f8419f8a2214aa0a1d1750d1104060f79056809301ac1f5845307da0f8c04880010286012478f80c1005200648cc92231e9a1b8408083cf0d0a15ec2f380a51e1104061b9838323323c7c0338685088610e42f28ef71e123bec77f8f050cda1734074829703660bc403f858d108d01260a1806b07d60fb41f18f1f012200048cc854d009204047848f010886077443f41019e3e19b486481010af6175a080c66d2332114c06780c100ce1a1434e837f03c2) (ReplayFast.packedGroup 6 0x28d2879c3471759293601e806e902b205497f8a4c86bb0314061835ca1e335341268c5ca1df0fac1fb8f6aa1db197457d50dd85be4372264c4c90986190a86ec2e1006d20561a4834d14c100060008814a033192c80c41438c96050a86cc32d0849434e0df8fd6982b30541a68bc6a197145c28c8ce0a193197425482e10c8542f604f84489ce339c427849178686245a85ac2e3073d42ce02b8138a16330341a68bc0a15f0d241a38bbaa157054473750a3a4f62982086c10b021a190a850c0c701ae07a284cc1bd06b90e8e25383a29a2f49ec1a38d16a08b417c3974835868e20d2821c4ad0a11399e0c284ad1ccd35be1a18d6e9e33135c2ea4f0d9e1a3c623cec5ef0f390bae10b82ea8adf15bc1724f2da08a3cb41f69042907b155441e507b849210142f150798b862dea839c5550bb933a6288851d19d141c6156835e973314445cc4f59842e3d6282ec21720b31e5c30f822ea0af196c2d54c558f163152827c1d70af91cfe07d873e9b3b40546ce504d8a322e1a824c6590c8605162af8144876b0ed425f47bf8c961efa117c22f0ad5411e14c80e922d5407e28b8aa88adb407c2b650418bde177a81dc405238534be253855f1c311a262f78689232a177a688cd2f0a2e3442369c0e90da540e631f8090845f1e041175033a066199a0bac29502e939763278e5ca06b1984819d121105140c62888d1ea05f2a7c2898ab69fff17bc7ff4d5785b2355a816c217145d40ae28b8b92988f01546234ebb9d76177a813c5550bbd340628b850f1a01409610b9021a03e20a280dc3670e8f1d1c1735019a236199280bc0f303d2035c2474a7d858629f280ac46b0ec13e1e25386428dc317bc7c344f589ea1b82809c405074a1112808c8bb201f014c0d4500d8bde3552805c2c30c29401e1e08586a00b343c28e8cf29fff17b469a46898bde194c3444ffb8f6244523c2c46b083d166e3da87850b353fe62ac8586917706a407580a4829b053445d4ff78bde184a785c01f006a0f3266ecf0b19ba14642878cda9e07191c7814cab993614646554ff58a22145c5f7482f8bca026c417468b8ca61a2a7f7c5e50042026c1e38e049fd73fbc7f54ff385b2193c17a4fef8a2e14446924feb9fd634327f6c081010e02fc06691d09fd7143c6824e858cc23a143da409581e60252601c64b0c9e19346014fe988f611f45b84fe78aae17b42ef4fe588f6184a7efc5c7146d3f762e38b769fb717bc0674fd9817e03240f44d9d8ec236742664fd7835203ac0f44fc78a32143c5ec4e059c0a112a7dfc2a904b53ef61d180369f330e6c20f4f978c964a4a7c9c5ef24653e3e2f785c7019d3e062e386668c4312543108f809f17484c3454f87a2621cba67fc5f30b76184a27ac5bf0e5e1eb488b84f50ca1333e2f28cce890312043974cdd99fe144c66e4f83823639d27c0d173097d3dee5f7851317b53dc68a482209edb17bc2ee861b0d153d9610b85c11eb3192c7ac4f539ea6146c28c89de9ec30e6c2114f5f8b82171c6644f5d8c96193c6024f598e5e448c3d7861f244d2c3e58786669eaf3d5c28c850f19d13d5e691851319dd3d5628d850f13e93d4e677852113fd3d3e10b8a249e9b04743584f438cb615843214f379e6e349428a8a009e6f143c28d89f69a4f18f43198f36972b349c4be85151729349e287851b12f533ae693850f0a3233aa7a0c2d925252fc65fb850f17e1349e67985131a4d3cfe79f8c6d0a26321279fc50f0a3231aa79cc9b70a1e26e279bc23b0b653cd602b83ce8dc316fc3708ef09e63324c795c51b13810bae7e382ea9e532e7c793c51b130133c616c879693c333c44f08519140133c6290851b19e13c967918c6d0a4226e2791c5190a3626ca790c52112b13c7e78f8cf30a42280a78fc5190a36278a5c0cf1f170214844be4f1f8a32146c4bb497f970614844bf4f1d893e3c6e02c8055097d3c66683851319c13c5e5f1850f17c9279e78b850f0a2a279a78bccff0a36279243ec87d10853c5615f83689e273bc48ca86509e23085c50d4f0f8a3e144428b89f09e1b144428e8cea8ca317e432886889cbb0b643d48e5c9e17144428e851719c53c2607580a091fb047c47e4f078c4a18a42d44f058a2e2642730c58b0b0a0f1c730492f823a24ba781c65d23ad3c0606a81e0919304844644eff842e3a9675291149dfb171442245b98c9a16e277bc2171de70b641724ef18aae17e42ee4eb188da036a455c8ab0b6527567588ef113aa14644f34ef18a36148466e4eb18a3a145c28f89d89d5b01440514ea7857e0a22358c3490d610e861d085628b7316e43314ea585b247da740c5591c3319643214e1188ca1242705c17313993816750846508991df6043803702661df2701c0d706bd37e60198ea09bef17042e18cd49bcf0f1472c4ddd8e66376e3258e3c9baf0cec4494db7868621626d7c34910b136960a0858a9b3b035c0a94d97806200cc13080d91d41364e0b68e489ae700cc01081389acb0ef49174d5782420b9a6aac65306921a2a69fc6590b65345e8b38d7a9a2b0d1c39791631af50eee1dd928c99a711b415a8cd299af0e841cd8582841b08340ff858499a7098401a8ea0999f0ef44064cc781e612423cbd1f70ccd1ac635891648dc3192c37087969917464c62ac79f0c253116328921897eb17cc68a4bbf8246))) (q (ReplayFast.packedGroup 6 0x21b4433840910e522268e788839136222428788829137144c28c889a9047208c41c450b8ce2033406480870106142a411c4d310454cde04080850cf619f41474823810e020c8e188230a222092894c5e922514cd60ab8ffc8e8f0b6c3a348a78b6a0fbc4534fed844e0a1a79ec6470bce213a77dc5e51fda3be61de91d49deb3be479e8ef504ca3bea79ec26704d23cf2346c6350d1922a67d085671f592276454850f11393d462c683e09e7712f41e84ef99df23cec1358f50a65f0f4c2014e618bca3982996c03500660b8a995c5e50b0505961e181651cd5225e1478291112e368a61bcc37134a145c4d04c378a36147c61b5329806612ac947c50d251e141a993cc790a3626d2992c9ed0a2e28024f4c51b0a2e27a261acc350a2a14444d04c359346147c61a4c41a64a310428d89a2a64b145428789a487ab113422483a5080a0f5279ccf390a36145464248478bce0f244235323851e03b405153218aba0874735531f868e492c85c531d875a210a98ccd8326223b8298ad2bd0de94c461f68ecca61f0644405530d81ce039473e414981f2052211ac1ef04694c1e2fe83de9e9f3d3c560461f8c3e0b92982c6470c8a173a981c6470c8a175a97fc5fd24c54bee21b80ef08ca123297cc1ef25ef0a5c11952f58bfa01ca979c43b07a54bc621f8e229017038c931842d10154bbe0d987cea437039c90d4e4d8c9e3932976c5c119594bae4f6812113014ba6323864515950ce616d824d06714b8e847903f05e2431a919c1b9274d3a9e1a1910f06ca092475351f7857e48ca876c64922510c8e08d83229abf14340fb8506860f190c2d98207060d2e9600f8d5e860f0adc183823e96bf179c2c24ae5a1da00da335c46f23ed0dd633583748e372b945af824d17490866072829503e200fc13282c70e36086270dc1fd1c354b7e32492dd8ce21a1296bd123073602d2967c34d05ba0cca92dc46f24b54b1e2908278a58317942c54237854608da45ac593054622d23b2c4610ec94afe1c180b2a577037c03852b9856a0982941d10f06864a0a565cacb159e16dc56a52b5959e291c10b8a2c959717042dd8aca860b389c0994245848a09041828206a55f00ec04652a981fe05f2953d2fb058d1036069840ca5470e5422c83daa53f00ec037529b88ca3e6294cc4050a0d4a460c39287803a4a1a19ac2dd06694a3e0e281868453016401b83b904514a1e01983cea16b00d401990b4a2d701f414a826522d54a1610282b1047d4a060dd8fd690d7003c00a886aa4ff0e6c3c242f980be018417c527d85720912114c059045149e62af85aea08f17cc2dd81de8f1b184c3c68568869f11540db904683f70cbc0fd834f256548ce2aa87810f1e48cc2b54c8b9916177293bc05920853a3e21b8e8ea4eb165c2c890d48c030a5c30052738372061a937c05d267520260428081050e2022936c0850562036a931c459072a0f620c4c10f03110dbe1bd836f0d0949560da814aa497492c3a2525181ca01c2927c2db1f2d493623081ef1165492e398928aa493048c8b2524382da49c287cc3e921f148fe28b8826a47b18fc3188318a46b0b6c3114ddfa2ee0b6c31086228d3300fc34c8dde9dab3b540385233a04e08441248288a44f179c0b28588a44b0ad490ec20b04c11afe22986be9e1f027c6fa49e79e1e279a429c5e910a539ae2f28e6a84f3038413c51918bce46428fec597231247f411b48b38b2e22cc00c521b87e6010403748af915e4a3290cc2cb0592036a90bc05722b604d2909c1232519482607992689c9b39343315205823a4a4a8fbc2af22891d1e3a390b8a3af0a4414782c904c13e2e1a38f8aa3ab0204043844aa3a3020c043850ca397053c18c50eda1ba43b28ccc6411cd918ce3198635023145ce2ad83b90b0531de8b98c6b0a3a31da1e6c58b0b0a156c1e651958b4e190a47fc34711fd37fe283850d1bfe071406d4cab9956145c28e8c9e9fb3196c2d744a3893e128c35b4813902604b47ec51918aba08742c2420d841a0982448c0c5112146160dc86b6a307061409381a8a3030b8435b517fa39e447401b4c07980e32627c3c65d1f0d45f628c8a38866f093419b426d849a09b28bac5311c9d45ce288851318d11dee3bd85de849f101c127870e97530b6c5d451618a3a28e28a5c26506c9432e1dc84a1097d427684e8c410a2630aa84ec50f0a3230a2831c2651af52bee32c8afa86bb06f41ae81e8900742744019062a00b432c8025043810e452a7bfc67120852ea61a3833496c7101c05a8f7f0e552c1e532851d14cd2ba65828517160d178e28c8c6888ef29ac531847714c9155e5b18ba717522ba42ab824d0bc5053618a814d0659410e86e86a290a3061482146a3894a2142285c6a30a151e8e1268332849f1e8c127826701751f5602387d4a2b3070408781529c4f00c4713514b873600da8a3c4230ab60e6c2c45143856609827bfc7a31efd44b62ed8254a24b00d401886710d6e460406b9123a62602d2280c7310f52140419a473f853e1cfa878c2b704811cfe198873ea17743c45a24c0798ba0d0c60350b9868e0d9a7b1cf6321720fa485d511d895a061488e91218f0a143288ec5070a12107c0c2914aa237060c28451018b2e2b5235ac64b0d6a45c287ec03f0fc5345e1268d16a15f196c86e8642982b42bc60a50a3a146) (q (ReplayFast.packedGroup 6 0x181c008cfaf00223ecc0f88fa30fbe15f47d2844f00c2043c7cf807b038e1c1c7dc846f08da3ed47d881b126b20e32383c1f5089e043c7cf81c70032165c384922925aa06c43d28fb5072a11ac7d840118fbe15f47d2844f018e00447d581f11f46043c7cf81c700561c1c2338faf1f723ed42cb81b124511f7e0088fab040a462c7d98eef01ca3e9c1bb88a88f4b1e94777452f898e3ed2008c10f1f3e03dc018852f23de46ec008846f08da1f7c7da44fd83021164128c4f31d423ec2008d1ef2376043c7cf81af01ee00cc018922509fa3ec413082511f4a13cc00844fd821e3e7c0d791ef237603dc01882611f4a0cc427e8180a44b043c7cf8033022647bc8dd80f700623ed491287df9f621f7c1988750a44b142475051ef8a5e043c7cf81af00f6071c0f88fa300c247041ad844f0e0a00c4302858d241a1d428e0c0250056081406e918b01b611a47d9452f821e3e7c0f88fa3004a00ac1028fb9238203748c580db1f66119c2328faf1f6a3ec4281852e8ea309847d2452fa3121d4429751c19f72043c7cf81af03e23e8c030807b038e4dcc8a7d20723fe3ebc2cb91ee83e34d5c0f843619b1636342d28fb908c2163403d86590c86167c7db83ef122e480a188c031048107c6018823e838f4df41498031047e4df40e38fb9054e3b5a0e3d37d052603dc01881f108d211bc2368fb31f5e3ed47d881c7048e0bb49ac83111f3a49548a79262862300c49be8293038e091c6c68d8b02260c441868fab244a4d8a0e3c1f10b1a11b47d8846f1f6a3ebc9be829301ee00c410282611f4a0a7c7d58361038e0bb48cac7a71f3907c69be8293004a00ac018820501b609847d2829f1f5609040f891c08b4b16948ca537d9f460a747d282930afb00c41304301836e15f41808faa9a4f0b7c6938f42a6c70a7c7d241619f5606dc7da80f11f5606cc7ce81af1f3e043c1028161070607a429886b69b030aa46c05269855e49a26cdc709236e4b5435c83db000e01ca454c163246d1ab635681b71f564d8c6cd441b88363ea2356c3ed2316118403182a100fa1d9c35c88a90d5a165c7d191a91b9e3e82356c07d05421184031918b0d5922a6031918b0db64b5445451378b1a0f7a896d1ab04823e940f68bbf854244b236cc58d226e3e8c15586d905a60b4419d8bbf0bce173c1908fa8a26f16342cb8fb908de44da9bdc22b0989462e0738eee840b08147d74dd180823eb2102c2051ba122d61f28d8e840b22d47d98453040a3e8c0dc81bd1dde3e7c7d580e70f5522d645a8eee9ba306ec7ce48b5916a3edc06b80c326e936061388dd0916b08147d1918b03763e740de8fab1f5e0bc42c983ef116a00546c052bf886612328c5c1bf1f6a117c7d7513981ca3bba102c1bb04093b5e9a88faa840b081489c8fb8840b3e7406a8205047e0bb47778fa9037206fc0de8f9f1dae3ed47d5918b24a908160fe82051f4a030c0dc81bd1f3e3eac7d48331257e4de67d28fa11f4e0a1c1328a18a3171b8c375920f25aa4de40f681fd040a3e847d287bb04c609948c58fa6a6f309042c685a31f5e3edc22f83ef07bd4dde28d894ca5874b0c7d247518ea21d7289ccfa922723edc06b80c301aa44ec7d3860f1f664dd6200934aa273030c06a860d22723e9a9b9c4611f5d4dc60078fa507c216348d5535385da08fa985c0e724dd2c6e40f8b1b1f564c2c9a98fa496370a641538b1aa6170a541508b1b9f4e3ee407a846927251a7e1f785930d3d22a62c6930a847311441c8841080230cc40c0400d8366017c178800b240e477c92380110471002e005800d16351aa614982ab055a3e8c7d581f505e208e48c6871084373e741868faa83e33bbc0f882111f5e168c7db858d01ba031c01f83ef00e2385435d8fb126e21aa47d38265043622a4308839b1f6610cc20f537181ea3ecc01f858d0fc63eba403c80700e14d9e9b38eeea3833ea48e08fa0a483004c00a9241231a08ca9b7c75d0ebe45341159241002208ca9b6c3ed0a7e3eca9b5c07d053e481a764c39f1d914d9e9ac8fa701d200fc03886b9234a4d9c7dc846d24c63ec29b3c60f1f4d4d9601f935aa6c70dc47d453618c1e3eca9afc3831f514d763088fa6a6b7039c038535987da3bba9abc3031f514d5623083dea6a74a149a8c2ff1f5148a603e9228a69f18347db534981d20a949a3c3ed0ec94a6e219929aa09f10cc7d6481b821e206a48bc57d1f511e468ff83de8afb1bfc0b0810f0f223e7c7d381b1035e3ed47d583730afa072488f87e18c1e3ee23c8d1591f3e06bc7d580f10f22413c3f045a18b2e0e3c23083e08b3b16842ce490991fe245c48f48ff91fe2422603cc15180d4d1688a8c00a687137c19648fd91fa24d26bccd7125e635e223fc64708fd4d0602c83d2a5e7014c323864925e54cfe0aa832ca5e70e6c979533d8c8a0cb46df533b91b2238c09188c08d330e5434c4e539ca616442c98ece9ca7394c2c78e42977f46ac8d4828e9203004c1ec48ff91fe240247ecbbf11fa260a99ccb4f15de085c5fb52838a2e146c4aa51638a6e142c06d4187822a061a879c34921e53e165f68c3f0686320a788ca351e222a0277cc3ed07ca3e1270cc49d1c31226e1619282904717944114825a22a458c88748238786475240fc81f104617042e3882d102e179477c481fa39e2094289881e90db) (ReplayFast.packedGroup 6 0xabc154814b1f723e94374859726f508fe0c08fa300223e740e380f705760ad47d58fa503660bc4621423383023e8c0058fb500d23e7c0088f9d038e03dc2828fb100fe08cc11f8fb905763eac0d98354847f08cc0348f9f00163ed42828fb109e606047d18faf00223e740e38597001a10547d585db05663e92119c0d900163ed40088f9d01ee02ac8c591391f663e9c26582af0552052c7dc8fa50dc63adc12141819dde08fc2c680111f3a017c0c082ab1f4e44e40e382b11f4a01f415b8fab0366481c8ff80691f3e045c08a8faf1b1a362c1ef865907de08ca121c0691f3e3ebc27985050f663ec211fc18105563e9c89c80111f3a0adc7d581b305623e9403e8258830306047d780111f3a03dc0188eef07da0c442c683df0eba453411f82ed10de3b5a119c6430b3e3eda0c0c00b1f6a0094015824b1f65003e012802b040a03748c580db08ce3eca005c03100163e8c00782b726a6002c7d1800f056e00447ce81b5038e03dc0c091df00fa4b147d2418180620602007c00b1f4600c4119800f22723e9c155818183021634120400f9f56090c7d780f700223e7411992550dd64b548f2800b1f4606d40348f9f022a017c0e3803123be4dac0078fa507c20ac42c68e6d048d090e7d780f700223e7411992550dd64b548f2800b1f4606d402f81c70486477c9b59370848701a47cf81171b1a362c89c8fa7055609142c681808467002c7d182ed0022148c0348f9f022e00c41c28242801700447ce800b05e20d5c7d5400b84663e9c7d783611f72165c1c680111f3a06d40e380f70302002c8ef435784663e9c7d783611f72165c1c6820505da0d5a1c6c0111f3a03dc15482ad1f4a3eac17883d724a9094e0068fab04a63ea21b0c2331f4e00447ce81b5038e03dc10282af23820d6c8ef82ed0a5d0d6e018807d0ea109462cb8224846744e40088f9d036a3ebc0e38031044a165c2c98fb91f6e08cc03e92b91f4908ce0088f9d038e06d47d480f71da2477c0aa82ed05e23eac1b99300844b38bc43583e080d300ac1198fa7044a0094102913904a2036c7d7806908a6447a034c0691f5608cc7d38225040a4d3403d80111f3a06b41198fa722720e32034c23300d23e9a119c2331f7200940158205055e4704452825184663ee40088f9d035a01ec7d7805f038e113c23684690db63ec47d992d5072a4d641ec4069844a44e40348fa300223e743d58faf004a00ac1028360844b44e41198fb900d23e8c0088f9d035a3ebc0e380f70066036415d82b51f563e941788331044a13f4383423380d23e8c0088f9d035a3ebc0e3859708c208cc1ad8fa722720944178857d1f550d6e1198faf00d23e8c2cb80111f3a0aa43548fa484673ebc0348fa30b2e00447ce820504660d6c89c81811f4e14be1788fab06af0d5c7d4435b9f5e11840348fa30b2e00447ce81ad00f6017c0e392890db608ac96a852e84a31c447d742339f5e11840348fa30b2e00447ce81ad00f6071c07b82ed23be06067d780111f3a03dc012802b040a03748c580db1f66119c2328fb50f4e3ec2034c031030208cc89c80691f4d08ce0b68181046600c4128870684673ebc008803108c23ee415c8233048d06060188181056e4d4411f4181802205b431980310302462c89c8fb31f4e20141558db305c20e0c18b41818b1a3eac1ad8fb70b4606047d78fb90e231184383c0111f3a01ec0d6838d81ee071c8ef41819f5e3ee423080111f3a06b403d805f038e03dc019803105da0e347d39139047e4a1496486db01b23e948d892d5066206042798ea11f621bce1ca83e086b705b47d78011004a00ac10285b50de60ae41ad8361889e114c88f80da86b700440b685b50de60ae48e08f9d035a01ec02f81c706b645341b087108de718cc81c85a90c7a04621abc37106ad15f615682b31f4e3e9489c9228899700447ce8025005608146c880f51f564e4c1788fa2881301c4002823087af4634262438d85560d86018935284b3071c07b803123be0946176824284670b8445842258de6491c0fa82f1046100467d7801104a23ee415c8fa306c20ad47d281f5038e00741578fa70466164c7db8061021e3e7c15d8fab066244e4088838d00f6044c07b80311b1a362c9bc825903021bdc8dd871306b61eec22f82631f6a08942658d7e84b300441288fb905723e8c1578fa7056a3e941b081f5038e08cc777806122720e340878f9f00f613cc12c86bb2592116422983d71f623ecc928912b1ba10966279801104a23ee415782bb021e0ad47cf8fab1f4a0cc400e82b91f464de41b081f5038e08cc2c98fb71dde03640198031241e1bec3dd825904c6089475085650afe3ec47d6839508120fa402083b086c300441288fb905723e8c030810f1f3e0aec7d582b51f4a0cc41578fa722720e3406c807b038e03dc0198701248e46c427e920684a30944380801106c23e9c1558fa305523e940fa80191f5d09460878f9f00220d847d382ad1f560aa47d2833105563e8c0fa838d01b2071c07b8033241e46c412c81810bb609421b0cfaf0afa3e8c89c8eef1f52043c7cf81110226071c018830306c2090a2bed139098e3ed4231838d00c2043c7cf807b038e453a297d1ed00310e3608781f19f3e06c429740119f5e0e347dc802b004a081400880db03e23e8c0e380dd223e4d643b28eee871b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe5422c807f22723bbc02e920723fe0f8414d913900fe3bbc02e86db0a52152c2f68489084e1042012c45900fe00b47d98067002244e4777806904863ee414d8025240649bc2c6803f231e3e82012ceef0016081410d81b7036a3eac7ce802502a61ae40aa807480d300447778205103e036c2348fb90b1e0a6c3de80691f5100b600882bf005a4d747db402d802200b42d187e0805b3ebc00882050482095c016401180223e9a034c301036a3e72013cfb90bb620ca008c06900223edc6c68d8b1f5e0b3401382431f720584200848d0456071c21384611dde0aa47d28253086a10f47d88fad0bb60fa4208931b07b508ae1ca838f1f6206047d64177891a1b442484161870a00447db8027059a3ebc77781771f6206047d683e91f5e00447db82cd004e05dc7d881811f5a0e3c12181611f7106061fe92be82ef3ebc008802704863ee423082cd00d20e5403b83db0eb2483c16982cf0552098c7d281f5177d058623088b3249a07d47d08d811f4901de1f1934a804f0b347d78069040a3ecc0138fb102c23e940428da327263e8c1ad80651f3a3bbc0bb8077054606020bbc1b3030105867d780691dde3ecc0138fb10a4a1d7c115816102ee3e8c14e84c506c201dc11fc2ed122e3e720bbcfaf00d23bbc7d980271f6214943ac8eb7059a00447db8205047e4e4c7dc80830542176c3d98f9f00ee05dc4394161804e3ec47d78fb302c20e169508fa282c301a477785250eb2483c0fa829d00ee02cc7d48fb902c22efc15692e0804f3ebc7d984531dde0fb48c582cd00d20174013835b1f4a0b4c7d482ad1f5605843c8936a86b708148f98da2804f0b34102808727263e8c7d7806906b63ee415780db004e01947ce875106c3114c777918b00ba3ea41b88fab02c20bc49b5924709890d6e1528eef23164d1a1abd28516520a3a166c0d922763ea2129cd8d1b160df47d4423587da4d6a0c0c3771f55052e97f807080d301a47d1858d1f5e165c0358fb881a317b456d40698b1a00447db82ab235246ac0348fb31b660b4419d828f0bce10042e840698b1a00447db91ab1f4a01ac7dc8faf1dde1ab436c8fb480233bbc40f80690b1a03447d1825323520d5c7d0803f1f5e163c1f78fb900e211b435c80111f61034603485931f5d02b611a8073807e201a034cfa900e601a406892d280d33bbc0338fa31f5e01940348f9d040a3eac15181b30622496422981551f523ecc1c1923680e70b342da80ad0b5a02b41668fb9103e16d4777800b040a4e4c2278faf20720fbc1ad8fb308ca119c58d8fb11f6a0e5400792d50d8606045948fa1007e052c039806902aa054a0c0ceef072a003c3ae92e700fe0fbc15582ed0436480c034830d03024a921adceef07de207c0058d8d1b16462c0a58fa1165207f432d8ec91f5a096402092d50d864d6a056c81f015a3e8c12991a91f420d5c0a58fae86af3bbc005841b00d10d56103824082973bbc1f7803f089e429a056c2cd1f72207c7778205054a02b406d814b1f5e118418840ad854a3bbc22780ad1f5e0c461f7852a815b3bbc0568068859b207c7778205001a0abc7d980db231611b47d78fb10a4a1d7c11582cd1c2a00fc7d091a91f46483496142cd840a207c0068fb31dde11b47d88faf0a4a4b54361875f045647fc03f846f1f6a113c1fb918b055e0b347d185a726b63bbc0058d8d1b16000c020803f1f5a3e8459481fd1d920bb41859194859b3bbc10287e50d3e3eac176913484b3114c1f28d50848f3ebc7d1829700c6462c227860f1f7211b42378fb11f6a01fc1ca93592342002c10281b51f3a3bbc931875f25aa08ac3618075081205541234257857e07f49b38fa0843706d40db821a84a708140789392848f0bb40a94245807e0a6c89c876500e23e8c35c80670e16081414d8ec30eca3e949368fa2848708cc7db423f8572168c016423381e611a49ba41c79f5203d46d9837d0bd20b420c0cfab06c60d4a056d18b1f6608140e388a880d306047ce881f22723e9c8c58fb3040a052c7d783ef015e02ac05680691f6a095c0338fa30b2649049b783da80d306047ce814b1f5e0fbc057823300d20f7c03385931f4508ce1f7875d25aa45343618793000601ca0e3d13926be3e9a0c0d1391f4e462c7d9820502aa4d7c91b414b9dde44e47d382af05560aa47dc8fa31f4a1644906870925aa3ebc1f787d680d3081406e918b1f66207c89c8fa724d23ee406d8faf08ca003c1ca8fb0804b01a47d280251f5d01a622e91ab234a16343798fae804b0adc1ca91a50e1611742ed80251d863e847a8918e804b11741ca91a51f4e3d4415b870b225a098c0788377059900468d29262801f0fbc75e400d81ea49a2005c0331f5e01a47cf800b089e117c22c8fb51f621414750400b804a00ac102800b1f6a00340a58fb908de036c88f8faf03023e8c9ac802b004a052c7dc800b1f6a19ac7d38eef0c0216340088f9d038e017c006800f06b61cf40d98d891f55052e006800b1f6a052c7d380111f3a06047d1800f038e3ebc2cb825282973ebc0c08fa300163ed400680250056092c77793491f6500360c08fa31f5e00447ce81c70466052c11f8fb90b2e00347d582ad05663e9c7d2860f241a3ecc38492d5231216847d8912b1f59052e06c81811f46002c7da8faf00223e7407b80ab231644e47d98fa70996) (ReplayFast.packedGroup 6 0x50c4de4bbf894a0cfc7278dfb1cdd2ca66ee8ba89637256c28f8aac952327ec28f8d088f7f194c1a687bf0cca148c3d78e4f0e62490a3cdc9af0a3e30fa319c6331342048446246338246047448745f98c661e6a151c2a3053e41fa0a1c5f90285245e1a387be92172d745b4917b174124262638dfb1c9d23fe31a862d0c76190490e48bf866a0ccc145918d241922d61a6916886a706dc1a948b387d63be2458c6491c31106620c9328915306fc6d446fd83621bf23e5c0310f95229622c921e847310a411c487387ee4d92437c45311690d8632c836090d706ec454424fa35e093a419c0df253d20c601d92ba904f196493c480f88ca3a3a207c1a3081d201e0e09186900b18bc31b85af00d500a63968029010600cc3e991228fcb03bc97847e1894a37fa3efc33b23ad1f5e15291fc8f97007488e46a38ce21a8a3dec2df1e851eee0758e22883b03ac20e47b380aa45ba3d5c2ab22891e9e13392ae8f4b014c1cd843b079d0d4e153835286db0db46ca42b5856a39123c8d05321a11e36098812b0289186615f84730c311d7e2b285ce8ea307fc95c46df85721b7a39ec55922a64dfc2d4473b847a49aa107c23b041d1c4689886628e171564735404980920e942dc87af1bbe1eb2383c5ef0be6351a382cd4b0bda3532380c5e508320edc22546f988d21242379c70124424b1c05e46f18636054a376c53522351ba62b082608db717bc62a88428a5312f429446d980ae3cea368c0f103d10ba616d82e88d9712f48594355862e0c6415b83548d5b148c0fc46a985ba1ea230fc2170f1645dc30f856a8d4345c434fc5d10f6d19b61a385ad0f7d18ce3e385d18e9642e22d6c5231c9e05b498f45a7a0be45c22d0c20705c5167e2e185c119b115f661e8517189915be20084888a5f04c425e8fbc8a5b047409089b48a570b6c2b743a78b4649f2180c46b06010bce17983a7154114a602b8d7307a114160448267100513f60628f00874f467417983a715210bce179919c814f03ac05344cb8bde409a262c343069a319a0a5c3e9029512de22d8ee8891708d4229880e88bb015402881a883cf02fc06481e6883709347f344158bbe476c199440f81d6028e02780a2881316cc2d785eb0b6a033a1eec46d117d009625b802487af39542c343c5878a12fa1c6c5590b92401a1c2c11d115d0d862af85a886b7431c852833120b50c463258abe86030e6c75042ef8066008409942cd8576279408e8b8a8577047c090897a80cf021c03382b91d610a1623284370ec1095e043846b227d009e0138fd31f8a09947e742538cf61a0c1c54251890e1132123d03d2002055c7b742458b6e154c3c64243893e192c25f83a510f908fe16c9204846f1bc417242318bce1622115d2cf24e20954350817c844b0e942028f0e843709349674205a4e20d340b68e650f7d07c63768826838f4c9428f851b1a190606324868482d717a485e41618c7e18c418a407788aa06dc3b3406985764552032c43b1ec100b647f890906920d34485400788aa038c216850302fa1be48dd85290d96103c003808e804f009c84f826920dd009e135826720d1009617782848023014c821400380223e9c001911f0006183c6f88fb8802303c4001c0031f5d002e02083f326b5000e00580b90005002e005820500d20bb40b0800300d2009c7d58eef002200947d18297005a3ecc03291390a5608140da8fb51f524db40b5922c80d300b47d98eef002244e40128fa3052e019418882431f7214ac1f48fad1f6e47f47d88465030101962cb80768007000c03281c708b2117c7d880691f69071e0168fb3002200947d182972272089412880778b26090c7dc4069805a3ecc2338eef040a471c03483e307d24db4827848a80d300b47d98011004a3e8c14b8eef22721d947dc8243056a164c7d2920d0e1246dc96a86b907ba001c9284003805a3ecc00880251f460a5c77791391f3a3ea4034858d00ee3ee4121881f07de0c4422f8fb50a8a000c7d58d8506e6488a001c2f1046e1c148db914d0d7221bc001925080ef00440128fa3052e44e403b4069802200947d18297227201a47dc807788c20942034c02d1f6600440128fa3052e3bbc12184690b2620c43de873b1f623ed42a2852d1f4a48348db86b91c0e3eb41fd8433091500b600880251f460a5c7779139040a4d2412383ed08a63ee4295858d005a3e9404282b501b601947ce80770f9601a203bc1b3038e3eaa016c0251f463bbc008829708a644e41f6852b0b1a4d247dc8247005a3eac15d8077038e3e746d5808303e1071e0da8d891f6901de0128fa300fa114c77783ed00220a5c89c806980ba1cf2016c0251f4607d403e84531dde0fb400882972272017439e84531dde0fb400880251f460a5c01382310e1246dc35c9251000e370a013c1b3047d0096008802505723ee49b080250022009c1f182b91f7244e4777860d1f6e0ff47d78fad08c20e3c020880f00e1009e01282b91f7200449a78faf004e00b494d8fb0805b00941588fa505723ee42ed802701b20044777802d1f4201dc122402d83fa3b2a013cfa90cda152c0b58158804b019c102802d1f66471c7d88faf005a3ecc0338205004a3ed4233926d01b63e9440f8243004d00960168fb300223bbc0058205004a0f8c1f782431f7201a410d81b502c346f47ce40698536)) (q (ReplayFast.packedGroup 6 0x50c08c833b067e138479c46338b9216622fcc347064d16fe08c81430b7d13860a184e109aa04642dfc33f13cd14d6925836689c30e5c08c833f09c214d4350850f13f116b628c89dc8a6b146c270c14302320cfc27089370a2a233a296c51313b1138619f8143023a256220cc99d023a24321cbc119067e050c62041f783ee260a1c2c51f13250c9e1b3929d0e5d0c4612091ab05560a1a166c9610a3e2aca15dc51113ed071e2e083968287136c0a1417381be47820a1c119067e13642678143038e05cc0f882cd0576233428888ca859b27dc28889ec857730d432586650f5e45dc9468b29122e13dc1664173838e050c26c84cf02320cfc0b982bb062214445ad43118a2a1a845cb42bb97221a845ac417382e604743a38c3482e70aec0c381230c662ca40b9892c8577147c499924f121d071e2678119038e147c28a8d06838f133c08c833f038e07c64bd851112f1071e26c833f099e04644f7851113ee23344d18311057621020a1c4cf09b2046419f833b038e050c26781f0838f0cec19f8327028726dc28889b482330cfc19d84e10232133c0a181c7070a270c4e0899b12e6231c16d852d1f2d0e1626781f1064f147c48c8b67181a320408e924e83e3147c64141c789b604620a1c11909b6133c8ba816d067e050c0e3838503e20c9c47e8b290c6507c608f811d03e22e4a1c2c3850a6a18cc0908b2913dd071e0a1811909b60cfc8ba8dfb038e106429ac99f1305106619f811922ea05b426d81431bf6071c2988419135e21043278bbf133110667cb8b2905b2261432e883e870b23544618b291189071e267917502da071c193851f126a2ca448743278a3e23da0e3c4cf038e07c40fbc51f172507c635089d0838f133c29884a50a3e071c35086b11cde2ec20e3cdeb080a30fc4208385251a186c39387291a361e3c3db85dd0c1a199a0a1c33f09c2046426784db22ea37ec298833b094a36a47378142830f061c975811f023a2e420a1c13706b20c9c60a8ffd0286061e49988d3024623ea0a1cffd1bf640dc0ab8f6682330cec19f84e10232196432e8143038e07c40c381f70a361a844c289a9069221842df84d1133907de0c381f106760cfc27081190cba050c0e387b10f7e146c4c3418783e20cec19f84e1023219740a181c70cb2061c0fb8c8f1822411c5e2418783e20cec19f84e1023219740a181c70cb2061a0fbc95903ee2ed47a684d5122107de3a38195263d07c619d833f09c2046432e8143038e19640f88c4f192a34d45fe834309a233142df8e4c83e30cec19f8d4d06760cfc27081190cba050c0e381f10a3620ac4d741f19a9a146c42c8998838f284c0e38b9f1402324c5fd8f4d1b15071e7938f2b0a3607c42d689ac8287138419d833f0286352c0fb851b038e145c4d0866d136907de28d89fe830f2e745ae9047169d050e19f8aab0a3e256208cc33f0232352c19d833f1b8504660c384e106760cfc0a181191e6107c64d685f9132d04660fb86770d020cfc2708c4d094a142429191c323a2242426a81f113c2106408c8b9f140224ec08e874682330d1c202851b1302283c16d85f920363c4c4cb811b14160f143de877d21ba04620fbc4e1067e071a0a1c33b067e07dc4de853503ee0cec19f81430f63146c4cd41438a6a07dc252818723860cec19f87b1023612fc48484d10736146c79187f5078a1294284852323a21a043df898721ba3dfc0a1811902891ec629a81f706760cfc927851b12e514d60fb864b06760cfc4dc8c1116d20b6c902891b09aa26f20fbc4a5030e1424291833b067e07dc29a890b0f8a36043d88b8d09a23f74397453583ee0cfc350851b12e107de19d833f03ee146c28b866d1b8626820fbc4a5030e14242918917094a061c2848523067e312c61b84d11f1e30720c3c33f02da364429181f71b56061c32584e106760cfc29a851b0a3e14844d2897d182231e416d84d5240a246a4d2c33b1216376c3e2497d8c9612944d88c371856134425f8e75183a0e946c685c510fa312a29ac53512fa26944dc89b1a2f64aac5d445358c96129428c8535136626f426884bf1cea26c41d289bb0b8a21f44df45358a6a267e35089708a6b146432584a50cda30dc4cf84d1097e39d44d883a5134e171443e89aa830f36ac3408677094a0cfc6c88535030e190c2a881f706763c7c6878a030a2e27bc26884bf1cea274c1d28a070b8a48ea687c51b0a3e343c6e1c4d503c936ae19f84e11b56284e509851b1a7536ae19f816d09c20cec6268f31263e3ca26d4ca130a3e3472626cc4d0a3626b26d1c5191591365655a8517159127fe4c089ff13053646252833f1bf613326c6cc49191a2ca46984d8b89aa24ea686c343066927fe28d89710d4225ca497c5c120f120ae1a383431331138619f833b09a6138426c8c37125e360428f89bd0a2e280c4ff882b1a1a4a3439387210f1e445c91c8ba902da470c2028f6c9b03147c28b897c925f24bc6bfc9790a362e32497cd7f12aa146c4974d7f937a35fc3a389ee9aff146c3a38d0e9a1b34344de4d518a36260a6a6c51b1385352e6a589ef0a36343a6a5c51f0a2e280a6a3cab10a3e257a4aec51f12b934361a38c3698ab2524621c51f147530f64c1851b1741274628f8b58937b4c9c28f8517137126c64e989b113a21a844ce416f81c205ba0a1c9c3137e) (q (ReplayFast.packedGroup 6 0xca217ac5ef1fc908ae1158a96853b0d3488b923922d2148c19a816d03f108ae0e3829d0aa60bd417b832705ba10641a690f70a462ef43d78731066a05b40fc917705ba08ac28a819505ce2dd220cc64f13a62df48bc851b023a33142738928864f0bd45ea8b4713120eec5df811d09ce240a17bcccd17a22de41a687c121ee05b43568bcc85eb2eb45ab864f05b245e44e584e708310a760e3855303220a745318327149e2a64115c34d05ba193c5de81df21ee1ebc3d685f70a461cc488b8725259e49c417b82f502da06c407f81f5045513165e48519179d0c9e6668bd116f20d343e090f702da148c0fc81dd196e143c65f429d8aa6064426289b3177a1ebc3d68731222e1c9435483270c9e0b7419a833305ee0bd40b6829d035a03fc0fa86b521ee148c115c1f921ee0cd43278e9b09ee2dd47b2822a8d6b393463346a9898a2eb47268c088b3f084460845538aa630945e98cd9069a194c658859f1976313439b8c368b3f14446584553921a154c2cf8cb31796271c9768b73069a1f040ca83ba8b3f154c4868c4113523204354892f0b76167a354c9cf0aa724340c88553196632b45e592ed16e60d3439787c120b23d941dd81df21ee1ebc0d884f7042603ec2fb85ef0e6208aa2a9c90d1232293c3be85c10aa5167e1a682dd0c96199494986b50f5e1eb409087310e4a22fc7f945538b3e0d34325872f21ee1ebc3d685230e621c9493892cf02da142424a86a90aa615545228eff0f323fca3bec9190b821df248cc90d0b3e2f441a68927203217bc48c492796f20eec4d9812112230754493459f97aa167c5be864f05ba45e409085171252075c662490d98322eb45ab8c271222194c16c851f22f2145c4ce8121183a075c4864c4d8f8e3a6c66a4c37a4e205b428b91751985273e61b8c4d0c961cbc3d69117139e2f2c1a68e9b195d273e640834d0e5e1eb488b864b1d36147c4e74c818a3e2622626ccb31883147c4e94c379832147c4ce499f8bde18523bec77d133e31041a68c371965310632786610f5e1cc419a8c41196632a43f4c4f70fd1310632786610f5a445c61b85111d3632e261bc51119792f367058cb68b3f167c6664bbd8cc61cbc3278bd48efb2f2c2888bcc864f2f545e98327177913163be8bbd0efa1314604477d8efa0d0c8798bd48a6b14d43c24c1b8416097a60ac649224d01262a9864d009130461d2888a977f262428d8bce9397267428d8c1c938b2714290851b193d27164e5851913892e7606380d703c12e5e8c281a896bb2d7451b46198c3248ba5c6cef304222d625bbc3a50c4239725b3d0b5079d2d7610b8a1c96b7327c2898cb496b33c544b84b2985ce2b965bb851916e1284e8198a4493430cfc4d049b3983e332c63089b317a126968ac92809223269461248c991ea2322000c00112211c66000871891fb000447e44ab800212aa487c001121d1ece00087b28f5700043d5478d80021e32297c0010a5d0f5e00083d684af000412b414580020512507c0012091004600080109417000493b400d80020032034c00100d1280e00090ae9403000472a49ff8002458a114c001045127e6000921893cf0004904466b800219aa4eec00122fd1f8600087e093a3000482149c980023dfa4e1c00121b927060008e6082cf00040b347ff80021ffa4dfc00122891f4e00087d2937b0004714424b8002092a4ddc0011b09036e00080da806f000401b49b98002444a47ac123023e23d24dbc51f0a3a27123eec11d0fb926d61b28249057e20424d9c3431c9926c62f48dd6935b144454649a98a3e27324d2c5c1183d26862f4809f051d185635991f70c29267e60c85111835266e1618a1c932f06e40cd81e0900303c440049878476415a4c2c0f5272524d61f4909490430e3c1d740018002134449a88209303170482e4841824221024b9c5ed20150b0616085bb12e525f62f390ec92f30d0c8a5910e92e719342f6871089c30b642704971867e027c2f48290927702ac037493589ae48fa2cdc5530b3524ce2f686129167015c80744b389663e5487c90fe896712cc4598f8c8b2b17941e185948be3045c45d44758be211d430945dd8bba184a496c55d03fa161248dcf4f147d24667af8df71a85071e0e3837f152d245e1328fc08473176c11c4911a22612fa485c38f1215243e7c38ae49217018c230920091fb19c432184ab895a12ac01b42518bd2094247dca2d05862a1247bcdb301b21c1a2efc6630f5e464c38882650bbd2356028822691a7146479048cf82d2233625e813684ab07d414e82548a7f14fc24448cba66a3d9a463c071106200f40014719810a1c62300c3ed0c01231606180d70921230e8338fc304ce41b22eec4290bb9229688a91191aa9221687d90ad0bb643d2430ca250a2e2882238c88508e121668168a48907f148428e89c69057439493a908e8feb289428c8a1e8f7f06ec0a947bd80fa0a54903470781ea1242382c7070e091c8e452931b24c516fe04f85e91c0914d61778788872f05b429a4143867e046608c8143072e3cdc0a18119067e16fa336c3430e4634322dfc4d313cd13863279178872f19b42708397251a1ca43db8f8102320cfc3de85bf0a36134428789c88f7b050c08c833f13ce13444e5851519691ec630e91f88efb43cc613466d867e04640a18b9489c3050c08c833f172a) (ReplayFast.packedGroup 6 0x30fc641926716450e7613e84d1073923ae51c851314790e7613e84ed04fa0e74667855912ba193c11485b503ba19943db874b11d608445af8be50a3a23845b48a3891d73a948b08bd4873b09f447584d1073923ae3cc8b6909da23aa33ec67b0cfa0a224f5c3991d4a046c10884bf0c7a161a4aec95d13d6138c13e49db93b61484527495d96360e742dd895c963709f458d8ccf17592f965108b3914f52c6e2e08b1a97b3134413e49eb84fa13444f54bcd823639ea4f5c27d179a27524ecc50f13b1277e5ec89eb0a3a277a5ecc51f0a42337a5ebc95b0a422a825e6cbcd199e1df25e6c5c113b92efe2f78d40970317f49514493892614f25bacc8d0a2e31ea4e9c63d13a628024f4c9e91d4a2e025b8d267189d2d9658b851916652d6e6278519186527be4f78bdb0a3a2f92572cbf90a2e2fa24f7c5190a2e2f5a4f4c9e90a3614845ed49e395ca27bc28e89e295cb147c2908ce095232efc5f2851b1319234e4698a9f0a36254a4f4c98b0a3226424eec9e91521272e551852112bd13165e69283155509f6262827c8b2b0f0c2ca48a78a261464690473d93960a22262c4c50b8e08a432f85b5045615645af8211183a3f7a2ccc0eb0519160632f822a898b13142678580898b171c32f822915ca16d42c0822b114e277424f86710cbe08ac45384c50ab2192432c88b1265a1f2c17191490b321a0c39e4ae58b02133c5b249dd93ba2d6a39ec65f0456229c57284d5093a196432788a71e82046c25f90110e7a45644d94b658b8e16d42c082290cbe08ac45389c4830317a40c048a78ab2243a2d8c8a70b623df41f88f88961743bc7b783ef21a127ce290851517b1276e4f9851313b5293e28a8ce48b032d942ac85810b6a3f7c2e38c2516bd16062c085c7151516067ef8b650b02171c2da851d149e193c752866504221ebc3db85990e621d2c2f28b0b18be25e460b4a4f8452293a2c0cc1116ca156432385b50b8e30646128b710b0214445ba86710956145c7ee4b71a6562dc2612c211183b08a47528a4e983308a41088fdf1d4a32025b8c51d16e130465b285b50b3217942e382290a3a328c6538bc90bde40641a68c169813297c7528a4897ab28ec7528a52979b147c28b8958979712945074bbf8a3e3c12412c24d10492da632782d920452d9632f81c696af2da428c8b64968f207c2da84bd02560f5a25cc6470af212e2561c51d0a262c62557c3b7265524b68d5892c93fb36046bf49dd8a32143c2e38c9c935b04ac09883d6921b0ee4486490f87864caa2cac5b50bca1654960812b13f9213632386a30aba27722f0c24d067221342f044ab8d2a449a19ac4ab0a0d08a611484cf06691ece2919298873b16ec5574335866a09f426b8228866b08a426b85f70452197c5df839d065a1ecc2f281dd06691ece1148bbf0cbe0e74196869516ae17dc2ac85b50b0601643d98f0b044226b419d88fd8ce241923d9cb570bee16d42ac858300b2196c323881f076e270c4d6890f11f90e762fb85590b6a0e749958ac2873b2d5c2fb85590452191c3d9839d073637a44d6c5c7135a2a2a487c65b168d1ece40f8059138616d42128a030f6608ec4874bbf89b608a25abc5f70b6a3fe42cc86750ab2191c40f8b57071a0ecc4e186b58d6a243a5abcb570bed0cd62e38334975b2eb454d852112a92eb628f851d12a52d5e2f28ac38b8e2a4e545851d15111e662dd8a42845308a413e84d10f3123ae2dd88ea925b090415582888f3308a43bec5bb092f2b0c28b8aae8827031406c848e84fb171c20942298bee125c114865b103e16d48a9823b08061ffc39e8a92845308a42fb827d0b6a15645af821f103e179c8b9849d232200dc0a7865b0e7a39ba13ec5f70b6a196c32f827d0c721cf4738427d8b6a17dc2ac822916be207c10f85e70b06464432390c9006e0edc5ab42298bee156432d8647103e16d45d68e27165a09f424e87990b0201641148a03125a1df23ccc647103e16d42c186750f3109f613e8bbd8cbe13c21b5c36b1ac52eb62fb8559103e16d42c28ff90cea2eb41dc88b105be24325d6c5f70ab216d45d6858484fb135413e85f7175b17945abc5c7195524362ac83c9121909f62fb85b50b3215642c18b57165a016413e4b578bee16d42cc8e27103e17dc2da85590b06166402c83b70cb600dc5a3c92d22a5125e2fb85b5168e125c2da8b47198d125e667848f1be2125a5a3c469092d1be66f886f88b17162c4fec5b522e6191c40f85830c7a18dc3188798849f093c05a49d3825612fa4e7c14f063916b62d689fd0a4233b22d6c51b0b5912e625c864293973ab414649b993861f6218bc63f062d162e40f85b50b16161418cc3c914010c5e3188319062e24b487845a7a2e21edc3a587af0e620d1c2d39063256126de10582889367127426649a983f211ac4c446ed894a1bb24cece7b252207e24c4c49f1abd24be28b89298a3a2a7a493c6490ce2127c321424f86a2093a48cc5191741243632489b91405223e44784029207190418584cc917f050c147483f8512235414647c18a3a2a9a3d9c63d1fb11e663d984be8bef17042fb477d900a261a2fbc65f038e135c2fb8ac08d6b08ec7ec46ad9bce04ac01b46a98a2e13a455645f78cbe071c28b84d11559154e5e78517179510662538a0e866b26dc41f8c9a864f02641e742f789aa)))) (q (q (ReplayFast.packedGroup 6 0x1d2c3d79177171a1eb488b8a7f201a2e4a53fd00d1731277653f8a7904fa005c26d89dc94ff178c53c801704fa193c33187b70e961ebc8bb8b8d14fe135426d8b0492f725ec67849fd810a020414749dd89aa27f460689dc960b2e3c28b8b9a94ff198c3d791930f16229253cc01709b6005c26a847684a30e9412848a58aaa21f44eb88288bc7005c26d801709aa178c45290048bc7005c26a85e30a2e147463645e38bc631e24bdc2111d4d25964b28d012061220e8f4888292f3031413049778cbe17524a7c9770a2625ea3fec5ef0ff9247e2f2814125811b761a6885c831f063c36e4815893e44840fc4017802e296c00b88ed102a005c13e864f0cc21ebc8bb8a4510ae257a40ac91f102a09f432786610f6e1d2c3d7873122ee005c52289479de628ac4bc8a70923f005c48f8a4492670d64744491f902a09f432786610f5e45dc3db874b171a005c6ab893315612056541801784fa005c52f881510b9209652a851714a5005e412801704fa193c33087af1182146c4738c8111b123464a3851b1449209600b827d123e09f400b8825099e234248fc64f0cc21ebc8bb8c7d18a9234632786610f5e45dc6db894d10ae319a412c01704fa193c33087af22ee253a016c5591161005e00b802d114a23c2016c01704fa247c016885c8d5315fc91740178d52229400b827d0c9e19843d79177156a355c52446a984fa1aa45b7885d069a2d52354c01704fa193c33087af22ee355c64190b110b913ee51f8517147511de53f851714f503f64b888011341005e26780fd1882193c13e8661002e03f445287af0e6245dc77991650422046c0b284fb02ca197c195833f244e26941df90a108ed03f6267801704fa193c33087af22ee28d453f91651de6146408d821102ca29e200bc0170d5203f439288d08d5303f413e80170c9e19843d79177184a315200bc27d0c9e19843d69117002e20943544aaf8802175a412c0fd002e1c9613e864f0cc21ebc8bb8aad1aae290217ccb930a3a2e2207ec4cf01f9005e17c80fd04fa193c33087af0e6245dc26788250c9e19843d791930f16210c41487ad0e4a1cc48bb8017184d0be607e8aaf099e0be2557c27d01fa193c33087af0f16210c1d28829042215548c98b051822193c33087af0f162dac2718b1081fb03f40f249d989a2175a07ec65f06562dc463d858109e203f432f827d0bae13c44ec84890efa437c5bb847d155d31ee5b8827d0c9e19843d7873122ee13443cc8825904a276632786610f6e1d2c3d7919322ee2e344ec8a4096e309f45b842f985f231ea5b8c64f0cc21ebc3c58b0523262a044ec8b70990345dc2678c7d118249244714c7d90ae355c4aa4c678a3628fa4a7c8df146a215c4a74825904a319c6ab8a2124ce299a633ca1524ce28ca62fc1651cd6313e098812b1401209646e882511ad11de5938db708ee091a626c1651cd604c40958823140131066db8a32986f48bc4e8816a984f458451d4c2586ce238c42b8954981b193c33087af0f1620a442191930f5a1c943989177002f3bdc1b3801696e32c442688b6b94f6147453c4b1194f220f453b4b0595023c4441446198c3225c257fc51726710d3e1a78612949f337c28c8d0a9267133c6db8daf16b5247623e8b108d4b2dc459944fb96ca499c5ad44f9960a31f420d8c0c893711f449943938a2e31b21b3d1150f5a193c16c8bd885f309f432786610f5e45dc48e8d5716d503f613e864f0cc21edc3a580fd099e160413e82f9149e2bfa17cc34306cd03f613e8b7704fa193c33087b70e9636dc1b482c315c1005e0268e410aaa193c16c91650426397417c839301fa005c3528713093613e427d90731c6e343415092b2955f229469849f387d23dca4baccdf0a26340a47acb4b17ce417457648c991ea23244ba44fd89fa26f24ecd0350aaa21f44ebc211074a30424c5c9f31316144c4c7490393b2275a31ac63512051e9e06f87a6938312844e049878ac2261a454c0f311511f2e01987ca8943156c55743b589420ed260ec6770cea3066148877f051d14be25d852e982f017476a448b87da122a0a5c041029508fe327823e8a0b0afc28240078362001a3b2c3f726210a7e152876483f70a7c0fd4c11934241ec7874be988f244425bbc6670f5e45dc3c5855516ee210a482c905023a264a5f2c51516fd26a6010809d00ae38124c4c989083e035c75189a897c71cbc4cf87b4933b035c4ce4bd98aaa21f42588622979719c48e78bca97ab34e428b8d1a9637344c28b8d30860302d418084cc931b263428f8511131d26365f18515131929665f3851717ed293e32786610f6a1acc412911108fa31224f5c2c3256126ae1a3885c932b3fd478b49659a02342249ec9ab0a3e30ea2fbc9950a3e2fa22f8caed0a3e25922ddc6750c8604342f8439d97d22d2c5768339176109f62dd839d04522964114839d127a09f42fb84e3199e294c28e8a50927b16ec1ce822914b208a41ce8bd90bee09f466789ee873b09f4268839c8d5324f448e900d127d0e761ce85c104fa293c35489ea949f09f427689eb873a170432f8aad1d562da447446a98d522b02498c517158124be1a68e9a91a324c428f88d0914b17bc452439d97b20e723bed17d147d0e7613e877d199e0e743ccc92f1556146454d477d8b6a09f41ce87990efa0efc4f5495d9a36) (ReplayFast.packedGroup 6 0x28ba5edcbc90f312f3e5558511156d2f3628c8a6493d728d450a8a3313d629225e4cb8d178b077400b4205946608145244bc18462313c91349798c9e19648cb8289057e25e46798c2b0dba33ba4bcc6030e2225e423c85ef19811f7e2f3855d140202643ef4bbf963e145c5974bb3877e2e625c6cb8d17592e96290894a973317247fc4b8d899e234a5c5c5e705212626177898896ef14ec3094979998a11e46794173a62a05ca152d0c3218a0fb47b3419f854a067a48ec61320162472051c9ed12f2028a5b8c68503ae1a5a57bcb1718ea33e44b98cfa92d3302c57b9397201513e633387ad222e1ed435987af232625a427c48098ae6202450045878baa161a5b7c69525b920260428808897312e473d42418412280406582409013207c0408808963b021404080bf01964772404c02710110af615e921104a92aa61db891e953b45246e549f393e640ba000ce79000127ce28785191539194632885150a3e2aa2495c2c314311836306826c8f0b43544f990ce81af357c20f878501ae3a8c28447898f124a1c947439f974a0e7c2b149219256248211ac03f04692c662f9900a89f313e463f496990f2402c57c8b1d106a2c8a30cc61308e618624b3c9670a3e145458c4393872631a24b3c9670a2225a2506c517189104d625e8134928325042f78944826b04d4506499d9c22112a3c4cf6124fe26743c44b6b81b2380a588c8790a2e3ffc5888bd490f321e42f78bf48c2b16dc30a487990f2346a4f6d32305110aee15d8d050a2a27b25aacf8521620d1c1a48bb094ff443453f4b4d8a2a146c6714b118be634ca585c5ed177d1396695894f09ca1332582d25f0831190632084cc95ff3d4c4f086e11e3d2bee90e82868faf442484d91050fae43fa465c8cb206d282e3388675016a4b5c5054a918bae2a424c8d10313223e6a52dca5b179116462eb859095db19640a285b29523071c3864a799b3a00cc21148c3897a485a3e4c7c914f20fa41f990ea8f9343a47ba83ed21cd106657d8419006d0c1e32c83070999086677a87c907e60fb485b90a9043241da3e4cef51ec61f2410c88c2950711f423c8a9e94ff329423d8cc2924b14844a84921924211ec4924a799eee0f947bc492b88fa11e44954a5b88f62f3a4e9ca5b1e891c5e79689d30e2e3cba2c9c9b10bad16461f8822a8b1f163c2c8859321ad163e843858f2121296e84383ed2115293e24484b2941b015c1e84935a0c23f24134907e8b6316c449a4a0b889a1d8209ac033004204d24eec0c501aa078a4ebd33103c524d67a58f4707ca3d222d8c5b107e60fb484945b1926a425a001c03d0076000a259c5b10965274e1f983e9209526567c88f5b0bb63e6a4c8c3ed22110fd63b6876907ca1daa1f8c3f513220fdc1f88f6893233dcc1f990ce92af2c2c4c847918f22255c9228f6e93233dcc86f83ed21a925d623c847d17b50aee28f82ba92df17b45064957a0120f947b4494f81b248c2183d25b060d0fd686f8f6f07ea433247ac2c3143d229e50089b8902b0f240988e7a81df208c1e189d2800300040b240a1914e339c2878cec80a31464289852113e1000641183c30bca432c702805100024c8405080c701de3a848ae47b3929e14845f241f183e2147c28a8b8a8ca3255c28889548c331e2c8c98843202641ca2f1c49f102a0e6c286452d8a2a14b22a9cec5028a280a1cec97113420aa490e43459de21ecc328422f830a00da10ac971102248bc0b581ff141621446cb41258bc6049452d4017802e075c2f18125002e13545724125802e136c092418f95da145c577412d932214545f74125831e25d42f1827d0cce1ebc8bb812d024a085428b8344842b2d2c93d8bb0824b178c4ba818f025a2a4413e8017045e265427981910cce1ebc398917702aa049428b8a54824b2bb45e08b4b17620e7410a82db251a093419980fb024908be4ca8a91067e027c77d8701045e087c10e9183006d08be54886670f6e1d2c3da86b312e2186415f83bd0c06154c23e8369178904b613e85e30cce1ebc8bb8017078604b40948211045e2d3c4c88b0f0a2a046c73d8bee845f146c287896f131e04be5e68b0e8253208c0b28e6b025204bc500412d878604b40b28e7b042208bc2878345969e49ec5da422f969a49ec5d9418f93ae178c00b827d09aa296447a855515fe08ba092c125068a063a4ebc9750bc6005c13e84d50cce1ebc8c9878b152229642aa822f13ae210a4bac5e3002e13544f7495d9f8e3dea4a3cce912e9178e2f1895d148a193c13e86630f5e45dc3db874b0e62251c541497b949e14744bd49af810a02048ec495d8bc6291416c895d0c9e005c13e917909aa257c0918ab092bb178c327827d12ba198c3d787b722ee1d2c4d78b8d148926be00b84db0bc626bc00b84d512f6337a4d7c01709aa178c28c851d1a1525ee28b8cee92bb005c0eb85e3002e135463f851719211a960b283c32642087c00045e38bc6136c00b45e3802e13542f18a790c9e09f433187ad222e1ebc398895d201a145c352495d8c9e09f433187ad222e1ebc398900d12b9178e4ee80170bc613542f481430c9e29e413e86630f6e1d2c3d691170f5e1cc453f900d0a3e260c4bd89ae94ff193c33187ad222e403455a49dd94f2178c00b89dd09aa29fc26d81430ce2419432f869694ff193c13e86630f6e)) (q (ReplayFast.packedGroup 6 0x1f0455a434b962e147459140a1802e133c19a8ab5145e2b445538a5f14920eb405083459f7647aa19ac2fb066a3d646134335943e147451042fb9542147455642d3a0ba2e4a12fc7f51eb21df2118ca2f15a2417452440b3958214645504093867a024a050ca2f15a23bdc5244093a3ce0e2a014c33d25b9005e32f80170052028417d80930ab2211c11883b9163a270c01691f50849024e050855905f608c42f386330052005c0a18f0b0cb63064029825f13da0a2404982d3016608f42d942fb85f60d2c05082fb176609f433387af22ee00a400b83350cbe0cb416783448697133c4f943458ab2127432d91e9124e217416b84cf097e122408d879116510cd626a82fb81420d14319838d17320cd400b86830b92196c2ac8fd904762eb48f882fa868b00a432f80a104fa0cd42ac80170c8e0cb41a2834b0f321a8c6f585310c6a34fc6f8846d091a1e44549434b84fa00a405080170c8e15641a2839306961a8a1c9c33517790d2e6f585310736107c31a846d1a7d0d167868c77128e1b841618ac311e90cd626d8798862f274419a40a1814213441a587988583053c1aa40a186960b04014865f0d2e0efc014834b04fa0c5c84e80a11e7e0d1c675431784fa0b041a5801700520e4c3e58883102a280424f86710cce1eb488b87b50d661ebc8c991770fb2081416b82df1cf6046c29782e7080a2d5c2ab8345062d0efe2f3833f0baa178a1c9c65f069600a413e82c10d2e0e4c19f88fd19b90e4e27c86670f6a2c4428e8cab0d6624741c94345877e0d143fe8c63135630821dfca450776304c6118be916010d2e26784d7058200a413e865f0696179c6d285e7077e0cfc8ad84db21660f345cb43bf867e153447e434b89f21474288834b18ee3c3467489ab18510d2e28e86670f5a445c3da86b30f5e464c2528af712d20efc1a2883518e1028e02780a285832eb42688585005209f4215865f0cce1eb488b87b50d6627147928f531e3e2bfc40485ad09360b046228475058a0d2c27a888708e110ae2c2827d0cce1ed435989c51e3e1ff47a94409969a240a1dfcb13185a2e142d38c6e862f2b8c58c8b8485f70ecc32389c30b761ffa014c02909a20bea187c63d189e12fa17dc02909ae1e6217ac41b15b508662f98a10840b0f241dc88a680530bd419e8219002e09f432f82fb0052179c6d283c907720efc8a38205010209cc4e18409029e0c5c187802c862f191c2ea870d06fa0c5a204c7df006e2d7c10785d4840b179c164828f040a175410643bf8bce36941dc83c90c8e19c43e591e9093e1f7c50186028053197c17a82fb043200a400b4371803a04c45cb4029a70e0dc43b0802901da468c0528131020500a699993870c8e0e0c1df8807094646040148f030cba0d521dfd333270e46d419e8647071206a40ec8351026204ac89382d127262804157895d1a7e161a1b8d1b5270e0dc486583831bc6393c1bb87ab08550dc640a89c310990c3e05a837108490c1e032835085f7086415f827d05f625ec370900485f7077417a42058bce0cec14780850ab208c432d8647108e0ee44e192c5124e451c1a8820485eb086415f827d0cbe2bfc2678219057e09f44ef86e113c5086600b83bf0ab2196c5c6833d0432179c144829104623f3404c825f0772270c4938f6105ea10943ec42f5870e0dcc05a897c84bf196c78592c5257216ca10cc017077e0bd42ac86470cbe086412f8da50cea094c24e830f060d097e00b83bf171a0bd40ee888310b908665c68017077e0bd40ee865f0912196c2ac836304fa191c33387af22ee220c42e8da50cea097c10781cd093a22c425f82d705f60bf408d81310832148c20482e716ca2df45e1821890bb0f241dc865b0ab2191c4e189271ec22d8c486825f041d20267a9885d1e3d19064c48e7a8b0b133c5d6442b898e0c4a107c2df041d1066320841884bf097c2158d26877f005c32f82f5077e0cf42c285e705120a4404c808517820ee44e192c50baa2d7c8c886310fbe450c4e740a19eae33ac48980a08b0b25d41df865f002e0bd419e85d5117619ec6d28585062e0f24404812b021e404245dc65f077e0bd419e85d5002e07742f1888312ba22ea4bac3bf0cbe005c17a81dd067a175444188bb12ba0e1c2f1495d8cea0ee41e48577137122ee2c3863d135a12fa301c5d516bd0efe1df88d28bc7191c2c286370d090efe26782f5877e0bd40ea8bbc879b17546d2805307990efe17a89d4862f0c5c2c242f583ba2eb2102c36d06fa0c5200bcb8d05ea005c45d865f040a2bac4ae827d040a197c5c682f5002e0cf445d8aeb0bce27bc2858bc1077e178c5a4866702da1ebc3988e4904920a2415f860312ea296a575c5e70c8e135442789798652109245dc20512f2257413e8205171a0bd44bc89ef102a005c19e8b490cce1ebc8bb8731251a046c45d816d15de14645ee833915d52bbe5fc833915dd2d265d78519176927be5a48519169d25e626782f5840a2f244f74205979227cc1028b8d0f96005c19f88fd266e2f243ef823117b6211c1dc8037077e2d7c24f827d067e23f42f3865f0baa0cfc4bc851915462a9c36e8a64840b2f244f98bdb179209f432786630f5e45dc1028e7b023645943be42058c9e198c3da86b30f5e1cc424f85e302da08145f28a7116b6299417a8a6a97cb49c47248adb049a) (q (ReplayFast.packedGroup 6 0x8442da904490b717cc668484d842202823bdc24d0ef64a3240ec2291eb1206613e86e08d071a0c540421f843e087401b4003800601ba40ac945069a2452404d08b21a24404870475f81d63ab2379c06300fe116490343e588620ec61f286c90ea647fc1c78259076216343af41ef83de1bcc97b480780b2014c60c47ffa58a20fa3fed05914251fd6040808708911f7e5f5851717f518562f686148d5b027c380849f0d4a4c8435647c98d2a396a3e0d1c5234a117c48087928817036420546018c0206a23d5d2e50da11ea6460851f11c51e368508cc68f1301740318f6a8efb11a4304471787864b0237cd08708be4232374c2290d5d1b4e72f92b705191ade8d4828c8d070b0c51344a791ae0b0c46f43a3894e0e8c266846b0a6d0ba68b382e88c83464401b821f13810b0632e89c3058200da319c5e7043e0f246d246198bce157410e85888b33166439e46038ce226c2300c1b90da1158632e85608bef0f0c5e045f185c223e229dccff0a763112094c129002d17ae24f85ea8bc31cbc3d791930e623f6c2f785230bc117ae33886491e3a3dc218cc319061d178e2b9830e8247281c0918ba2856f0adc51745df8be63512091c1231a25177616781c70bae41ba2ddcac70a3625822d8cd190a2e34da2d6cac70a2e2aca2d3d3a7071516865e7850f203d089636d82251915161e4ce84888b0b291410b8a2a89eb13d446b456185c2472a2abc151037e466473742ef85de0ed229ac899084514be09888b3097d14b669d85171a3913e65cf85171721102610589ec80a3014420444f5842e2362252cb330a2e2c8a24dd02b174112362f78a4488eb0214040828c87a31ba49628fd8877f450c962831485eb17bc30c401b803600bc1e891d485e3026c42d42d38316049215bcad705ea29d20c5c5c1031506566fc86b68317030432f8565077e0b4c32481950bd2062c27184a48317199c3d782b7074a1e2c42180c1077e0b4c32481950bd2027c19e8f5d05e206a40b6818b1b7225c4108888a85e3046c8bb8a45251a29c215bc0c105a60efc0ca922f1e1e11942688707092220444b880c5234d065606081dd05a606541d286670f5e1e2c42187ad095e291430f849b165e143c23a419585a6040c06081a3077e077416984d1032a11342258465198d065616980c103ba1274268815b02561fb4324867509ea19643c682b7091a15942c08d3f136617ac37c85230e2e1f242d880cf05e2065227ac0c10cbe075416984d10aca16042e683290f09129654884aa856f196424e8649166a498425282b7091912969308d3e856f0adc1688848891b168432142d381820cf41df81d523e20b4c2f4809f0cbe159419486670f5e12341c482c906ae457c238842509ea44a42e78e9c891b027c2b2881112e2092410886d71dca06a40b6878b0e6220a452292531c92228c61d4471a5fa00349b4816a86cf0ffc200922e85a71294060836303aa0d9c1698471091a1b740c74367948a3d7482e88f3163e210458042d386ce145c1698b2289eb22ac31785b2894b077406043bf8142084482c83be894700d445643bf814208445094367877e2e820cac19516a50306060812484ab133c0f841f78e260952060c5c101820d9c0fb864f09e907de1b381f70182128c252855510fa0e9433187af22ee18843d482d909eb2ff428d8998894b0d9c0608c3c86cf133c0fbc0c1156a128c0fb84a506ce147c52944a58182258a251c0c11a8e29145088c0505b23d7490284d5128507de06081f6893741745a14195a0ba2bd2060c72f032a030419d87b5171a17a44cf419592be065428d8ac4832b29144af80c106762e342f4872f0f5e45dc34a851f0a2a126c8b2819503160604558449b8bee4b7c5f940c181820d8c39787ad222e1ebc325851f0a2a11c423a855510fa0e94246892f0be2377c56f448d8e5e1ebc3c588290aaa1ed4359919315c217bc370904104261b4c309447596022cac579829d163d11c639787af0f163d645228555105210ae32585ef0bbd030639787af0f1615940608829148a41744b5412d825a146c287898e8147028c60c43cd973624e44fd885717ed0efe82e8b32841f1584107438d8a1e14b21a5c46b0a690cd6095852e85f704c45a3424388a61802059c2d905b6292a050c27d014202cc6d18aa68167133c1c680a1816602841318363002e0bec1df82430a320d2a121c72f0f5e45dc19a8a9f14d64a342898ac50236090c55b43bf8e5e1eb488b87b50d662b0428c8cf5069f17bc5bb8f9285f7077417d433592522aaa17dc8d30142098c1b1801705f62eb41a789db066a0d2a1c9c829185d0d3e24f84e313121e24320434b8e5e1eb488b87b50d66192c551881d10323a6c37088770bde0d3a19ac72f0f6a1acc3d791930c96272c12fc55504be21f217dc4e7175902ce0598b89123202cc5c4851d099e2e4a059c0170cbe3aac0598a4514721cbc3d7878b1086464c2aa87b505f31acc12fc5ef0bb902ce00b8b830166077412f40b3802e25fa050c0a101660bec17c822920ba28ba17cc2fb1712246417d80a10166133c17c822920ba0d2a17dc0b3014208a417d83351eb2287c26782291eb2146451243358efa133c17dc0a1002e08a419a40b3802e02cc00b84cf05f5097e28c8b9a814309f405042318b82289a050c0a1002e02cc12f8230871b) (ReplayFast.packedGroup 6 0x312a093c0a9042e0c8493d8ef701632ec428b8bb48153168426280a90f32218410681270a16051c33c86250c5205fc1c1881101624b140c187f116222b2c77541838c5234fa0bfc09f0bd20cf40e6816f10d227e20b7d1ad0715051e2628147015219c43cc88610bd20cf496e838702de18f431f8631073a45241df8389102105be3cc8869098a02a443087990bd2051c19e92dd070e142c05d820d024e197437689f910224b1469f87f11622166a0a3c147015213143cc8861041a049c7f5818b12c9051e05484c50f3221841068127028e2c6c0c5852c828f049c054814703161f7c32985b10afa0d340b7816d24e21cdc0b8c7c71d3505be09387df0a1613143cc8861013e02a419e81d90352046c727816f059220444b88249042215f427c82e9259d05be12b824b02d5051e05484c50f32218410681271a22296413e864b0cc21ebc3988147141a30e20a3c6710bd20d3487b8523259e49c4124816d102214243158db8824f21843cc80a90c061682054c0a90f3103f60d482491b2502a607e85ad01fa02a40a3812702e2049c23b816f098905c610887fc828f1314085812716ea34440a38c491736131416d86670f2e21143db4147898a042c6888b75024e051c0b7c6670b721eda0a3c4c50216145c0938b8f042213140858d1118720b6c3cb412784fa16b208bc971057e22ba08ac343072d02a607e811501522ba42528347022e063c37485ef177d045e1768124822b2c8428b8b3081fb218426285a10f32142c04f80fd02161b5c2518115006e01642f4833f05e203cc2c3845d030613bc0f44115898a1e64085850b01fa128c08a8645003e080c4e48824822b13143cc80fd098a142c08a810b067e128c36b8a6b022e00dc22e816d0cda11da08bc4c5022a084453581ff10220afc23b8d6f147d045628b8a6708ee145c1768b55098a0e5c51d40f597da145c5fe40bb81620abc23840b192e21d44408409b81360f1c22540a995f2145c57e4097878e2722032c8c91246271c08e8b7280c3255451d811d11c5011e4e1831a808b18dc08585e7008a12845af8583077a011c90a843f080e1db4308870c808f19c431b862f0e1a093c2198ea10ed61db423683eb0b5212640af40458216109c2f3826301524b14022821d04e215fc13b91432572113498484730ed647ec3b4840d080e1c3c0af8461008e065c0b7404581524b1408580d3031a19dc338863b0c6e18bc31c84270bce098c2c283b7081a1cac3ad806100ca0a443878351008a10cc66981c30eda057c0d8819e80cb4b143ad8061010a19c42138065012e10fc13980b5028e1db4203845101d20a5c307815f13761dac3b88395096e06c46f240a98c6e214c33b86710216179c058828f01520c1c36a40b18cee18dc317810b0bce15fc8ea931701620a346fa844d1bb2119407a815f0ed6036c4c2840d01760ab43ad85b302e2165c1988c56816315fc338810b084e098c90a81150d1e44bc05a8769081a02ec0a38771245621241c884b701621d6c3b785db03ed045604b810b242a179c2bf91d504c6111408a811723f6103405d84070eda1dac8e6875b02be114c0fa846d00d205c419881af02e904560858114822f1d5c0af4115a42a1082085c20d013e0cfc2f3810b03960454417922f08921fd41db8117035203f410e821f030a06546cb80d9254a204208bc10b0bce045491783b70fea049c11741158216075c77d820d039e074c0e7810b03ae3bec8c886410216073c0bf81cb041a027c19f85e70c8e049c0d48117030a045460c86d30b7e44ac05a85790e0619a4321417f839e076c08581d71df6083404f833f0bce191c3208127035206142df83bd198e23dc06c881102fe2dc20edc20d0216075c77d81cf03a703f404f833f0afe087c8c185be839f042c0e981d7013e179c25083b70561042e08581cf006a00cc010854b186d073e085809f067e179c32381cf090a153c8d99122839f027c2f3844902161fd40e780d90c8e0cfc106840b102205fc2a68702839f076c0e7833f0bce191c71092dd0a8e214410f889685630d9c2c3410b841a4284159809f0c8e042c34b912906ba4c4c50584a106ce1e32085c20d21420acc15884a102150ace0b580f31131042e77d822f041a4284750931302150ac610685cb198e1aa407e422f841a087c07e410b841a027c19f8647030a12b442881a9115206fc0858655245e1b44321857912e1083610682b10afe3c3c917846503ba0d9c6634195832a1c0411742b18562027c4b885f7067e179c32381d51b7218e431786370c7630748928585006242cc0d4420d841a0ac604380bf019a077444c420d8c8e179c1068811059236e41c4838308e218bc31b870d02be19bc2d4888a841b07540ec809f094219040ee8647067e179c124820d01b20acc15891230e0626c41c388991d421ab40c288510352148c2b0815b09263594278449388e610cc2c38583199e15442498ad915ba1a2452e4493980609f424992e314a922660b58f0f077a1242422c2110b731d2c5ac4397872e046c946872122ee48e43a289b51af50e5e04f833f072e06a22cdcacb21c9161632385890cea190a00cc585108a2d7200ac64d0b3616e2002c4610b2e366c00c8015000a4bd41ed488b84fa1c1216ec2db05ba28c2443c65f1552005a441c2111f062c3a42ece6b121e))))) (q (q (q (ReplayFast.packedGroup 6 0x11cc71d8f4513a6039c0ab8ff11b92420430782992122481c30491ff226d0196843845300c6011c23981550186068c0ce8ff120aa3d144e98157007a40a40dd806503d202f40589085071e00f424540bd8362131c84640b186c63d14073807b1c7238ec058836f1b72420c8408299261502c602980c317c2110c83091a305aa09ec052d08122d641fa032c0471e8a039c0ce9055034e421c2298063018638e471d85430a9a423434281b100ca42140298be108860b540528185210209ec35e87bd20fd0196023819d20aa068c7f88f450a8642340d8853902ae40a40dd803d08e6274c07d807b210e0e3c073845324de1fac60b82930852217c4de908908da17d4848405fa10e498c1ef908907ba163a023cfc9017a06e482a8047205202c48428f4502ae3fc425e80ff037a420c03280c9031a017c0718155026e06440e686a7100241fa05ec065008e40a402f8fc901c605540618e391c763d140ab8ff1233e420c05e81e10da2265c0c881a50a86153482a8685211a03fc07a40bd82aa02c4842804720523d140ab8ff1097a015c05e81dd027902f60328389008e40a471c80c302aa3d140ab8ff1233e420c0d9805f1f92038c71d81e30322066c893905501fe02f484680f588aa1a9c83f82a904ea097205ec0e300f2030c84384530d4e41fc154871904ae424484482a724163bb2023cfc903760554023806502a600ac0c680e3210e018c0dd81551a523fc4021915920aa064c0a980f7006202f484181af0d4e41fc15480f4817b06ec0a9802b06ee2dac3e940479f9202c48428065017a041c0c88ff10086038c03c84731e8a017426184c7210e274c84686f910164224043839b0306467c8418047036e0a8c02c8767126a3b7a0c4c4270795060e0c88fc91fe2010c32e8e391c760aa4105818306ee42620c1d083036e03d2083cff10ac20bb40dd8155018607841b1837721061bc493982df20aa064c39f877f20fd031e7a2803b00ae11cc1cd9089210e274c9879156817b02c48428155020d019623989d300ca06447e48f45007642040639061017a4af49ad40c780ca06447e480b1210a3d1401d908101c6016441886bb24421e9c046907f04c64b2a032c155016242147a290811f9211cc308908f210e274c1ff80652052055c7f888c3026a109c2bf80c680cb0ffc0aa80c30376078c0838ff1099e0192083c1070d9502c60938fc908620e9423980b10312467c0c14189831a3d1402e843101c601e40aa8e391c76467c841818904c6378436792210ef21ee429c87ab07120e040ca93a70356065c964419585920e041c482631bc21b14841818d1c7238ec0e689f9032a065e15182750d09065684180e300f2030c3b38077036606bc846902920aa11ac08787e1230906268cf9083031a3d1402e80e300f2030c0c481910faa1b143a682d126660a4c15482af0ece01dc83f9091036606bc84682392052415440d9088831305548cf9083031a3d1402e843101c601e406181950eea1dcc75b82d105260aa4157876700ee41fc84881b3035e423411c902920aa062484441958f7214e44eb4183a106020c042808720aa41fc223833110cd02c67a290811f92060c21886c90dea09e4307826304ce41840589090831b115c22a90910cd642320bfc6c300e1051e8ff8d8e81eb01e412d92b904c6424404682a7241503ae95e8de0818703ac7e490871e8a030c079908b08a603d406e883100761aec36192210ef2023c28d8482818f42048308185257a09e2061c427018603ac7e480f3211610b4844843124fe4212061c17f01e6422c23d80c3018a031c079908b137a3f240789081031a098c135826720c241fc15a8146831b030c06280c7137a3f247a280f50dea1b240c1c6bd106105fe84680eb1f92060c0bf908883073d1401d80f32116115407a87eb01e6422c06384270862060a0c2cf45046a41820c1cf99210905fe7a2803b01e6422c22a80f5085a1faa0b8d081028f183c848412787e63d12082c60f210103d607989d281630ad483f40a9898e40a204dcdd51ba61a1204bc555013e0f542398224800f061426280a9012e06446ca8477068e0b0c1b287450e921d0c38a873123261acc88b817f049a17bc19b8f6d02e209bc75d8617020a001a04bc799012e049c0588229015213ec82e8182812f02c40ca8ccf0ab213142d086470a1602a41318097165a026c20b89c9198e20ba04dc0a904c6131459685590bca191c285809b1391025e2d081950ab2333c2f286470162142c0938589110e025a058c12704fa16840548147032e02c40c685e101e9065e05481270c9e198c3d78731030a086c0cb4147833e049c13e814717aa077c572419f82fe17bc07a8185032f049c24d84c50c9e07544788841156906560938195030a125c8238d94832b209409382290152098c0c284970c9a198c3d787b50f5a464c3599117056e106c29d8ac4831f09340b84127824e13ea0c6cb4f0a2e2d2a093c1270b5a13142d086710c8e0cf434987030f31049e093818282e317bc19984150e6e186c0b8418392622ab2093c4c5067a16843388127112616b2093c5ad0152085c0c282db02fe093409383411aed049e054824d0b42085c0c182bf04a6049c43f872702da1e3c81d8e36830b29ac28b8a6683070b6c0548217046e09b20bfcab10a2e2b120a3cc3b0a2e) (ReplayFast.packedGroup 6 0x176341804b00ae199c3db874b00ba0da4788405d8d06088c167805ba0d64d0c2ee405784fa012e47d8223256a0b3c2ee906b065a13b4167822311f64ad4835832d0bba13a4003404789a2001a021c81f010202148da8027109500ee0a18b8a80271344008c4d7000d003e2f985ef15a5002626c8006800700ec0098191002206ec843800f1fe2030c71c8e3b1e8a00f400183e307de1fbc84781630a9648dc1198f3306c6424400480431f92011c213843d011e131c0d4836f0d8a42348ac90830e720bb41a9404780763d14001908707de423c2a5856e8087152c21f856e8013037c7e4843f0911000e0078ff1007a000c844908700124bd4931403b93a6422c02180032112421c93192d50d86003c7f88009149a3d12009d087000642240078ff10012004c8458f4513a600f4073803a8027152c00881bb0186058c0f14011a052421c0019089001e3fc40048f45007a004402392628023003c7f88f45007a004c81480f900064224843839508b2018c03f800907c6274c1f7908f04664244008908d036a1e4c6b686e30dd607b475b92d508220f843d085fb1da2039406f90811f9209cc7df4013801e3fc481480032112421c22c8009002642147a287ef0096363c023c75d25aa4534361893b0f9d004e81480132116109c1fd8dbc8027109c0019089018610b42148fc9210a014c3dd91a3083a064482a80130087039c7a24013835a003c7f880f9210e000c84480130dc647948d886f302fa0a4c281908d037e26f4237909105360a84840827320fd004e0d6800f1fe200243e74011818644f2001c0c300063f240088465086e152c2474011a1160044842800900261ae402b4013802242148d2886f210d000e0448f4501be3d140089085001e3fc400490870fde000c35c91a5238a363c05c86f90f9e02a2008c01100263f2201dd2ff00dd004621d80530736002475980111cfe135497d80468023421c029843b0186388c8d1839b001e3fc400483e307f60ffc2688f452116423c1e9803d01ce114c8c8806f00221ae407b91a500b6017c81484c710a1004e0438009018601e401d83e307f60ffc8438f450f12422c84780e71066114c35c91a507b20f7c009858f00b611b481484c7211a01942ff403b8076422c23284330d3500ee7a280e30076421c229800f1fe2010c00486bf00de46ec35c86bb234a48841ec801300b640a4263908d00ba41540d881931172023c27984271ec10176843803b01c600240078ff1008601bc22986b9234a0f64009805b20520704263908d00c601e404380c300ba11b406d806580d20a4c03b908280bb421c004800f1fe2010c071806f0d72018c03c909100ba420c153807680bb467c082405b80121afc8a68087001e3fc406192ef0f26420c846825713760ab40b8403b88e6274a007c00f0076136c07a4057a4363d1201dc03b03463f2201dcf450076017484280570322003c004819b20aa0194814854b2116031c4e9805b084e3aca032c009035a01942a2908d05161b8c8d892a909e6140c895908880cb03fc0d680091772422c7a2803b01be1b14776808f2112109c1cd8eb280bb003c0c880091e8a1f4402e405b9066037c6cf400f801e001a023c9212115003e023908b00b6011c84584bd210a049c25780091e8a0104007921a80b712f42179084808f011c2688488808f109c25780091c7612f47a290850082135484387ef10421d54361883300de3f24072827f2101003e84386bb0df62082004c0091f923d14023908b02aa030c00786c700b60f8c1fd90870df242141c783d925aa1b0c418405b81860554023908b0a96003c46281e2801f011c845854b00123f247a2803b01be05540618e3b0322016c3c6849109120364227846508d2109c84390892122023c1ca86c90d8a47fc3a6800f0822423c3d0825d041a164a02dc04721160fec8429087071e100484783e30322152c0048fc91e8a20c40048fc91e8a00ec06f80472116030c35c86bb234a488475e808f2122109c234848e80133d14023908b00ca10dc8448441084e016c0ce905503463fc407d81911c7238ec0ab902910d602f4263836f1b724234841908108b6140c14c80e50011019603280472116122402d81a31fe23d140ab9029008e422c43584c7211a06ec0408401211e01ec00683772122163c3f986e7210501ee023908b00b6068c7f88f45210e0fec842838f0802423c1f181572052131c37c819d20aa02f40dd803d00f603ec040908101ca305c937885f0526279c2c74065808e01762a5908a80b7011c84581550186016c2a581e280b73d1402e804721161f9484281551c7606ac0dc81bf037a06ec82a908d210640a403d81571fe209fc2079081084e10dc072829921120e4422d8de5096d011e032908708a6011c2398155018602c429c810703c202944e980ab014e055406180650162041c0f080a5015602dc34a83631c7638e4023908704c6016c141828121024a9c0c24107837640a403281551e8a055c7f880f5899e04da052c0b10a7201948438453008e11cc7a289d301ce0294053c0a71e12109c0298483210a051c3bb40a59c7638e40618155008e019405881d11e8a039c34a8363210e114c031828300b6418413d8281014902c684380c302aa01940f181bb205206e482a807b037a420c0d5915103ca27742298063008e)) (q (ReplayFast.packedGroup 6 0x18d457640d58156179c16f88ff0106018c26a90a1037e26f44df8fec8157020c31d802f21da370a041c4d301060b7c1708063006e18ec0a1802f0302128c0508ac70a322a92041c0630c76050c017818105c218fc2f3897d040a16243af8083063e0e0c4ee81a4810718fc2f3806305c218ec1028589028600bc0c0897d0ebe19240b780f109aa44cc07a925c80c700bc31d81430192133c03185e712fa11d426a93a680c718ec0a1802f0302133c0d884d323d213442eb8fcd06ee0e0c041402f899e19ec0a1802f138611d41c481b0805f19ec31d81430c9213540558db9005e018c4ee88ff0b3100be31d867b0c9202ac1b78db909a60b7c01781ad0286127426880d5097e0ed486580fd0ffe0c4a07ec67b05c20b7c0a1830b098e031c5cb883f091209dc95c80a115da29fc40440d5835a192433d863b015636e416f802f09a20dbc170863f0cba050c24e81a31bc60a3490e92c501b20c4c6638c37098e393c3b0833481570b7c01784d5035a19ec31f863b028619240f280ab020e068c0da80d502a206fc0de88ff062603f435b410789aa07940d6867b028612741da81ab020e10740dac1e90da203140d240ab85be13540f2867b0c7619740a1849d0c9230641ce840f015606aa0d8c81303cd06b61c384d5252906ae86990ab1fad03d60a8830905fa169a069c0a114fe12241c190de804f134c26a84cf065a10940138b8c8057159c004402782861a5c0c04013805617c40e281ab0a6e0b840a7865d063a00ac2f892330026007401585f1258a034c17087d909a6197407a85eb035a0f0c0e388a1004e23420d7c991005106b605089e081eb00740a181ad078603d42bb89ec835b00c494385e9107d06ae01585f1038a14cc8cd402b805623320d3c51b12b500ae46782e1006200ac01984a9003a137c36c8647084a01ec16041a591fe0a32041c81f010e0214041835b10da436a0d0c3c10766270c32385c90ab21ad20cfcdbf1b821a120cbc3e51bc106560fe88d483270d1477b418d887a12220c2cc070549060e9468a6a82ff127c73d87a50a1905f62e08ad4815f474c522408f89e212bc87d808f2212109c881838f10de1d6437d8f9b00820eba047d0fb09e212bc24484271f3601048818821011e1d5406e817e811f010421388210e9e1d4c8d286c91b1e498c057845f220e442c21b8fe3011e064436340ab815606745ce4147869a1a2a08fc539000d0186030811f02422522093c8f1024e134c09e412791da2364471851d11c2049c47487a9027a1914003869111ba0b6c28888e50ce244a403482e50e4248e4393878111ae20a468b821b0b6a237c32b88da827b049c47488ef11e2192c8b887af0f16464c09e88e30f52147447088ed04fa1ff44528068827b23bc47891710f6a1acc3d7878b11b2049c47484d10052171482c806911da20f447085e905e9049e09384cf11c604f428e88e0827b23b409e88ef024e23c440c87a902160774253413d89b2049e00384d311de001c473813d0422049c28c88e0824f23bc00388d9028e1ebc8bb812682e3084408d8165002d051e33286670c9e08a446d413d802e1c5c38584d10ba9049e37283c309a20562055c1b90155041e0de8556820b156412040ff90461a9207ec659083103d633884b8818f1fec18b4029818e029401440c789b200a60148a89124a28dc07e821100522a2454a8a9704fa03d440b90590a3a144c0048a8b151a04bc3e58a990772206410f80c681fb00a45448a95152e09f407a8125002e002454c85550c96012c43e87af0f6a464c17c40f5946e2a5c01480a10422298c13e9045153100a607a80fd00520cec085804512a21f2428d8a8e80532a5c50e827d146e2a5c82e800900522a3c003850f07862a3448f8211025d00a607e8a37152e41740048a990c8e17945318695146e0eec822811b04220594545851f0a2225440148a8c81fb2a5c13e8a9715321cbc53b869f14c503d6004856515322a5c0e3822b0e5e1ebc3da86b3146e207450e85e905ea2a52071d27b246a08442a880a8809708a4397400981ea012c0048cca8097333432580e317a208a407a8cad009631845bc8c1f0776210448883aa81eb133c65f8ccd01c62f442698ccb0c9608a433187ad222e1ed4359834f1991038e0718cbf05da160407a40e38a72001c176858109a6332a025c0e30096307a071c22b014a1364115404b9992038c66685ef009603d626c8cca81c732fc5bc8ccd183e0b6c1a3851b139a14646508397161a063c66440df869a063a068c2290ccd031e4cd8a76801f003c06840c389d6001a05ec5ed168102e66c18ecd07d23afa05bc0df1dba231a058c18701821fe2055c19d09f902a67358016814f134c00440a589a6001a04bc0550609022606580cd0c1502062c7882a80f7191c74040799462285c10b8a5680ef2164568406fa56a385a034c4f511d1019695a907480c71354177405f8bde17a404b405d921e0f0c411830e80b717bc240404f809e04240d0813280af0cfc04f80fd1341012e1a386e880330b3c111804b00ae017400c805f20ba016c1618a3480bf006402e804b00ae416450a401980ba012c02b8f1100be0b0c031891b0cce1ebc26b84cf0f16006451040638a723c4402f82c300ba015c02385d716ba11f428b8a2109aa0cb43c690de80bf012c02b92ad1e21) (q (ReplayFast.packedGroup 6 0xb8c10089b6806b027c2c3922e805f12f426884d50236134c009832b024a301c8608f67005e0fa4861402f98ca33645e986b116f500ae26984d50026127426784bd00560cac0928c07126500ae33886370c5e139405a8a790b7e07340ad83a28013066c004402189aa004c1944009893a12fc01783b9076a008401984d109aa004c8ac8649001219644d981c50e5a2d9a004c4d1099e00bc1da848909aa127425f83b9074a134c009802500122a0c01540098012160466c885b14fe091456a402f89a200bc24e84bf09a6133c26a8013006a014c03683cf091200ec2bf83290103255c014403b833a00ea036c013005e00d4029849d097e134c0a1801f01323c6c40382870cf638cc0494053893a12fc26984cf09aa1344009864900a60f3c2eb81c71e36034a029c329084a179c6dc4035805e134c26886490bd2042c01a8a911b7100d624e8de7013e042c2f4814325b625c2017c4d500264564268802f0026049426984d50656133c0a18359180e3a2402980350bd2027c30088910fee2042029c4d3099e1a5c4be403580260d6426984d5065612740c884d104c6020c7ea88cb00da3d9a017c4d3024a135419584cf093a12fc1da83b92142224459381b906be0614115402b8bae0ca486f4027a5b20a42009c4d10c92127432e802f0102004c01384d3005600942e9870c8057128c54e4027804e192432e8013093a45240408f1b044d009e00984d30102127401386710c6e1974212802b05fe0c0c180402b8bae16ba013c6370cba127425f84251c3635a42d7401389aa134424e802b097e009c04480350056133c04084d3005e127432480530026028454887d90b4a071c53f808f09120c0c86f408fa4be14fc80e8f9520a244240ab8940802700d4029823b0112009c0a1802f0056133c04084d3093a19242f483c5076a27f401b814f013a023c17f87a5013e02d40098b04813b17a401781430c921094736818106da450c33e4053806a0224013858d0102134c0a1802f0056133c32e849d0c92209c02985e9078a27f404e84250ac2059a04ec1430bd227f432e8a9106d6273c0b3408f85222a441be405381420f3c0298489038e29fc069909b20fa42fc0f78fe0804f022404084d3005e00ac267849d004e19d42f487d9097e06342a883a5065a071c86f8a7f0cce1ebc3c589570ad20022013c4d30056133c0ac8143006a00bc04084d3093a1924047829100a602743398ec5079e25c4013409da1b21a12047c1430102192404787a5013a0d44342409d806a0204029802f099e127432486731d8a0f3c04f81e4811f022401a88bf05520f42041c327097d00d604084d30ba600ac2678081005e19740a1849d0c9200d42f483b501061f640c085630416082414489a103ca0df41bc81608107020426980250e1900d6015808109a600bc32e849d0c92009438687d9073e12fa015c02b0bd219d4040802f093a192401a8ec51e6a133c2448089096600a201ac0810056134c2f485cd0052133c2948a4e805700ac0a1808109a600bc32e849d0c92133c04187d9006a023c1038563047a1a1404e8e6d04c21a74144409d86f61a5a047c02b0cba00bc18e80830fb248f40a1864906ea1a1201ac02f01061f6401581430c9200d42af8685011e48f432e802f028602aa047c143010600bc3ec855f006a24b2041c08109a62a42015c4bd0102134c044802b0c6e109438683031fb20092015c02b029e19740a1849d0c92020c48489a90265020e04180a280570224267814f028627f404084d3005e12743248131098e023c015809d0aa63c3c0128489096601ac24c81ae813b10948e480b48057133c040802f0cba192404e809f050a14d41fa872b0ed200ac386409d82a219740a1849d0c9222fc14882a9243a10941c186d0811f04c40a8814f010200bc32e849d0c9219c44938bcb0a0e07e41d0888d041622fa044c08109a6175a040c09d09a2135404485e7028627f4040814f040a023a040c1430bce00bc04e87d909aa0224040855d093a01ec32e9065015724b41ba831c811f134c6d24089805e02743ec8579010212742698143011e022425f408f8af2179c324830f0d3a11d2044c08109a2134c196802f013a1f642bc84cf0aea127403d85e70cba050c324815d0d3a0dac18e806b231e46ac06280d902ee1cf425984990872023a040c4d1013a050c324802f093a01ec3ec855d0ab6179c269863301020b0479e89ae8103192432e802f093a027403d8355029e1f642ae855b09a6175431982c1020a47a444e80890101027626a84d3013a02ac26880450ce2179c26984230baa335a055c4d50c6e011433884d30cba1274212809d202a1d84266846d060616ca04ec425016a0dcc1964083803e1022028d04d147d00be16f802f013a020c029805081070b7c017809d010601ac269863f108e13442e6802509aa133c010863b0cba0bb40a1849d0c923c6c5c683710dda122418880ab15f600a454180d9083e1f5a055c0d30da102760a1849d0bd202741e280551831020e268802f09a618fc42385d70d1a40e439d863480a300bc2678021093a12fc09880d700a1018e2eb83f0805f133c04184d511224a5401784d3010602ac16f806309aa134431d81430302405c85085e705c2035484c860701e200942e690c721ca438c24c868719d6031c1f840f185c2) (ReplayFast.packedGroup 6 0x1aec92840dd801a191c340867f03fa0c0c94280cd907e088a046c00d1d06039476686290c4a16bc728829f1dd602347348d590fb60bb407b86fe811b11a40bc407f801a3a0c07286470c92386c0b4807f026e394477282630322494407b86bb0fb64884734808d04ee36b2002c00d1d0603940ab8a4d0d72471400282ed029100167668091000a1aac728400582ae003474180e5149a1ae43e08ee7238a03e40028def1dd6362475740918c52189478386df0b5d0216200801c80df00742008d82803b00a4981801c80d301a4745802780b2003432386810c9219fc11184a31c120f4c21f802680d3191c3228069155e3a72034c6450c8e071c3248085090e09f45678ab3075a2a92033c041007e387200ec0b9003a21ec6ba401d87ce0fbc6b840118b5e2b2a007cc5d0bde3162006c01d0c4a18b4008800d001e0e0c18a400f86ee0072006c011003a18b4033800d0c8e19142eb8011061a0074181800f001a3a342d18e9f1d0e0bb41b1858d07c64d543ae92e706a6131c74c406787060ddc736400d803a0e0c0078011003a191c31486810cf21914324867f1d3a207c114806905963aac0e38ab30122137c0938121033e04dc6b981cd00ce00340b5888e80d3191c322822300dd004603480110c8e4e1c32284db09be1c1c06e4069802201a400e4011819a192400840cd803a0b2432386450bae071c014800f0c5202448dc931880f3136c003401d81ea03b403c867f0d024b943228325001e18a431286270c560ab46d9852706ae34fc06681c9099a137c00e815281eb03b432283251d0e03c60928c0680f34b9432283250c8e088c70b8f1100f241c403b83491d0d03b6312862d0c8a4a9415682ab029903760149303038e4c62066c6450c8e006413186490052175c0e38e9d1dc236b46c1832d07e6055475f818902e5003e32386450b9e19143238acb001e191403587051dd502163248006801f09f40358eeb010a003c13e806b1dd6191c0668b0b1a79033613e82490c9201ac7758879057e19fc16980d10f5e1e2c8c98ad310864c7471b83a501da1014968844a810b192413e806b1dd621e404282bf0c8e39a406680dd148a34f46a48f650c963a1459e84730a3a147c67b8a091342167c91740dd8c8e2c2c324887904fa0b4c06887af0f164c7407680dd04fa176416980d10f5e1e2c2b5821110860e948c98c11167e260438d40ed903233e206ec51f12dd03362f6827d1cd2191c2ef82d301a21ebc3c5851d0a3e03c407680dd01ea21a406640f58be633ea076c2d304fa291482e82ed1cd20aac15e8e5081bb036c06e80ed1b5903c628f82190dda033206ec2a101b6037436687cc819b14442f98d2c810b192404280870196033440f91cf1cd23b643028eeb0bb62254288889e80d3191432382230c920ca470b92b500f201a40c5872481df1a1c03b408b8236022a070c2c31f15035e7f48a3e81ab33c40b884e081a7038413582c6818f075c8f8401b8036121c3fa40819006020448b8fd080cb088c03240c5976e215c4d340b1948649ec53740ab8bde340a051c54f0f2101160228f3c813b0b0c3708a4481330684406409394e629b401b8a18807700ec485408f80764c2a019c03b24dd00c601d8100803b131c268810f00661f9c089808f07c604440a7807b021e00cc00e803120b6435486d90e30a061c8c213932e806300ec1f18113022203dc00e8031074e16740018e8d1d2a35ac7488e091c2e039c34c408f89ba09f408784d7098e2b1c727850f1579022e02b916d16b1022653e8a228107005c7f780ef01510206401850504d241aa03fcc471dc901f60c38229016101b6306877a80a7046c02b404f8a92150402781f8809718bc31b870d100a09f42d5870502bd00ee01d80530096193c3258862809700ec025866480c70844094405380760344025c7af0096464c03e807f1cc620ea025c7af0e6229143a08870807700ec26c88368077029403f807d117a215445b88750e823a4c39a4037806e098c169822910b21ff201bc2d30452207402587b50f5a1acc88b8a3f069e291201ac65f003100ae0c18a3e8043134426784888013004c0a1849d09aa002401584cf006a196401089a521a61332010c0350012050c01581a9013e134426a849d097e133c26981910026192401080370bce156424484251b7222c41b7803b0222014c53f8247218a20544834053802e09dc2bf827d1ee6400c1ad905b02f640fa01bc009028600ac0e684d1006a19640d4809f09aa127425f84cf09a6004c041928702fe054c4d992650bae0d82010c4d3004100d626a84d300260ca40048143005606a404f84d1099e134c24485d5010100be3ce85ef0c36322a015c4bd09a2135401584d3002619240178359166a253c01a81770bce00da017c4bd099e134426a84d3002600bc01a85e90bce122401bc22b0652018a01ac02b0012076425e84cf0286134424e852f0256134c0098649006a122401b8053116200ec171837d0c321642029c1450ab246fa01bc4d1099e12f400481d9006a12240a184d5093a14bc09584d30026022c2ea8037140208ac19483f0806f004c04584bd09a6134401b822b09a2133c25e81d9006a122426985d5096500de015812b09a612740a180090a5e134400986490c32160c01b82e31a5e175201dc0130286127432486591162)))) (q (q (ReplayFast.packedGroup 6 0x1c403a803d02aa04e46da82431b8d00c635c86c1236e1c7c97b82c7052a38c2001c03f0052191433f800d0d02191c111883f03da007c14684a30dae163401d86b9236e4bdc001933f006100fe323864507c6175c3b2403b8c9201c403a803d02aa04e499e4033801619fc00686810c8e009c111883f03da0a34322801d0b1a00540028d7d1ac2184497b8d830e12175c96a83e3007500c61f1858d006238fc90d86b9234a096472140318c8e192497993411c86391c04f852502764b546da86c31499002e01892cd000a07fc704805900aa00e4323822304c6007400a86450066002c6be8d4f1ae218446f084311b060ec46ba400b8cfe113432386490016369c75c8dcd05e60f8c0cc80b6801716340058e3f04863ad2005c58d00161ae435d91a5244209646f08da08067003473e8d671b3239cc075800a806300340138e131ace00fc0028e7d003a16343f18e76804f191400a801d0b1a001400686470d0219fc01880331afa358430892f91b061c242eb802725aa0f8c148803b9aea4a8c12c8d7880670074322801500621634002800d0c8e1a0433f930d0066392c3088e510bae009c1f182911c86373c35c91a50a4a096472392f31c7d00ce00e8645006200fc2c6864725f246dc35c925106fe019a018c58d002a00146ae8e0d00663892013c01d0b1a191c32285d707c6009c2da8015000a00340188d671c2638d498680ad1b9e4ad432786b90e2246dc7e540318b6a163430780311aba3834019c2431c3d00c607486470c8a4ad403b86af019e0a6422a81b70062358401f808e804f0054002800d1afa392c73e8e25261a01cc97c401d800a19143238acb0b9e3b840068e830c1e01ac7754015800a003432386810c8a19fc116801d0b9e2b2c8d58e831dc2009c0198e2b05124ad45148a270c1e0052019c00d0c8e1a0433f81fd0199009e3238263044600347418e2b04ca39a200ec033003a0014026801d00ce010401980050076009a033c0050c8e19141f185d7263100ee32382230b1a00ec2d18ee11d9a43f4715403b8c8a191c00c83630446163401d860f1c5a00fc3f18ece80773b8c7638e25053600fc92886b90d82469438f92a301a63b4c9798da6804f19143238041044600cc00e858d000a019c2d185d7004e0f8c01d8ec680cf4c642018028804f009c2c686470c52189432285a90bae0f8c3078ecf00fe3b02020c033003a0014020804d9b06168c6c3860f1af90106019801d000a01047638ecd0b46183c7674041806600742c68005001a1a0433f80410b463b8498c8029080601341488e2b25e600fc92880671db10106019858d000a191c31486250c8a16a42eb83e300de00ec03e8ec1008201fe12c92d50d86494203ec60f006500ee006930d0c8a3b8c75c829b08c2380401d81551d2a0ca417f83031d5206cc6f6406f801a1a0433f804d05224bcc0378e251da600fc5c0925080df183c7168edb007e4944033c5fd0a4900ce0068005003a3a0c73b8e7d0066384c0068d67007e001473e8e7707da00a4073858d07fe39cc7078258806700343238645009a11fc0ca82231ce600e46cc8263032d0076006801d1ace001473e83f7005216d42c68e7708060fdc006804d1c2621cc2299306803b16d42c68005003a184476383ef0052100c019804d80b211fa019c00d261a191c34086450cfe389401f8e151da64bcc6d3829104d608c495a401d800a18446be40118b6e05f2002c011000a0ae48dc4005800a16d432386290c4a19142d48aca802300142da86470c5218943228010800b0014006801d00660f8c1fd8401004e3afc6c18e831d9a494435c91a50af6363c2c6845f08c23b9c6c48eea80671914324854b009a058c278401d803a360c2009302803b00742c6800d0c521894019806707c60fec20085af1d9a3c1c75f8e8305720e3c0728dcf0d7246941ed92a308be3b6477380870495019e9818e9d0c8a19242a59140809b1e0c0f54033800a191c3228aaf1c5500762a5801d000a0134244841307c61df49828032809b001400686470d02191433f804d052210fc03380290b9a02e2033c01d00d60014323864507c6173c019c00d1b063a0c7158eaf1dce3bac072803f053206dc2318032809b007400286470c8a01ac2e786471c563abc77580ef1dcd007632386810c9219fc233801d017e032406589ff0036031c5c6401d88ce0014006801d004e4c1475f8d831d0638ac07280f30f06151424783e3084e01c435d922104f236b44078ed902963b32013c0671ae201346ae401d8c8e191400e83fd0b990076002800d1b063a0c71580e5007e1e0c125854507c6104c0388427087e1aec6d6922104f100160138005003a1924034c4ed000d001600285b500d2191c314862500fa01bc03f85af1c3603746d8407fa5d20012037c069000a01f400e85b507c6191c314862500de02146a9407d903e16d432386290c4a19143248acb00fa3c1c2d7809108d208f419681d9039a036a037c07f011a01bc6e2408d8b6a191c3148625010b386c2d792e880ff1914194813f024e055c03f800d0c8e19146e38dbb1c0e1ae48d2857b0b1a2b2a03fc2290b6a191c31486250c5a191470d85af063a2b5472984691ab501be0ab8126800b00741f18069001a1a0433c867f00de02147418ebf1d9a01041c7807f013600146f980dd011a) (q (ReplayFast.packedGroup 6 0x2bc1089193148a00542aa822910860e9460885e9009e28fc5f18d50809f00dc16980d10f5e1e2c05782112326291400a85550452210c1d28c110f6a17a43c586b30aca0bd430a8983174e147c28a865b1726002c039804f25bd00de169822901a21ebc3c58a4510860e940578211232600542aa8c110231005600a818b01a21eb488b87af23261e2c11482ed06c600dc04185551052216432585ef10ee132c74d90730a4606dc0fd84050c46125427f807e810700dc515407f8a0e002a01bc015006e07740c5822901a21ebc30f89490a3e133c51d407d975245ec0b6852309ee07e400540798c961b8443b8ff71d36132c16281b708aa05d203bc191068e0eec68a928b22f64ac407d86fd0dee1c4c4d58ec280e7127c8f48e7b076a0f141d289c300e615a203ac4d10065013e26884e7026a013a039c551124d016e2f4805a80c3018499d4053a4f64a3410880528007000c26440718006306a037c0030d4501b6001810c80cf000c0b3405b8006213a02cc0031b71015e0019148809b000c32140458126291c5678ad9145a155494687270dde0b6c10b806d20490106001854f014615fc4ab403d8f0a00a201cc4d5012d00062678001007200d410889e88003135401c80350066197c01483c304fa00043ca84bb0652109403d85d50f0900ee00191e3044217541008a0e8073135401c827d024a00ec5228a490cce1ed43598ff703ba035a01dc039005200cc01a827d0422197c587811b099e1224081857f0652255a01cc0030066179401a82110cbe049401c84e712f212aa01cc82307860c3c2ca8039147e29ac678885d17f900e61e186670f6a1eb428786b3222e002c0978a45069e302201ac033002e00d401c80a90e2e208c2f14039806a2f1400340358066005c01a870b12ee1c5a01ac0350072147c4a54039806a351c13e851f12c61b744a640359a8e294c55a864f1c7a17bc3e2814714cd00ce0928035007600e40c5803d0f5e45dc019803f83ba001a019c7f9006645941c24039899e062c01c8bf1031600e4005803d0f5e143c3988d3114d61fa49384039831600d401e87af22ee00e49468399176d00e60c5803d00721eba01ed171268900e601a80390316046c01d84cf22ee1cc401e833d04fa199c3da87ad0d6600fc59d8c531a8a0ce40b6817f035100fe88b827d031600fc535834f18a100fe13e818b053a2bc42f08bfe807b010401e87ad22e100f601e8905053a010201ec0c5024d00ee26a8078807300ec0c58039006a00a401e804122e200fc3d79177079901066008a07047e24fa01fc18b22e21ed4359851b0b8e11f47fb8a04807700e401d803d89aa00e4003403b8cbe0024278403983ba00d40c5827d0072300450382d90c9e45e408e812309ce24fa01cc003006a00e419d8b8d0bd22dbc28a800a807309f40c58993140a0b6439787af0f5a445c5c680030e62192c19d85e916de269c00581df116a0d3496785d90a0100d60c58a4080672e3c8b28be6800b001401440318b7a00a2005c0a7006a002c55e803100660492005cab9157a2afc32580310072049406887b50d661ebc8c9827d001600ec12f8b7e807700e4522400b957a2afc3258031007200d409280d10f5e464c3c5827d001622945224039957600c455e8abf0072303c13e86e1058a2ae401a800b157a09f455f86e1057e192c018812501a21eb488b8e9b0f6a1acc7fb84731f26148c10a81b708aa098c3d7919320b2084c12f84cb110205d201ccabd157e192c018800b006a049406887b50d661ebc8c9873122ee09f493d928d0bf2084408d8c871912015c12f8c6a806b00c40448abd157e206455d4033957a03443d791770016042c00b8211147a49ec5344031957a00c40c58abf0066288c40e8a3c80672af40188abf00162aec0c580d10f5e1e2c114882900be2132018cab914d2002c0ee8abd157e09f40058031208a084404180068063291455e8abf04fa1cbc3d691170f6a1acc1a78ab6803b022c08b400b8016194200ac5650069002e267800a801b09f419181648017002c79c80150a36003400a851b13461a8455f4015947e002c5358c8513e22afc00a8bef068e1a7c3ee80d1126e030c6924015957e17443e3900d1a45003605289f68017002c053800d01a22afc3d787ad0c9645dc00a801d006200cc4f88b25103a148468f8ce3000e0f0c31080e314d500ce26786508063005412a8a3e804f01145c6401d8016004c32840158016029c0068229157e14e4023802908fa016c7aa400d8576133c79b400b814e2af400a800d001600743d9898b003f09f406a401d81fe011408d827d172a1384096400b800e01140054015957e192c00a801d03e2263416c8e3d0f8a30d406f81470156147c4fa401d92ce005600684cf04fa005406a8b94802b263c28d8bee801b030455c400b8982336c29089e4800b16f42e38ad480070054002800d0c8e191400e858d0016000c6b38e571c6a4c3490691b70d72007c1f1837f0bae3a0a00fc00d0c8e19246e7807100ea384c01c803d02aa1b5c09c8dba80071914005801d0b1a0054002800d0c8e1a0433f802704461b5c131883f003e07b4019930d0006392c14b92f7248e46dc38e86b9058e0d8c01d83e306fe175c7704003801a4c3433f86810c8e088c41f81ed003e098c36b858d0c9200fc00183630062) (ReplayFast.packedGroup 6 0x2de05b80a10186147404840c3899e28fc05b8519014102de08580b0811303841a3861d031d00560588089000e02342f1850f0a32002c027810b1cd6005432c85ea815b3aac02f406b8b8611e403083a90db6009a012c0ad00d617340129102816302dc26780b08183170c0144079832601e205fc05705c5018e16d82d900c502f605082170145014e8bb873100a500060008ace808b0004022400f8002003a032c00100c902e600080bc816f0004166405180020142021c001008502ce0008ad4816300042dd40af800229fa056c0010e0902ae00090ba8153000464940a580022f7a051c001162902860008b86813b0004639409b800225b204cc00116d9025e0008b60812700045a8409180022e42047c001178d02360008ac68117000456e4089800220e2043c001166102160008b08810700045a2407d8002212a03cc00117f501de0008c9880eb000467e4073800234ea037c001186101a60008b0280c700045dd406180022eaa02dc00114e5013e0008aa4809300045734041800228b201bc001148d00d60008a848067000452e402b80022aca013c00115b1007e000848d1755005e428800a802b13442ea890e801b0c1425f4001801a14e40038001002a2b4400b8015000229b4416802b001a45c43d7917724f64a34108811b003e08a4009849d0cba289c3508a8101420ed46f389c30a1e002c4938acd0aa210aa00fc00100e9005e0068001002a069a000c02b001a005c019801f000203443d7917726ee49ec10880268067134400f4017801a14e400384d10066005c108802b001a000406887af22ee49ec5e640338056197c2f284d10786165402e8883028100ae006865f003e00ac01980350216179426883c300ba00046d285d50cb6143c2f5800a806b45f400640339292146c006402b802a290200fc11f001b00cc006801f01a21ebc8bb8035006e28fc4ac802b14d6047493d8063024d00de2678035801a007c06887af22ee00d401b8c43003e03443d79177001a00dc946851f14cd00de0348948806b003400384db00c100ce006801f002a2904560895b14da03443d79177002a484c2678aac801b007c1148015001a00cc5408ad10bf229b2019c1dd0065003601981dd001a042c00b8211006a003419f80330bce042c00b89af003e197c01b85e71cce14c46fe821f1e32335a01bc10b002e179c19f89af0ce2197c04c84db00520cb4020400d803e03443d791770452003400b8211006e156401a806f05ae0b9451a8a49013a285201bc00d002e084400f80d10f5e45dc0588037214500d600f80d10f5e45dc005851311d649ec532400d803e03443db874b13d6007c06887af22ee0034108927b14e2298453a892b1031003600f80d100921edc3a5800d16722a1a006c0330c9600d4530800d14f6210426d88de806b007c06887b70e961eb488b87af0e6245dc114803505862064538404981a21edc3a587ad222e1ebc39891770452286c5178a19006b01dc93d4033802a2b0400f8a3f01a21ebc8bb8a6b24f608440038027801a005a00fc125004e007c0ee8a3f144a29545358ac901660d347fd87330f462b1200fc02700e6007c5188a49142a28cc16e80df1489007e01980b3006a007c2688048806b00a401a85c704220b946788729252e297a024cccf09da300c13e806122f100ce00a865f009d009e092865f009201cc013803300f2016c27684d1026e0ca40308dc08093049400a81dd009101e600a8bd6809f00cc0278a40803f01e45d2801f175901e651c895314a2007c28f8a9a80e70054024ca3f00922b02027ca5709c613b45568b690279012652a801f000d00de06887ad222e1ed43598229006e20d42f9900b143100de06887b50d6608a4517897315b5005604182d3009203443d7878b006e08a4027807300fa15a425880150ad614743d691170f6a1acc8c982631866192c31181f3185e219403c8c0a80fb147401b8555185d01ce024851d006e028401b822901a21ebc3c5804f04220e4a027c049006e013c28e8aa3045203443d7864b0f5a445c8c98bd91d360cbc265404f806e0124027851d19f5013e01b822901a21ebc3c5804922ee210c98e84b5251a2e22024c037160e08a4024800703ba29ec2fc8ab480932e3401bc2d3002a004c01b804905a603443d7801504521e2c02780291dfa1ed435985e905ea30fa01bc04905a603443d78015006e08a43c58843074a013c0148efd010a19c48bb928d023639ec003805b14f61a7c55a4049806e0b4c06887af0e6245dc00a80871a8e0b4c06887af22ee00dc044928d02360054114878b0e62021c04286710f5a445c02480730cb628246a4851b00fa34cc02d8c968113005416980d10f5e45dc3988037010e004c49e408780a629c2042c03705a603443d79177010a1cc400a805301061942042c01505a6004c16980d10f5e002c28891930f1608a400a8c3b187e192c4528c348107005400982d280d34a344a6404f89a201a416980d10f5e464c1148015009e00dc398917700a61e2c041864b114a29c2041c03705a603443d7873122ee00540278053024e13448c9878b045230fc09087b1114a316a027c04f09a20b4c06887af22ee00dc946879b05a603443d79177006e4a3416980d10f6a1acc3d78229002a17a417a893c809f13440304037806e0b4c06887af0f16))) (q (ReplayFast.packedGroup 5 0x32007c555004d001626980b1001e001426984d1001612740048013002a005c0ee843f0866331c3c180d9129e01fc12e80b5182a01641c3850f0102021a00bc01509a2133c08180950346161a00ac00900061344269800b087a10d42678103004e23140958cc701b211a405b825d0b9a0314012401389a6000c0048018801f0084002c4d509a6002c194800521bd003651f8079010d001626989d900071354269800b0652134c00184d1000a133c73a80af0912437c7b7809121a1000e26a84d300160ca4269800509aa049c24e84bf0ae613442678e75015e12240058e97048e000c08887be800b134c26a84d1001600141e1800d001e0ca401e400f800a00341e184d12656134c061400d89aa0034007879509a61344005849d0652109403d85d4801f001426984d5001a0154268800b093a0024095805d0652109401d400589a600342688017025612f4009881f0b160c6433a800f0009004e26984d1099e02bc244849d002e04ac00a800d00aa004c86f8e970075005e0068039002b134c26a800d09a2002c24e80090f2a0ca4212807b0166175401884bd0079003600684d309a2002400584cf002a3134057811b05f6014400b80c70e4e14643598087222202a200ac00900161fb426984d1099e317c24480af097a008c009c4d300160bda007c00b093a1964016806d017d003626980b08017134c26a800f0016133c1e1808d0a32013a005c015099e00dc007849d001a179425f8133029e0424014838d00150036007849d002600dc00a800d09a2369200ac4cf0026003c24e84bf006e1974017822124ae015c00a804a805f133c00984d1001e009c24e84bf025619746d2891f05f619d424480af009e01c402185710baa01341078889066a101401182fd24ba148c28c802f00e5010e02183d6806f003c24e83c91cb202c2014c49d069639ba011d0cd1ede02b4868400f89a6003a00bc0a3014201bc04e82c3115d003e00784cf0236004c022400f89a6133c00980010cba127426884bf01820e94007804900fa021c035803700d214ac04d87630f0e1e7c01485190c26008c05e8de7076a270c287853d0a46005c05c80670165026e3c58843004d00de28d809a801f00dc00084d10182085c30f879f00021344060849d097e0e9429584cf14d601ac007861280cb0ca403240c780c60b9a062c995015a2212061c031038e156405940b78cb2127423384d5166d00a61fc8028815b0fa4014409187de00a2035c47d0051002e286800a808f02c403580290122011a008c98700210246058802700c202dc00084cf0122147405680a080d7009c03080b70002170c035805f0141) (q (ReplayFast.packedGroup 3 0x302004c02700b600d404580410bde0222002c02b0012016c002803300c603c4006800f010602ac44d400f801e42e2006c077010a063c013400581e2016c0048013011e01dc002865300a61f0c006401381e2016c00480130a3a0e5c0524013822a001c28e80750e8e04840eb81268013002404b400f8ca61d0c88b800d9d36009a005c02b0a3a013a004c0990126011c030801f0092194c07040058a3a0272001c4d3000613440e384d30012000c11184d3000a002600480b0800b134c26880050016000c0098017002a000424e800d074a12fc08d800f05d5005e0358086802b01ac51f401389ce175c032400d80d6) (ReplayFast.packedGroup 1 0x29c00180b1007e02c4005805b000a009c0048047067e17a4085809f05b60004003801b01760034108801d183201dc02f85b500210036810856d04a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37226 : (runProg 6 (evenMask 217) (s37226,get4 s37226 0) p37226).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h64 h68 h80 h84 h90 h93 h99 h107 h108 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s37226 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4114,(R Z7132 u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),Z5040,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 Z1861 108),(R Z5498 u127 127),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6264,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4521,(R Z7578 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1118,(R (R Z5121 u20 20) u84 84),Z1118,Z1118⟩,⟨(R u56 Z2049 56),Z5615,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u126 Z3206 126),Z6524,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z401 1),Z4800,(R Z7830 u99 99),(R u1 Z401 1)⟩,⟨Z1373,(R (R Z5231 u93 93) u117 117),Z1373,Z1373⟩,⟨Z2308,Z5762,Z2308,Z2308⟩,⟨Z3500,(R Z6723 u68 68),Z3500,Z3500⟩⟩,⟨⟨Z625,(R Z4950 u90 90),Z625,Z625⟩,⟨(R u80 Z1646 80),(R Z5366 u90 90),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2605,(R Z6020 u68 68),Z2605,Z2605⟩,⟨Z3754,(R Z6858 u68 68),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4150 u20 20) u84 84),(R Z7181 u99 99),(R u65 Z23 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5063 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1921 u117 117),(R Z5527 u93 93),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2947 57),(R Z6376 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z294,Z4644,(R Z7646 u28 28),Z294⟩,⟨(R u7 Z1145 7),(R (R Z5142 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2117 121),Z5657,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3321,(R Z6568 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z456,Z4838,Z456,Z456⟩,⟨Z1427,Z5275,Z1427,Z1427⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5818,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3563,(R Z6746 u68 68),Z3563,Z3563⟩⟩,⟨⟨Z683,(R Z4969 u93 93),Z683,Z683⟩,⟨(R u65 Z1704 65),(R (R Z5402 u90 90) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2644,(R Z6074 u99 99),Z2644,Z2644⟩,⟨Z3828,Z6887,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4216,(R Z7258 u99 99),(R u1 Z39 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5082 u20 20) u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1966,(R Z5559 u93 93),Z1966,Z1966⟩,⟨(R u121 Z2963 121),Z6420,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4733 u20 20) u84 84),(R Z7733 u28 28),(R u71 Z319 71)⟩,⟨(R u56 Z1191 56),(R (R Z5172 u20 20) u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z5689 u117 117),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3357,Z6626,Z3357,Z3357⟩⟩,⟨⟨Z496,(R Z4899 u117 117),Z496,Z496⟩,⟨Z1553,(R Z5308 u117 117),Z1553,Z1553⟩,⟨(R u108 Z2486 108),(R Z5856 u127 127),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3613,(R Z6798 u68 68),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z742 71),Z4989,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1754,Z5433,Z1754,Z1754⟩,⟨(R u56 Z2677 56),(R Z6132 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3881,(R Z6949 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4356 u117 117),(R Z7491 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z5102 u20 20) u84 84) u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1996 7),Z5592,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6468 u99 99),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4757 u20 20) u84 84),(R Z7762 u28 28),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),(R (R Z5194 u90 90) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z5716 u127 127),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3422,Z6682,Z3422,Z3422⟩⟩,⟨⟨(R u80 Z578 80),(R (R Z4919 u20 20) u84 84),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5338 u90 90) u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u121 Z2548 121),(R Z5978 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3651,(R (R Z6832 u68 68) u99 99),Z3651,Z3651⟩⟩,⟨⟨(R u80 Z805 80),Z5010,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R Z1791 u43 43),(R Z5463 u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6192,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z4010,Z7029,Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4124 u20 20) u84 84),Z7143,(R u1 Z11 1)⟩,⟨(R u65 Z853 65),(R Z5047 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1879,(R Z5509 u93 93),Z1879,Z1879⟩,⟨(R (R Z2876 u120 120) u127 127),Z6284,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z247,Z4528,(R Z7591 u28 28),Z247⟩,⟨Z1124,(R (R Z5127 u20 20) u84 84),Z1124,Z1124⟩,⟨(R Z2077 u120 120),(R Z5628 u117 117),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6536 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4812 u127 127),Z7848,(R u65 Z418 65)⟩,⟨Z1379,Z5245,Z1379,Z1379⟩,⟨(R Z2344 u110 110),Z5768,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3506,(R Z6729 u68 68),Z3506,Z3506⟩⟩,⟨⟨Z647,Z4954,Z647,Z647⟩,⟨(R u80 Z1652 80),(R (R Z5372 u90 90) u127 127),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2611,(R Z6028 u68 68),Z2611,Z2611⟩,⟨Z3760,(R (R Z6864 u68 68) u99 99),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4164 u20 20) u84 84),(R Z7217 u28 28),(R u65 Z27 65)⟩,⟨(R Z915 u90 90),(R (R Z5068 u20 20) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1925,(R Z5534 u93 93),Z1925,Z1925⟩,⟨(R u121 Z2951 121),Z6392,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z298,Z4656,(R Z7660 u99 99),Z298⟩,⟨(R u71 Z1158 71),(R (R Z5149 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5664,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3325,Z6582,Z3325,Z3325⟩⟩,⟨⟨Z470,(R Z4848 u127 127),Z470,Z470⟩,⟨(R (R Z1444 u84 84) u90 90),Z5287,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2417,(R Z5828 u117 117),Z2417,Z2417⟩,⟨Z3570,(R Z6753 u68 68),Z3570,Z3570⟩⟩,⟨⟨(R Z703 u110 110),(R Z4974 u93 93),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1724,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1724,Z1724⟩,⟨(R Z2660 u99 99),Z6084,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3835,(R Z6891 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4240 u117 117),(R Z7272 u99 99),(R u1 Z43 1)⟩,⟨Z1023,(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),Z1023,Z1023⟩,⟨(R Z1974 u110 110),(R Z5566 u93 93),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6428,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4739,(R Z7740 u28 28),(R u71 Z324 71)⟩,⟨Z1210,(R (R (R Z5177 u20 20) u84 84) u127 127),Z1210,Z1210⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z5694 u117 117),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3375,(R Z6636 u99 99),Z3375,Z3375⟩⟩,⟨⟨(R Z517 u43 43),(R (R (R Z4905 u20 20) u84 84) u90 90),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1560,(R Z5316 u90 90),Z1560,Z1560⟩,⟨(R u108 Z2497 108),(R (R Z5865 u117 117) u127 127),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3617,(R (R Z6811 u68 68) u99 99),Z3617,Z3617⟩⟩,⟨⟨(R u71 Z751 71),Z4994,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1758,Z5443,Z1758,Z1758⟩,⟨Z2695,(R Z6144 u99 99),Z2695,Z2695⟩,⟨Z3895,(R Z6961 u28 28),Z3895,Z3895⟩⟩⟩,⟨⟨⟨Z156,(R Z4384 u93 93),Z7510,Z156⟩,⟨Z1082,(R (R (R Z5107 u20 20) u84 84) u93 93),Z1082,Z1082⟩,⟨(R u71 Z2013 71),Z5598,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u108 Z3103 108),Z6486,(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4762 u20 20) u84 84),Z7771,(R u7 Z344 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5207 u90 90) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2283 108),(R Z5728 u117 117),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3428,Z6708,Z3428,Z3428⟩⟩,⟨⟨(R u108 Z588 108),Z4929,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5345 u90 90),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5988 u68 68),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3663,(R (R Z6840 u28 28) u68 68),Z3663,Z3663⟩⟩,⟨⟨(R u80 Z809 80),Z5015,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1822,(R Z5469 u117 117),Z1822,Z1822⟩,⟨(R u126 Z2818 126),(R Z6208 u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4042,Z7048,Z4042,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4132 u20 20) u84 84),(R Z7152 u99 99),(R u1 Z15 1)⟩,⟨Z864,(R (R Z5053 u117 117) u127 127),Z864,Z864⟩,⟨Z1894,(R Z5514 u93 93),Z1894,Z1894⟩,⟨(R u56 Z2897 56),Z6356,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z270,Z4566,(R Z7596 u28 28),Z270⟩,⟨Z1128,(R (R Z5132 u20 20) u84 84),Z1128,Z1128⟩,⟨(R Z2081 u120 120),(R Z5634 u117 117),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3302 126),(R Z6546 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4819 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1387,Z5261,Z1387,Z1387⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5777,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3522,(R Z6737 u68 68),Z3522,Z3522⟩⟩,⟨⟨Z652,Z4959,Z652,Z652⟩,⟨(R u1 Z1666 1),(R Z5380 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2620,Z6040,Z2620,Z2620⟩,⟨Z3789,(R Z6872 u68 68),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4171 u20 20) u84 84),(R Z7231 u99 99),(R u65 Z31 65)⟩,⟨(R Z938 u20 20),(R (R (R Z5073 u20 20) u84 84) u90 90),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1937,(R Z5540 u93 93),Z1937,Z1937⟩,⟨(R u121 Z2955 121),Z6402,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4702,(R Z7689 u28 28),(R u7 Z308 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u46 Z2141 46),Z5670,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3333,Z6596,Z3333,Z3333⟩⟩,⟨⟨Z484,Z4862,Z484,Z484⟩,⟨Z1461,Z5296,Z1461,Z1461⟩,⟨(R u107 Z2428 107),(R Z5842 u127 127),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3591,(R Z6759 u68 68),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z720 7),Z4979,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1735,(R Z5421 u93 93),Z1735,Z1735⟩,⟨(R Z2664 u99 99),Z6102,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3860,Z6895,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4288 u90 90),Z7285,(R u65 Z67 65)⟩,⟨Z1041,(R (R Z5091 u20 20) u84 84),Z1041,Z1041⟩,⟨(R u7 Z1981 7),(R (R Z5573 u93 93) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3029 57),Z6442,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4745,(R (R Z7749 u28 28) u99 99),(R u71 Z328 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5182 u20 20) u84 84) u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5700,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3382,(R Z6652 u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4909 u20 20) u84 84),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1577,(R Z5325 u90 90),Z1577,Z1577⟩,⟨Z2507,(R Z5956 u68 68),Z2507,Z2507⟩,⟨Z3633,(R Z6818 u68 68),Z3633,Z3633⟩⟩,⟨⟨(R u80 Z794 80),Z5000,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1762,Z5448,Z1762,Z1762⟩,⟨(R (R Z2715 u84 84) u120 120),Z6160,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3931,(R Z6982 u28 28),Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4407 u93 93) u117 117),(R (R Z7524 u28 28) u99 99),(R Z164 u20 20)⟩,⟨Z1103,(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),Z1103,Z1103⟩,⟨(R Z2024 u99 99),(R Z5604 u117 117),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6500,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z4767 u20 20) u84 84) u127 127),(R Z7800 u99 99),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1358,Z5216,Z1358,Z1358⟩,⟨(R u108 Z2294 108),Z5736,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3443,(R Z6714 u68 68),Z3443,Z3443⟩⟩,⟨⟨Z606,(R (R Z4938 u90 90) u93 93),Z606,Z606⟩,⟨Z1637,(R Z5352 u90 90),Z1637,Z1637⟩,⟨Z2587,(R Z5998 u68 68),Z2587,Z2587⟩,⟨Z3670,(R (R Z6845 u28 28) u68 68),Z3670,Z3670⟩⟩,⟨⟨(R u1 Z817 1),Z5029,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1830,Z5482,Z1830,Z1830⟩,⟨(R u56 Z2828 56),Z6224,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨(R Z4058 u90 90),(R Z7097 u28 28),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4145 u20 20) u84 84),Z7158,(R u65 Z19 65)⟩,⟨(R Z885 u20 20),(R (R (R Z5059 u20 20) u84 84) u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1902,(R Z5522 u93 93),Z1902,Z1902⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),(R Z6364 u28 28),(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨Z290,(R Z4588 u127 127),(R Z7616 u99 99),Z290⟩,⟨(R u7 Z1137 7),(R (R (R Z5137 u20 20) u84 84) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2093 57),(R Z5652 u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3317,(R Z6558 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z436,Z4828,Z436,Z436⟩,⟨Z1391,Z5269,Z1391,Z1391⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5784 u117 117),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3545,(R (R Z6741 u68 68) u99 99),Z3545,Z3545⟩⟩,⟨⟨(R u46 Z670 46),(R Z4965 u127 127),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u1 Z1675 1),(R (R Z5396 u90 90) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2633,Z6058,Z2633,Z2633⟩,⟨Z3806,(R Z6881 u68 68),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4184 u20 20) u84 84),(R Z7249 u28 28),Z35⟩,⟨Z943,(R (R (R Z5077 u20 20) u84 84) u90 90),Z943,Z943⟩,⟨Z1956,(R Z5545 u93 93),Z1956,Z1956⟩,⟨(R u121 Z2959 121),(R Z6410 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4716 u117 117),Z7707,(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),(R (R Z5166 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2164 108),(R Z5683 u117 117),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3351,Z6610,Z3351,Z3351⟩⟩,⟨⟨(R Z490 u90 90),Z4883,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5301,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2454,(R (R Z5849 u117 117) u127 127),Z2454,Z2454⟩,⟨Z3606,(R Z6776 u68 68),Z3606,Z3606⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4984,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1746,(R (R Z5427 u93 93) u117 117),Z1746,Z1746⟩,⟨Z2668,Z6124,Z2668,Z2668⟩,⟨Z3866,Z6900,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4340,(R Z7357 u28 28),(R u65 Z71 65)⟩,⟨Z1049,(R (R Z5097 u20 20) u84 84),Z1049,Z1049⟩,⟨(R u7 Z1990 7),(R (R Z5582 u93 93) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6452,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4752 u20 20) u84 84) u90 90),(R Z7754 u28 28),(R u71 Z332 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z5707 u127 127),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3388,Z6666,Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R (R Z4914 u20 20) u84 84),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5330 u90 90) u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u121 Z2535 121),(R Z5964 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3644,(R Z6824 u68 68),Z3644,Z3644⟩⟩,⟨⟨(R u80 Z798 80),Z5005,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1787 u43 43),Z5456,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2732,Z6172,Z2732,Z2732⟩,⟨(R Z3986 u90 90),(R Z6999 u28 28),(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4474,Z7541,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1109,(R (R Z5116 u20 20) u84 84),Z1109,Z1109⟩,⟨(R u56 Z2042 56),Z5610,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3200 126),(R Z6508 u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4793 u90 90),Z7810,(R u1 Z389 1)⟩,⟨(R Z1365 u28 28),(R Z5225 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2300 46),(R Z5746 u127 127),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3449,(R Z6719 u68 68),Z3449,Z3449⟩⟩,⟨⟨Z618,(R Z4942 u90 90),Z618,Z618⟩,⟨Z1641,(R Z5357 u90 90),Z1641,Z1641⟩,⟨Z2596,(R Z6006 u68 68),Z2596,Z2596⟩,⟨Z3696,(R Z6851 u68 68),Z3696,Z3696⟩⟩,⟨⟨(R u1 Z827 1),(R Z5035 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1844 u44 44),(R Z5490 u117 117),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2836,Z6248,Z2836,Z2836⟩,⟨Z4082,(R Z7121 u99 99),Z4082,Z4082⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4120 u127 127),(R Z7135 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R Z5041 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1867 u68 68) u99 99),(R Z5502 u127 127),(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6268 u99 99),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4524,(R Z7588 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1119,(R (R (R Z5123 u20 20) u84 84) u117 117),Z1119,Z1119⟩,⟨Z2052,(R Z5616 u127 127),Z2052,Z2052⟩,⟨(R u126 Z3208 126),Z6526,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z402 1),Z4801,(R Z7832 u99 99),(R u1 Z402 1)⟩,⟨Z1375,(R Z5233 u93 93),Z1375,Z1375⟩,⟨Z2310,(R Z5764 u117 117),Z2310,Z2310⟩,⟨Z3501,(R (R Z6724 u68 68) u99 99),Z3501,Z3501⟩⟩,⟨⟨Z629,(R (R Z4951 u90 90) u127 127),Z629,Z629⟩,⟨(R u80 Z1649 80),(R Z5367 u90 90),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2607,(R Z6022 u68 68),Z2607,Z2607⟩,⟨Z3756,(R Z6860 u68 68),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4152 u20 20) u84 84),Z7203,(R u65 Z24 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5065 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1922 u117 117),(R (R Z5528 u93 93) u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6380,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z295,(R Z4646 u127 127),(R Z7647 u28 28),Z295⟩,⟨(R u7 Z1146 7),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),(R Z5659 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3322,Z6572,Z3322,Z3322⟩⟩,⟨⟨Z459,Z4839,Z459,Z459⟩,⟨Z1439,(R Z5276 u127 127),Z1439,Z1439⟩,⟨Z2401,(R Z5819 u117 117),Z2401,Z2401⟩,⟨Z3564,(R Z6747 u68 68),Z3564,Z3564⟩⟩,⟨⟨(R u80 Z689 80),(R Z4971 u93 93),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1706 u99 99),(R (R Z5407 u90 90) u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2646,(R Z6076 u99 99),Z2646,Z2646⟩,⟨Z3829,Z6888,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4224,(R Z7265 u99 99),(R u1 Z40 1)⟩,⟨(R Z967 u84 84),(R (R (R Z5083 u20 20) u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1969,(R Z5561 u93 93),Z1969,Z1969⟩,⟨(R u121 Z2964 121),(R Z6422 u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4735 u90 90),(R (R Z7734 u28 28) u99 99),(R u71 Z320 71)⟩,⟨(R u56 Z1197 56),(R (R Z5173 u20 20) u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5691,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3359,Z6628,Z3359,Z3359⟩⟩,⟨⟨Z499,(R (R Z4900 u117 117) u127 127),Z499,Z499⟩,⟨Z1554,(R (R Z5309 u117 117) u127 127),Z1554,Z1554⟩,⟨(R u108 (R u80 Z2487 80) 108),(R Z5858 u117 117),(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,⟨Z3614,(R Z6804 u68 68),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z745 71),(R Z4990 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1755,Z5435,Z1755,Z1755⟩,⟨(R u56 Z2678 56),Z6136,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3882,Z6954,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4367 u127 127),(R Z7502 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,(R (R (R Z5103 u20 20) u84 84) u93 93),Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z5593,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6472,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4758 u20 20) u84 84),(R Z7766 u28 28),(R u7 Z338 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5197 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u108 Z2279 108),Z5725,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3424,Z6686,Z3424,Z3424⟩⟩,⟨⟨(R u108 (R u80 Z579 80) 108),(R (R (R Z4920 u20 20) u84 84) u127 127),(R u108 (R u80 Z579 80) 108),(R u108 (R u80 Z579 80) 108)⟩,⟨Z1606,(R (R (R Z5339 u90 90) u93 93) u127 127),Z1606,Z1606⟩,⟨(R Z2556 u117 117),(R Z5980 u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3653,(R Z6834 u68 68),Z3653,Z3653⟩⟩,⟨⟨(R u80 Z806 80),(R Z5011 u127 127),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1818,Z5465,Z1818,Z1818⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6196 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4018,Z7036,Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4126 u20 20) u84 84) u90 90),(R Z7145 u99 99),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),Z5049,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1885,(R Z5510 u93 93),Z1885,Z1885⟩,⟨(R (R Z2877 u117 117) u127 127),Z6292,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z267,Z4530,(R Z7592 u28 28),Z267⟩,⟨Z1125,(R (R Z5128 u20 20) u84 84),Z1125,Z1125⟩,⟨Z2078,(R Z5631 u127 127),Z2078,Z2078⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6538 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4813 u93 93),Z7852,(R u65 Z421 65)⟩,⟨Z1381,Z5247,Z1381,Z1381⟩,⟨(R Z2345 u110 110),(R Z5770 u117 117),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3517,(R Z6731 u68 68),Z3517,Z3517⟩⟩,⟨⟨(R Z649 u93 93),Z4955,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1654,(R Z5374 u90 90),Z1654,Z1654⟩,⟨Z2612,Z6030,Z2612,Z2612⟩,⟨Z3776,(R (R Z6866 u68 68) u99 99),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4166 u20 20) u84 84),(R Z7220 u99 99),(R u65 Z28 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5069 u20 20) u84 84) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u46 Z1926 46),(R Z5535 u93 93),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z2952 121),Z6394,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4666,Z7662,(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),(R (R Z5150 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2126 121),Z5665,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3326,Z6584,Z3326,Z3326⟩⟩,⟨⟨Z473,Z4852,Z473,Z473⟩,⟨(R Z1445 u84 84),(R Z5288 u117 117),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2423 u43 43),(R Z5831 u127 127),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3572,(R (R Z6754 u28 28) u68 68),Z3572,Z3572⟩⟩,⟨⟨Z705,(R (R Z4975 u93 93) u117 117),Z705,Z705⟩,⟨Z1726,(R (R Z5417 u90 90) u127 127),Z1726,Z1726⟩,⟨Z2661,Z6092,Z2661,Z2661⟩,⟨Z3854,Z6892,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4248,(R Z7273 u99 99),(R u1 Z44 1)⟩,⟨Z1027,(R (R (R Z5088 u20 20) u84 84) u93 93),Z1027,Z1027⟩,⟨(R Z1975 u110 110),(R (R Z5568 u93 93) u117 117),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3019 57),Z6430,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4741,(R (R Z7741 u28 28) u99 99),(R u71 Z325 71)⟩,⟨Z1222,(R (R Z5178 u20 20) u84 84),Z1222,Z1222⟩,⟨(R u107 Z2234 107),Z5696,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3376,(R Z6644 u99 99),Z3376,Z3376⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4906 u20 20) u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1563,(R Z5317 u90 90),Z1563,Z1563⟩,⟨(R u108 (R u80 Z2498 80) 108),(R Z5868 u127 127),(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,⟨Z3619,(R Z6813 u68 68),Z3619,Z3619⟩⟩,⟨⟨(R u80 Z785 80),Z4995,(R u80 Z785 80),(R u80 Z785 80)⟩,⟨Z1759,Z5444,Z1759,Z1759⟩,⟨Z2706,Z6148,Z2706,Z2706⟩,⟨(R (R Z3903 u20 20) u84 84),(R Z6972 u28 28),(R (R Z3903 u20 20) u84 84),(R (R Z3903 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z159,(R Z4390 u93 93),(R Z7512 u28 28),Z159⟩,⟨Z1088,(R (R (R Z5108 u20 20) u84 84) u93 93),Z1088,Z1088⟩,⟨(R u71 Z2018 71),Z5600,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u108 Z3116 108),Z6488,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4763 u20 20) u84 84),(R Z7777 u99 99),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5211,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2284 108),(R Z5731 u127 127),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3430,Z6710,Z3430,Z3430⟩⟩,⟨⟨(R u108 (R u80 Z591 80) 108),(R Z4933 u117 117),(R u108 (R u80 Z591 80) 108),(R u108 (R u80 Z591 80) 108)⟩,⟨Z1633,(R Z5346 u90 90),Z1633,Z1633⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z5990 u28 28) u68 68),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3665,(R (R (R Z6841 u28 28) u68 68) u99 99),Z3665,Z3665⟩⟩,⟨⟨(R u80 Z810 80),(R Z5017 u117 117),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1824,Z5471,Z1824,Z1824⟩,⟨Z2825,Z6212,Z2825,Z2825⟩,⟨(R Z4046 u127 127),(R Z7061 u99 99),(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4136 u20 20) u84 84) u93 93),(R Z7153 u99 99),(R u1 Z16 1)⟩,⟨Z873,(R Z5056 u127 127),Z873,Z873⟩,⟨Z1895,(R (R Z5517 u93 93) u117 117),Z1895,Z1895⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),Z6358,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨Z287,Z4570,(R Z7605 u99 99),Z287⟩,⟨Z1129,(R (R Z5133 u20 20) u84 84),Z1129,Z1129⟩,⟨(R Z2082 u120 120),Z5636,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3303 126),(R Z6548 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4822 u93 93) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1388,Z5263,Z1388,Z1388⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5778 u127 127),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3524,(R (R Z6738 u28 28) u68 68),Z3524,Z3524⟩⟩,⟨⟨Z657,Z4960,Z657,Z657⟩,⟨(R u1 Z1668 1),(R (R Z5381 u90 90) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2623,Z6048,Z2623,Z2623⟩,⟨Z3801,(R Z6875 u68 68),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4176 u20 20) u84 84) u117 117),(R Z7241 u99 99),(R u65 Z32 65)⟩,⟨(R Z940 u20 20),(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1951,(R (R Z5541 u93 93) u127 127),Z1951,Z1951⟩,⟨(R u121 Z2956 121),Z6404,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4706 u127 127),(R (R Z7690 u28 28) u99 99),(R u7 Z309 7)⟩,⟨(R u71 Z1169 71),(R (R Z5155 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2145,(R Z5671 u127 127),Z2145,Z2145⟩,⟨Z3335,Z6600,Z3335,Z3335⟩⟩,⟨⟨(R Z487 u90 90),Z4866,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5297 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u107 Z2438 107),(R Z5843 u117 117),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3593,(R Z6761 u68 68),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z722 7),Z4980,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1741,(R Z5423 u93 93),Z1741,Z1741⟩,⟨(R Z2665 u99 99),Z6104,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3861,Z6896,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4294 u90 90),Z7290,(R u65 Z68 65)⟩,⟨Z1044,(R (R Z5092 u20 20) u84 84),Z1044,Z1044⟩,⟨(R u7 Z1984 7),(R (R Z5576 u93 93) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3031 57),Z6446,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4749,(R (R Z7751 u28 28) u99 99),(R u71 Z329 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5183 u20 20) u84 84) u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z5701 u127 127),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3384,Z6654,Z3384,Z3384⟩⟩,⟨⟨Z540,(R (R Z4910 u20 20) u84 84),Z540,Z540⟩,⟨Z1578,(R (R Z5326 u90 90) u127 127),Z1578,Z1578⟩,⟨(R u57 Z2509 57),(R Z5958 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3635,(R (R Z6819 u28 28) u68 68),Z3635,Z3635⟩⟩,⟨⟨(R u80 Z795 80),(R Z5001 u127 127),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1763,Z5452,Z1763,Z1763⟩,⟨(R Z2716 u84 84),Z6162,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3947,Z6990,Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4408 u93 93) u117 117),(R Z7526 u28 28),(R Z165 u20 20)⟩,⟨Z1105,(R (R (R Z5113 u20 20) u84 84) u93 93),Z1105,Z1105⟩,⟨Z2030,Z5606,Z2030,Z2030⟩,⟨(R u126 Z3195 126),Z6502,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4780 u117 117),(R Z7801 u99 99),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1361,(R Z5218 u117 117),Z1361,Z1361⟩,⟨Z2295,(R Z5737 u127 127),Z2295,Z2295⟩,⟨Z3445,(R Z6715 u68 68),Z3445,Z3445⟩⟩,⟨⟨Z609,(R Z4939 u90 90),Z609,Z609⟩,⟨(R u80 Z1638 80),(R Z5353 u90 90),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2589,(R Z6000 u68 68),Z2589,Z2589⟩,⟨Z3689,(R (R Z6846 u28 28) u68 68),Z3689,Z3689⟩⟩,⟨⟨(R u1 Z819 1),Z5030,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1831,(R Z5484 u117 117),Z1831,Z1831⟩,⟨(R u56 Z2830 56),Z6226,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z4064,(R Z7100 u99 99),Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4146 u20 20) u84 84),Z7164,(R u65 Z20 65)⟩,⟨(R Z887 u20 20),(R (R Z5060 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1918 u117 117),(R Z5524 u93 93),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u57 Z2939 57),Z6368,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z291,Z4624,Z7625,Z291⟩,⟨(R u7 Z1139 7),(R (R Z5138 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2105 u43 43),Z5653,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3318,(R Z6560 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z440,Z4831,Z440,Z440⟩,⟨Z1392,Z5271,Z1392,Z1392⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5785 u117 117) u127 127),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3546,(R Z6742 u68 68),Z3546,Z3546⟩⟩,⟨⟨(R u80 Z679 80),(R Z4966 u93 93),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1692 65),(R Z5397 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,Z6060,Z2635,Z2635⟩,⟨Z3823,(R Z6883 u68 68),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4187 u20 20) u84 84) u127 127),(R (R Z7250 u28 28) u99 99),(R u1 Z36 1)⟩,⟨Z958,(R (R (R Z5078 u20 20) u84 84) u90 90),Z958,Z958⟩,⟨Z1957,(R (R Z5547 u93 93) u117 117),Z1957,Z1957⟩,⟨(R u121 Z2960 121),(R Z6412 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4720 u117 117) u127 127),(R Z7713 u99 99),(R u7 Z316 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5168 u20 20) u84 84) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2166 108),Z5685,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3352,Z6612,Z3352,Z3352⟩⟩,⟨⟨(R Z491 u90 90),Z4887,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u126 Z1541 126),(R Z5302 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u46 Z2456 46),(R Z5852 u127 127),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3609,(R Z6794 u68 68),Z3609,Z3609⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4985,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1749,(R Z5429 u93 93),Z1749,Z1749⟩,⟨(R u56 Z2671 56),Z6126,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3868,Z6905,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z88,Z4342,(R Z7360 u28 28),Z88⟩,⟨(R Z1072 u117 117),(R (R (R Z5098 u20 20) u84 84) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1992 7),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3059 121),(R Z6456 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4753 u20 20) u84 84),(R Z7757 u28 28),(R u71 Z333 71)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z5709,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3390,Z6670,Z3390,Z3390⟩⟩,⟨⟨(R u80 Z573 80),(R (R Z4915 u20 20) u84 84),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5332 u90 90) u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u121 Z2541 121),(R Z5968 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3645,(R Z6827 u68 68),Z3645,Z3645⟩⟩,⟨⟨(R u80 Z799 80),Z5006,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1788,Z5457,Z1788,Z1788⟩,⟨Z2735,Z6180,Z2735,Z2735⟩,⟨(R Z3994 u93 93),(R Z7009 u99 99),(R Z3994 u93 93),(R Z3994 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4486,(R Z7547 u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1112,(R (R Z5117 u20 20) u84 84),Z1112,Z1112⟩,⟨(R u56 Z2044 56),Z5611,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3201 126),Z6512,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4797 u90 90),Z7817,(R u1 Z392 1)⟩,⟨Z1369,(R Z5227 u93 93),Z1369,Z1369⟩,⟨(R u46 Z2302 46),(R (R Z5749 u117 117) u127 127),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3489,(R Z6720 u68 68),Z3489,Z3489⟩⟩,⟨⟨Z620,(R Z4944 u90 90),Z620,Z620⟩,⟨(R u80 Z1642 80),(R Z5361 u90 90),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2598,(R Z6008 u68 68),Z2598,Z2598⟩,⟨Z3703,(R Z6853 u68 68),Z3703,Z3703⟩⟩,⟨⟨(R u1 Z828 1),Z5036,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u108 Z1855 108),Z5492,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2838,Z6252,Z2838,Z2838⟩,⟨Z4092,Z7123,Z4092,Z4092⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4121 u20 20) u84 84),(R Z7138 u99 99),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R Z5043 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,(R (R Z5505 u117 117) u127 127),Z1871,Z1871⟩,⟨(R (R Z2874 u117 117) u120 120),Z6272,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4525,(R Z7589 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1121,(R (R Z5125 u20 20) u84 84),Z1121,Z1121⟩,⟨Z2058,Z5625,Z2058,Z2058⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6532,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u1 Z404 1),Z4807,Z7835,(R u1 Z404 1)⟩,⟨Z1376,Z5237,Z1376,Z1376⟩,⟨Z2336,Z5766,Z2336,Z2336⟩,⟨Z3503,(R Z6725 u68 68),Z3503,Z3503⟩⟩,⟨⟨Z632,(R Z4952 u93 93),Z632,Z632⟩,⟨Z1650,(R Z5368 u90 90),Z1650,Z1650⟩,⟨Z2608,(R Z6024 u68 68),Z2608,Z2608⟩,⟨Z3757,(R Z6861 u68 68),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4160 u20 20) u84 84),(R Z7208 u99 99),(R u65 Z25 65)⟩,⟨(R Z913 u84 84),(R (R Z5066 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1923 u117 117),(R Z5530 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2949 121),Z6382,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z296,(R Z4648 u127 127),(R Z7650 u28 28),Z296⟩,⟨(R u7 Z1148 7),(R (R Z5146 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5661,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3323,(R Z6576 u99 99),Z3323,Z3323⟩⟩,⟨⟨Z462,Z4842,Z462,Z462⟩,⟨(R (R Z1442 u84 84) u90 90),Z5285,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2404,Z5821,Z2404,Z2404⟩,⟨Z3566,(R Z6750 u68 68),Z3566,Z3566⟩⟩,⟨⟨(R u80 Z690 80),(R Z4972 u93 93),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1712,(R (R Z5408 u90 90) u117 117),Z1712,Z1712⟩,⟨Z2652,Z6080,Z2652,Z2652⟩,⟨Z3830,Z6889,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4228,Z7267,(R u1 Z41 1)⟩,⟨(R Z968 u84 84),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1971 u110 110),(R (R Z5562 u93 93) u117 117),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6424 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4737 u93 93),(R Z7736 u28 28),(R u71 Z321 71)⟩,⟨(R u56 Z1202 56),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z5692 u127 127),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3372,(R Z6632 u99 99),Z3372,Z3372⟩⟩,⟨⟨Z514,(R Z4903 u127 127),Z514,Z514⟩,⟨Z1556,(R Z5312 u127 127),Z1556,Z1556⟩,⟨(R u80 Z2489 80),(R (R Z5859 u117 117) u127 127),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3615,(R (R Z6808 u28 28) u68 68),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z746 71),Z4991,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1756,Z5436,Z1756,Z1756⟩,⟨Z2680,Z6138,Z2680,Z2680⟩,⟨Z3883,Z6957,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4377 u93 93),Z7503,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,(R (R (R Z5104 u20 20) u84 84) u93 93),Z1077,Z1077⟩,⟨(R u71 Z2007 71),Z5596,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6476,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4760 u20 20) u84 84),(R Z7768 u28 28),(R u7 Z340 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5203 u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2280 108),Z5726,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3425,Z6688,Z3425,Z3425⟩⟩,⟨⟨(R u80 Z584 80),Z4922,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5341 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2560,(R Z5984 u68 68),Z2560,Z2560⟩,⟨Z3656,(R Z6837 u68 68),Z3656,Z3656⟩⟩,⟨⟨(R u80 Z807 80),Z5013,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1819,Z5466,Z1819,Z1819⟩,⟨(R u126 Z2815 126),Z6200,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4022,Z7045,Z4022,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4128 u20 20) u84 84) u90 90),Z7147,(R u1 Z13 1)⟩,⟨(R u65 Z856 65),(R Z5050 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1888,(R Z5511 u93 93),Z1888,Z1888⟩,⟨(R u56 Z2885 56),Z6350,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z268,Z4560,(R Z7594 u28 28),Z268⟩,⟨Z1126,(R (R Z5130 u20 20) u84 84),Z1126,Z1126⟩,⟨(R Z2079 u120 120),Z5632,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6542 u28 28) u99 99),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4814 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1384,Z5252,Z1384,Z1384⟩,⟨(R Z2346 u110 110),Z5772,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3519,(R Z6734 u68 68),Z3519,Z3519⟩⟩,⟨⟨(R Z650 u93 93),Z4956,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1659,(R Z5375 u90 90),Z1659,Z1659⟩,⟨Z2613,Z6032,Z2613,Z2613⟩,⟨Z3778,(R (R Z6867 u68 68) u99 99),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4168 u20 20) u84 84),Z7222,(R u65 Z29 65)⟩,⟨Z917,(R (R Z5071 u20 20) u84 84),Z917,Z917⟩,⟨Z1928,(R Z5537 u93 93),Z1928,Z1928⟩,⟨(R u121 Z2953 121),Z6398,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4668,Z7665,(R u7 Z305 7)⟩,⟨(R u71 Z1163 71),(R (R Z5151 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2128 121),Z5666,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3328,Z6592,Z3328,Z3328⟩⟩,⟨⟨Z479,Z4860,Z479,Z479⟩,⟨(R (R Z1446 u84 84) u90 90),Z5292,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2426 u43 43),(R (R Z5834 u117 117) u127 127),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3579,(R Z6756 u68 68),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z716 7),(R Z4977 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1729,(R Z5419 u93 93),Z1729,Z1729⟩,⟨(R Z2662 u99 99),Z6094,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3858,Z6893,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4274 u90 90),(R Z7275 u99 99),(R u1 Z45 1)⟩,⟨Z1032,(R (R Z5089 u20 20) u84 84),Z1032,Z1032⟩,⟨(R Z1976 u110 110),(R Z5570 u93 93),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z3020 57),Z6432,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4743,(R Z7743 u28 28),(R u71 Z326 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5179 u20 20) u84 84) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z5697 u127 127),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3378,(R Z6646 u99 99),Z3378,Z3378⟩⟩,⟨⟨(R u107 Z529 107),(R (R (R Z4907 u20 20) u84 84) u93 93),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1566,(R Z5319 u90 90),Z1566,Z1566⟩,⟨(R u108 (R u80 Z2499 80) 108),(R (R Z5871 u117 117) u127 127),(R u108 (R u80 Z2499 80) 108),(R u108 (R u80 Z2499 80) 108)⟩,⟨Z3620,(R Z6815 u68 68),Z3620,Z3620⟩⟩,⟨⟨(R u80 Z787 80),Z4996,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1760,Z5446,Z1760,Z1760⟩,⟨(R Z2713 u120 120),Z6150,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3907,Z6973,Z3907,Z3907⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4392 u93 93),Z7517,(R Z162 u20 20)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5109 u20 20) u84 84) u93 93),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),Z5601,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u108 Z3117 108),Z6492,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4764 u20 20) u84 84) u117 117),(R Z7780 u99 99),(R u71 Z363 71)⟩,⟨Z1341,Z5212,Z1341,Z1341⟩,⟨(R u108 Z2286 108),Z5733,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3434,Z6712,Z3434,Z3434⟩⟩,⟨⟨Z599,Z4935,Z599,Z599⟩,⟨Z1634,(R Z5350 u90 90),Z1634,Z1634⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z5992 u28 28) u68 68),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3666,(R (R Z6842 u28 28) u68 68),Z3666,Z3666⟩⟩,⟨⟨Z811,Z5019,Z811,Z811⟩,⟨Z1825,(R Z5472 u127 127),Z1825,Z1825⟩,⟨(R u56 Z2826 56),Z6214,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨(R (R Z4052 u20 20) u84 84),(R Z7088 u99 99),(R (R Z4052 u20 20) u84 84),(R (R Z4052 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4142 u20 20) u84 84),(R Z7155 u99 99),(R u1 Z17 1)⟩,⟨Z881,(R (R (R Z5057 u20 20) u84 84) u90 90),Z881,Z881⟩,⟨Z1897,(R Z5519 u93 93),Z1897,Z1897⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),Z6360,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨Z288,(R Z4576 u117 117),Z7607,Z288⟩,⟨(R u7 Z1132 7),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,(R Z5637 u127 127),Z2083,Z2083⟩,⟨(R u126 Z3306 126),(R Z6550 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4824 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1389,Z5266,Z1389,Z1389⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5779 u117 117),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3528,(R Z6739 u68 68),Z3528,Z3528⟩⟩,⟨⟨(R u46 Z659 46),(R Z4962 u117 117),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u1 Z1672 1),(R Z5390 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2629,Z6052,Z2629,Z2629⟩,⟨Z3803,(R Z6876 u68 68),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4182 u20 20) u84 84),Z7243,(R u65 Z33 65)⟩,⟨(R Z941 u20 20),(R (R (R Z5075 u20 20) u84 84) u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1953,(R Z5543 u93 93),Z1953,Z1953⟩,⟨(R u121 Z2957 121),Z6406,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4707 u127 127),(R Z7692 u28 28),(R u7 Z311 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5156 u20 20) u84 84) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u46 Z2154 46),Z5680,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3339,(R Z6602 u99 99),Z3339,Z3339⟩⟩,⟨⟨Z488,(R Z4867 u127 127),Z488,Z488⟩,⟨(R (R Z1470 u30 30) u61 61),Z5298,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u107 Z2440 107),(R Z5846 u127 127),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3594,(R Z6762 u68 68),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z723 7),Z4981,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1743,(R Z5424 u93 93),Z1743,Z1743⟩,⟨Z2666,Z6118,Z2666,Z2666⟩,⟨Z3862,Z6898,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4307 u90 90),(R Z7322 u28 28),(R u65 Z69 65)⟩,⟨Z1046,(R (R Z5095 u20 20) u84 84),Z1046,Z1046⟩,⟨(R u7 Z1986 7),(R (R Z5577 u93 93) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6448,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4750 u127 127),(R (R Z7752 u28 28) u99 99),(R u71 Z330 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5185 u20 20) u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z5703 u117 117),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3385,Z6656,Z3385,Z3385⟩⟩,⟨⟨Z546,(R (R Z4911 u20 20) u84 84),Z546,Z546⟩,⟨Z1579,(R (R Z5327 u90 90) u93 93),Z1579,Z1579⟩,⟨(R u57 Z2512 57),(R Z5960 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3641,(R Z6821 u68 68),Z3641,Z3641⟩⟩,⟨⟨(R u80 Z796 80),Z5002,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1764,(R Z5453 u127 127),Z1764,Z1764⟩,⟨(R (R Z2717 u84 84) u120 120),Z6164,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3974,(R Z6992 u28 28),Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4415 u93 93),(R Z7529 u28 28),(R Z166 u20 20)⟩,⟨Z1106,(R (R (R (R Z5114 u20 20) u84 84) u93 93) u127 127),Z1106,Z1106⟩,⟨(R u56 Z2036 56),(R Z5607 u127 127),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 Z3197 126),Z6504,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4787 u90 90),Z7806,(R u71 Z370 71)⟩,⟨(R Z1363 u28 28),(R Z5221 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u46 Z2297 46),(R Z5739 u117 117),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3446,(R Z6717 u68 68),Z3446,Z3446⟩⟩,⟨⟨Z612,(R Z4940 u90 90),Z612,Z612⟩,⟨Z1639,(R Z5355 u90 90),Z1639,Z1639⟩,⟨Z2590,(R (R Z6002 u68 68) u99 99),Z2590,Z2590⟩,⟨Z3690,(R Z6848 u68 68),Z3690,Z3690⟩⟩,⟨⟨(R u1 Z823 1),(R Z5032 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1834,(R Z5487 u127 127),Z1834,Z1834⟩,⟨(R u56 Z2832 56),Z6232,(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨(R Z4068 u93 93),Z7102,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4147 u20 20) u84 84),Z7165,(R u65 Z21 65)⟩,⟨Z897,(R (R Z5061 u20 20) u84 84),Z897,Z897⟩,⟨Z1919,(R Z5525 u93 93),Z1919,Z1919⟩,⟨(R u57 Z2941 57),Z6370,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z292,Z4632,(R Z7633 u28 28),Z292⟩,⟨(R u7 Z1141 7),(R (R Z5140 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5655,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3319,(R Z6562 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z452,Z4832,Z452,Z452⟩,⟨Z1393,Z5272,Z1393,Z1393⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5788 u127 127),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3547,(R Z6743 u68 68),Z3547,Z3547⟩⟩,⟨⟨(R u80 Z680 80),(R Z4967 u93 93),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u65 Z1694 65),(R Z5398 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2640,(R Z6064 u28 28),Z2640,Z2640⟩,⟨Z3826,Z6884,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4188 u20 20) u84 84) u127 127),(R Z7252 u28 28),(R u1 Z37 1)⟩,⟨Z961,(R (R (R Z5080 u20 20) u84 84) u90 90),Z961,Z961⟩,⟨Z1962,(R Z5549 u93 93),Z1962,Z1962⟩,⟨(R u121 Z2961 121),Z6416,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4731 u127 127),(R Z7716 u99 99),(R u7 Z317 7)⟩,⟨Z1177,(R (R Z5170 u20 20) u84 84),Z1177,Z1177⟩,⟨(R u108 Z2177 108),(R Z5686 u127 127),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3353,Z6620,Z3353,Z3353⟩⟩,⟨⟨(R Z492 u90 90),(R Z4890 u117 117),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u126 Z1542 126),(R Z5303 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R Z5853 u117 117),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3610,(R Z6795 u68 68),Z3610,Z3610⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4986,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1750,Z5431,Z1750,Z1750⟩,⟨(R u56 Z2672 56),Z6128,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3875,(R Z6910 u99 99),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4344,(R Z7370 u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5100 u20 20) u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1993 7),(R (R Z5586 u93 93) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6460,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z334,(R (R (R Z4754 u20 20) u84 84) u93 93),(R Z7760 u28 28),Z334⟩,⟨(R u57 Z1248 57),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5710,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3412,Z6672,Z3412,Z3412⟩⟩,⟨⟨Z575,(R (R Z4916 u20 20) u84 84),Z575,Z575⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5333 u90 90) u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u121 Z2542 121),(R Z5974 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3647,(R (R Z6829 u28 28) u68 68),Z3647,Z3647⟩⟩,⟨⟨(R u80 Z800 80),Z5007,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1789 u43 43),(R Z5460 u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6184,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z4002,Z7011,Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4490,Z7559,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R (R Z5119 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u56 Z2047 56),Z5612,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3203 126),Z6514,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4798 u90 90) u127 127),(R Z7824 u99 99),(R u1 Z396 1)⟩,⟨Z1370,(R Z5228 u93 93),Z1370,Z1370⟩,⟨(R u46 Z2304 46),(R Z5752 u127 127),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3491,(R (R Z6721 u28 28) u68 68),Z3491,Z3491⟩⟩,⟨⟨Z621,(R Z4945 u90 90),Z621,Z621⟩,⟨Z1643,(R (R Z5362 u90 90) u127 127),Z1643,Z1643⟩,⟨Z2599,(R Z6010 u68 68),Z2599,Z2599⟩,⟨Z3708,(R (R Z6856 u68 68) u99 99),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z840 65),Z5037,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1856,(R Z5493 u127 127),Z1856,Z1856⟩,⟨Z2839,(R Z6256 u28 28),Z2839,Z2839⟩,⟨Z4096,(R Z7128 u28 28),Z4096,Z4096⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4123 u20 20) u84 84),Z7142,(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R Z5046 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1876,(R Z5508 u127 127),Z1876,Z1876⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6276,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4527,(R (R Z7590 u28 28) u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1123,(R (R (R Z5126 u20 20) u84 84) u127 127),Z1123,Z1123⟩,⟨Z2067,Z5626,Z2067,Z2067⟩,⟨Z3231,(R Z6534 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z415 65),Z4811,Z7842,(R u65 Z415 65)⟩,⟨Z1378,Z5240,Z1378,Z1378⟩,⟨(R Z2342 u110 110),(R Z5767 u127 127),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3505,(R Z6726 u68 68),Z3505,Z3505⟩⟩,⟨⟨(R Z646 u93 93),Z4953,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u80 Z1651 80),(R Z5371 u90 90),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2610,(R Z6026 u68 68),Z2610,Z2610⟩,⟨Z3759,(R Z6862 u68 68),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4162 u20 20) u84 84),Z7210,(R u65 Z26 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5067 u20 20) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1924,(R (R Z5531 u93 93) u127 127),Z1924,Z1924⟩,⟨(R u121 Z2950 121),Z6384,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z297,Z4654,Z7659,Z297⟩,⟨(R u7 Z1149 7),(R (R (R Z5147 u20 20) u84 84) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5662 u127 127),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3324,Z6580,Z3324,Z3324⟩⟩,⟨⟨Z467,Z4843,Z467,Z467⟩,⟨(R Z1443 u90 90),Z5286,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2415,(R Z5822 u127 127),Z2415,Z2415⟩,⟨Z3568,(R Z6751 u68 68),Z3568,Z3568⟩⟩,⟨⟨(R u80 Z692 80),(R Z4973 u93 93),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1723,(R (R Z5411 u90 90) u127 127),Z1723,Z1723⟩,⟨Z2657,Z6082,Z2657,Z2657⟩,⟨Z3833,Z6890,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4236,Z7270,(R u1 Z42 1)⟩,⟨Z969,(R (R (R Z5086 u20 20) u84 84) u90 90),Z969,Z969⟩,⟨(R Z1972 u110 110),(R (R Z5565 u93 93) u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6426,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4738,(R Z7739 u28 28),(R u71 Z322 71)⟩,⟨(R Z1203 u20 20),(R (R Z5176 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5693,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3373,(R Z6634 u99 99),Z3373,Z3373⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4904 u20 20) u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1557,(R Z5315 u90 90),Z1557,Z1557⟩,⟨(R u80 Z2490 80),(R Z5864 u117 117),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3616,(R Z6810 u68 68),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z748 71),Z4992,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1757,Z5441,Z1757,Z1757⟩,⟨(R u56 Z2683 56),(R Z6142 u99 99),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3886,Z6959,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4380 u93 93),Z7507,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,(R (R (R Z5105 u20 20) u84 84) u93 93),Z1079,Z1079⟩,⟨(R u71 Z2012 71),(R Z5597 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6484,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4761 u20 20) u84 84),(R Z7769 u99 99),(R u7 Z341 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5206 u90 90),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2281 108),Z5727,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3427,Z6702,Z3427,Z3427⟩⟩,⟨⟨(R u108 (R u80 Z585 80) 108),Z4927,(R u108 (R u80 Z585 80) 108),(R u108 (R u80 Z585 80) 108)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5342 u90 90),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2576,(R Z5986 u68 68),Z2576,Z2576⟩,⟨Z3661,(R (R Z6839 u28 28) u68 68),Z3661,Z3661⟩⟩,⟨⟨(R u80 Z808 80),Z5014,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1821,Z5467,Z1821,Z1821⟩,⟨(R u126 Z2816 126),Z6202,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4026,(R Z7046 u99 99),Z4026,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4130 u20 20) u84 84),Z7150,(R u1 Z14 1)⟩,⟨Z859,(R Z5052 u117 117),Z859,Z859⟩,⟨Z1893,(R Z5513 u93 93),Z1893,Z1893⟩,⟨(R u56 Z2888 56),Z6352,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z269,Z4564,(R Z7595 u28 28),Z269⟩,⟨Z1127,(R (R Z5131 u20 20) u84 84),Z1127,Z1127⟩,⟨(R Z2080 u120 120),Z5633,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z6544 u28 28) u99 99),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4816 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1386,Z5253,Z1386,Z1386⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5773 u127 127),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3521,(R Z6735 u68 68),Z3521,Z3521⟩⟩,⟨⟨(R Z651 u93 93),Z4958,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1663 1),(R Z5376 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2619,Z6036,Z2619,Z2619⟩,⟨Z3780,(R Z6869 u68 68),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4170 u20 20) u84 84),Z7224,(R u65 Z30 65)⟩,⟨Z932,(R (R (R Z5072 u20 20) u84 84) u127 127),Z932,Z932⟩,⟨(R u46 Z1935 46),(R (R Z5538 u93 93) u117 117),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z2954 121),Z6400,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4670 u127 127),(R Z7668 u99 99),(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),(R (R Z5152 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,(R Z5668 u117 117),Z2136,Z2136⟩,⟨Z3331,Z6594,Z3331,Z3331⟩⟩,⟨⟨Z481,Z4861,Z481,Z481⟩,⟨Z1458,(R Z5294 u117 117),Z1458,Z1458⟩,⟨(R Z2427 u43 43),Z5841,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3589,(R (R Z6757 u68 68) u99 99),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4978 u93 93) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1734,(R Z5420 u93 93),Z1734,Z1734⟩,⟨(R Z2663 u99 99),Z6100,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3859,(R Z6894 u99 99),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4284 u90 90),(R Z7276 u99 99),(R u65 Z66 65)⟩,⟨Z1038,(R (R Z5090 u20 20) u84 84),Z1038,Z1038⟩,⟨Z1977,(R (R Z5571 u93 93) u127 127),Z1977,Z1977⟩,⟨(R u57 Z3022 57),Z6440,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4744,(R Z7746 u28 28),(R u71 Z327 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5181 u20 20) u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z5698 u117 117),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3380,(R Z6650 u99 99),Z3380,Z3380⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4908 u20 20) u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1574,(R Z5320 u90 90),Z1574,Z1574⟩,⟨(R u80 Z2500 80),(R Z5954 u68 68),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3632,(R Z6816 u68 68),Z3632,Z3632⟩⟩,⟨⟨(R u80 Z788 80),(R Z4998 u117 117),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1761,Z5447,Z1761,Z1761⟩,⟨(R (R Z2714 u84 84) u120 120),Z6152,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3915,Z6980,Z3915,Z3915⟩⟩⟩,⟨⟨⟨Z163,(R Z4396 u93 93),Z7520,Z163⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5110 u20 20) u84 84) u93 93),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),Z5603,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3119,(R Z6496 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4766 u20 20) u84 84),(R Z7798 u99 99),(R u71 Z364 71)⟩,⟨Z1355,Z5215,Z1355,Z1355⟩,⟨(R u108 Z2288 108),(R Z5734 u117 117),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3441,(R Z6713 u68 68),Z3441,Z3441⟩⟩,⟨⟨Z602,(R Z4937 u90 90),Z602,Z602⟩,⟨(R u80 Z1635 80),(R (R Z5351 u90 90) u127 127),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5996 u68 68),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3668,(R (R Z6843 u28 28) u68 68),Z3668,Z3668⟩⟩,⟨⟨(R u1 Z814 1),(R Z5020 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1828,Z5481,Z1828,Z1828⟩,⟨(R u56 Z2827 56),Z6216,(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨Z4056,Z7090,Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4144 u20 20) u84 84),(R Z7156 u99 99),(R u1 Z18 1)⟩,⟨Z882,(R (R Z5058 u20 20) u84 84),Z882,Z882⟩,⟨Z1899,(R Z5521 u93 93),Z1899,Z1899⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z6362 u28 28),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨Z289,Z4584,(R Z7613 u99 99),Z289⟩,⟨(R u7 Z1135 7),(R (R Z5136 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),(R Z5643 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6552 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4825 u93 93) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1390,(R Z5267 u127 127),Z1390,Z1390⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5782 u127 127),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3531,(R Z6740 u68 68),Z3531,Z3531⟩⟩,⟨⟨(R u46 Z661 46),Z4964,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u1 Z1674 1),(R Z5395 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2632,Z6056,Z2632,Z2632⟩,⟨Z3805,(R Z6877 u68 68),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4183 u20 20) u84 84),(R Z7248 u28 28),(R u65 Z34 65)⟩,⟨(R Z942 u20 20),(R (R (R Z5076 u20 20) u84 84) u90 90),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1954,(R Z5544 u93 93),Z1954,Z1954⟩,⟨(R u121 Z2958 121),Z6408,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4715 u117 117),(R Z7705 u99 99),(R u7 Z314 7)⟩,⟨(R u71 Z1172 71),(R (R Z5165 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2160 u44 44) u58 58),Z5681,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3341,(R Z6604 u99 99),Z3341,Z3341⟩⟩,⟨⟨(R Z489 u90 90),Z4876,(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5299 u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2451 u127 127),(R Z5848 u117 117),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3596,(R (R Z6772 u68 68) u99 99),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z725 7),Z4983,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1744,(R Z5425 u93 93),Z1744,Z1744⟩,⟨(R u56 Z2667 56),Z6120,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3864,Z6899,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4332,(R Z7333 u28 28),(R u65 Z70 65)⟩,⟨Z1047,(R (R Z5096 u20 20) u84 84),Z1047,Z1047⟩,⟨(R u7 Z1987 7),(R (R Z5580 u93 93) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3048 121),Z6450,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4751 u20 20) u84 84),(R (R Z7753 u28 28) u99 99),(R u71 Z331 71)⟩,⟨Z1235,(R (R (R Z5186 u20 20) u84 84) u127 127),Z1235,Z1235⟩,⟨(R u108 (R u107 Z2273 107) 108),(R (R Z5704 u117 117) u127 127),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3386,Z6664,Z3386,Z3386⟩⟩,⟨⟨Z548,(R (R Z4913 u20 20) u84 84),Z548,Z548⟩,⟨(R Z1600 u93 93),(R (R Z5328 u90 90) u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u57 Z2518 57),(R Z5962 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3642,(R (R Z6822 u68 68) u99 99),Z3642,Z3642⟩⟩,⟨⟨(R u80 Z797 80),Z5004,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1771,Z5454,Z1771,Z1771⟩,⟨(R (R Z2718 u84 84) u120 120),Z6168,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨(R (R Z3978 u20 20) u84 84),(R Z6996 u28 28),(R (R Z3978 u20 20) u84 84),(R (R Z3978 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z194,Z4470,(R Z7539 u99 99),Z194⟩,⟨Z1108,(R (R Z5115 u20 20) u84 84),Z1108,Z1108⟩,⟨Z2041,Z5609,Z2041,Z2041⟩,⟨(R u126 Z3199 126),(R Z6506 u99 99),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z387,(R Z4789 u90 90),Z7809,Z387⟩,⟨(R Z1364 u28 28),(R Z5224 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 Z2299 46),(R Z5743 u117 117),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3447,(R Z6718 u68 68),Z3447,Z3447⟩⟩,⟨⟨Z615,(R Z4941 u90 90),Z615,Z615⟩,⟨(R u80 Z1640 80),(R Z5356 u90 90),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2592,(R (R Z6004 u68 68) u99 99),Z2592,Z2592⟩,⟨Z3691,(R (R Z6849 u68 68) u99 99),Z3691,Z3691⟩⟩,⟨⟨(R u1 Z825 1),Z5034,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1837,Z5488,Z1837,Z1837⟩,⟨(R u56 Z2834 56),Z6244,(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z4074,Z7104,Z4074,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4148 u20 20) u84 84),Z7170,(R u65 Z22 65)⟩,⟨Z909,(R (R Z5062 u20 20) u84 84),Z909,Z909⟩,⟨(R Z1920 u117 117),(R Z5526 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2946 57),(R Z6374 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z293,(R Z4636 u117 117),Z7641,Z293⟩,⟨(R u7 Z1143 7),(R (R Z5141 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2115 121),Z5656,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3320,(R Z6566 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z453,(R Z4837 u127 127),Z453,Z453⟩,⟨Z1426,(R Z5273 u117 117),Z1426,Z1426⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5817,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3550,(R Z6745 u68 68),Z3550,Z3550⟩⟩,⟨⟨(R u80 Z681 80),(R Z4968 u93 93),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u65 Z1695 65),(R Z5401 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2643,Z6068,Z2643,Z2643⟩,⟨Z3827,Z6885,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4196,(R Z7255 u28 28),(R u1 Z38 1)⟩,⟨(R Z964 u84 84),(R (R (R Z5081 u20 20) u84 84) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1963,(R (R Z5550 u93 93) u127 127),Z1963,Z1963⟩,⟨(R u121 Z2962 121),Z6418,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4732 u127 127),Z7725,(R u71 Z318 71)⟩,⟨Z1182,(R (R (R Z5171 u20 20) u84 84) u127 127),Z1182,Z1182⟩,⟨(R Z2187 u110 110),Z5687,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3355,Z6622,Z3355,Z3355⟩⟩,⟨⟨Z493,(R Z4893 u127 127),Z493,Z493⟩,⟨(R u126 Z1546 126),(R Z5306 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u108 Z2485 108),Z5855,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3611,(R (R Z6796 u28 28) u68 68),Z3611,Z3611⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4987 u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1752,Z5432,Z1752,Z1752⟩,⟨Z2674,(R Z6130 u28 28),Z2674,Z2674⟩,⟨Z3880,Z6912,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4350,Z7489,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5101 u20 20) u84 84) u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1995 7),Z5587,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3071,Z6464,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4755 u20 20) u84 84),(R Z7761 u28 28),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),(R Z5193 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z5713 u117 117),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3413,Z6680,Z3413,Z3413⟩⟩,⟨⟨(R u108 Z576 108),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R Z1604 u127 127),(R (R Z5335 u90 90) u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2547 121),(R Z5976 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3649,(R Z6831 u68 68),Z3649,Z3649⟩⟩,⟨⟨(R u80 Z803 80),(R Z5008 u117 117),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R Z1790 u43 43),Z5462,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6188,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4006,(R Z7017 u99 99),Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4514,(R Z7568 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1116,(R (R Z5120 u20 20) u84 84),Z1116,Z1116⟩,⟨Z2048,(R Z5613 u117 117),Z2048,Z2048⟩,⟨(R u126 Z3204 126),Z6516,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4799 u93 93),(R Z7825 u99 99),(R u1 Z398 1)⟩,⟨Z1372,(R Z5229 u93 93),Z1372,Z1372⟩,⟨Z2306,Z5761,Z2306,Z2306⟩,⟨Z3498,(R Z6722 u68 68),Z3498,Z3498⟩⟩,⟨⟨Z623,(R Z4946 u90 90),Z623,Z623⟩,⟨(R u80 Z1644 80),(R Z5365 u90 90),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2602,(R Z6012 u68 68),Z2602,Z2602⟩,⟨Z3752,(R Z6857 u68 68),Z3752,Z3752⟩⟩,⟨⟨(R u65 Z843 65),(R Z5038 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u108 Z1858 108),(R Z5495 u117 117),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2842,Z6260,Z2842,Z2842⟩,⟨(R Z4108 u117 117),(R (R Z7130 u28 28) u99 99),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37226 ok37226)
