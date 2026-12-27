import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s32626 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506545) (lf 855760899175481356) (lf 155653)) (node (lf 7046750217) (lf 8412490002516081475612) (lf 8560289158177139441734) (lf 7046750217)) (node (lf 42336231399437) (lf 116555749425210) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030211084363) (lf 1130525561656688652) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1155085) (lf 918834388602028086) (lf 828753601236353050) (lf 1155085)) (node (lf 4362477585) (lf 963856089278496796) (lf 4362477585) (lf 4362477585)) (node (lf 119311307530437) (lf 12885819456) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147479) (lf 1130514568285077542) (lf 8121147479) (lf 8121147479))) (node (node (lf 1745053) (lf 9329049690) (lf 1071947978161569828) (lf 1745053)) (node (lf 11732417495893935505438) (lf 900814490990870572) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6510321741) (lf 125358016593996) (lf 6510321741) (lf 6510321741)) (node (lf 3178761) (lf 5682227753418909384712) (lf 3178761) (lf 3178761))) (node (node (lf 10671579287) (lf 112155286781976) (lf 118758664699946) (lf 10671579287)) (node (lf 8412634141899923931268) (lf 7822338321638029361206) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 129757943210210) (lf 7517061210) (lf 129757943210210) (lf 129757943210210)) (node (lf 3522881) (lf 101164196954120) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1204363) (lf 3391869) (lf 972862191973908502) (lf 1204363)) (node (lf 783720904639398026) (lf 900805692213379100) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989323) (lf 15301640250) (lf 6375989323) (lf 6375989323)) (node (lf 7315693645) (lf 138003206029334) (lf 7315693645) (lf 7315693645))) (node (node (lf 385041) (lf 105557411708935) (lf 101165807468576) (lf 385041)) (node (lf 34638307581975) (lf 125354795368476) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104422856248672326) (lf 9150548940839411433544) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 206716307144808) (lf 16845832240) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 963857191810515078) (lf 15301640199) (lf 1044939574134423588) (lf 963857191810515078)) (node (lf 106115691389089) (lf 963864884297777196) (lf 106115691389089) (lf 106115691389089)) (node (lf 12913153249393756454942) (lf 1008922871206723668) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162391) (lf 7231799291609604079624) (lf 3162391) (lf 3162391))) (node (node (lf 87046200935750735069642768) (lf 918844280247222296) (lf 127555697705008) (lf 87046200935750735069642768)) (node (lf 7896134315035445444742) (lf 1026920777310224438) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407277777063) (lf 125351842627684) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391821) (lf 7305766411889671651336) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221568645) (lf 7516389383) (lf 8560036930209727168534) (lf 13221568645)) (node (lf 130303739125901) (lf 864776896402423836) (lf 130303739125901) (lf 130303739125901)) (node (lf 15101190345) (lf 7822338327135587500096) (lf 15101190345) (lf 15101190345)) (node (lf 131407076245678) (lf 1130531060154433562) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695903) (lf 13422878792) (lf 999887084515098656) (lf 1695903)) (node (lf 135801968320663) (lf 8264961094718503436332) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061472918) (lf 13422641224) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1007675) (lf 16846094520) (lf 1007675) (lf 1007675))) (node (node (lf 85772310036618) (lf 1106032) (lf 855775192826642470) (lf 85772310036618)) (node (lf 14161584323) (lf 1026915280557473836) (lf 14161584323) (lf 14161584323)) (node (lf 141302345490649) (lf 116555749605460) (lf 141302345490649) (lf 141302345490649)) (node (lf 3178785) (lf 7305631303900850290696) (lf 3178785) (lf 3178785))) (node (node (lf 1335331) (lf 116555749425176) (lf 891820490707484740) (lf 1335331)) (node (lf 110514274869385) (lf 100063075188790) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870067985174806694) (lf 16845283376) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490139) (lf 972888579313844232) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4899151881) (lf 819749693805658123) (lf 8560145016600784257046) (lf 4899151881)) (node (lf 7449600047) (lf 918820091930968092) (lf 7449600047) (lf 7449600047)) (node (lf 5839151123) (lf 963875880890449984) (lf 5839151123) (lf 5839151123)) (node (lf 2056439) (lf 137999849668644) (lf 2056439) (lf 2056439))) (node (node (lf 1204243) (lf 116557561593940) (lf 7453376406470775062560) (lf 1204243)) (node (lf 34638576050203) (lf 94565516656684) (lf 34638576050203) (lf 34638576050203)) (node (lf 1117015867454554312) (lf 1008918473160212556) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 17248821441) (lf 1130514570432561222) (lf 17248821441) (lf 17248821441))) (node (node (lf 990879889489084556) (lf 10469212184) (lf 8560145025396877279270) (lf 990879889489084556)) (node (lf 112713432342723) (lf 100062672142390) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369789635) (lf 1117010363385987158) (lf 15369789635) (lf 15369789635)) (node (lf 3408183) (lf 7231871349203642138632) (lf 3408183) (lf 3408183))) (node (node (lf 1368103) (lf 15301640216) (lf 8781541996272953114686) (lf 1368103)) (node (lf 8560262138234951729288) (lf 1116998268757737530) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8121032805) (lf 1130525561388253192) (lf 8121032805) (lf 8121032805)) (node (lf 3539301) (lf 693631311650439180) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548883) (lf 3473779) (lf 891813890684928012) (lf 548883)) (node (lf 7046832137) (lf 9150359765465805717532) (lf 8781695125257353756746) (lf 7046832137)) (node (lf 13758980293) (lf 1117010363385823290) (lf 13758980293) (lf 13758980293)) (node (lf 61030076604459) (lf 1130491477466808342) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000833945388945089052676) (lf 963870384875814966) (lf 8191102050933888303130) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 1008892084881145884) (lf 1466419) (lf 1466419)) (node (lf 121510599237829) (lf 8486421118188385828936) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986667575) (lf 1130534359494672422) (lf 7986667575) (lf 7986667575))) (node (node (lf 30238247673875) (lf 1106010) (lf 1044928579017981988) (lf 30238247673875)) (node (lf 105565935550622) (lf 8412634126500250615852) (lf 105565935550622) (lf 105565935550622)) (node (lf 6241755165) (lf 126457528238156) (lf 6241755165) (lf 6241755165)) (node (lf 3178765) (lf 828739306377019400) (lf 3178765) (lf 3178765))) (node (node (lf 14966579351) (lf 126450682773528) (lf 1044936280029069354) (lf 14966579351)) (node (lf 47834058006599) (lf 112162400469046) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892455) (lf 917594) (lf 1892455) (lf 1892455)) (node (lf 3342661) (lf 118756382998536) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597587) (lf 3506557) (lf 747680004066017302) (lf 1597587)) (node (lf 1417261) (lf 85767947239452) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 136347495776314) (lf 7449862223) (lf 7449862223)) (node (lf 15906676909) (lf 1130491477735243802) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187979) (lf 136348770959418) (lf 1044923081459793952) (lf 1187979)) (node (lf 11437512784544503578662) (lf 85769424027676) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311441748119) (lf 9150593976835685220424) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303956185305) (lf 138001997414448) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 153933775577110) (lf 126453166243942) (lf 118760812396580) (lf 153933775577110)) (node (lf 140750441922744) (lf 117659287601196) (lf 140750441922744) (lf 140750441922744)) (node (lf 123160269340878) (lf 14227816532) (lf 123160269340878) (lf 123160269340878)) (node (lf 3326231) (lf 5903651732698609958920) (lf 3326231) (lf 3326231))) (node (node (lf 106113677910173) (lf 1008916274136809496) (lf 1044939574134423600) (lf 106113677910173)) (node (lf 8486466157489704943750) (lf 8486511180285328752694) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143526599) (lf 15301738596) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375445) (lf 8560145008904202862600) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1105927) (lf 819740903148535836) (lf 855766396733620246) (lf 1105927)) (node (lf 129753983303820) (lf 864776897878818844) (lf 129753983303820) (lf 129753983303820)) (node (lf 15101141137) (lf 112163071557696) (lf 15101141137) (lf 15101141137)) (node (lf 1657386792662171752) (lf 1130496975696117792) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1140957193) (lf 112159246467148) (lf 891813892027105312) (lf 1140957193)) (node (lf 9076626847213796245654) (lf 819749697698054188) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136903762043093) (lf 7896161338824648720460) (lf 136903762043093) (lf 136903762043093)) (node (lf 892989) (lf 1130511271360757822) (lf 892989) (lf 892989))) (node (node (lf 33537319477275) (lf 774704900767711256) (lf 1044926379994775590) (lf 33537319477275)) (node (lf 15235342531) (lf 126455380754476) (lf 15235342531) (lf 15235342531)) (node (lf 15101305049) (lf 14227996756) (lf 15101305049) (lf 15101305049)) (node (lf 3227943) (lf 8560009900915381501960) (lf 3227943) (lf 3227943))) (node (node (lf 2886000675) (lf 117655261069336) (lf 1044943977549987910) (lf 2886000675)) (node (lf 128107668906183) (lf 12214730806) (lf 128107668906183) (lf 128107668906183)) (node (lf 57731273498697) (lf 1130488177992351752) (lf 57731273498697) (lf 57731273498697)) (node (lf 3318163) (lf 1044953869933412360) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900799099506311300) (lf 900814492534374444) (lf 8560172038198548529174) (lf 900799099506311300)) (node (lf 12819226791) (lf 918820093407363100) (lf 12819226791) (lf 12819226791)) (node (lf 14430150867) (lf 105560633196608) (lf 14430150867) (lf 14430150867)) (node (lf 2056419) (lf 138001460477988) (lf 2056419) (lf 2056419))) (node (node (lf 1269907) (lf 117656804606038) (lf 8560199065293870940192) (lf 1269907)) (node (lf 4362575931) (lf 7527136367765052981292) (lf 4362575931) (lf 4362575931)) (node (lf 52232909905947) (lf 112157702963276) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195139) (lf 1130534361642156102) (lf 3195139) (lf 3195139))) (node (node (lf 4228128799) (lf 900814488306286616) (lf 8191237165519779430438) (lf 4228128799)) (node (lf 125907840311491) (lf 7379562420672666271798) (lf 125907840311491) (lf 125907840311491)) (node (lf 1035953273856082082) (lf 136353804124246) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391803) (lf 8191102041038283653128) (lf 3391803) (lf 3391803))) (node (node (lf 127005875298467) (lf 136347495825432) (lf 8781695118660283990078) (lf 127005875298467)) (node (lf 58829979639883) (lf 109958679560250) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584161865) (lf 1130534357481406472) (lf 7584161865) (lf 7584161865)) (node (lf 3457383) (lf 8560009903114404757516) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 7453376395475658784780) (lf 1138821)) (node (lf 1400875) (lf 7379517370382741323804) (lf 1400875) (lf 1400875)) (node (lf 14832738501) (lf 7516930106) (lf 14832738501) (lf 14832738501)) (node (lf 1941613) (lf 82471626866710) (lf 1941613) (lf 1941613))) (node (node (lf 112710479126669) (lf 1026920779927552054) (lf 855768595756875802) (lf 112710479126669)) (node (lf 1466515) (lf 85769423896604) (lf 1466515) (lf 1466515)) (node (lf 990910679573217476) (lf 112163608428616) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16577781975) (lf 1130511270018580522) (lf 16577781975) (lf 16577781975))) (node (node (lf 47832447000599) (lf 123154631360608) (lf 14495907876) (lf 47832447000599)) (node (lf 1581121) (lf 112161729380396) (lf 1581121) (lf 1581121)) (node (lf 15101304989) (lf 1117004865827897420) (lf 15101304989) (lf 15101304989)) (node (lf 3293453) (lf 8190984947447971807240) (lf 3293453) (lf 3293453))) (node (node (lf 35736342749209) (lf 900825483422728216) (lf 972885283060613162) (lf 35736342749209)) (node (lf 98531217821735768226848774) (lf 8486457137089800208438) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029808136231) (lf 123152819372128) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342663) (lf 855785093397463048) (lf 3342663) (lf 3342663)))) (node (node (node (lf 872488965) (lf 136348770959367) (lf 882787994900398102) (lf 872488965)) (node (lf 33538124898341) (lf 85769020981276) (lf 33538124898341) (lf 33538124898341)) (node (lf 1958095) (lf 16643981370) (lf 1958095) (lf 1958095)) (node (lf 62129856929895) (lf 1130496975293464602) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695889) (lf 105562445135936) (lf 8191102054232423186464) (lf 1695889)) (node (lf 101717107957911) (lf 10469900316) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441649815) (lf 1026930673720262728) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058410315186392) (lf 16846094384) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1269787) (lf 15435874315) (lf 1071984262045827108) (lf 1269787)) (node (lf 4765294659) (lf 94565516918828) (lf 4765294659) (lf 4765294659)) (node (lf 1008928926440472734) (lf 9150593983432754987092) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3195163) (lf 7305604282303086018568) (lf 3195163) (lf 3195163))) (node (node (lf 123705863938193) (lf 1117002666804314136) (lf 118760543928368) (lf 123705863938193)) (node (lf 57729259986953) (lf 8486529194683838267446) (lf 57729259986953) (lf 57729259986953)) (node (lf 135805726941351) (lf 15435956326) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490133) (lf 8191237149027105013768) (lf 3490133) (lf 3490133)))) (node (node (node (lf 581639) (lf 963856091224653852) (lf 882806692101259286) (lf 581639)) (node (lf 3288719399) (lf 7822320292945868685340) (lf 3288719399) (lf 3288719399)) (node (lf 123159128408208) (lf 8486457142587358347328) (lf 123159128408208) (lf 123159128408208)) (node (lf 1007735) (lf 138001058627616) (lf 1007735) (lf 1007735))) (node (node (lf 3288473609) (lf 112159515033676) (lf 1071957877122252832) (lf 3288473609)) (node (lf 16711622839) (lf 900814488306401324) (lf 16711622839) (lf 16711622839)) (node (lf 123709622493385) (lf 954875278302806092) (lf 123709622493385) (lf 123709622493385)) (node (lf 2056429) (lf 999903578733396030) (lf 2056429) (lf 2056429))) (node (node (lf 10478164998020038606860) (lf 900805692213133336) (lf 909828290939273254) (lf 10478164998020038606860)) (node (lf 1613893) (lf 1116987273641852972) (lf 1613893) (lf 1613893)) (node (lf 17248821409) (lf 1117010363385856086) (lf 17248821409) (lf 17248821409)) (node (lf 3457321) (lf 101164196855816) (lf 3457321) (lf 3457321))) (node (node (lf 12013854883) (lf 7516930072) (lf 130856380727406) (lf 12013854883)) (node (lf 13490495625) (lf 954868679756480570) (lf 13490495625) (lf 13490495625)) (node (lf 7584161895) (lf 1130496974085505032) (lf 7584161895) (lf 7584161895)) (node (lf 3440993) (lf 675616912335618060) (lf 3440993) (lf 3440993)))) (node (node (node (lf 106507) (lf 94567328858156) (lf 1071975468637208598) (lf 106507)) (node (lf 3288719405) (lf 8265096193911231774748) (lf 3288719405) (lf 3288719405)) (node (lf 14430134419) (lf 1008911877164236864) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 138003608223780) (lf 1859763) (lf 1859763))) (node (node (lf 12013723795) (lf 1117010364392734806) (lf 8781650066171335786528) (lf 12013723795)) (node (lf 4362575901) (lf 8265006130714777223212) (lf 4362575901) (lf 4362575901)) (node (lf 104576584825608357357961242) (lf 8486511192379956658252) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293443) (lf 1130534361910591562) (lf 3293443) (lf 3293443))) (node (node (lf 6375596059) (lf 94565113888792) (lf 999917875672891430) (lf 6375596059)) (node (lf 125908377215173) (lf 864791190053584950) (lf 125908377215173) (lf 125908377215173)) (node (lf 107598678076773038304280644) (lf 1117015860944044122) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211583) (lf 828755799051681800) (lf 3211583) (lf 3211583))) (node (node (lf 1035927981061849222) (lf 774704901707366428) (lf 8560199085085080240196) (lf 1035927981061849222)) (node (lf 99740291233317385855918090) (lf 1035940071326974010) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136904835915977) (lf 137998104821772) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457387) (lf 1044912086343516172) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1138823) (lf 3539321) (lf 693636808403271702) (lf 1138823)) (node (lf 90067113590792198824411146) (lf 819740901605031964) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15906480269) (lf 123152416636986) (lf 15906480269) (lf 15906480269)) (node (lf 7315742765) (lf 1130511268676403222) (lf 7315742765) (lf 7315742765))) (node (node (lf 7526974222789667537028) (lf 1116992772206690358) (lf 1044953871141371930) (lf 7526974222789667537028)) (node (lf 1507506) (lf 1008892085552283676) (lf 1507506) (lf 1507506)) (node (lf 47834326425623) (lf 8486457146985404858440) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039929) (lf 1130525563669954602) (lf 2039929) (lf 2039929))) (node (node (lf 84023517546408279781031942) (lf 125353654567012) (lf 14497021988) (lf 84023517546408279781031942)) (node (lf 1441187619047702576) (lf 8486457131592242069548) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1826911) (lf 8412679184486756958292) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 6124994647185017716744) (lf 3244303) (lf 3244303))) (node (node (lf 35736342700049) (lf 1008911876090232856) (lf 104465953177648) (lf 35736342700049)) (node (lf 127007486189767) (lf 8486466144289054965814) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608643271) (lf 136354475212896) (lf 128108608643271) (lf 128108608643271)) (node (lf 3162443) (lf 999900281473581064) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630618117) (lf 117656804573208) (lf 828753600967917590) (lf 4630618117)) (node (lf 26941055082509) (lf 7379562406379015110684) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972615) (lf 8265042170506912530496) (lf 14966972615) (lf 14966972615)) (node (lf 16040902862) (lf 1130511268944838682) (lf 16040902862) (lf 16040902862))) (node (node (lf 1302663) (lf 12886040640) (lf 882793492458635296) (lf 1302663)) (node (lf 101717107859607) (lf 7379517379178834346028) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571270) (lf 9150620998433449492552) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153058409375531192) (lf 104465953628222) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 85232590957989897410068490) (lf 1106026) (lf 7453250308979743342630) (lf 85232590957989897410068490)) (node (lf 5570617411) (lf 1008900882047959084) (lf 5570617411) (lf 5570617411)) (node (lf 1585320401457348640) (lf 125358553464916) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3375389) (lf 6125039683181291503624) (lf 3375389) (lf 3375389))) (node (node (lf 1008894837821505680) (lf 13690830872) (lf 1071984262045827120) (lf 1008894837821505680)) (node (lf 1477237857281671176) (lf 125356540198966) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 9076870068535266394278) (lf 16643981418) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359067) (lf 972886380290555912) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1630343) (lf 85771235967004) (lf 1044936278686892054) (lf 1630343)) (node (lf 4228243499) (lf 9150485866255372320796) (lf 4228243499) (lf 4228243499)) (node (lf 5839167571) (lf 116561118134336) (lf 5839167571) (lf 5839167571)) (node (lf 1007715) (lf 118757994225696) (lf 1007715) (lf 1007715))) (node (node (lf 1187981) (lf 116557561413716) (lf 7305793446681575456800) (lf 1187981)) (node (lf 34638710399019) (lf 94564040261676) (lf 34638710399019) (lf 34638710399019)) (node (lf 1008925627905638600) (lf 8486466156383682871372) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1941725) (lf 138003206406212) (lf 1941725) (lf 1941725))) (node (node (lf 10537361549) (lf 85767946993688) (lf 1071957877524906022) (lf 10537361549)) (node (lf 55531042054213) (lf 918834384642457654) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181475939) (lf 1026938370301657174) (lf 7181475939) (lf 7181475939)) (node (lf 3391789) (lf 1071931485487136776) (lf 3391789) (lf 3391789))) (node (node (lf 1017911383730471075) (lf 1117015860944044056) (lf 8191237178713918963774) (lf 1017911383730471075)) (node (lf 15638143177) (lf 1026926274868150330) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642341) (lf 1130511267736879112) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391845) (lf 972859992279531532) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1155211) (lf 1116987274648551468) (lf 765696601867190298) (lf 1155211)) (node (lf 3288702993) (lf 954848890426392604) (lf 3288702993) (lf 3288702993)) (node (lf 12544308438262509879364) (lf 125357211287616) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 958565) (lf 138001058676774) (lf 958565) (lf 958565))) (node (node (lf 14295474323) (lf 125353654517850) (lf 101166210138148) (lf 14295474323)) (node (lf 35738356244527) (lf 864785693971841068) (lf 35738356244527) (lf 35738356244527)) (node (lf 6241869909) (lf 8486529206778466173004) (lf 6241869909) (lf 6241869909)) (node (lf 3482023) (lf 1130531064717836382) (lf 3482023) (lf 3482023))) (node (node (lf 10805829787) (lf 918834384642424856) (lf 8781695105466144456742) (lf 10805829787)) (node (lf 125907840311429) (lf 900819987072614454) (lf 125907840311429) (lf 125907840311429)) (node (lf 130307766132963) (lf 15301640282) (lf 130307766132963) (lf 130307766132963)) (node (lf 3408193) (lf 972870987127537672) (lf 3408193) (lf 3408193))) (node (node (lf 2617548809) (lf 7822194192156302082076) (lf 8781695121958818873412) (lf 2617548809)) (node (lf 113263389532298) (lf 13690830906) (lf 113263389532298) (lf 113263389532298)) (node (lf 128108541542600) (lf 138001058463756) (lf 128108541542600) (lf 128108541542600)) (node (lf 3408241) (lf 7453250294686092181516) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 286725) (lf 3359091) (lf 118756651433996) (lf 286725)) (node (lf 3288637449) (lf 8486276978811053899804) (lf 8781650087062056714310) (lf 3288637449)) (node (lf 51132458639373) (lf 1117009263874179130) (lf 51132458639373) (lf 51132458639373)) (node (lf 61030211084331) (lf 1044912087619141644) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 42333143932933) (lf 918834388870463542) (lf 7010510430214329516058) (lf 42333143932933)) (node (lf 7583834161) (lf 963856089681149980) (lf 7583834161) (lf 7583834161)) (node (lf 14564368595) (lf 136352327729216) (lf 14564368595) (lf 14564368595)) (node (lf 8121147447) (lf 138003206160422) (lf 8121147447) (lf 8121147447))) (node (node (lf 1745029) (lf 136348502523994) (lf 93461709930532) (lf 1745029)) (node (lf 11732417495893667069982) (lf 9150485875051465343020) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6510321693) (lf 1035940071595622476) (lf 6510321693) (lf 6510321693)) (node (lf 3211529) (lf 630578717038575624) (lf 3211529) (lf 3211529))) (node (node (lf 12819095707) (lf 116553870163992) (lf 1044928579018031146) (lf 12819095707)) (node (lf 8412670170696942895236) (lf 7896125297933001785398) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 127558718603460) (lf 136347495776346) (lf 127558718603460) (lf 127558718603460)) (node (lf 3547567) (lf 855758700152225800) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 3416479) (lf 8191048005539336503318) (lf 1335435)) (node (lf 95669055742090) (lf 918820090991296540) (lf 95669055742090) (lf 95669055742090)) (node (lf 7449731147) (lf 126450951569466) (lf 7449731147) (lf 7449731147)) (node (lf 7315693613) (lf 1130525562327777302) (lf 7315693613) (lf 7315693613))) (node (node (lf 647185) (lf 9328869434) (lf 909815090625413152) (lf 647185)) (node (lf 65425170161687) (lf 1035913683719208988) (lf 65425170161687) (lf 65425170161687)) (node (lf 12618104422856248672278) (lf 117661166649416) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303956299961) (lf 104461456883760) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 963870385950048390) (lf 15301640203) (lf 1071961172301299748) (lf 963870385950048390)) (node (lf 141300197744825) (lf 963864885371519020) (lf 141300197744825) (lf 141300197744825)) (node (lf 12913153249393488019486) (lf 116555346821204) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3211543) (lf 972859992011096072) (lf 3211543) (lf 3211543))) (node (node (lf 87046201075363972919820304) (lf 954873077803057176) (lf 909831583300042800) (lf 87046201075363972919820304)) (node (lf 8486430125394151096454) (lf 100063075057718) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805324288199) (lf 1117018059967381604) (lf 135805324288199) (lf 135805324288199)) (node (lf 3457357) (lf 7453340364479616499720) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1155205) (lf 9060614168) (lf 765694403246637078) (lf 1155205)) (node (lf 11611226252) (lf 8265006121918684200988) (lf 11611226252) (lf 11611226252)) (node (lf 15101173961) (lf 8486421113790339317824) (lf 15101173961) (lf 15101173961)) (node (lf 131407076245678) (lf 1130534358689366042) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695919) (lf 954875280248963148) (lf 1044923081459892256) (lf 1695919)) (node (lf 7010591510958326464662) (lf 8412535047308448284716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 1117002666804641864) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007725) (lf 138003608961118) (lf 1007725) (lf 1007725))) (node (node (lf 86871821664394) (lf 1138800) (lf 909818389160394790) (lf 86871821664394)) (node (lf 15235326147) (lf 9150611975841031946284) (lf 15235326147) (lf 15235326147)) (node (lf 123710025179297) (lf 1117009263874359380) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211553) (lf 7453205256490795139080) (lf 3211553) (lf 3211553))) (node (node (lf 2617548835) (lf 1117009263874179096) (lf 999906881764573252) (lf 2617548835)) (node (lf 14564270279) (lf 1116992771199942710) (lf 14564270279) (lf 14564270279)) (node (lf 1908841) (lf 138002266234954) (lf 1908841) (lf 1908841)) (node (lf 3178845) (lf 8191264170624869285896) (lf 3178845) (lf 3178845)))) (node (node (node (lf 79791760533807327459983364) (lf 819749699509993516) (lf 7305793441184017317910) (lf 79791760533807327459983364)) (node (lf 11745452199) (lf 8265060165114212745244) (lf 11745452199) (lf 11745452199)) (node (lf 6107586627) (lf 117660629778496) (lf 6107586627) (lf 6107586627)) (node (lf 2023651) (lf 138000118136868) (lf 2023651) (lf 2023651))) (node (node (lf 1812127763) (lf 14228185172) (lf 972886381901168672) (lf 1812127763)) (node (lf 94905178124558541550665770) (lf 1116987273641410604) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52233044189211) (lf 1026932871938129996) (lf 52233044189211) (lf 52233044189211)) (node (lf 141303889002688) (lf 138003206422598) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1302559) (lf 819749693805658136) (lf 8781505954281794551846) (lf 1302559)) (node (lf 117111478853827) (lf 100063074795574) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789603) (lf 14362165334) (lf 15369789603) (lf 15369789603)) (node (lf 3424567) (lf 7305658325498614562824) (lf 3424567) (lf 3424567))) (node (node (lf 6912663591) (lf 15435874328) (lf 999917877283504190) (lf 6912663591)) (node (lf 1663051) (lf 12885426234) (lf 1663051) (lf 1663051)) (node (lf 7047258185) (lf 1044909888193232904) (lf 7047258185) (lf 7047258185)) (node (lf 3359079) (lf 828747003226963980) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548899) (lf 3252619) (lf 1044936278015803404) (lf 548899)) (node (lf 1333122667527847972) (lf 94568469331996) (lf 1044957173837004894) (lf 1333122667527847972)) (node (lf 15906480331) (lf 14362001466) (lf 15906480331) (lf 15906480331)) (node (lf 109412288176133265261609034) (lf 137998775910422) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 81000834017446539126980612) (lf 100064618561590) (lf 765696602269892634) (lf 81000834017446539126980612)) (node (lf 3959873587) (lf 1026906483659063324) (lf 3959873587) (lf 3959873587)) (node (lf 14832836821) (lf 918844282260521032) (lf 14832836821) (lf 14832836821)) (node (lf 16712130791) (lf 138000118186026) (lf 16712130791) (lf 16712130791))) (node (node (lf 47830433718291) (lf 1138778) (lf 1071950177184858148) (lf 47830433718291)) (node (lf 105565935485086) (lf 918828889097732140) (lf 105565935485086) (lf 105565935485086)) (node (lf 105180088500219139439820828) (lf 112157703094348) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3195149) (lf 7010393326728413020168) (lf 3195149) (lf 3195149))) (node (node (lf 14966841503) (lf 7114014744) (lf 1071957877793341482) (lf 14966841503)) (node (lf 56630687899719) (lf 7896161326730020814902) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029942616135) (lf 16643981402) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162439) (lf 999873890375565320) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597603) (lf 3539325) (lf 765694402843934742) (lf 1597603)) (node (lf 26941055131685) (lf 1008892084880883740) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695947) (lf 868410) (lf 1695947) (lf 1695947)) (node (lf 15906480301) (lf 137999044345882) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187975) (lf 1105978) (lf 747685502295261216) (lf 1187975)) (node (lf 11437512784544503578646) (lf 1116978477548781596) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610110881991) (lf 123158724870216) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303956185273) (lf 138002265882672) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 153933305790472) (lf 1117019160485757030) (lf 122060286967844) (lf 153933305790472)) (node (lf 140750441922720) (lf 1008900880974168108) (lf 140750441922720) (lf 140750441922720)) (node (lf 1008928926440472734) (lf 8412724220483030745172) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3490073) (lf 6272586614173472079880) (lf 3490073) (lf 3490073))) (node (node (lf 123705863954589) (lf 1035937872303685656) (lf 1071961172301299760) (lf 123705863954589)) (node (lf 1646665) (lf 1008906379606097974) (lf 1646665) (lf 1646665)) (node (lf 131407143526567) (lf 136354743648356) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391829) (lf 7305793433487435923464) (lf 3391829) (lf 3391829)))) (node (node (node (lf 73735) (lf 819740903416971292) (lf 118757322522646) (lf 73735)) (node (lf 15839109260) (lf 9150449837458353291292) (lf 15839109260) (lf 15839109260)) (node (lf 123159128408264) (lf 7896161332227578953792) (lf 123159128408264) (lf 123159128408264)) (node (lf 13577312605488510992432) (lf 87968782352416) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2214731789) (lf 112159514902604) (lf 118759605141536) (lf 2214731789)) (node (lf 9076653869361651826838) (lf 9150404810258172526636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509769) (lf 954875277229064268) (lf 123709622509769) (lf 123709622509769)) (node (lf 761917) (lf 1130512370872401982) (lf 761917) (lf 761917))) (node (node (lf 51129505521691) (lf 819740897712504856) (lf 855785095410728998) (lf 51129505521691)) (node (lf 14161633475) (lf 94565517049900) (lf 14161633475) (lf 14161633475)) (node (lf 15101304993) (lf 136353669906516) (lf 15101304993) (lf 15101304993)) (node (lf 3260711) (lf 747672307484622856) (lf 3260711) (lf 3260711))) (node (node (lf 3422871587) (lf 1117010363385823256) (lf 1071965575314260038) (lf 3422871587)) (node (lf 119310502125705) (lf 136351656640566) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047274597) (lf 1130491476527284232) (lf 7047274597) (lf 7047274597)) (node (lf 3342687) (lf 1071975467697684488) (lf 3342687) (lf 3342687)))) (node (node (node (lf 109960357789828) (lf 954857688062918700) (lf 8191246163922941165590) (lf 109960357789828)) (node (lf 16040452263) (lf 9150503880653881835548) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 1116998268757950528) (lf 14295916739) (lf 14295916739)) (node (lf 2056403) (lf 138001863180324) (lf 2056403) (lf 2056403))) (node (node (lf 1466515) (lf 1026938371845161046) (lf 999917875270238240) (lf 1466515)) (node (lf 4094124077) (lf 7822284272944942678060) (lf 4094124077) (lf 4094124077)) (node (lf 52232909840411) (lf 1117004865827717196) (lf 52232909840411) (lf 52232909840411)) (node (lf 3219847) (lf 138003206455370) (lf 3219847) (lf 3219847))) (node (node (lf 6375612447) (lf 954857684640038936) (lf 972886382303821862) (lf 6375612447)) (node (lf 125908377182403) (lf 7527136373262611120182) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876069) (lf 1026943867054456922) (lf 1876069) (lf 1876069)) (node (lf 3440955) (lf 8560036922513145774088) (lf 3440955) (lf 3440955))) (node (node (lf 127005875364007) (lf 917528) (lf 972886384317087812) (lf 127005875364007)) (node (lf 58829979607107) (lf 13422362682) (lf 58829979607107) (lf 58829979607107)) (node (lf 8121032777) (lf 1130485979237498892) (lf 8121032777) (lf 8121032777)) (node (lf 3359083) (lf 765688905285795852) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 8781559983183671934988) (lf 1204357)) (node (lf 58827831877675) (lf 7822239228152575868956) (lf 58827831877675) (lf 58827831877675)) (node (lf 15906480325) (lf 136347495645242) (lf 15906480325) (lf 15906480325)) (node (lf 7584194667) (lf 137998776008726) (lf 7584194667) (lf 7584194667))) (node (node (lf 112711552835717) (lf 1035927978913873974) (lf 118757590958106) (lf 112711552835717)) (node (lf 12282388643) (lf 1116978477548650524) (lf 12282388643) (lf 12282388643)) (node (lf 1761367) (lf 954873078205808712) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 1130512369530224682) (lf 16577781943) (lf 16577781943))) (node (node (lf 84022336846697872777953286) (lf 15033491552) (lf 127550328537124) (lf 84022336846697872777953286)) (node (lf 35738356260913) (lf 7896161321232462676012) (lf 35738356260913) (lf 35738356260913)) (node (lf 14832804045) (lf 13691125836) (lf 14832804045) (lf 14832804045)) (node (lf 3326221) (lf 8559919828922833928200) (lf 3326221) (lf 3326221))) (node (node (lf 35736342732825) (lf 918839882200645656) (lf 8560172049193664806954) (lf 35736342732825)) (node (lf 98531217821735768159698950) (lf 954863184077553718) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214782563847118798918) (lf 15033253984) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408201) (lf 882806691161735176) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2483101701) (lf 85771235328024) (lf 118757322424342) (lf 2483101701)) (node (lf 24741897609229) (lf 85769423634460) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 7822320312737077985344) (lf 13893198023) (lf 13893198023)) (node (lf 62129856929871) (lf 137999044444186) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1302667) (lf 1035933476740448320) (lf 8560036935707285307424) (lf 1302667)) (node (lf 105015777091751) (lf 136349911810076) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976631495) (lf 9150611991234194735176) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153058410315186360) (lf 138003608223792) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 50031738724379) (lf 15436177510) (lf 765703199339659302) (lf 50031738724379)) (node (lf 5033730115) (lf 1116987273641672748) (lf 5033730115) (lf 5033730115)) (node (lf 122609909481630) (lf 123159530176596) (lf 122609909481630) (lf 122609909481630)) (node (lf 3244315) (lf 972862191034384392) (lf 3244315) (lf 3244315))) (node (node (lf 123708011454621) (lf 13422362648) (lf 999907975236206640) (lf 123708011454621)) (node (lf 57729259970569) (lf 1026920777712959542) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407143297191) (lf 136354877866086) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539285) (lf 8560172030501967134728) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1122439) (lf 85770967400476) (lf 891813891356016662) (lf 1122439)) (node (lf 4228259887) (lf 900805693421453340) (lf 4228259887) (lf 4228259887)) (node (lf 123159128375440) (lf 954868681233039424) (lf 123159128375440) (lf 123159128375440)) (node (lf 974947) (lf 1130507970812559392) (lf 974947) (lf 974947))) (node (node (lf 3288604689) (lf 112159515082828) (lf 972881983854592032) (lf 3288604689)) (node (lf 136902151184567) (lf 918828887084318764) (lf 136902151184567) (lf 136902151184567)) (node (lf 136904298930389) (lf 954875278705459276) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056413) (lf 1130525565012131902) (lf 2056413) (lf 2056413))) (node (node (lf 10478164998020239958028) (lf 918820090991050776) (lf 118759605190694) (lf 10478164998020239958028)) (node (lf 55530505150531) (lf 11543642156) (lf 55530505150531) (lf 55530505150531)) (node (lf 9445746397716005191840) (lf 14362034262) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3522857) (lf 855758700152127496) (lf 3522857) (lf 3522857))) (node (node (lf 15235080355) (lf 737304) (lf 1071984267011932264) (lf 15235080355)) (node (lf 128107668906181) (lf 963875879145439290) (lf 128107668906181) (lf 128107668906181)) (node (lf 66527500755017) (lf 137997836484616) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490145) (lf 6272568601973985820684) (lf 3490145) (lf 3490145)))) (node (node (node (lf 221195) (lf 94567328989228) (lf 8560289131788860375062) (lf 221195)) (node (lf 4362477615) (lf 8412670146501176623132) (lf 4362477615) (lf 4362477615)) (node (lf 963886882651390098) (lf 123158187999296) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1728691) (lf 138004682096676) (lf 1728691) (lf 1728691))) (node (node (lf 14161207443) (lf 14362402902) (lf 8781695102167609573408) (lf 14161207443)) (node (lf 4094009373) (lf 8412580083304722071596) (lf 4094009373) (lf 4094009373)) (node (lf 104576584816600607743361050) (lf 1008918474234003532) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3318163) (lf 138003609223262) (lf 3318163) (lf 3318163))) (node (node (lf 4228112407) (lf 94565516541976) (lf 1044953871946678310) (lf 4228112407)) (node (lf 117111478853765) (lf 8412580088802280210486) (lf 117111478853765) (lf 117111478853765)) (node (lf 107598678076773038304280612) (lf 15033172058) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277119) (lf 7010528434717234380808) (lf 3277119) (lf 3277119))) (node (node (lf 1035927981531652230) (lf 7084324429206577840156) (lf 999917877686157380) (lf 1035927981531652230)) (node (lf 99740291233317385788735498) (lf 112157300195386) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835899593) (lf 1130494775330652172) (lf 136904835899593) (lf 136904835899593)) (node (lf 3285391) (lf 828753600296828940) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 6125012669280108625942) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 9150404801462079504412) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854107422429315212) (lf 123152819290170) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194661) (lf 1130512368188047382) (lf 7584194661) (lf 7584194661))) (node (node (lf 7527046280383705464964) (lf 1116992772475125814) (lf 747685501624156192) (lf 7527046280383705464964)) (node (lf 1499191) (lf 1008892085954936860) (lf 1499191) (lf 1499191)) (node (lf 65427317907527) (lf 9150539933640156676168) (lf 65427317907527) (lf 65427317907527)) (node (lf 1693419988264583272) (lf 1130531061228175402) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 118209782145171) (lf 125353654616164) (lf 127555697704996) (lf 118209782145171)) (node (lf 1441187619047702560) (lf 954857686116761644) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 53332690034775) (lf 963886876006727764) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260687) (lf 675614714117668872) (lf 3260687) (lf 3260687))) (node (node (lf 53328528744465) (lf 1026926274868150296) (lf 107764488110128) (lf 53328528744465)) (node (lf 127008023060679) (lf 963870383332311094) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608643239) (lf 1035953266137808996) (lf 128108608643239) (lf 128108608643239)) (node (lf 3195211) (lf 1044936277747367944) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630814725) (lf 9060433944) (lf 7231871356900223533078) (lf 4630814725)) (node (lf 90673421238059478307651620) (lf 7527136358968959959068) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040714439) (lf 8412616123096857378880) (lf 16040714439) (lf 16040714439)) (node (lf 16040902830) (lf 1130512368456482842) (lf 16040902830) (lf 16040902830))) (node (node (lf 1433735) (lf 918844284206678088) (lf 891800691847594016) (lf 1433735)) (node (lf 135802102669479) (lf 7527091331768779194412) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191327264458147414166) (lf 126457259802696) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056315) (lf 138001461477438) (lf 2056315) (lf 2056315))) (node (node (lf 711654513434574986) (lf 1138794) (lf 8191120071929467584550) (lf 711654513434574986)) (node (lf 6644359235) (lf 9150593961442522431532) (lf 6644359235) (lf 6644359235)) (node (lf 193520556802080) (lf 1035944470044786772) (lf 193520556802080) (lf 193520556802080)) (node (lf 3391773) (lf 720650710391455752) (lf 3391773) (lf 3391773))) (node (node (lf 1008911880453079196) (lf 1008922871206674456) (lf 891817192172601406) (lf 1008911880453079196)) (node (lf 13490512069) (lf 1035927977370370102) (lf 13490512069) (lf 13490512069)) (node (lf 8781695141208057757862) (lf 16643981424) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391835) (lf 8191246156226359771144) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122313) (lf 85771236016156) (lf 1071957876451164182) (lf 1122313)) (node (lf 7449468971) (lf 109961632350236) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 8265105220901695832128) (lf 6107603027) (lf 6107603027)) (node (lf 1007699) (lf 138003206111264) (lf 1007699) (lf 1007699))) (node (node (lf 10805715081) (lf 1008922874092453972) (lf 972885282389524512) (lf 10805715081)) (node (lf 34638710399003) (lf 1026915279751823404) (lf 34638710399003) (lf 34638710399003)) (node (lf 1117015867454570708) (lf 963882477960216652) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 140754267504860) (lf 999906877268279364) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 10805813389) (lf 1026906483658555416) (lf 7305766428382346068006) (lf 10805813389)) (node (lf 55531042086981) (lf 954863182198292534) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778806307) (lf 125358687682646) (lf 6778806307) (lf 6778806307)) (node (lf 3457325) (lf 6272640657369000624136) (lf 3457325) (lf 3457325))) (node (node (lf 6778298403) (lf 15033171992) (lf 8560172060188781084734) (lf 6778298403)) (node (lf 14564270217) (lf 1035933474257109050) (lf 14564270217) (lf 14564270217)) (node (lf 62129454227529) (lf 1130512367248523272) (lf 62129454227529) (lf 62129454227529)) (node (lf 3424613) (lf 693631310845132812) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1269899) (lf 1116987274916986924) (lf 84665616859162) (lf 1269899)) (node (lf 7583703085) (lf 9150539909450900865052) (lf 7583703085) (lf 7583703085)) (node (lf 1531287651155091538) (lf 126456722931776) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 958549) (lf 1130507971215212582) (lf 958549) (lf 958549))) (node (node (lf 1745043) (lf 126452897726554) (lf 855775192826560548) (lf 1745043)) (node (lf 35738356244511) (lf 9150449846254446313516) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241869901) (lf 1026932872340865100) (lf 6241869901) (lf 6241869901)) (node (lf 3514795) (lf 1130534363252768862) (lf 3514795) (lf 3514795))) (node (node (lf 10805829783) (lf 954863182198259736) (lf 855777391849898026) (lf 10805829783)) (node (lf 125908377182341) (lf 900819988146356278) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108474425541) (lf 126451354222682) (lf 128108474425541) (lf 128108474425541)) (node (lf 3440961) (lf 8191120055436793167880) (lf 3440961) (lf 3440961))) (node (node (lf 7046750245) (lf 7895981168451274506268) (lf 8560199086184591867974) (lf 7046750245)) (node (lf 112163810721930) (lf 963886874261880890) (lf 112163810721930) (lf 112163810721930)) (node (lf 1117020816129425608) (lf 1130507969470382092) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3441009) (lf 972870987395973132) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 548871) (lf 3391859) (lf 1044912086343614476) (lf 548871)) (node (lf 7046832165) (lf 774704904928591900) (lf 8781695123058330501190) (lf 7046832165)) (node (lf 12249124504285601153036) (lf 14227767354) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 61030076801099) (lf 1130534357749841932) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 42334217805837) (lf 954863185621057590) (lf 7305658335394219212826) (lf 42334217805837)) (node (lf 7583703057) (lf 9150548916650155622428) (lf 7583703057) (lf 7583703057)) (node (lf 14832804051) (lf 7822338331533634011208) (lf 14832804051) (lf 14832804051)) (node (lf 7986798679) (lf 1130525563401519142) (lf 7986798679) (lf 7986798679))) (node (node (lf 116558702723204) (lf 136348770959450) (lf 855777391849848868) (lf 116558702723204)) (node (lf 11732412989545260630046) (lf 109962706092076) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6241820749) (lf 1035940071998275660) (lf 6241820749) (lf 6241820749)) (node (lf 3227913) (lf 6272523563778688778248) (lf 3227913) (lf 3227913))) (node (node (lf 14966579355) (lf 123151745237016) (lf 891813892698193962) (lf 14966579355)) (node (lf 8412670172896167501956) (lf 8486421108292781178934) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 129757741859012) (lf 868442) (lf 129757741859012) (lf 129757741859012)) (node (lf 3178821) (lf 882780298319101960) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597579) (lf 3441021) (lf 720658406972850198) (lf 1597579)) (node (lf 94569476931722) (lf 954848888547131420) (lf 94569476931722) (lf 94569476931722)) (node (lf 6375989319) (lf 1117019159478976570) (lf 6375989319) (lf 6375989319)) (node (lf 7315497005) (lf 1130531059885998102) (lf 7315497005) (lf 7315497005))) (node (node (lf 647179) (lf 9329000506) (lf 118757993512992) (lf 647179)) (node (lf 65424633159703) (lf 9150620974244193681436) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104419007622332438) (lf 1035937872303833160) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 136905775456441) (lf 138001460478000) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 963870386419851398) (lf 15301959780) (lf 118760543928356) (lf 963870386419851398)) (node (lf 141300197695649) (lf 963864885774172204) (lf 141300197695649) (lf 141300197695649)) (node (lf 12913148743045081579550) (lf 116555749474388) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3227927) (lf 8191029983444245594120) (lf 3227927) (lf 3227927))) (node (node (lf 87046201075363972919787536) (lf 963880277192015896) (lf 118760006991920) (lf 87046201075363972919787536)) (node (lf 8486466154191170060422) (lf 1116992771199811638) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805324288167) (lf 15301689444) (lf 135805324288167) (lf 135805324288167)) (node (lf 3539277) (lf 972881982243979272) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13221601413) (lf 136348502523928) (lf 828755799991205910) (lf 13221601413)) (node (lf 15839109290) (lf 8412580074508629049372) (lf 15839109290) (lf 15839109290)) (node (lf 13758963857) (lf 918839884214009920) (lf 13758963857) (lf 13758963857)) (node (lf 62129856913457) (lf 137999446999072) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7600842271574581133446) (lf 954875280517398604) (lf 855785095008075808) (lf 7600842271574581133446)) (node (lf 9076653869361651925158) (lf 8486322023603420708908) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509781) (lf 13422690376) (lf 123709622509781) (lf 123709622509781)) (node (lf 1007709) (lf 138004280049768) (lf 1007709) (lf 1007709))) (node (node (lf 1286173) (lf 16644104312) (lf 118758396264486) (lf 1286173)) (node (lf 13624729795) (lf 125355869110316) (lf 13624729795) (lf 13624729795)) (node (lf 17248821471) (lf 14227947604) (lf 17248821471) (lf 17248821471)) (node (lf 3244321) (lf 972865489569316872) (lf 3244321) (lf 3244321))) (node (node (lf 2885984291) (lf 14227767320) (lf 909835988728627270) (lf 2885984291)) (node (lf 15638012103) (lf 12214681654) (lf 15638012103) (lf 15638012103)) (node (lf 62129454243941) (lf 1130480481410842632) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244383) (lf 8560199052099731406856) (lf 3244383) (lf 3244383)))) (node (node (node (lf 79174032212100) (lf 94561892663303) (lf 972885281718435862) (lf 79174032212100)) (node (lf 12819226795) (lf 8412634117704157593628) (lf 12819226795) (lf 12819226795)) (node (lf 6107586579) (lf 1008911876090445888) (lf 6107586579) (lf 6107586579)) (node (lf 2023635) (lf 16844718116) (lf 2023635) (lf 2023635))) (node (node (lf 5570256915) (lf 14227767307) (lf 8191246169420499304480) (lf 5570256915)) (node (lf 94905178124558541550665754) (lf 11543199788) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398278171) (lf 1035940071327088716) (lf 51133398278171) (lf 51133398278171)) (node (lf 3162371) (lf 1130525565549002822) (lf 3162371) (lf 3162371))) (node (node (lf 2214846491) (lf 94561892663320) (lf 7305793449980110340134) (lf 2214846491)) (node (lf 125907571876035) (lf 1116992771199549494) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007363) (lf 1117010363386036310) (lf 15504007363) (lf 15504007363)) (node (lf 3522871) (lf 7453232278088559411208) (lf 3522871) (lf 3522871))) (node (node (lf 88859811120685952352403462) (lf 7517061144) (lf 1044953873557291070) (lf 88859811120685952352403462)) (node (lf 58829174317131) (lf 963880277192015930) (lf 58829174317131) (lf 58829174317131)) (node (lf 66528037642313) (lf 1044909888595886088) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408231) (lf 720652909414711308) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 972881982512414732) (lf 77978150488493595035746308)) (node (lf 1333122667527847944) (lf 819740897981153308) (lf 1071984269159415912) (lf 1333122667527847944)) (node (lf 13758980237) (lf 126450683035706) (lf 13758980237) (lf 13758980237)) (node (lf 109412288176133265261609002) (lf 1130494776001740822) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 81000834017453136398098442) (lf 100064886997046) (lf 828755800259641370) (lf 81000834017453136398098442)) (node (lf 1499315) (lf 1035913683048022044) (lf 1499315) (lf 1499315)) (node (lf 14564368581) (lf 918844282663174216) (lf 14564368581) (lf 14564368581)) (node (lf 16712130775) (lf 138001058709546) (lf 16712130775) (lf 16712130775))) (node (node (lf 30238650343447) (lf 1026943869671735392) (lf 12348424228) (lf 30238650343447)) (node (lf 864796144030826654) (lf 918828889500385324) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305045) (lf 1117004865827848268) (lf 15101305045) (lf 15101305045)) (node (lf 3244301) (lf 7305541231908302716936) (lf 3244301) (lf 3244301))) (node (node (lf 8191210140627843104918) (lf 7516667928) (lf 972881984525680682) (lf 8191210140627843104918)) (node (lf 98530627489893313900199942) (lf 8265096208204882935862) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029942616103) (lf 1026943867859796064) (lf 61029942616103) (lf 61029942616103)) (node (lf 3227975) (lf 1044909887320358920) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 82466593603606) (lf 7158066364012550996100)) (node (lf 33538393350187) (lf 1026906483658801180) (lf 33538393350187) (lf 33538393350187)) (node (lf 1695943) (lf 136347495825466) (lf 1695943) (lf 1695943)) (node (lf 130307430383788) (lf 1130494776270176282) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1302673) (lf 1138746) (lf 828753601639006240) (lf 1302673)) (node (lf 11437512780695877238806) (lf 10469851164) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610110881943) (lf 8486529204579442917448) (lf 122610110881943) (lf 122610110881943)) (node (lf 141303956054201) (lf 14496473136) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1261025489527685128) (lf 1117019160754192486) (lf 127557845188644) (lf 1261025489527685128)) (node (lf 140750441873568) (lf 1035922479141044268) (lf 140750441873568) (lf 140750441873568)) (node (lf 123160269340830) (lf 1008922871877861460) (lf 123160269340830) (lf 123160269340830)) (node (lf 3522841) (lf 828747002958528520) (lf 3522841) (lf 3522841))) (node (node (lf 123708011454623) (lf 109958276907032) (lf 118760409694256) (lf 123708011454623)) (node (lf 57729259987013) (lf 9150593966940080570422) (lf 57729259987013) (lf 57729259987013)) (node (lf 127008828350631) (lf 126451354255462) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424597) (lf 7453367386077380771848) (lf 3424597) (lf 3424597)))) (node (node (node (lf 188423) (lf 864776894657298439) (lf 1044917583901753366) (lf 188423)) (node (lf 1433647) (lf 105563585773596) (lf 1433647) (lf 1433647)) (node (lf 1008919579920498832) (lf 8265096213702441074752) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 1657386792662138928) (lf 87969185005600) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 3288473613) (lf 1008918476045942860) (lf 999900283084193824) (lf 3288473613)) (node (lf 9076653868811560468630) (lf 100067101294636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930391) (lf 8265096220299510841420) (lf 136904298930391) (lf 136904298930391)) (node (lf 14020074998952721350716) (lf 1130514569895690302) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 51129505521677) (lf 85765799510040) (lf 882806693175001126) (lf 51129505521677)) (node (lf 15235375299) (lf 1116987273641803820) (lf 15235375299) (lf 15235375299)) (node (lf 17248821465) (lf 117654858448982) (lf 17248821465) (lf 17248821465)) (node (lf 3309863) (lf 765686706262540296) (lf 3309863) (lf 3309863))) (node (node (lf 6644097059) (lf 14362001432) (lf 1044946176573243466) (lf 6644097059)) (node (lf 14564270277) (lf 900825483422728250) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642343) (lf 137997836386312) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375457) (lf 8560289124092278980616) (lf 3375457) (lf 3375457)))) (node (node (node (lf 109960827576454) (lf 954857688331354156) (lf 999917874599149590) (lf 109960827576454)) (node (lf 16040583343) (lf 112160655638556) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 12885639232) (lf 14295916691) (lf 14295916691)) (node (lf 2056371) (lf 138001997414436) (lf 2056371) (lf 2056371))) (node (node (lf 1728659) (lf 1035945571099918422) (lf 1044953871544025120) (lf 1728659)) (node (lf 4094124061) (lf 7896071249239915102252) (lf 4094124061) (lf 4094124061)) (node (lf 50033349713947) (lf 13690945612) (lf 50033349713947) (lf 50033349713947)) (node (lf 3252619) (lf 1130525565817438282) (lf 3252619) (lf 3252619))) (node (node (lf 2080595991) (lf 1008900880973791256) (lf 8191246172719034187814) (lf 2080595991)) (node (lf 117111747322053) (lf 7822284278442500816950) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731139018789) (lf 1035951066443415642) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506491) (lf 8781397851398063046664) (lf 3506491) (lf 3506491))) (node (node (lf 819750800901554310) (lf 16643981336) (lf 8560181070686570725444) (lf 819750800901554310)) (node (lf 99739700883462732043010058) (lf 954875276826345530) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835916005) (lf 1130488178260787212) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391851) (lf 855760899175383052) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 999917873928060940) (lf 1335429)) (node (lf 58827831894059) (lf 7896026204447548293148) (lf 58827831894059) (lf 58827831894059)) (node (lf 13758931085) (lf 737338) (lf 13758931085) (lf 13758931085)) (node (lf 7315742821) (lf 138001058545686) (lf 7315742821) (lf 7315742821))) (node (node (lf 112711552966797) (lf 100064887128118) (lf 1044936278955327514) (lf 112711552966797)) (node (lf 12282388627) (lf 10469720092) (lf 12282388627) (lf 12282388627)) (node (lf 52232641470535) (lf 8265096218100487585864) (lf 52232641470535) (lf 52232641470535)) (node (lf 16577650871) (lf 1130514568553513002) (lf 16577650871) (lf 16577650871))) (node (node (lf 84023517438318590189256710) (lf 15033524320) (lf 130849266073636) (lf 84023517438318590189256710)) (node (lf 35738356260897) (lf 954857685043019820) (lf 35738356260897) (lf 35738356260897)) (node (lf 14832803997) (lf 136353133035596) (lf 14832803997) (lf 14832803997)) (node (lf 3162383) (lf 5682272789415183171592) (lf 3162383) (lf 3162383))) (node (node (lf 53328528777241) (lf 954868679756480536) (lf 8560181056392919564330) (lf 53328528777241)) (node (lf 118210990497987) (lf 9150539923744552026166) (lf 118210990497987) (lf 118210990497987)) (node (lf 108203214782563847118798886) (lf 1117015860944175200) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457353) (lf 891813890416492552) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630585349) (lf 94567328481304) (lf 1044917583901655062) (lf 4630585349)) (node (lf 59926403964941) (lf 1116978477548388380) (lf 59926403964941) (lf 59926403964941)) (node (lf 14966972619) (lf 7896107289032050409536) (lf 14966972619) (lf 14966972619)) (node (lf 62129856929839) (lf 138001058578458) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1433739) (lf 1116998270033264704) (lf 765699900804775968) (lf 1433739)) (node (lf 105015777091735) (lf 819749694074175532) (lf 105015777091735) (lf 105015777091735)) (node (lf 118211661586583) (lf 125357748158536) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315055288) (lf 138004279394352) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 85231410240267290920763402) (lf 9329049706) (lf 828755801064947750) (lf 85231410240267290920763402)) (node (lf 5570601027) (lf 11543461932) (lf 5570601027) (lf 5570601027)) (node (lf 1843297) (lf 1026937270790029396) (lf 1843297) (lf 1843297)) (node (lf 3277083) (lf 8559982879317617229832) (lf 3277083) (lf 3277083))) (node (node (lf 123708011454609) (lf 954875276826345496) (lf 122060286967856) (lf 123708011454609)) (node (lf 1477237857281687620) (lf 1026920778115612726) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 135805189808295) (lf 136347495825514) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359063) (lf 8781532959386884407304) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1237127) (lf 85771235835932) (lf 118759605059606) (lf 1237127)) (node (lf 7449485359) (lf 8265042150715703230492) (lf 7449485359) (lf 7449485359)) (node (lf 123158994157712) (lf 954868681635692608) (lf 123158994157712) (lf 123158994157712)) (node (lf 974931) (lf 1130512368859136032) (lf 974931) (lf 974931))) (node (node (lf 9731940489) (lf 1117004867103031372) (lf 8191210140623480274976) (lf 9731940489)) (node (lf 16711688377) (lf 954857684640153644) (lf 16711688377) (lf 16711688377)) (node (lf 136903762026697) (lf 9150539935839179931724) (lf 136903762026697) (lf 136903762026697)) (node (lf 2105581) (lf 1130531062570352702) (lf 2105581) (lf 2105581))) (node (node (lf 10805813403) (lf 954848888546885656) (lf 999900283486847014) (lf 10805813403)) (node (lf 46734412161093) (lf 136350985551916) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859683) (lf 9150593984532266614870) (lf 1859683) (lf 1859683)) (node (lf 3195179) (lf 118756382900232) (lf 3195179) (lf 3195179))) (node (node (lf 12013887651) (lf 1026943867054456856) (lf 7305793463174249873470) (lf 12013887651)) (node (lf 119310502109321) (lf 105559156588602) (lf 119310502109321) (lf 119310502109321)) (node (lf 8121032807) (lf 138001058430984) (lf 8121032807) (lf 8121032807)) (node (lf 3514795) (lf 675616913140924428) (lf 3514795) (lf 3514795)))) (node (node (node (lf 352267) (lf 94567060602924) (lf 720660605190799386) (lf 352267)) (node (lf 7583703087) (lf 8486457122796149047324) (lf 7583703087) (lf 7583703087)) (node (lf 1744981) (lf 8486529200181396406336) (lf 1744981) (lf 1744981)) (node (lf 1126035161941164210) (lf 1130496976098770982) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 14161240211) (lf 14362435670) (lf 765703198936973348) (lf 14161240211)) (node (lf 1564735) (lf 8486367059599694495788) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 9150593979034708475980) (lf 1810525) (lf 1810525)) (node (lf 3326211) (lf 127557845344360) (lf 3326211) (lf 3326211))) (node (node (lf 6375596055) (lf 1116987273641295896) (lf 8560289140584953397286) (lf 6375596055)) (node (lf 125907571875973) (lf 864791191529979958) (lf 125907571875973) (lf 125907571875973)) (node (lf 107598678076771388835266596) (lf 125351842578522) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3350935) (lf 7231889363602151653384) (lf 3350935) (lf 3350935))) (node (node (lf 8486322024707295297670) (lf 7379472334386467536924) (lf 1044953873959944260) (lf 8486322024707295297670)) (node (lf 927853687049044106) (lf 112157702848570) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1117020816129425608) (lf 1130496974353940492) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3309935) (lf 765688905688498188) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 828747003898052630) (lf 1335431)) (node (lf 90068884532267569981440010) (lf 100066027552796) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 1117015860944044090) (lf 1695823) (lf 1695823)) (node (lf 7584194637) (lf 909809595953266710) (lf 7584194637) (lf 7584194637))) (node (node (lf 7527046286980976582794) (lf 12214919222) (lf 765699900402073632) (lf 7527046286980976582794)) (node (lf 34638307680279) (lf 9150593952646429409308) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232641372183) (lf 116561655005256) (lf 52232641372183) (lf 52232641372183)) (node (lf 1693419988264583272) (lf 1130534359763107882) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 118209782210711) (lf 1117018060974129252) (lf 118760006991908) (lf 118209782210711)) (node (lf 1441187619047604256) (lf 954857686519414828) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 52232909938767) (lf 9150548947436481200212) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293455) (lf 828744803935240200) (lf 3293455) (lf 3293455))) (node (node (lf 53330676293657) (lf 105560632983576) (lf 108863999754288) (lf 53330676293657)) (node (lf 127008023044291) (lf 9150548930943806783542) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805726957799) (lf 9150621013826612281444) (lf 135805726957799) (lf 135805726957799)) (node (lf 3260747) (lf 1071957875511640072) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9463472261) (lf 125351036649479) (lf 972868789043773462) (lf 9463472261)) (node (lf 90673421238059478307651596) (lf 7822284264148849655836) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040845519) (lf 900825486107148352) (lf 16040845519) (lf 16040845519)) (node (lf 131407076245678) (lf 1130514567479771162) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695879) (lf 109960491647048) (lf 909815090625511456) (lf 1695879)) (node (lf 105015642841255) (lf 7822239236948668891180) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002144061571222) (lf 109958679838792) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007723) (lf 138001998348358) (lf 1007723) (lf 1007723))) (node (node (lf 711654513434574986) (lf 136348502524016) (lf 8781415882289246978086) (lf 711654513434574986)) (node (lf 13356277955) (lf 123156845821996) (lf 13356277955) (lf 13356277955)) (node (lf 15101321437) (lf 9150621005030519259220) (lf 15101321437) (lf 15101321437)) (node (lf 3490077) (lf 828750301493461000) (lf 3490077) (lf 3490077))) (node (node (lf 1008911880453079184) (lf 1026937269984591896) (lf 1044939579503476798) (lf 1008911880453079184)) (node (lf 119310502125765) (lf 9150620988537844842550) (lf 119310502125765) (lf 119310502125765)) (node (lf 9076843046387410583718) (lf 137999850315814) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440987) (lf 8560181037701221892104) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1677860873) (lf 1116978478823964700) (lf 972881983183503382) (lf 1677860873)) (node (lf 4228243495) (lf 7822338307344378200092) (lf 4228243495) (lf 4228243495)) (node (lf 5704933395) (lf 8412679173491640680512) (lf 5704933395) (lf 5704933395)) (node (lf 811091) (lf 1130525562998865952) (lf 811091) (lf 811091))) (node (node (lf 1187977) (lf 1026937272333533268) (lf 8191237162221244547104) (lf 1187977)) (node (lf 34638576115755) (lf 1035922479140782124) (lf 34638576115755) (lf 34638576115755)) (node (lf 1117012018962530504) (lf 9150548943038434689100) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 17249018081) (lf 999906877670932548) (lf 17249018081) (lf 17249018081))) (node (node (lf 14832378013) (lf 1035913683047514136) (lf 972881984257245222) (lf 14832378013)) (node (lf 55530505150469) (lf 963870381587251254) (lf 55530505150469) (lf 55530505150469)) (node (lf 7181492323) (lf 9150621006130030886998) (lf 7181492323) (lf 7181492323)) (node (lf 3522861) (lf 747672308155727880) (lf 3522861) (lf 3522861))) (node (node (lf 6778363941) (lf 125351439925272) (lf 972886383914434622) (lf 6778363941)) (node (lf 15638012041) (lf 105560230330426) (lf 15638012041) (lf 15638012041)) (node (lf 7584161893) (lf 1130514566271811592) (lf 7584161893) (lf 7584161893)) (node (lf 3457381) (lf 6125012663782550487052) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1400971) (lf 11543863340) (lf 118757590859802) (lf 1400971)) (node (lf 35737416605713) (lf 116558702215196) (lf 35737416605713) (lf 35737416605713)) (node (lf 1531287650685304900) (lf 12885770304) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2023543) (lf 1130511269750145062) (lf 2023543) (lf 2023543))) (node (node (lf 1286277) (lf 126453166162010) (lf 118758396182564) (lf 1286277)) (node (lf 34638576148527) (lf 105564659515436) (lf 34638576148527) (lf 34638576148527)) (node (lf 6241869853) (lf 1026932872743518284) (lf 6241869853) (lf 6241869853)) (node (lf 3547567) (lf 1130534363923857512) (lf 3547567) (lf 3547567))) (node (node (lf 12819112095) (lf 12214255640) (lf 891806189405732906) (lf 12819112095)) (node (lf 8412670172896167502018) (lf 9150485880549023481910) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130307766132933) (lf 1117019159478976602) (lf 130307766132933) (lf 130307766132933)) (node (lf 3473729) (lf 8560054936911655288840) (lf 3473729) (lf 3473729))) (node (node (lf 3288653833) (lf 774704903854850076) (lf 1044953874094161990) (lf 3288653833)) (node (lf 113263322349706) (lf 1035944469373550650) (lf 113263322349706) (lf 113263322349706)) (node (lf 136355080093896) (lf 1130512367516958732) (lf 136355080093896) (lf 136355080093896)) (node (lf 3457393) (lf 8560054939110678544396) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 286739) (lf 3424627) (lf 1071933684510490636) (lf 286739)) (node (lf 7046733833) (lf 774704905331245084) (lf 1044953874362597450) (lf 7046733833)) (node (lf 12249124504285601103884) (lf 117655261069370) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 61030076801067) (lf 1130488178931875862) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 80999653353768227677749252) (lf 954863185889493046) (lf 7453232287984164061210) (lf 80999653353768227677749252)) (node (lf 62126769446929) (lf 117658213859356) (lf 62126769446929) (lf 62126769446929)) (node (lf 14295916741) (lf 918844281186779208) (lf 14295916741) (lf 14295916741)) (node (lf 7986798647) (lf 1130531060959739942) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 737287) (lf 118758664650788) (lf 1237015)) (node (lf 105565935550638) (lf 918828888023990316) (lf 105565935550638) (lf 105565935550638)) (node (lf 6241820701) (lf 9150621000632472748108) (lf 6241820701) (lf 6241820701)) (node (lf 3326217) (lf 630578717843881992) (lf 3326217) (lf 3326217))) (node (node (lf 12819095703) (lf 125351036928024) (lf 118759605223466) (lf 12819095703)) (node (lf 1630279) (lf 9150503894947532996662) (lf 1630279) (lf 1630279)) (node (lf 129757943210180) (lf 136347495825498) (lf 129757943210180) (lf 129757943210180)) (node (lf 3195205) (lf 891787497708060680) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335443) (lf 3473789) (lf 828750302432985110) (lf 1335443)) (node (lf 95668988559498) (lf 963856087936090140) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449731143) (lf 15435874362) (lf 7449731143) (lf 7449731143)) (node (lf 15906676941) (lf 1130534358420930582) (lf 15906676941) (lf 15906676941))) (node (node (lf 81605370723245044590002182) (lf 9329049658) (lf 999887084515000352) (lf 81605370723245044590002182)) (node (lf 11437260579116744491030) (lf 126454307012636) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 119311441748167) (lf 13422510152) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775325369) (lf 138001863180336) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 18143619768329) (lf 126453166194790) (lf 1044943972181000228) (lf 18143619768329)) (node (lf 106115624272032) (lf 9150548925446248644652) (lf 106115624272032) (lf 106115624272032)) (node (lf 123710025162911) (lf 1117009263874228308) (lf 123710025162911) (lf 123710025162911)) (node (lf 3277079) (lf 8559964864919107715080) (lf 3277079) (lf 3277079))) (node (node (lf 87046201075363972785569808) (lf 109957203165208) (lf 999903577189630000) (lf 87046201075363972785569808)) (node (lf 8486466157489772093574) (lf 12214550582) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 128108608413863) (lf 1117018059967430756) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342675) (lf 8191210127429340741640) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1613957) (lf 1105944) (lf 101165136478230) (lf 1613957)) (node (lf 129753983303820) (lf 864776897476165660) (lf 129753983303820) (lf 129753983303820)) (node (lf 15101173905) (lf 918839884616663104) (lf 15101173905) (lf 15101173905)) (node (lf 62129722695729) (lf 1130494776672829472) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1187857) (lf 963882479503720524) (lf 882806692772347936) (lf 1187857)) (node (lf 9076653869361651925142) (lf 819749697295401004) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441764553) (lf 136352864600136) (lf 119311441764553) (lf 119311441764553)) (node (lf 893021) (lf 138004682702958) (lf 893021) (lf 893021))) (node (node (lf 18143888236557) (lf 16644137080) (lf 999890383049981990) (lf 18143888236557)) (node (lf 14161600707) (lf 9150620983040286703660) (lf 14161600707) (lf 14161600707)) (node (lf 15101321377) (lf 1117009263874408532) (lf 15101321377) (lf 15101321377)) (node (lf 3277089) (lf 8191075019440519381000) (lf 3277089) (lf 3277089))) (node (node (lf 3422855203) (lf 1008923970718318616) (lf 118760544862278) (lf 3422855203)) (node (lf 13490512009) (lf 1116992771199991862) (lf 13490512009) (lf 13490512009)) (node (lf 66527500755045) (lf 1130485978969063432) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277151) (lf 999917873659625480) (lf 3277151) (lf 3277151)))) (node (node (node (lf 900799099506311300) (lf 864785695783780396) (lf 8191237156723686408214) (lf 900799099506311300)) (node (lf 16040452267) (lf 918820093004709916) (lf 16040452267) (lf 16040452267)) (node (lf 102157552558725185994768402) (lf 105560230543424) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023603) (lf 16845832228) (lf 2023603) (lf 2023603))) (node (node (lf 1237139) (lf 14228217940) (lf 8560181050895361425440) (lf 1237139)) (node (lf 94905178115550791936065562) (lf 7379562415175108132908) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 51133398212635) (lf 112157300310092) (lf 51133398212635) (lf 51133398212635)) (node (lf 3187075) (lf 1130531063107223622) (lf 3187075) (lf 3187075))) (node (node (lf 2214846487) (lf 864785690750451736) (lf 972885282792177702) (lf 2214846487)) (node (lf 117111747289283) (lf 12214288438) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007331) (lf 14362214486) (lf 15504007331) (lf 15504007331)) (node (lf 3359035) (lf 972868788104249352) (lf 3359035) (lf 3359035))) (node (node (lf 100617059360931) (lf 868376) (lf 8560289153779092930622) (lf 100617059360931)) (node (lf 58829979623499) (lf 1035937872303685690) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121098345) (lf 1130531058946473992) (lf 8121098345) (lf 8121098345)) (node (lf 3424615) (lf 972865489837752332) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 972885281047347212) (lf 1106053)) (node (lf 1333122667527831560) (lf 7084369465202851627036) (lf 8781695136252470034526) (lf 1333122667527831560)) (node (lf 112713566560397) (lf 7114276922) (lf 112713566560397) (lf 112713566560397)) (node (lf 109412288167125515646877738) (lf 1130496975025029142) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 95118293082253) (lf 1008906381418037302) (lf 101165404913690) (lf 95118293082253)) (node (lf 1466531) (lf 85769021243420) (lf 1466531) (lf 1466531)) (node (lf 14832804037) (lf 9150503904843137646664) (lf 14832804037) (lf 14832804037)) (node (lf 16712130743) (lf 1130507971483648042) (lf 16712130743) (lf 16712130743))) (node (node (lf 47830836387863) (lf 123154362925152) (lf 104457765781540) (lf 47830836387863)) (node (lf 105015575691422) (lf 9150503889449974857772) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101305037) (lf 13691076684) (lf 15101305037) (lf 15101305037)) (node (lf 3260685) (lf 972854494452875272) (lf 3260685) (lf 3260685))) (node (node (lf 1318945) (lf 475160) (lf 8781505956480817807402) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 8412670160794827784246) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273252903) (lf 125359358771296) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260743) (lf 1071931485487235080) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1089541) (lf 9059893259) (lf 101165136379926) (lf 1089541)) (node (lf 26941055131661) (lf 1035913683047759900) (lf 26941055131661) (lf 26941055131661)) (node (lf 1827023) (lf 917562) (lf 1827023) (lf 1827023)) (node (lf 1957999) (lf 765696606900404250) (lf 1957999) (lf 1957999))) (node (node (lf 1433745) (lf 954868683447631936) (lf 972868789714862112) (lf 1433745)) (node (lf 11437512784544503480342) (lf 1116978477548830748) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 135804250415303) (lf 1026930673317609544) (lf 135804250415303) (lf 135804250415303)) (node (lf 136904835801273) (lf 14496522288) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 153933775577096) (lf 15436144742) (lf 130856380121124) (lf 153933775577096)) (node (lf 1597507) (lf 94565114265644) (lf 1597507) (lf 1597507)) (node (lf 123160269275294) (lf 1008922872280514644) (lf 123160269275294) (lf 123160269275294)) (node (lf 3162395) (lf 7010456377123196321800) (lf 3162395) (lf 3162395))) (node (node (lf 106113677893777) (lf 109958679560216) (lf 999906875724562480) (lf 106113677893777)) (node (lf 40136939708425) (lf 123157516910646) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805726941383) (lf 1117019159479058534) (lf 135805726941383) (lf 135805726941383)) (node (lf 3473749) (lf 972885280778911752) (lf 3473749) (lf 3473749)))) (node (node (node (lf 319495) (lf 900805696441352220) (lf 855785094336987158) (lf 319495)) (node (lf 3288719403) (lf 7527172387765978988572) (lf 3288719403) (lf 3288719403)) (node (lf 113263389507728) (lf 8412670166292385923136) (lf 113263389507728) (lf 113263389507728)) (node (lf 1657386792527921200) (lf 137999447097376) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 2214731785) (lf 1026932874287022156) (lf 1044936279357980704) (lf 2214731785)) (node (lf 12953526455) (lf 864785690750566444) (lf 12953526455) (lf 12953526455)) (node (lf 136903762043081) (lf 8486457149184428113996) (lf 136903762043081) (lf 136903762043081)) (node (lf 2105595) (lf 138003206357054) (lf 2105595) (lf 2105595))) (node (node (lf 10478164998020239958042) (lf 864776894657298456) (lf 891813892429758502) (lf 10478164998020239958042)) (node (lf 8338874188302428700867) (lf 11543593004) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101272225) (lf 117655261102166) (lf 15101272225) (lf 15101272225)) (node (lf 3408169) (lf 74770012209160) (lf 3408169) (lf 3408169))) (node (node (lf 11476983971) (lf 7114276888) (lf 127557845844072) (lf 11476983971)) (node (lf 15638012101) (lf 918839882200645690) (lf 15638012101) (lf 15638012101)) (node (lf 62129454243913) (lf 1130494775062216712) (lf 62129454243913) (lf 62129454243913)) (node (lf 3408225) (lf 8781695088973470040072) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1138699) (lf 963864887317676076) (lf 1044953870872936470) (lf 1138699)) (node (lf 1071961176664260774) (lf 954848888949997596) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430134467) (lf 8412724209487914467392) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 138002265882660) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 117656804786262) (lf 8560289137286418513952) (lf 10403111059)) (node (lf 4362575917) (lf 864785692495446060) (lf 4362575917) (lf 4362575917)) (node (lf 104576584825608357357961290) (lf 8412724216084984234060) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3285391) (lf 1130531063375659082) (lf 3285391) (lf 3285391))) (node (node (lf 4228112411) (lf 1026915279751708696) (lf 8560181054193896308774) (lf 4228112411)) (node (lf 125907840344261) (lf 7896071254737473241142) (lf 125907840344261) (lf 125907840344261)) (node (lf 59930162274341) (lf 123152416637018) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522875) (lf 765686706665242632) (lf 3522875) (lf 3522875))) (node (node (lf 1035923583015338118) (lf 6715389547731715719196) (lf 972888583340376132) (lf 1035923583015338118)) (node (lf 99740291179273090748661770) (lf 112156226453562) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108608659657) (lf 1130491476795719692) (lf 128108608659657) (lf 128108608659657)) (node (lf 3441003) (lf 118756651335692) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 1044953870201847820) (lf 1597573)) (node (lf 58827831861283) (lf 819740900128636956) (lf 58827831861283) (lf 58827831861283)) (node (lf 14832738445) (lf 1026943867054456890) (lf 14832738445) (lf 14832738445)) (node (lf 7315742797) (lf 1130507970141470742) (lf 7315742797) (lf 7315742797))) (node (node (lf 6346382602072256233604) (lf 100064887177270) (lf 8191210137324945391642) (lf 6346382602072256233604)) (node (lf 1515699) (lf 8412724189696705167388) (lf 1515699) (lf 1515699)) (node (lf 52232641470487) (lf 8412670170690432434248) (lf 52232641470487) (lf 52232641470487)) (node (lf 1117028512710705334) (lf 138003206193194) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 84023517546408279848181766) (lf 1035953267949748324) (lf 104465953177636) (lf 84023517546408279848181766)) (node (lf 35738356162593) (lf 8265096202707324796972) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832738461) (lf 8265105231896812109908) (lf 14832738461) (lf 14832738461)) (node (lf 3211535) (lf 675614713312362504) (lf 3211535) (lf 3211535))) (node (node (lf 53330676293661) (lf 963875879145439256) (lf 1044953872215113770) (lf 53330676293661)) (node (lf 127007083520195) (lf 116560447045686) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407277777123) (lf 15033303136) (lf 131407277777123) (lf 131407277777123)) (node (lf 3490121) (lf 118759604944904) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2483134469) (lf 116557292929048) (lf 747680004737122326) (lf 2483134469)) (node (lf 33538393350181) (lf 10469457948) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040714443) (lf 900825484630753344) (lf 16040714443) (lf 16040714443)) (node (lf 13503521126143398363182) (lf 1130507970409906202) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1695883) (lf 12886007872) (lf 855771894291759136) (lf 1695883)) (node (lf 135802505339063) (lf 7084369473998944649260) (lf 135802505339063) (lf 135802505339063)) (node (lf 122609976533143) (lf 1035937872975020104) (lf 122609976533143) (lf 122609976533143)) (node (lf 1121531562716496056) (lf 138004682096688) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 85232590831888008332066826) (lf 136348770959466) (lf 7010528451209908797478) (lf 85232590831888008332066826)) (node (lf 5033746499) (lf 8412724198492798189612) (lf 5033746499) (lf 5033746499)) (node (lf 193520556818524) (lf 9150611997831264501844) (lf 193520556818524) (lf 193520556818524)) (node (lf 3293467) (lf 720650709586149384) (lf 3293467) (lf 3293467))) (node (node (lf 864779649745649808) (lf 112157702848536) (lf 127557845188656) (lf 864779649745649808)) (node (lf 12101532526851584983048) (lf 9150611981338590085174) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 9076870068535266394310) (lf 917610) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424599) (lf 7453376393276635529224) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1368199) (lf 1026906486276390940) (lf 999900282413105174) (lf 1368199)) (node (lf 3154468903) (lf 900805694495195164) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 9150539929242110165056) (lf 1728595) (lf 1728595)) (node (lf 974899) (lf 1130514567882424352) (lf 974899) (lf 974899))) (node (node (lf 10805715085) (lf 963886877550231636) (lf 8560145022098342395936) (lf 10805715085)) (node (lf 136352328261814) (lf 963864884029112364) (lf 136352328261814) (lf 136352328261814)) (node (lf 136904298930377) (lf 116561923440716) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105565) (lf 1130534361105285182) (lf 2105565) (lf 2105565))) (node (node (lf 88521223397517) (lf 963856087935844376) (lf 1044936279760633894) (lf 88521223397517)) (node (lf 55530505183301) (lf 864791188308705334) (lf 55530505183301) (lf 55530505183301)) (node (lf 6913040483) (lf 123159664394326) (lf 6913040483) (lf 6913040483)) (node (lf 3309867) (lf 1044909887320260616) (lf 3309867) (lf 3309867))) (node (node (lf 15235113123) (lf 123152819290136) (lf 972885284402790462) (lf 15235113123)) (node (lf 128106595131529) (lf 1008911876090232890) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274569) (lf 1130507969201946632) (lf 7047274569) (lf 7047274569)) (node (lf 3539297) (lf 828744804203675660) (lf 3539297) (lf 3539297)))) (node (node (node (lf 614411) (lf 94567329038380) (lf 7305631313796454940698) (lf 614411)) (node (lf 4362477613) (lf 954848890023739420) (lf 4362477613) (lf 4362477613)) (node (lf 51132995625029) (lf 1026926275673751616) (lf 51132995625029) (lf 51132995625029)) (node (lf 991349) (lf 137999849750566) (lf 991349) (lf 991349))) (node (node (lf 1286291) (lf 123154631229530) (lf 91262686642212) (lf 1286291)) (node (lf 35738356244535) (lf 864785693569187884) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321755) (lf 123158993305676) (lf 6510321755) (lf 6510321755)) (node (lf 3350935) (lf 138004682965102) (lf 3350935) (lf 3350935))) (node (node (lf 6375858207) (lf 11543085080) (lf 8781650069469870669862) (lf 6375858207)) (node (lf 125908377247941) (lf 105565330604086) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678076773038304034852) (lf 1117018059967332442) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3375425) (lf 7305676339897124077576) (lf 3375425) (lf 3375425))) (node (node (lf 3288653861) (lf 7527046286976412385308) (lf 8560289157077627813956) (lf 3288653861)) (node (lf 927853687049044106) (lf 1117004865827602490) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136355080093924) (lf 137998104920076) (lf 136355080093924) (lf 136355080093924)) (node (lf 3375473) (lf 7010528436916257636364) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1597575) (lf 3375485) (lf 7010456384819777716246) (lf 1597575)) (node (lf 96218878664867) (lf 864776894657544220) (lf 96218878664867) (lf 96218878664867)) (node (lf 5302214727) (lf 15033172026) (lf 5302214727) (lf 5302214727)) (node (lf 7584194605) (lf 1130514567211335702) (lf 7584194605) (lf 7584194605))) (node (node (lf 7527046286980775231620) (lf 12214951990) (lf 87964151742496) (lf 7527046286980775231620)) (node (lf 30239992635415) (lf 123155772080156) (lf 30239992635415) (lf 30239992635415)) (node (lf 65427317907479) (lf 963880278534307912) (lf 65427317907479) (lf 65427317907479)) (node (lf 206716307161204) (lf 12349038640) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 819742003734659206) (lf 1117018061242564708) (lf 999903577189629988) (lf 819742003734659206)) (node (lf 1441187618913386528) (lf 116559775957036) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 105784551419033653416149022) (lf 117661971955796) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326223) (lf 7010438362724686807048) (lf 3326223) (lf 3326223))) (node (node (lf 87045020344130017658339344) (lf 12885426200) (lf 14497022000) (lf 87045020344130017658339344)) (node (lf 127008023109831) (lf 117659958689846) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407277777095) (lf 126459138850916) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342667) (lf 7231979435594699227144) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1122437) (lf 125353386082328) (lf 8191102048734865047574) (lf 1122437)) (node (lf 90673421238059478307602444) (lf 7896071240443822080028) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15101190349) (lf 109964048269376) (lf 15101190349) (lf 15101190349)) (node (lf 16040706222) (lf 1130525562596212762) (lf 16040706222) (lf 16040706222))) (node (node (lf 1433759) (lf 1026930675263766600) (lf 118757993611296) (lf 1433759)) (node (lf 105015642742935) (lf 819749696221659180) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076770979996205891734) (lf 1117002666804592712) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007707) (lf 138002266783818) (lf 1007707) (lf 1007707))) (node (node (lf 86871888846986) (lf 136348770959472) (lf 101166210220070) (lf 86871888846986)) (node (lf 13624713411) (lf 1026915280154820652) (lf 13624713411) (lf 13624713411)) (node (lf 15101321433) (lf 126458065109076) (lf 15101321433) (lf 15101321433)) (node (lf 3522845) (lf 7231844327605877866504) (lf 3522845) (lf 3522845))) (node (node (lf 1008911880453062800) (lf 116555346771992) (lf 1071961177267748926) (lf 1008911880453062800)) (node (lf 128106595147973) (lf 126456051843126) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 138000118751274) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473755) (lf 8781541966586139164680) (lf 3473755) (lf 3473755)))) (node (node (node (lf 40133852274697) (lf 10470121500) (lf 8191210135125922136086) (lf 40133852274697)) (node (lf 7449468967) (lf 7896125283639350624284) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 8486466149786613104704) (lf 6107619411) (lf 6107619411)) (node (lf 111830139851395718072385586) (lf 1130534359092019232) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1319057) (lf 1026937272601968724) (lf 8560172043696106668064) (lf 1319057)) (node (lf 34638576115739) (lf 94565114003500) (lf 34638576115739) (lf 34638576115739)) (node (lf 1117015867454570696) (lf 117661435084876) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 17249018049) (lf 1130534361507938372) (lf 17249018049) (lf 17249018049))) (node (node (lf 14832345229) (lf 85769423388696) (lf 8191210143922015158310) (lf 14832345229)) (node (lf 97926090784102505085681668) (lf 100061598400566) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504023779) (lf 126458199326806) (lf 15504023779) (lf 15504023779)) (node (lf 3359031) (lf 828753600028393480) (lf 3359031) (lf 3359031))) (node (node (lf 6778298373) (lf 125351842578456) (lf 8560181067388035842110) (lf 6778298373)) (node (lf 128107668906121) (lf 105560632983610) (lf 128107668906121) (lf 128107668906121)) (node (lf 66527500738633) (lf 138003205914632) (lf 66527500738633) (lf 66527500738633)) (node (lf 3506533) (lf 6272586616372495335436) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1663115) (lf 864791193341919286) (lf 6272640667264605274138) (lf 1663115)) (node (lf 62126769446957) (lf 8265105201110486532124) (lf 62126769446957) (lf 62126769446957)) (node (lf 1531287651155091524) (lf 1116998268758130752) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 8121147495) (lf 1130512369261789222) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295474309) (lf 9329000538) (lf 1044926379994693668) (lf 14295474309)) (node (lf 96111964126363120197550110) (lf 900814490588217388) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510321749) (lf 9150611993433217990732) (lf 6510321749) (lf 6510321749)) (node (lf 3383707) (lf 5534653800828964536328) (lf 3383707) (lf 3383707))) (node (node (lf 14966595743) (lf 105557411708952) (lf 909820588183650346) (lf 14966595743)) (node (lf 7822338331541218279556) (lf 109963377180726) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1062977070778040516) (lf 15435874394) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3506497) (lf 8781415865796572561416) (lf 3506497) (lf 3506497))) (node (node (lf 7046832167) (lf 8264916049926136627228) (lf 1071975471858434118) (lf 7046832167)) (node (lf 1679437) (lf 116555346772026) (lf 1679437) (lf 1679437)) (node (lf 136355080077512) (lf 1130514566540247052) (lf 136355080077512) (lf 136355080077512)) (node (lf 3482023) (lf 101164465389580) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p32626 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21cc3048ebea61f4b5471a4ea1964200149828ea0a61b00fc032530b80fe4c1e21580c4a60b4bc496b826900ae1b4c15992e725860c3c0f680b30182058c0c58183002a00ac0e0816107fa4c149838e4f1c6637dc7328e8b1d663aac0a384eb046627f2983c04d260e4c34985822b045e37c2986c04d261a39ba983c6d302c237d47318e311c923a5474c8239028e13ac4fe5305830e02cc96b93051c1d4aee72880a6a4e7202c3924e518e4a202c38c4dd59baa013412a80d11ca238d495d812701c61c6c9398112a60701cc03a8e30a5df38c40b68e0ea5d301e40ad92c68e43206c3904005800a09a402b866d260607b295dce151d86013421480a6800b1b441348079260209145908015004e00ac97092bb015a03040b1818b02fa026c04b83fd07fe0514002818725dd001601392e10382005436882692602091402b807504b64c1c0268005261a38cc7598eab01c610a4275860907e24ba409b47358fe61cd2986c20304564c2c0328ddca617096c03a84230c122cbc10d87550dd61c5c05380d31c5213ac72e40059cca38ac7228e711cde038c0698004a57709a402b830f05664aec03293099cce3a841018dd4a60f1b441349301048a4c1418782b3057e3852982c02725c200ac060818b030e0ff47098e0b1c0e387c711822b0c1213ac59752efa5de383a981c2b305314aee36780ad01ae4aea979ce6b1b9a0ebc73652ef9c923a2c7188e991d2a034c12a807301c6001621484eb00092c863688b2125e601e49778269048a4c060e78226a5ff0eec1c052fd8b120e4a97dc2b3060d4bbe73992f325de3a240fc8de9007a494a97cc26905914bde0ad81b682af055c09f52f583fa3ada979cb2125e31b4412552ef96421b44976c0d904954bae40d878a8f3b1cc4377c81d0e2d001609b87310e6a1bac37787170f3a029c00283eca5d31cd43f9879ca57b1b3c95e52cb814e4b2c3a0413f80f604fa973c17d06420c2a972c1fd1d114b860c192b69d8f039c08f474b8e4e1fcc3a54b2196424b5c74e8eb7045639ca590cb2125c23b1c16792e5061d4b8659092e506152c869708b20a5cb09a4967ce891d6e4b260fb8e72964321c4967866b0cc202b40c58187030605f477d8e271c86038c9648ef124fe2c82971c12500ce0f1c25c4b219dd2130c24e8b20a5c319ac330818b030e060c77d8e271c8613ac778927f1dd2130c24e8b28a5af01f496b52df881a0fe2932c07f24c91bce379874ca5bb00f403247ed90461fb296dc2b5023d4b5e1328222a59f4b3c72f92d71c8605b47138ec725b30ad41908306a5af4b3c72f816325ab01ec969c155027d4b461ea92bea59f058c0b281671c86389c966c07b01de050a965c81b0e294b267218e5f25924b1403986d309d627f409b81610e6a010c04d86ef07fe1e741f68333082a3b7a964c145028e3814963c043012d4b1621284211dd249fc77852c3815a4b06057830ea57f014c03547fd85a21aca37cc6f90ff94af605792bb865a0c2a91fc041247d4ae6369866b06e2124295bc07b02850c26335866107460e9421c84bc860f0c2405f8306a56b030418552b386da1d9628984908dfb1bf43b252b189921ad2957c1d103a619d2048c51701214ab60f082a8a5571354954c5f10d611a7e23d87b10d3e1bee37d8816a54f140c0ca8538829f04cc0a75297a52e1d9a952c68f0dbe0b4c35a47778efe0c6a37fc6ff0eed4a8e18d82ab25431ddc3afc82d0ebd4a7e33b869ea53b04441554807900e197a3d6c8130f591cae37d872aa537018479152998f821f543b647b9905a1ee294bc82d10191ed641687b4a52b19d4949c027005215a2048c1af01220582948c689251f04442514287850e066418f528d84c60882945c4d30dba1ac2232c45b08ca0d7c006878510361b92944c69b250f14dc22ac81110261f42225c44b01621152942c57f0db21242941c67b08b211e2940c01300520dfa1fac34507e949fe03f8433068a0ff293ec5990ce91ae636e86b8a4f702c406081b8a4f301641d18691074149de02980db00cd49d63c792738fe61c9a938c059086649be1d1926d8b32168c33a526b816e02f401652698d9a1f6c4098824a4cf016421983a0a4cb10d41fe526380b21ac4345868d0751498602980df24bf0f6c033525d81da11ca92dc6630cde12f292cc6df0d71495e34586b6a4ab036c929c05300c906fe9209244837706fc05681baa4a3135c35c524f8c561b6a926c547098310bc22943f580fe10cc1fa44bb8982199425d454b8aa2152c36d524b8a8a14f436d5249885e491e22980ad0a5d49166ee84eb1bc1490e25e84bb0d2214b291ec07f067e48f2296c42d00b20eec19e83a28a5314b40608528a48305fc2a3842f0a5d48fe02980dd07a2019a91ec40908560fd291dc673053148e636683191042208c3bc52378a2e1b6a91ac4fb0d7e0f9c30b84ef0d9a1ee4919c82d103d48c61338222a45f19dc34e8573245b203c3ecc8230fb148ae31592298a1e1b6a913c6bf09f60f9c279413d8882112406240f581ea04f2912c66f0cca16f42db826b03d9488e33b92218d061a7a90fd21f05d20bc4519521f94920bb45ef521d85e20bcc57c521b94920bbc503521988d611b401652178c3e09fc32752158d820a2c17b82e905c5484e27b86bf0a36117c277521183c6082a34dc6770d35) (ReplayFast.packedGroup 6 0x13346a28d9309f24dbe0ce853aa6d301ec769818526bb03a40a14811902620429adc71d014d4d5671b92cd1c2d0f561ea93411c0d1eae41187aaa6a74d0471a534586224d14615534797ba4d165e282f718f91bfe18c86ff0ecd4cf60d9832aa6233b342118ed6a61f01ec1128223004e02fc95b415782f2055a977c5c7245d4b360c092cca57b01ec95e52e980f600c46fd92bd81d205640a0524581ae4ba2761c26d057f10c431f42739c62182471e41bf84e600140df82be9ccf02b406d92bc84e706fc13982bf9cf207dc7334281a48a3722139c26d04e60c2c18781bf057e0a0470ac4310c850a06367832d0cc219ac2d99241098638547619311165109ce13681bf25ae1b3c06081630306061c0c5817d0c864c0c19693150b660c1c14d8afd1d7a3b0c21282730502385471a849d01c6394296dc431018906fe0df92db05664d946e792e78406398296dc1bf00d64b6613686eb061d4b1e212842126b939ae05680b3258d37c6029935a8e9301540c392da8dcf107431f41bf837e09b437386eb818218fa373c1bf04da37c20dfc02f037e1b9c0b1933e8dcf00fc029925518ce0ad49618064837f2d3c017816316424b5c3758749037e319c03d86e7018637c6987830e98cf4cf470381651c1106fe01786eb02c64b346338165037d319e0fe8dc88e93058c724816502ce38c49668e0e8dd700bc59092d725b24b9c05a80c30dce4d0497746e78c1207f40b18dc71bba05b41fe8dc900524ada052c0a70dde1d52017cb2100d63a1c0278255014a034c3758c670e9201dc05387150dce1c249a2802f007a010497892d7267607dc6f88e6b0802022a99dd369267637d29a2c6eb00a6019405680af25864c3e167830a8e931bac3a4806b000a198433485c100a62c8406e806500da004400b803d07ba4bc49aa8b4926a637e621583fc98cf19ac330841d0852109c3a48ee5031614cc297853f097d1d2602980dd078e01b2375d36b00d509e674a927f1d2502960358b2126ca02940dfc1fd1b9502969b28e8704aa05f49738321015e02d40618265060e06dc14d8145014a09e4978809502ae0fe4375874901a237446e481bf0c120a046334749a6064d12375d3031c7a387c6ee80e301a21baa052c0a3014a108c214842725ba4c3c37387090dda490477646ed87f237f41ff8031011109e6190830705364b9c13280c3016a013c12a827907c60ff49a8802925c24c0c05387190dda1d240fe8dd125ba07242c881e484f309e40fe8ddc84f30514190830705364b9c13280c302fa3a1c027825500ee4dbc0ab8df90c1209e49a2c1fd1b8e372407186ea84f303446e481bf04f22cba375c04f014e394438b81fd09261bac6e485330e62491409b4df99c1e37e49a29346a6df01dc0a2817d009e09549b680a70e2e1bac3aa936f1c1e37e40aa9346a6df01dc12a81c90c1207f410d822f1b894db606880cd1b894d4e9a98e6ea6d707dc0fe8dcca6d308e41178e62a6cf036c986536580a64d8e01f935b81ba01929acc7450e0b202c382534f80aa3b1a987c04f04aa1c540538423084e07f496ecddd24fe376a035c06b1d0f01541eac187056a3b1a035c0051d0e0f54706806b02ce05d49ad8e469d0f01bc03980751c5a39d40c1930e87ab031c0688dcf00a64b72035c0051c1a0134590935f04aa029c38a87190dce1bb43a087250f1a4d8c73a806b1c8e05f49738321015e06f42a78e8280d701349af934f024e373c7418053007e01ac1e583d524a60f7c73f8e7d015a02c4743833126b2162c1c9534fa69e013408981150536124c1838311034a14d42948e85093a146c73f8d8524fe1824740536380fa0994111822725e2005400e8e610406373c9b0c0d500c94d7e211842726bb3a0493f8e7ea6b749047424e51809a029c7288118a5bb03440668dcf25ba37ca9a7c0e101c64d3a9acc493093a14cc7425357905a1d9a9aac58d0b223b9a9a9c22904564b5c74a535181a2033496f8dc4a69f4b84716534d81820c3a6fec07f24fe0fe42068dfca697162c6d6534981a603446e5534780ee4bbc71880a70e2e1c6437586ed0e621c9409b811909d6124c2998e98a68b4b5c06380d301a203347248dd11bea05f41908053007a019c03c809b2687110c0de534183064cfe07492b6a67b059c0b68e28a67708ac6f85277807e49da99cc66d0cc205f497382c9061d4cde40e870aa66b4b7c6f952338cbe1b349198802a66737f425b8e00837f06fc6e55331903a1d52997c1b3065912de21c84b6a65b1c5440d8708a65701e401e8096a6530154993c03f00cd4b7e21592dea64b108c2138ee08def1e4405386f70e3d4c8e37693218e32029a98fc0a7071e1c6498ec80b0f194c6e02780511cfd4c6675493178b220cdc1c952df80f24b7a98ac6cf0cda1984164832d060d4c4e19b849d07254c3e95b8265004e089a25bc4b70a654c1621184271d7f3aac93f8ea89bab49fc7724005800a4bc496b8b21260a37547464ea18852490474c4df981c2038c9708e309bab2c84002930504d2015c36780751d4237e4196830706160a6c15f80ad02c6062c0c18e15261a37526fccea11642001498292f104d205f4187829b057e37e470a8057261e05b4071804d019a08bc12d80751d7e037c062841d014e1c643768725023210bc2168ec32623127475e4ebf80fe)) (q (ReplayFast.packedGroup 6 0x44e70d8179270a392406781831d1e1bb438a87191036202c3a0872527420c5c74540e19c3605e40c181630166012c38580e1024e394c77e8259006203a405381410e2a051440d8709010e08cc72240e18e161bb470d818302c6012c070800125d2044c12c92ba81c31c2c97986ed1c36060c0b180c1017e02e4059804b022e0504013802901c20ff408987270fe61c6c3c780a704b2096c0f78ecd1dae16242d993131d951c2e064870a822f05e402d93af03064e8c0a292f30dda04c496981630096029c38d93810fe6045c3b9822f04260c1475253a384b2093c75253818dda386c0bc871b0fe63bf49d289d29dfb4af46f7470b82624b4c0bc80c1017e033c6f792df1dfa395a08bc0c925e61bb470d818302c6030405c804b010e4e04386870b0756202c40e87250e2e045c0538493093a096412d8ecb1dae16cc1d352f3a70a1bb470d8179030a060c0b1804b1da6397474c80cf00ea096497980a70e2a1c6440d880b0e821c949d083171d654bce0c280c1017e4bcc776927f1dca109c31f8efaa5e7030405f841f08463b9477d8ef98b66190a376c6ed030a0a6c9d68e851ce24e1474c813125a6030405f80b90166081c0f68ef900564ec41fe8efb0c123bb2376d3ad0dda4e3a712d3ad258e060c73d938b02624b4c0b180c1017e012c03a8259014e1c64405878d1c4a3a04304863f1d113b9e01892bd1be539b602580350766018a712d3ad258e386c06080b3009649fc1fe8e7f065e0cfc24e838d075e39f2376c0c1017e1bb43c5c4290c7e4b12376d385030638943c5878d1036202c38487191cda3b9c74786ed04b63b5c10393b11da93b9e7368e250f1a202c38c938502f2058c02592f31c92033c1038ee71d3601dc9d880a725fb098474e52f39cda38943c6880b0e3204c4969817902c6030405f804b00ea096405380cf1dce3bf6304863f1cbd39b6712878d10161c640bc818302c6012c9c48e691c8a01d412c80cf014d389670d8e251dfa0304059804b00b639bc93f83fd1cda0cbc19f849d25e60e3277ece251dcd3bbe06080bf017202cc766927f07fa3b2c015832f093a4bf40fa4ee7a70a0a6c70d8179030a060c9668163018202fc05c80b30096198433581ed03e6009c015814107fa051472b8ecd1d2a033c093807504b2029c38a820710363bbc3a085a7033e3b8426182f71cc712746054e25a70a0a6c70d813125a602fc05c804b1c4a1824731820703e63a6c2c485a726263a4a712c29b1c3602fc05c804b03e616249898e251dd239cc2d382071df938962d993b11cda081c7734e1ba75a04c49698179030a060c9668163009638347048e171c464e1406793a31c1e01d412c80a70e32202c3c693b30536386470f86091c4e4ec471282091c25386606080bf017202cc025927f07fa386c015832f067e07d470c8589276f0ebc1c753b58b1207ba9d9d2cd030a388c9d181831c2e4eb470693851c1e09640bc8e09019e058c0258075014e1c6c3f987731c260c5c18153b1818202fc2d08642a75f033c9a48e4ea75b07f49d5c1f91cc94ea621492c4a74f395c93f8e54a74b1d1c39381630166012c0938113022e038428d8141028a06829d0c1630166012c0938113033e03849d053a38842109470f927f1c354e860a281408ddb060c0bc8e53019e06147698163018202cc02592bd01d237ec0a08071028a029c21084250dda3b329cfcea50542384a9ced34517b94b560bc92d48ddf003405386ef0dd14e6e02a817b1d8d4e6638e82190eaf1f243ab539781ce12b29c8d3911c854e561fe8e6ea727030c22944ad80aa06242568120a7230b8474e47918eea1e429c7d2e71ced4cb699680a6a71b1c5c053479d85c2029c3ce8134a717033c0648e4702ae37ca9c4d3851cc54e1e74582e11d494e1603e92caa70719b414c53818096032404380630e0a1c329bfc2e104314df627b845f0a3613c29bdc51b1b1d4de603a8218a6ef0f5440a53759cb6029a9a9c2ef04ee0c7a969c2fd00f64d4c0bc92d28ed3208c3b4535385fa279c96693531c9e049c7095353840639140938e0a85fb0bf471993531c524d946e481fd1c6a38b415c8e07024e279a9a9d3531b924dce0299366a6e338b40fc8e2aa6ab1d5c388c7c90e214c06408877aa597073c13182268ea30ebc71c46f18eae00343e486f08d3b1a7428ec6cd101e208c41043d58ffe1d4217ec3d518564d5403d92cd257a03a40a092b7028a055405f8163030a279c75d82fd0a3a049c0308bc51272198433581110542358c6608e4709860e6c0f9451d8da237145e282a11b9e4c046e68dd1049208cc5a742fd9c4219843358deb1c12388c6e380710196012c03082fd1ac6130c1e18cc085fb4d145e282fd1b0a146c28e92cb0345396e3f9871a9c43388472d81271bbd4d561ea9345268e0bd436793531b92014c01f806501b60caa9a9c93b1c653aee05680b926191a7e33b845b09f21a7a37dc6fb0f6124ee1018e2a87ab0f54615406b80d639da3ddc8230f751d9e1e2844e87ab1d9c63e893912763aec4f393531c6e0c8496183d51c52049c9868dc8a6a703a49a08141256e4d540aa80fd015a394c03281271bad3aee9a98ebaa6d30a0c18c47678d760ba45e2828b05ca1d9c41687cd06220c1c75d9355020e38dc330866b05ae4da428c89e7022236146b184bd0992) (ReplayFast.packedGroup 6 0x1bc40be82e11d9e1bc40be80c10142017c1708e251d95017e06081170142385c9c280b91d26017c74b83c3194e0e841d3833d0b4e3a441d98e9a80bf045c15180a1270a1bc40bf8e9902f6383c0718e931c2e028c0b1804b0cc219ac24984bd0a4a0f0c3e28ca71016017c39281149c2f0a8c06480c1014237f470b8eeb01421bc406082a3019237f470b8e251dc1385e05086f102fe13ac7728ee71de535362a7845281431bc40bf817d02f60a8c0648117270a1ccc0508e6325fa19ac330838709863b4c70b8ed71bf6127496f8efd1a99398e3358661070e130c77c40a18cd61bc40bf866102f60e1c261817d0546032408b938502264e049c482e11cc6028410e4e639cc639ae96f8e00843b39ac77640a1822e4e1415180c90de205fc089817d27120b840bd938101c61ccc05080e126060cdc2758efb0c12087473853899da637ec27593bea703387c96f8dea82273a646fa84eb02251bc69c082a2843b012c01981c50de20872989c3eb07e54bf61708c148e3f1c7c053449f85c2127a70fce2309d6387a969c27908463a72962cecb1da649fc2758ecca4eb09e42758e989dfb18247664ef99c1e3a6424e8d529ddf30541708e0f1d3212742924edf891a138275ac3ff07f13a860258127022939ae33585190cc20e1c2618c15181613ac24e8e1e9277045c9c280e1100b4b4c139c2731c850fce30483f28f1f13ac54a449784b24bf21c8c71910161e34197802b00960ebc9da838e8547045c0708163018202fc02582a31c66125c752817d030e062c0028e4f1c263acc32193b11df2049c07185891d6a3aa41d88425093a045493a8390892f0a8c06080bf092e4c1431f8eb68e4f051c5104497822e4e141518e8b01c238cc17080c1017e125c754927f1d563be475b849f8c1230aa1f5c25905c20024005813907d6087224bc0e1022e4e1498182a31d1609640b1804b014e1c6c3f9877301c20a8c7198117270a3a2c1708163018202fc05c80b300961b4424b8e4f093e3acc0c48e13024e1c9c0a281471bee0914735449fa70a3a2c12c82e1182a0c14275829b1d560ff401581ec892f0e1c330866b02f605fc70984c31cc63aca151c0c1017e18fc9ca80e1022e4e14981804b000a4eec4029395092e127c151475185c22f8a24fc423093d0a8e0708117270a4c0c00293bb02c6012c053871b0fe61dcc15183010ea2080c9c4475181c20b8449d4497840639ca151c117270a00149dd939501c24c0c0b180c10166012c77782a31c86397c9c8817b02fe389c77d80e3258a029c38b8719103a202c398878d027213ac778927f07fa3ba4197833f093a0e341d78ede8547012c0708117272a00149c293bb1dde0c4c9818163018202cc9dc84970c061824303849f014e1c64405878d054638a477e8e3d02f649fc1fe8e071c760cbc19f849d0ea20e3224fd30f08524c4a151c2e1182a4e540708117270a4c0c0b1804b0cc21aec33580a70e2e1c6438d881d10161fcc398878d0ee60c1414d849f1d4205ec0bf82a301c604d427e829d09d2117c3c78eec9d434e143688e45048a38661158ae48547045c70c8e1e853b0a8c14e9232893f030405986690da219e46e18c2107f20ff41b48584892f4c0c0b186610d7619ac7248e311b7e3a840bd817f014e383c74c87170e321c6c071881d10161fcc39887250f8e125c74a827924fe1274261811905ee302a24bc0e309d618143008139026e148429282df0a06127c24b9232a7734c0c0b182fd268a0a6c9dc8e491d4205ec0bf8e0f1d32038c728849d1b0a13ac13c53b985c230aa989c42702fe3752777d385260620164028e531c6e3b5c7478ed302f6385c071931302c64ee4053871910161e347668eef24fe0a6c765849d1ca14e569e38283022e030405f863f000a1b3c0c7832b278e09ec9c293bb01c21b449e293951c863a7412293bca72b045c06080bf017202cc10193cb03da4e249a3802b0c124e529e5c0e1022e4e14981816300964f2c053871b0fe61dcc14d8302a79718cc63e53c984ee32029e3c117018202fc31f80050d9e063c1958c81062e4f161018e68a64b4c94774841f1de14f0e0a3831714994f0638a80a6a77f4b7c76653bd862e0b8456753bba746094c747459f9d6a167c75453b988421094766927f1d954ede9db825f04c239ea9dbce8904ba3b5a97ad2f51d114ece96f8e04a75f4aec7424dd59baa3bb29d6c31718d94e9e74a84eb1afd4e960398e7d1be600d40a38088a74316449db538b8c12303a9c0c0cf01a2393a989c4eb0c123612987c423084e4e9a979c1fd1d494ba63048e8e900b05fc0c58e528e9b208c402865e8e231c443a652bb83fa3aca77ece3f02fe38a2773c0c11c4b02b42a783c308a5386e5d382f718291e3e93f84c318151e2e246837e85ff0b8417f4733818202fc31f472781c601cc09a87330e62202c40e87250e8604540d084930e1714d429446ed85ee263a08bd3ad271d03860b180c1017e02cc0c1818502f24eb470d80e11cf63a147238e251cea4c3c1138229004e00ac0a083fd028a3a0403b8117062e39da08bc1271dce4e2c0cf87470fe61c3c95e80871be5038606080bf270a4bcc08b878b01c1045e03a807100ee37d4089d2df1d2903869c281790306058c02580e11d1e392406781170226029a08bd385018202fc130863f1d39))) (q (q (ReplayFast.packedGroup 6 0x4e5421392f48f9301fc21a83fd067e017c29783f907c60bd409886d30d9e09e474883af25be49042218df502c2392419581471d160c5c51c439180be10d4299849300fe0ff419f832f24fe0bd40258391259603849db80a70e32202c3c692f5272a012c1c68393075e164473e4391886a0e4231bc0c70a4618dc3e4842708464b4c03e92cb278a4d7a3e4c0c71b861f22735c4ab1d2d370e9c2842f0723017c1c8852e8f9318dc06387c91b86031c7358e8380be39fc21c853309563a0a735c05f1cd6030c2999381095607f47584e6b80be4e0421c893a9b8709840b78e7100e6370c9c74e178a7e3a0a6e1c3370096029c38c880b0f1a017c6e147c984c201cc0b7804b014e1c64405878d00be3a5473a8e171d2612dc21c87c91c1d385e02f804b066e370e2c8839309261fd621785328c6f031c29186368f9314cc07182a10e3b124c72846379d3a01f496592f48a4710f4291860784d618fa291c05f087a125c77c4313883e0c4a271c25304ba39da24bc26712750e4629f8e968627028c74a421d81c60a8472840c7a762031c10e839104b63b4c95d831284b7125c039816f04b5125e0648e6a84b73bec12d927f1dca109c03f804b014e1c5440d87091d664b7c21583051c010e46063821d1d3201fc96593ae86031644611421da762031c776821d1da60c04189c0051d090c0606392ba843b4ec40638efb043a4e1424f8e98843b4ebc063d3b1043a031c18983010722032400293888723031c9d8821d06260c04089825b00fe4ea40b880730096029c38a881b0e120014752849727110c161178390860305c403982e109c601fc30380c307fa0cfc197802b04b2084493f93a900961b4405385230e321c6c38e880b0fe61f243c687730fea0c1418092df048e2b9470b86371b8609fc7544e178536015c2c481f09b87012c31b838f04fe0ebc7534607a78e096402b821124fe01fc9d4805f00961b44053871b0fe61dcc18092df247a10ac12383f9018a30bc572844504fe3a9c5f583af1d51148e9d482590096029c38a881b0e123adc03f93b3092f08bc21583919d6a148a189c21d09c64ec410e80c707220c4c089807f01860ff419f832f049a49fc9d4817100e6012c053871910161e3424b9395264616443014497a762044c02592c51cf64e84764431381860934330927f0cd217049d4817100e6012c1708313014e03246fe93b3184e164499a4313849a198433485c102e2125c38d87f30ee6198433485c106263a221c8c21d09c6031c9d883910226096c10e927f00fe4ea40b8807300be012c05387150e32206c4058709272a4b7c91e842b07f20ff41ff801f065e031477e80df0b224e94723460380d639e21c8d3b10cc2087493f86690b82031c0b8807305c2125c1c880c927650e4674482590cc249fc33485c12752012c053871b0fe61dcc189cc2703c60c12063d3b1018e0c4c9c280051d1d0c4e0638ef9062609949798e7a86273be410e807f0c05044e5908ed6818f087403f93b1275205c4039804b018e030c12683f907fa0ffc19f8313270a3a44745803501a2044c05380810e2a206c384933b01150c4e10e807f018e030c1fe802b049a0c4c112839109c74b7c976439184524ec4330821d24fe19a42e093a902e24bd496f8391092f30ac6138631185d0e46039804b014e1c5440d870900fe0fe41ff8133011a37cc0fe8df686274ec474e84e30192044a063c21d00fe4ec49d4817100e6012c063831300ae4e1493a8497014e48f42158e9107220ff2063c07f00be031c0648113044e00749834313a7620bd49db821d00fe4ea40b880730096029c38a881b0e120c4c2718603844e00ac6fc45238062022a274c631154d138e9d893a900e605c417a93b70096029c38a881b0e12198410e927f0cd2170403f92751cea16446138133022610ac0188eb501110c4e03f80731d3a088c113822900560fec73983ff081a00cc0458e04843b13ac10e83131d9a09a4738431389d6385c74a821d049a02bc05d93b11de2370c27184e9275205c4039805f00961aec1708c2b0c06181c75580d1014e1c6c3f987730f8e0c14180829b06220c5c1898e57053a387c09281bd092614d429153c780ba263a712c4930249385e10e84eb1d5602d49658e24843b4ec4275805f278e08749e58e9505c222b44558e17018908769d884eb1de24f1c74a825b275205c4039804b043a029c0688eaa843b4ec427593c71d2a017c10e93cb9d9a4f140028e80843b1c6c3f98773085a3b8405880bd1de2096c0b886610cd60b841828301043a0a6c1888eab062e395c09281bd0a9e12e29e3c4eb00fa4b2c73853c583f239ba9dfc4370c7d4ec69d882bf04d64eba9dcc1fd1d094ed62c48638a7630afc135824d018602d4275817100e63b9c93f83f925be10241fe832f25da18e42c49323272b39fc9c0c1fd1d514c8e025842526463bf2976c0d1019237da77ec04b0f1a0e3c1d78e7d03fa3a9a77cce8b1de707f473a4ee784d639c67558e2583fa3a0249dc07d044e007449d4e179d563a5417a86cf0da2037c06c8e57065637fc1238ded845e4ef249dc6d100fa088c97680c48f8b0e3424981208de308ac0df42a384da18fa070c07d04ce089c015843707f9028e21880a184ce18fa02fc0bf0182038415180c900be37b496f863f1275017e70b8c1500be) (ReplayFast.packedGroup 6 0x96c590800504c207f49af425b8262002c20e82a2826301ac12d92fd02610b7e18b8bd48263002c09893a92622044c769927f084e18da098c00b026209ac37341319dc23b3c0988ee104b601ac02f866d0cc21b3c17082df24820cac13c8bd5059a0c5c25b8e5485bf0b7c9dc8ee085bf002c77081fd258d04c6770825b00161074035813100be1b4c20f842505be3b4c766852f1ca6490403f92df247a0fe429f844302c237ec73e814714a50b7e0058425083e01ac17082df0e4e127a16fc2110da23bb496f82471c0208bc56c42799c3631b212dc00b00d61b3c12d93a904c209e421384231baa490431b832b261e49fc9d68ecc84f33a7403e92cb25c909869828eb684b7002c02f825b1d1e098413c84210a463a62130c42506261f2474c425b883a125a005c2610016096c002860284b73b0c005c26100d601cc0258e7112764e149dd80a70e2e207439887550f36398412d82df25fa044c765927f1d9a319c30483f307e2002400583ff026e086c0a28229045e37ec06c809c85bf096c7308e7100e6012c130893b270a4eec0538717103a1e6c38a881b0e1201ac16f81131d4e3b3403f92df08560c146fd42df9c2e096e7308e7100e6012c130893b270a4eec053871b0fe61f1c0358e9d1d1e3a3412d8ec91d260b7c24a8e9b0c8a362224ac057078a169c1d342df80d6124c73585251d69096e16f893b270a3a3c7308e7100e6012c13093bb014e1c6c3f987c70e2e20743cd805700d6017c36784951c3631b419592411dde096c7128524892b4e14039829b0572398c707853301c61c7216fc93b270a36fc7478e611d3a39c4039804b04c24eec053871b0fe61f1c38b881d0f3601ac35d842f0856096c74a8525066e0fb424d8495182a3614290861705be0b6c3028ebc9cc3370c49dc2611d7e3ac47388073009639849db80a70e361fcc3e3806b00be3aa47448e7f1cea3a0c216893b1d093afe75f82e11d9f07f473d4ebf80d63052758c26125ce39843308669070e170403580c725e93aa60fe82609cc33984738c16f02ca394c7384e619d524e8c130806b00e6012c0538717103a1cc43aa81fd1cf60b8409c8007043208ac7304ea984c2028c779426184c23aa400293ab1ced3aa6761826180d601cc0258ea502de3b8475b8261014e1c5c38d881d0fe61cc43aa879b0f8e3b5c7548ebf1d624e149898e8a9d6310b47528eb702de01ac02f8eb11d663b3c745893b8a4224ec29a80af1b0a10b433486611b12114c31883c50b7235fa76bcee100d63b649c28ed69dc310c4035805f1dc1180e0fe86029d63017c29984ab1d613b8624b8ed69db30e1c33086690b8239dc0638eb69daf4e1c60a4ecfa5fa3a92764cec925fa10b47654ec9885a3a4a1c8c0a707221c5a75ec501246539ae7358e929d6b3b9474c8efb24fe0b849c58eec84b701ac0398efb1d32096c7768ea7866e0fca738c16f02e23b4a70bc06b25f9319e03e92e911fd1e3e1508ba68c6f107402f852f0a7e3b8a1f5c1470f1d0e4640e879a84ab01fc1fc40c78b2235fa035c0c71d4e031c02f86cf00d63ad4134830b061e0acc920832c80d7385c063805f0c6e14bc299849302620e443178eb504aa490429f8e71096e319c98a806b07d607f498243eb80e6012c053871910161c940fe83eb1c26038c7504e718cc219ac25f8e871d790e4631b83911ce20a8c0894e71818e0e4431b805f1ce214ba75ace17018e017c31b853307223b2c2558ece9c2f031c02f86370a5e0e4470b8eb5000a39c275ac39104d6190c2d08ec31d4a082476a4e178c6e0e44063807300963ad408984271c2e09543c6880b0e32029c0b283eb248207f47234eb5818e017c31b852f07220a8c738c53f1d9d394e9208e529c2f017c2978e17065e0cdc73883fd80fe0ff270bc42700be14cc249852f00960e4c2c88e1684ab095412f8e768723031c1c88ea7819e03441f54dfd8c122d821f5d2411c9d0e461c882e107d63a9c063843524fe084409886d30da23aa46fe8081045e49041238e5502c2051c4f84ea7818e0fac393839097d309ac9df472780fe10d41fe833f00be14bc1fc82e104220bd436786d125be490429f8443048e0cac3938e7d17d22b4413f8bcc9cfb0ebc76c47278da604c40b08ea71bee393c1d7872687d7031c02f83eb083a14cc24f8eb51cfa3b8275ac0c707220fac24f841d05c2108c1f48ec90c0e3ad2764c2f500be19b433086cf1d9212dc166934517ba49041954ec985ea1b3c75492411caa0cac2cfc31717b9127e1c3841f264a3b9c15f43eb8722031c02f83eb0b3e127c77084390a6639f62558eea8b3f0fac0638e7d1d6a181c2cf4eb580be39f42998ee909563bda2cfc0c700be39f4299849307220964741821d1d2218e40fe82010b3d3a4677484b71c4d08760b78073043939f621c843d1dd10fae1c880c700be0fac24f86370a5e39c629f8eea8c6f10bc06343eb87d618dc7788dc384d60afa31bc0c700be39f4061826b0c6e14ba1f5ce7107220964039816f0096029c38c880b0f1a1c5c40e87550e62084417a80c700be0fac2178dc30a6609bc24993b5072539f61c8825900e605bc02580a70e32202c3c68717103a1d5439880c707d6370e02f804b085e14cc29784930726162432186378a7e3bda1c8c16f018e01cc31b807f24fe0e443e492cb01c2)) (q (ReplayFast.packedGroup 6 0xc549a2923516ce09e40998a1d012a2e22098c66d0cc20b34367832b09c609840988e471c92397c70482a1092d04c613c816f00e60c5c069934707d204c402680a70e361fcc3b982ff0c1239d41508b7685ff05bc7448e9d05420bfa130c495270e4e720a1c6cf0656019c37383011cee393c1308eb3009e050a10ecbd517ba13ac3048efa814b1b3c19580a504333aac72b8317000a377402986d318da2f8c0998a4d007e058406a925f1dd50296367832b00ce029410c830107d6087400285431b95087603e84e302de01cc002831701a608747448dcf26be10bc29783f30e8e1fcc38d80a7009a4c6c25b8e0c843b034c18b807d02de01cc02783f90846029c38a881b0e82087421783f30a5d08760b7807301a6013c21180a70e32202c3c68005085e14cc249821d1b8e12dc98b8dda87f3013c069831700fa05bc03980051bd210bc297853309260fcc3a2874710161fcc392871b014e107c74880e307f10fce29a80d5007a014c0d181450f8a02621f5c51909c605bc03986d302c20664061852f0a6614d424983eb1c8e397c9878def009e0334053821d0e32382440584b70f1a4c5c72a43eb82de01cc18b80d307d637cc0a3884d0f1d0fae0b78073009e1e3c0a38e05084608740538deb0e324ccc40583370b221e341c943018d9e0cac1808543000a372c14093ac8603066405d80af0da6058498680051b960fac6f042198d9e0cac2718e771c9e098475b804f02863acc10c804f02de01cc6fb80cb014e1c64405878d0332030c2998493043a384c25b9318833301f4368824b0445050e271816f00e613ac63689d3033a066429080a71cb61f1a052c6cf0656019c13783010dce0c1402980a500f203541f940a580ce1b3c19583010da61b4412381610b3e050c37386cf0656138c217852f0a6a02922cfce49278637d2182c0051bd237446e5860905c2167a180c495270e30aa033c06704ce1bac368807d04ce088c113824b003a00541809361000a4dac6e74301800a374c06a92da80cf1ccc033427d84fa148c3e4427d8da2091c3368661059a3a2c73a8e991c1e13ac150933b157d050e7238ded1be5019e00280671bba3a5417081430c6e3a5475586d1048e37fc1178ae482873a541708eab0d9e0cac72b831717c5019e18092410f361f2429186370285002e01e87c905c24904271816f00e61b442758e85009e002c40e87170ee2180c053830500ce09f41228ae480cf014c17080df17ba0f9c5e7934300cd0c16930805301be4904271816f0cc219ac18882ff05364b8c1824603a482107c77283c724ed002e03987310eaa180c0054143a48200140a18de08a470b84271816f00e61b441238523045e033456c886515be13ac1f48e85014e07249cc47c985c249043688eb309d609147328ad9046649146fb479b800a4dcc6e843018862138c0b78073000a1b3c195879b1b9e39d473b8e4700a60374170831701a622845ee8bd507ce0fa42758bcf014e3a1438a852f103614d422187410346051c1808df28f371b3c195843109c61b9c2978535014a150c3cd47c5888601a23cdc53f0e4f00146ef4219800a150c6e940a5809e05bc03986d30da2091c0b0879b05c207243e287270f9237bc11780cd15be08641f480a48f934cec9de47c5800a4d946e9479b82de01cc7458df51c92051c06683170f1f068c5238a410e8e0fa49ba471d8e36029a373c6cf06560b7c2a186d30da2091c0b086e705c21c7439384eb1cba37b4700472797aa2b6418b822f1bdd1c767278df71d66051c2758a288dcf3a2c6fa8e491d32051c18b84eb14810b7e0028dd11ba6372c14082e105bd18de01e92548c0708a49224543807a014c9b045238da2091c6fb8e0109d64cec56c449f800a373c6e382810f1d0fae1f58dc48937001414092fd1ba1125e1708dfc80d701ac74c43f3885e0312063c6610cd217040028dcf1bd2376c14080c687e3005403243cba65a022a182c4eb1c3e0a847424301807a01a217ec2e1115909ce02a930c84b709cc17e4169800a19a43308dcf1bae37746f482e10c12303c14084b70b820c046ed414389d6001497e8dd6822f3a5474e84231cea013c38c880b0f1a050c08b8e98828700146e88e3100d63a5c1e5932882733a64216806b8cd2198474985c100d64e9a08bc4b70a663a4c249833700d60e4a02fc03d26c1002e10c8007039204e474084eb1d09001600593410016045c02f8269061e0acc0028e348017001400583f11c6d002e002805f04b649fc08b8057270a0c4c5f4814302d2002c21a852f07e64b342a38e28828749fc03f800500be0c140a18e3a860b01fc02f83050286001402f804b1c66381c9818e4301a2109c053871910161e3421583fd065e0cfc71c83af071a124c24e85331c7d0c16002805f00964b3471993031c86034421380a70e32202c3c6842b07fa00a4197833f1c720ebc3e24143828600a46fc425b84b6045c9c283f1060904c60988e26892b3aac74586091d6d0fe6150811884b7017c99f825a87e7001402f86610cd605cc0b4800b1c1214cc2978543097d0fc603d805f26b9096e21880051c66096c13586430b4208247204313a7464eec7454305800a201212dc00526e104c63048e0e80d73a742c88e7480bb4bac380400b82e605dc71192cd1c7d0016035800500ba274a002c00b0262) (q (ReplayFast.packedGroup 6 0x4d5c30147c980560e023e3c26d0c811f1619e81388f870a6c72847c1867a0e8a3dbc42d02711ec60c3934e8f4f1d7432f47a384da0c2a3d0c0d9082a026a3cfc33d0705086e043935504351e6e32f875d06351e661a183410ce9119606f844c85971abc2fe421d88a6087422742c38586199c16543cb80e20f2a231c46308c91e5e02c926e8f2b0d14938478f80ea4dfa184c05906111e360b38ea08503001414040638096018a307c6bd0c1d183635e860c8c171af430544ef8d7e13ba2bac6790ae904d60398134811701c4045421b80ea086a09bc073026d0e3e028838e810f01c404343ef80ee0fba1c6c05107190e4e028839283cb013c0f24119809a046208ac04d02290fb603b83ec811301c4044408d80e2023223ec67b08f911fe33d847e88f719ec23d42e38d820b8a279c6bf09e513c635f84f085cf1b0417342e58d820b92350c6770d4111e633d84788f13487490d45778cf215da2b8c6790ae115ce33c85728f0f204c403478390261f9a3c0c8130f6d1d8e40987628eeb204c3ed4605904618123b9c8230f411d6641187588e77208c39d477190364f02273c81b09cd1dbe40d87988ebb1e0c3c0475b8f061dba3aac7830eb91d4e3c187528e7f1e0c39f472d8f061cb23a8c7d50fa51d1e3ea87c08e7b1f543d847318faa1e5a397c7d50e791c963ff87f08e371ffc3f447198ffe1e8a38bc7ff0f291c563ff87dc8a4320b429046f5905a1faa375c82d0fc5119e3ba84668dd31dd43e546e78eea1e22372c7f30f8d1b363f9874689db207427646bb903a1e1a32fc82b0d9918de41486cc8c0b20843664603903e1b32300c8270d99167e41286cc8a47202432f45219006197a285c7c30a15119e3d38466801b1bd400644ed8dd20032273c6e50019138e35f937c896f1a2c955449f8d1a4ac224dc07d2519125e06f924c813f01e404f409b80f2026a0f6c05703d90fde03f83f687f701fc1fd41f580ae07d20f8c05703e107be02b81ee83e7015c0f9422780fa089a110c07d0441088e03e8222844b01f411243a380b20e8a08fc055023d049602a812480db014c036409980f2026204bc079012d027603c809c82470154091412180aa0482034c05300d103d603d80f4827701ec09d414180f605021d2c05907490e9e02c83a6874301641d04495800a4b72211c34524cd0fe60028de887e700146f043f1800a37721f5c0051bb50fa60028dd8875300146e94315800a3742182c0051b9d0c0e0028dcc860300146e542ff800a371a16fc0051b890b6e0028dc8853b00146eb427d800a379a13cc26d25b5098631386da84b71ffc3ad421d8832152a10cc6e12451066602a817b023d05a631582448287133c34686b0827301641d4413181be113a08bc7750f3d044e40d872e818f01c40668239006e021a005c00b25aa002c002811702264e14367832b0016031c0028dd31b960c5c0028dd11ba61b4495e8dc5048e08bc57e4117818e375a089c00b014e031e0748ebb256d029e0028dcf26d6374a052c0532619002e0059385014a096c719826b1c5618ec10285a11c810296053800b014a00146eb80db018d029e05280a701b6002c063c0572619029e052800b270a490424d40a580164e1402b8005014a375c7668e8f1b86044c30480dd264e044c75280051bae19a433083dd078e3b542db8ecb0c8a4d2a052c6cf0656002c9c280a51d56395c74a83170ea1029600586cf0656029402b9362814b4e140028dd305be0c14035c26b087a18fa02fc39b097d002e0058e2d00be38ca033c07d2461017e0fb8e2a8017002c02f40658c8a16346d8405f9d4a39ec0fb8e688017029492080a5000a002c6ee8065018d002e02f80a500ce00149678117001601ac6f0806581b6014c03e814300c901ae21184e302de19b433084eb04f22424166817b26ce01cc03580d725ed01ae483819926da02bc05381bd0e3614d43f987c70a41002e03380a5022e017c967866d0cc2126c0358e9905c21824291821d181e4d14098800a80d7029402f866d0cc213ac97e82791cea01ac098c17b0599045e09c813080bf017c7408eab03ee39ba063ce6f1d561b4474a824505c2386202fc6cf06520c440528067000a045c0b480c71b9e3a1402984eb120e017c10c40c782d20c4402782190c6e031c167849f02f601647634219884604e403e84e302de01cc3688199017602bc05f821904960fc41124219800a0a046f0936d014e1c6c3f987730f8e0c0c292829b0926049424f416985fe04e603e80051ba6036c09c8143802a00f49788224827300149298dd2822f02940028131022e01ac6e78e750a46002c97e4117814a19b433086d1015a05ec0d482cd04fa127c122932a80d7019c05281310286108c336866100d6045c1668637093d045e052842300d6035c03c806704de0154062813902d20b84304800b181d01ae02780a50262019c271816f00e6001413e85231bea374403580cd01b610b408b80a682871b4474e93911df613ac1228e7304562b62098c7c91d150296367832b0432029405f80b30d9e0cac03381430a3206240988223033209847238e4f03ee3912130c66d0cc20b3413c84e709da1aec1308317268e0bfc3028601060236f47068b77053a0b6c5f1430183ee2ddc1508e0a85ff4b2474442618cda1984166827909da39dc6e0939f16ee) (ReplayFast.packedGroup 6 0x212e17586770d82397c4258101110e13fc31b873d09fe39ca73ac4ff0a7539ce738888c9cd321f4281889f05d619dc3609223101e1bf43024e6585d619dc36088170c6e488c72f415182a2398c43e487188b621c2492c07900fa092248cc07900fa18a4124490d89a2124246fc1950a7505460a888ac8edb01e403d890c80bf1a4402f415185aa251c72a88df02a2246405a802303da004403e807b20f243d488181fd1e9a49543b64919816a008c0f6807d100e39cc03e8e68900f02a440348d18bc224920a8c1510dae02d405988d110ad23fe6e0859e91a301e419088d111fd0546008815124aa246447f80b5004607b403e807b20fe422c0fe8f2a9233004492a80b5004607b403e89191cca39a4739cf5b040644ca734c1f903ee3dba732c0b5004607b403e8e7292330c8403c88d185c222464688233045640020a8ce5505aa251c46f815112320bac36082290dfa399409988f7111a240428188909ccb212c42d86830bce391e13d8def91f237bc40a476d80fa440c3b6827b10b5246648c88ff91fe399248cc07900fa01ec7ef8e6920f123fe03c807b046608ac7f048d19fda08bc88748918d06147633b851c910715642b941519caa0b544a388df0ed61b840a886da90af0c3c195476d80f201f47f5814721391dae05a80b300fe0c3c00541518152029401180b503da01e403d815110962234099876d110602143b58fda8edb02d401181ed0c4e39d444841518dc2054228ec51d11f1054605480a50516215c19582f500f201ec0a8821310b2234447f80851cca1dae7ee81f91e010546145868305d60b8c3b5876d10221cbc47c885b02a2240247cc5e70d350546175807d00f613f409981511cd2399242bc6770c4e0cac17a8e7510ae23e448c84fd1c8d39d603e81dd1cca23fc1098e73a2063d340fe90f491ff23fc42c48df80f201ec46f890d8a2206cc0b048df8152004492980b5004607b417586c1016e02cc00c807f00f639d4466851701220c84192810100161b6c308862711be37344478e731219237e05a802303da221c46f8e7383ba39ca6e6c4ff1b9939d673a862505d61b040808e771b9b19dc31b859f0e7a373273bc677110e14749104e758a0a140408088da919b0bac36086771106233491088111cea167c27f8101118939d630c88d09ce701f47328e7305c243ec7a981fd221d39ce882902b054243d2738c45b08f539be344929c9cd7008400881049cd308e48454e6580f201f403d8fdb20f208bc83d4e6380f201f41214e618db20582717c2a11e2a07e480c45978b2e19d23e5c6c100fa01ec1738e2f0f951c5630087150ae137261098dc90c19391e36082eb1c8d23fe09988fe8dfb1bf449a861f10e51bf6309861910ed0aae34182ab253e1bf440c4e5f8c32225272ec2e90d060a2c17b92a29cb71bec23d4e578d1a1ad272ac0210166047a729c6f90c01373e6e7859e9c9f1f6430286590ae5392613181cf03dd391e30c82130c064d5c17141d783aa075c33a421b8072086a722c531015a114240dc33d1035390603b84210ee138fe10491568277060c09d4e3982fa031271bc0291c3248640824e358bbe176465b4e338b9a174c2e38cb0919f48b434d48bf85de0c6a157c055055d15d62ac8574917722fc45d8359119d22fe1ad8355117d38ae177827f247138a632586578df22052157c05909750a9e1538657055d389e27583ec9c4b08bc043935526f1388e3a886369c3f09a40f64e1b838a08cc9bc4e198aca385e34986749c2702c4057863e9c1f16143138629013d3836213858b071d37d62198df49c1728941788bd09c13155c2b94e0788b211ea702c6df0db5380636e850d0db537fe2868dbc9bfb14342484dfb8cc21b6a6fcc4910cde15fa6fbc0d908a137d61a283a2870b1dd43f7437d86fa005c1c24df38c0237be37c864e8137036404d440f808a103c19f837e9bdb1ac433185809bd719c42c24de98dba1b6a6f3c4f70a71371e30a8dc69bc31eac3ec85710cba11e26efc6950985377634a82c69bb70ddc2c24dd98e5e18da6ebc7cf0a6d37561b892849ba7158c0164dd18e7a205c94f4dcf8f5a11ea3e8c7cf0fa21eac6e6c81108f6195494f4dcb8ac615840164dc98dea180a633c4f918cd06c6980831a835706c40d580c48e734d5c39c440580ee01c42024dc780ee01d46df4dc590221fba6e0c811253d36fe2ac860e9b7b1b8436d4c6788b613ca048c5170122031403c81608a471c6c2914173808a02620b8c17302da05c20b9c173203e05d484b417382e605bc0bb902282e305c40b7905e97d300d41d7838f00ba018a5ead1b1148f0ebc8d6493ba02616448084907830203bc09d48a18c56106a432c181023d21362a686da905b05f40de43db87b601b2415c18b0a6116be1ec82ca8b5316a42d7867490530d241a386748f3b01d412c879c904f152c0dd48258f320dfa411c42d074520861e183a6903f0a3414c481d887204e240dc3bf0745204e2a381bc9017062408f4809a5420c62403c01124a520160218096900702fc0db47ff818611323f9c5130db51fc608280eb05311fae263846925651fa6198838c84f3061c02a82788fcf1e641c147e38a0a197a3eec4390741086e0698147045e086a3edc42d07411f56216844c843b035c10e47d3815e02b4185415f81b2057c20b80988f97))))) (q (q (q (ReplayFast.packedGroup 6 0xeac05e80ab089e16fc0698ec71ce20ffc2a385450a7a3b6c1d580bb00b201540298049003a3ee47918f451eaa3ebc0b3803b0db60ce431584191f820884787841f1f12230c06588bb07953b6e05e80b900b201543358661097e14ca738c4130b7e034c7638e7124963b2602983a89ce3014c7aa805700a623760fb8f669187015c0298251049e3d6a45dc22f04723d320e5c413089d034e2df83ab00a6072c29f854f0a9215347a380531f1601540298f2502ce034c05e80ab089e014c1f984a11f621b6c1ff805300ae3da412880591f7602ec024801d067218ac20c8fc304423c4420f8f7b105f00e4378c22f0795128624681cd1de112663788314839b12340e643899176230c1ab88dc854b13e473841cb8b7e072c1d983af054a1314269805900aa14fc2a7906b21ca049c42288390d021a6c40687b50942117c41d4339817a02ac205844e854b0ebc00283ab017a02ac02c80550a7e153c2a4854d20d6439409388370db60d642278627107d072e2df8efb0a7e072a0e6c01f001e0e0c313837e839700141d5801f001e072c2a682a5091a0e0c0e6837e854b153c86e41cd8c4e3bc20e5c05900ae3b2406782a50756015c02a8049076215242a68339098a134c2468839105e21148338edb1dba470c8b4838b07121a0424c869b101a072c0e68251235d0ce600280bd01560ce48fb91c30d5e1b6c379c44f0677189c2ff4339800a007c007838304c20dfa152c0050756007c00d800f054a12341c1837f020a189c2a69236854b015429f854f20ce049c86e41cd82ce1c749ad86cd0de6059c0f2829b02220b5c18881a4839707340e5852084bf164412f9321263a0e4c004833b06723944152829f1dfb1a6c290880c9df714d42df4ef98ab218542b94ef78abe1602779c66f0cc612fa766cecd1ed53bc600d800f1ddf48dc08247318e62205a776c5ff0bfa157c2c24ed98d223b622dfc3ab1d5516ee2df86630b753bae19b83ec919b188c4664109821a042437742d38d1e0b4c72f4ee98c521b6a773c1fd22213b9634782d11d693b8e141831e97d30cc45f448ed83ee07e47c4485991da2162770d0331eaa049c8524ed980b2015476ac469097d216642c8ecf9d8e015c8b881fd23693b268b681fd23653b1e0298fc691db02f405c852e9127049c86648599d56211c05c80bd099e14c41ec80551db23b1c7678ed5112621644764ec7817202f42678531108e0f64770805300aa3b1c792820120e53b1e05c80bd099e14c442383d900a63b1c7e680b9017a14c47648ee09d8f02e4055812705aa06f47634ee1817202ac02b805500a63da481f812722aa42c416a81bc9db302f405d805900ae16243208ed79dae45d48b6858b22ed3b5e76b92010b1a480a76bc58f0b22483a76ac0bd0176016402b868b1da718fc2df4ecf817602e402b805505861a3c72f830a9d9b07dc7c647cd8f9a4a42765c4110db53b2602981fb03fe3d3a763c05700a642c47a3820121dd3b0e02c805500a6414c7ca812721913afe0fe81f922193af63148deb9bd60a6275ac05700aa0a341644eb38c52161a758c55f0b791f363da87cc9d5702f405584529d530f7c0364ea782da05bc9514ea5a5420c6a750c66f0ce6076206ac515092100f601e80d49d3b01049684e25a4d60e8a39bc43b074504d606080b10379000e95781ec80030b841178003026a00040038e2480071cdc39a87570e1e1e3c00180869c4b093c712411982da038c08c4e9b869a19d206ac0d500d13a661bd85849d2f06740d886a09d2b4cfc0b047bf8e4a1efa749c05703de008c0624e91901e1f642b84e8f8cfe1a6a746c4691d171a5433a4e818c423a023dbc7b707c13a2601f92be9d0b0d64741c5590ae13a061ab85df0ae12c86590826d0c7539fe1ac8de08e330bcc38c48f78abe23da38cc625010a180438c84069cfb18c42ae860a9cf718ac04a82469cef0d941ba802c911f188c17781dd04ee08fa31ec88f0c7939ce48c8090912f3d7c8a683af229d18f6048863d123217da44ad13522a218248ac463d9cd202d401181ed02a218f444b8e73125118f67348151016e02d403f807d112a46248e6863d124e18248e948959cd202d40a880b70c7a02d401181ed1ce6474c31888949ce7078c8ab492d8ba224b2734c9431cd217444994e699cd21a2c4a185e7128d39a62e1809102a2397c734893f0bc2246448d4e698bce05442e18e5f0122177448c891e9ccb1a2c72fc6df0d65395e823913f05424662048c091115924562838e0691ef17bc2bf4091911e02444a348db90aa1602466c1dd0aed227e33d8dce911f1b7c0a880b501660c3c194485f899e395a42cc11120ad212e48a851b12151f2e05a876b804607b23adc0b70152114a11ac4cd1cad024644f8e550ed6054443e80911096216442f87cb046a37fc47b42358cee02d403c807d004601ec27e813305160bac360908d1fc6407411a865f0eb60b9415081ed21011f2e43e809102a2212c42f828b05d601e403d8611121613f409987cb1fc608bc84748598122212c73548558ce20a62425c1010eda236c44786830d3e23da048c87d1cd2212c04882eb0cee1b04080885509ee488440786050c322162048c85f012213fc27b88d8812302440c78e65110f1d4429d40918a6a0bac36080b7016a02cc00c807b012223343128dcd1ced) (ReplayFast.packedGroup 6 0x184c73e47c389fe381a077c0ef10c9098636e925081c301cc03b8e3d24fe38ec03a8e31270a38b40708e430cd21984748401d803a02ec113801b01724adc981805500a60bfc16d80e300b20fac00f80bd07fa0fc420f8ec900ae0c14128826107e614cc249816d00164ce49a487c3061d08d636e823482bf010c0af4e918b2217044984e7189a61ad2719c4c7092138262e581dd0c4638226e2cdc5253d388e32786578cae1a82705c6730591379606c809c887b10f46f1c18b0a5d32e670582e905da28f2656c2e905da28fa530ca8705da302a4dbc7ab08f520de27c8836921f243c4db861d0c3633ea4dbc90f1b421884685490f8c26185c30a8cfc909b2c6c30f8d40906f141c2828a608f231a143408db28f17277c4db835b13811cc634a869307491ca62ed85cf0bca3672389ccbb0c623302379c6930abe16da378c5e70ba232e2374c5e90bce32ca320c5c50bb6176465c463b996638cc656463980c227b228fc185027d053e27e814e8937159c016445d867a1f6a208c1cf0935036e06d8ea8879718e4061863a876f01cc071816d0ddd0e4e3108570871319fc2ab8e910d350cee711853a867311cc33a425f863e14ec3a8877e84af189c91b41cd8ce60b320e5c54d0a921b6a09dc27f05de0c7a069c731076d01261d580bd0156114c19c81cb0de2034c02c8053009204ec0e6854f1e81073602981cd0a9e3cfa0e6c0530a9e0eb47a486af0a9a09842a483ab0a3d04ee02483390de2014c2a78f3c8093104419c81cb0de2034c1d5805900a605ac0e693091f2a3e4c21283310a92095c024825f1e11012638980bd0156014c024801b00e2032c01c871f04ba113c7c883ff011205140a3813b1e59095e02980591f2a015478e849d084a02f405d8791072616242c886411f390736208833903961bc406983ab0a92073402c80531f560cec786803901960fac0b5854d04ad0cee029805907d6097e2a686e90db5095e36d80bd017602ac02c80530092007422783ff0c56102c1108fb71eee108412b83cb045e3e1a0e6c6f103960ce40698535039a134c262825f08ba127447885e5121d097e1d586f10672152406983890dd205ac02a805306763c9c78980cb04bd1ba605e80ab0832113a19dc6f1039a134c2a4833b071116fe02c80570d2216f20e6c6f10036003c082818f0a920e2405c81cd0832128695b81608713034c130884d0de1098628c80bd0172016402a8053003e006c335866105fe0ff495b84c3093a0a04474425f80e21bc40e5833901a612741308425082214d41d580530092378c6f2827d0942153436d861107121314478825f121e1a8432b86488713014c7d980390a320eac00d800f09ba041476d81450b060e24029804907fe102c0448fc50e123e341288e4084c3014c00d800f0d5e133436e84d31f6609f446b810506b20d5428888eb04c2231a22ec3ab00aa014c17f8f21075a3c9c2a4854d0d5e147a208c33903961bc41d5805900ae014c7b18f5f1ec20eb47b585490a9a1abc0298057060a147a19cc6f10756016402b8005082211741d98339229e45bc3578eab0942153428fc6e90db50ce637883390b7e15342a48e708943006c007848b020a144427043398a3e117401a84110de2034c1d580bd017602ac02c8055009200748298339094205d422791c521920ffc31584190842033c1109009230a095c1e5822f2339147e22e83b30822147c02c81f9224d147e28f86f08dd302f405586f28943153c755445d875602f4055845300b2072c208805722ca08040e5841100b2015483186f10a9e436409391c123da0ed43578717108a2054350441183961bc402a83af08ba16fc250841120a1128637885bf0a9a073428783b1075e00140e584a10db61bc41d781cb076216fc2a7845d024e437c28fc6af067707341d5833a89430eac02a90690d5e0cec36d445d81a60eac37881cb075e0ec4250849d084a02f40558453107205d429a84cd098a211441b86a1101e1eac23e845d08b6045428f86e90e51128602b8055207607e48184411824e153c86341cd875602f4055844e83971bc41d5801f001e1e2c20886f101a614641d5805900aa007c007848d039a0e0c25085810d5e13740e5866b0cc2130a0e5c41100361bc4246800f003e0eac1c181cd01a6146425085810d5e3b7c08285170395128624686691db6128435684dc921f243c26288ee9dbb084c90a46fb8df61a8276dc05900aa19bc33184c28913146c47944118756104402993090de202f405584530397072c42644118756007c00786f1091210441bf4ec78d024a7a523c00f020922ee0cb853a8de3034c02a88bb148e3b1c37881fd20951bc60698a47093a14643784ec78a320abc02b8055207a12744794a4780b2015c8b58059236207f445d48c383fa467a45dc0d30a32016402a80531f723c8c24e86f1855e23ca2a2d1eb076647f229ec3af076247d2069c3ab0b7e034c45d8ec7075e1514461853d23e5151645d8ec70b7e034c2a283af000a0eac05e80bb0156015c02a8049003a1b6c0e591f320ca459c52385470672034412890db089e47bc0b383ff0c56106420f8221201e1bc48c84ec79176034c02c805722d607e489241cb817a02ac0e546f180621bc2738c0050db515167388545236939c602b81fd0a8a45c2461c01f001e123c287837e9177)) (q (ReplayFast.packedGroup 6 0x36f258bd07b162d4bce34885b8a5df12fc40584b89d031564740512f8d062f22434c5ff239d012602488688c1f08441f1860ea253441c8948609225d4bb62ac860a8b9317246d74cdd87ce3372974c11120a9339e27c850519cd4a3e22c928ea5a30d6c9684ec98c623b22973c6e10c5a1b6a951d2a3047d4b9616b8298a5c71f643fc9216a5bf1a2c36e84d725514b760588532a5a74b4c27c84fb19a94b4e693850519d54b461ac8c8ea59f116c22f8d1c845b1714318822c888f111c21f80c48f7f1efc91352cb9a721a7c6bc51038d7a13ec88152c98d2219d424dc565093548b686e802ca2db0d448b648838ab21854441503b8222409a80fc6152459128e22f84a29107178481d46f588de15943bb42318ede1c22116c6230cf208b43028603203e1fe437a864b04561832116c22d0ff21f643f6888304621832788c1dd1e221a82916c69b1e2348b444148bf9cb61a6a251c6890222128a278c2ef0f4e22fa251c51b094613c268bc4d91376345c64a8f1117194b1e3f0875324214b166b984f91a654aee27f84f71a510e1614192ba846f133c35b422d8ab2192c1168237070a183295dc5dd0c9543d613f82ef19c12d0687a86130c3218545a052b3820234a2958c4ff162918362ac860ca55702b40608452a5471d543f0526fa4de193a096c11100c204b429d92a18e5a1f5a94ec28316954a662ae86870c621e060f1859489471e042514dc58f7e182a239c02b08e52cfe23c8dc51d052c265848b3ea51b2e3c4de81111a314a1e0ee8aeea50b20a409c5275897a12fc21c852ea4e309ac001526f8df21df2226c0c1089949a62f382831c45499e07981228f9b1f3429b526181be06f492fc0c108a149461418ae69b8318c46e087fb0c914196177819d20ca197a926c43504a9492e13d864aa46b11bc33a52338bce48c613d8e2290031d44400522188be146c948521d84fe192a3fbc3750b051bae37587f6a4371414679521386aa4a0a907c6bd0c09480e40a871b0b2940c62af9030a3eb09ac0f651f38abe160a818c39b206123fe34088fe99c3067418f4ccd99c233328f7d287253d348600a802b06fd3336666850109ee332a666cccd09f6348270bc55f1c2d449e35e9126909b21343098619163947b635f86bd1a4547ae93f84b8a39b09ec11d46fb8df611f28e2d39b2485470e13b83189187454c4618f96a3831a0c33f8bbea3671574318860ca35f19dc47f51918ac607625b7c6830d022dba8c2c1bd02c1360e35f86bd1b05440e30187b9244d375e88186190c262d4a685c51b1bae484a586cd0b0c2e18643098b0ca2ef45dc6c08619166145de309861f165d2d365a686170c322c3a5a6cb4d0c4a34328bac5ed0d6d45c630c8613159145be2b1855f1c4945b622b8490a2d311a42648490a2cf07a48b2c5bd0b7210ec1d04fab8c4e3eaa893c6bf1b0944963028779063d440e6db861f169d3f0e27f84f71a45342e7e18d0b0c4a2d2a87dc33f07f53f0e30e861f16151ef62348fc28f031e043de50f5969e188c6d24fc389923f0a86ec6930ace19d2866d0cd1ae213f454e50cd89ee140c54950c980c204ba863c66f0cca431a520ca4109ee290a863c1e90b811a7633b869ca163011c1c0457586a215d23bbc6910ce91cbe397877699eb33d45358501153933d6284850319e933be67785010a062992677ccef0a122a5a852d0a519ee142454f50a58a02140c5364b179a5213ec66b4b15962a13dc58b4a71a14a13dc27e8a70a14b34842818a6e919f18544678e82a13b188c302509788b611646a84a898a0e2a22846c42b04a9422e2b18584951313e427f8a88a0f713e42828ceca0f30d6c6f0507383c216f281dc1dd245d338627c850509fe33823efd03b0fbd18062828600a0d71bac40650678aae19fc9774dd38b0e16041bc8dd2a0cb1d749a941538102054a831c1110f661cb40944e9b83264d4a2e3c67f0b8d33ee1a58e9a961318545844b3f967e188c3108b0a967f2cfc3128cfa9613186430b8b08a0bf115c23d5053886e1702531ca6320a629742808a70a0a7140c2848ccc94c7141427f850714c541466208509147940fe06c8098a0771cf423f45c78b8e1a6a818c6910b6d408e22d8fc6a03f1af42ac8615202749a42b950118d161702807c19703262752804c6910b81400607c802c9c7b38f45224fed81820c327f5c2f71d21230602488c085cf4a641734dd78f76375a7f1ce5b0d413f86237802c9b7f18546df4fdb81be05827e3c6bd0aba19fc77e4fc38d1a12e27ddc4791b8b1cf43ef4c678266319a432c67f1b8a21927d8c66f0cc612e27d5c36f11ed3dee06f84529ec317643254f2d8c0a3cae40786a09e4b17b42af8f149e431fb43fc86489e2b1a2c2db4f1182224a6a786d25d0ce93c2623886749e0337844074dd19ba211fa77dc0bf0379115629d84550d413bc63188d3e9d930e2c2c947878f0e1fbc3074eab817600b2754c36f0b093a460d892229d0b05e40624e7d8c36197a1c2c3850ae539161418df29c87203c34d4e3d832a266a427c049109d38ee2ed8e348e33144474a400184a60002127c5090e31086e127821a8f3b05bc3ce43898b8e0e222a2c42f1c89053e176814e8a7b14f42a24e358c2a3a12718c5c71c69101630e84048f1f09643c7490d8a1a2432716c17b024115d630a857490cb) (q (ReplayFast.packedGroup 6 0x20f634381e3276d20ce21683a68dff485417b86fe8ee31dc488d91a103ee455a3b8c771040a07ec89f4771a21a07fc87c476b81be154a387c67b0a0e1812366c6cd0baa17842f38d9a8d9b147c6d385d11b39147e2e585dd1b5d0e3e2f18da6849b1dac0624071820201c20d1c1fd2079031e7cb812720a901c691f848d27b201c4286851f030a1b840c7855301960c4429a832b031606fc063870f0d9a068c0b2813f204106fe82b8f54830b412c0938f8880e348fc040923d00e2002c1d492f1037d04560f981ef05764aba038cdff022a01c49ec818f0309069e0128380830b1434370848d0aa60cac1968487082610bc22780af03164b7418782b7097d0456038818f0dc214342468553010211742938e95022a0014038833d031e1b84286848d0aa610bc93c84870a5a011c065851f062214d40d38743266e00c404483ff0702157c33a805910663ef208ac50d0dc2063c246855300e211742938493062214d428f80cb034e1d1493993d9247e4cfc7918f3302ce038c08a4071a47a0c4429a851f0196069c3a2870527b2123491f808100e20eac1b883cf07764f4c29a8311034e1d147e4818f0a1a4c743a086e10aa64f6c3b68161030a0e3c421884104990e3e3b683ab1f920e3c41f883d049b04f41268f231f723f040b3841f0ee10e3e2e28fb9071e3f029edc95b0bba257a9ecc50d091a1b840c7855301ce4724405419f82ce049c0cf507d848618b228fc50d0dc2063c2468553028a147c91f814720f94f5e34c85fea1270c3c057844ea0433ccc0939020a0fb3ccc849820320f94f561dd845c871f0cdc20f838ea7a700c403153d1815a030422742e585160b920c4c18902490f6e06e83daa79f157c2f68580947f073c13181ec932f049409180ad002601a24abc997033a065c4ab4997932e065451f53cda79a31cc4cf819514994f369e68a9f0326276a9e6c19d032e2582165c3d30595013e026804f05594f2e36a8244a78f039c09153c584d607ca9d4c18702494e3628391ae9bcf146c6f345938dba4ea211bc68d046d148e2918592a6f311c425f51eb85da18128e4c2cf103d3cb633b850905e23cb2790cf210c1537de93291ea8e3f10346fb43ed8dba135c358433b85da0cea08bc5910b1a4722046c337083e014403b816d0e3e4e3408b9331266e0fb49bc813301194f0e95781f0a783107c19b838ca04b430485d849d20491e4e3d58792a0af049c8194f99a38e127482a4893a0ae224c7cc51bf8d2a23ca8ddd1bf0b2246ea9dfc13309c54d6627b850310a5067e067819f26b2018a9dec05700aa4eee338866305914ee626782aea76f0a2c17b82a8a76b120c33a53b38d263ad29d8c109055923de1b888f6a7531a349d448a1812a2282976c61525d9183630a860c94e32a245384e838c2a3a0a6edc6271bb510162808404a6ff18a49bf4e2d81ce38b29d7d27f001538de0158e36821301340844ea782ca3a9a84ec6792139393e33c8e4ea75b13ec2cf53ab808e4a0408253a9899a1ac29d3c4d10aa54e960af824aa427141490952db81be4b6a0d8c1b10d3534369d28db50c3a34329d2c6130c2e3442806c07b00f240329abc07900fe106a29ec53d1f5e4d5c7e453a382364e8625f936309794e7e08d82c89dd710842758eeaa66b1e8499a539d9ac6364c28d8d84a7330bdc18c53958ac20dac2bf48cb89f214144654001819a0002755c0b51d5516c62d88674a723062c185538f8d2616f2236c46d256d4e2e95f9308a6ff158c2c04efb815e3bea9afd35f190548d68a581f91f21461634a9234a20b058407b9104a3030a3470c512b842608ea883c3a9037e0b7a685c4f71a153c263488f08a20b01ec0164ff7912245ec7fb82392209403605480b32309400e03f937e9ff744748d2823920193fbe7f79181200608cc8884fef9fde08ac11c8ffa9fdf3fbc1179106a02b44ac80a823923694e261d4800b09320c0a9c3c041257d1136056844ca70309dc1074d6185d22b920dfd2d7037e08bc18a47ff815e1ffa66ecd5119ba35829bfc33f00594bde1fd856125ed4df6023837ea6eb09941134499a5ae12629b8c3fd00154db616482c5030e04828e1c2ef23854b7605692dca6cf09a40f7536388720e8a9b0cfc9236e07f48b95339a6722d529afcc3105ee2f2a993c0fd264d4d7633b8f2c9d170a347455357875a3ee29a5c2eb05de2f8a9a3c6930f4219d29a2c2f718554d0e312823ea58b0cf47de5147833a4d4a75fd1471ea23afc87c518da34a4474115918ca5774aec962533b81e619d299ccdb9042630c299ac6951e11408e145867720454cce2c085610ac64c9e07b802c9f7b0a3c148802c8f430a4c7de4045808a1e827e3c6771f8d4c6659e8b350a362ca28a3d32726313ef614a802c9f173c9c24e8fbc9ed33e2c8a382091ed13e2e0ff82011f154cb613581eea657465c8f282e121314ca6280853aa64f080c0fb8f5e8913244c2448908a64b1a5423882950ce94c8e7cd91a103fa455a98dc9d30a36273298cd13f1d7e3e0298bc04706fe0a343cc5315823a377a989c5111bd103ae07580ed0ce94c460be830aa6034c0489f82011f01228628b88a0a61f1bc465b85d519854c364a285d5125d4c1e5e482f7185d4c1607884bea60706ac062808f0e314c060ff82091ebd4bf630e851ca5ef0cfc2c252f58a22) (ReplayFast.packedGroup 6 0x31e417b8c20911b12bc253867490fb2bf456682f715c91bb64be86ed133d21de43b823304563f5243bcfd1045e40b2438c7a11bb921b634a84bc90b74c04991485587b6091a3e5c1fb04023d6237ec6fd2136080479b46fd840e07ec79c42479d9a1f2c12386fd1d9a1f2c1238f4e909707bc1664807972e301417b8c588ffb302c5cf82f718c51f2e7668205040e07ec7ae46fd83fe3d2a37bcc3f05e20ba451045e5829a223a1dbc2ef05e227d217ec617220501be23487768033006417e83b700de01e4010801100f6170c48085e50b9a22f447e8ef723e639841b881048033006403785e7114d006635f82fd076e01bc00c8079004a004401186f70f96216c48c910502021bf443b851111c20bac6e689108f97179c03746f785fa01bc0108011028a041448c841f0bce21dc49a84ef11a5107e313841e8a97488c94b921489df01fc03c807d00f602147fc8fdf07ce04cc452441f8a260ddc9ab440786e2210a1dbc2fd016602a41db81b7037a0404277840712321bf445686c100de19dc20f88b1115e219c22d82eb1b9d13be05b80b501660094313830b26e2152a20fc3b7016602a40db8101115a0ba448c86fd0d82063c03786770cbe1d7420f88e1027621b220fc6c105d21bf433b859f0f5a107c36082e90cee197c3ae813b1285107e438847a880f232c46c84fb11890ede8e48e6885fb2344037c06f128d03361f386171b8a13ba037c06f016e009401080110046170c0668e250272133c0a186d705fa11a42488371122d0bf600880210b860bf403780b7004a033409c80231c4a050c73586df0f9503361db82fd00de02a437b80110166101c2e180b7004a0e840de8079004601ec20f8e6100d202d403e81ed01991f2e36b900c8def101c05b802500de0edc1d0868b05fa02cc01085c31cd613242349275023e107e345828d05a2190c16384b124ad101e2e182d51cc90ede037839b05fa0f0c1db40cd849221f412380cc876f1a2c05b80b5016602a400880230b861adc29882d124a607b47b4884b11e90bf603780b7004a170c4a3859307424b7c09c42fb8c5648da17cc6670ce216da126c61f1c550856042840681074314093904e80df020c10a806f02e30a34168829880df01bc2e1885480df0be400c80b3016e02a405a824d04020bec186807f00fa01ec037907f227244dc27588a311620bdc446406f85f2006405980b7015202d4126820105f6395403d830d02e2012c03f807900de0bf484390851fba406c84184210762032424e82590dee4f0217ec2f9016a02cc18682090402006405b80a9049a0bf48a042fb816a02cc186807d00f644ec8af82fd21110be62e182d302a2399431e42478402082410390f6842b22a40418201126e091c8e4804b016e02d40598019015201fc03c807d00f6093472a815122a23fcc840914f226a40e40648031083e0cdc10b8215076d091e45a893701060824100804b016a01fc03c806f00fa008c32188a9048e21ec109913322fe45f47fa917b03de0ec420f833701920bec17c8589263d190e05a80b30615091e03c807d048e18a448f4083900e020c3e585c30c861a3c48d86dd0ff9246e2e1868f123620c436b87fc9063189c418491b816e226e054845090631d6c1b79356900f020c3e585c327e61bca39ac63f0b75190e496893e8107020c05a80b3061d033603c807d011b3c140468f0304563c1a046c22f04663d3a041c7cb00fe01e4037807d00f639cc40386431062226c49b88b51caa22a448d82f71e5e3dcc7858fa31f063c7c10a8213042e033420f833702da038c046871d0dde0f9c39a8083026d190e3e588071e4a24cc05a80b70c86008c0fa892712513c9605b80b50c7e3c9248dc07d00f63ddc48d8f30924f163c49347cb8f96245a493c0b5016e190c05a802303ea01fc7b2807d1e9a3db42c589269e9b3d6c3048f6c8f971f2c4a34855816e02cc29785930a651f2e2e188550f953b4e24683828f971a2c05b80b50f963b4a42ac0b7016a170c168863f10aa3c5248fcf4d123d24d643b89350426229a7a6c5dd127d3c167828f4d04723dba48dc2e11f41245e48b85cb0ba2246a494cfbf0b1a3d8a48bc9170bba24a29f9c0b7016a18fa6e9c6271ba54fc63338298a7df189c2bf4c4d8d7a185c2848604947b31342818a3ca7db29ec27f8a9c94e7140c27f8a7298cb2a542818d729483290428184fd18c93a663148e98a7d71af430991aea7d30bcc28186049ec3186c7b0405d80ba4f029f3c40d01b210ac22744678366154a006c46700194f9606c841502e506c634181b0a6374c6c4ed53e38d260b3239bc4c3097a131c39b47818d0e1e029f0c6310c914f7e90a821104894f7614193db85ee4f6636082e924714c1698292eea73309a499fc1ed03a20a6299ac1dd1df14b6e1348002a2570bac895528987364bba939cde11c850af633a85c1255e0af23e4c0150f910af613482bd03d9452601581eca2370a3c14c50ff8c523bda82bc6290b0140f617493989eaf144c1bb84909d934cd401645cf8b9e3b22766d03d1d9a3d5a81ed03d03fa07e4889503da1fe080c8a450218da209149c44fb98d02146c9444f33880208cc5854e95a6e20cfc0054e338a1a13146ffc047092136be34188f89b3b189c2c3484388d238ca133c07d04ce4b6a420c23308022c4241fc267044d)))) (q (q (ReplayFast.packedGroup 6 0x2c3a305c45f0266182a1dad2830f260ed2917cf4d0b8148b67ab866f1bb5373e33c861b1e6d20f617b88091079249e26489268faf116c3608dce8e5f186c827414f8e5e053a39fc195029e1cfc3eb853a834f00440d3521d8bde3bda90acd410c2e334a88cd119233e07dc8a951eb8aba1e028e6c61d0c3634028e2ce4904853bce9b18ef290e324cc13480fe8f4302d43d08870a307460c52648718d2a4be4438481b88d237f23b5c76b036e154a2ccc599103546ce2808509153546266dd82831905022e065808a85cb0bdc172518385ee287251eca3d0a0e13fc521517f99a2184c669517d84863924123517b8c2a343a8b7c19d032628aa4efcbb50c2a2f024eec9dd13be18544f249dd8c36184c4ee425d84ba096489a49d793ae26740cb895ea2bf3e4488b82032331450651c819d14a944ee333866d0ce622f289cc6710cce19b433981d7270a20fc2dc51378d062e7a899c689179544ae3408d52a213187c90e45978c42165a136c0df04d9441e30c912a902705fc409400182de000271fc1fd1c7d043e370810e81a714d40695105a5e2441a881c0c927a51c7e215871e910f056c4434e3388d238ca880c6610cd20f2c2de843b24fe0a8c0054e37804a38da47fc67b11fd43de3129232845b1af411650dd8c3e48ca868c5352561431e2b0916e9c170a4c86e40ff8cca382a07cc0ff01f2126a7eec6df1fb9431613481f2a12b0cf497f50898a020d6c9394f019e021a826f3c68d09921ac26e2c2f71cdd138e0888dc48293138c0a48de6a10f1a04842c4ff23dd39962f88e64a1071874324406b8abe3ac403585b6a0ff07a40ec4e6f851639ba83cc0e7024138a6714869a8ddf0d4423f45978a0a41e2233c67b0b2d043e28884668217043c08586ee84db10c4136504f85e2167a80ed01d1bf9410e30f91cca07f1dac227502b9b6636ec3188db88107020c7c84f9da1a2416c0938f9c9da710c42294c978cf219ec64b4877808e3b4a040c08110ee3f4a80ed1c50aa5406e2af8776a00b12fc07392ee9ffb078c7fcc11105593fd62e892989fe3044482e4fe9a15a40e40938f5e9fc30c1c8cc4fdf8afa17e27eec2d51fad1ce609982ed03260bdc0a7873905c93f5e14c86670d693e8e33584850db51ae626986b88f7f0a0c8d0460b87ce1efc3054f73a55e4cb27b7c6c105161d327b6c7fb0f061e027b4c6df05aa217a7b2c3d908953d8e22c8681117d3d760938f0e9eb7059c0d045a18b424f1250fc36f1b3927c650f89f305d227c250fc2ef05d6287a4a1c2f305da2b8a21ac43512853d3e02c92c48103020443b902b0472410a7a6c82907413d2e00a80270209200e05788029e73009c0158d211ba60e0a3f3c0fd01ee126a06bc0470fcd027606b809c9e6f1b048f54f3185ee30fa713c4211c4d3cbe02181609e4b084c48f4f1f8b3e19642b84b3f86b62cfa785c0ed1fc13c1e21684ba9e0b0a348c0922c9d9b188430b8da49ce7372c48d4dd985da37640a74e699fd2100486f4e39808640fa443c0d70e53010c04c463b90520e922efc887102d174e7de93710ce9172631d87290b92177c2e98d9a8b931ca46d3856b0e521722718ce311c723cec0fc90aa9c73080c0fb8f389c63427c79b81fd213538ae95185729c1b1b0417691ae9bbb372c2c147cb8f9645e489881f91f9d1f2e3e58f6d040e44020d8c2f7032606c26e6c35b0725230e32c922e8fef157c2f787f684f3064c18d875d0a12197a069c2791ae6034c6bc8683174e274c8e48c6d0bc2230c54a819305e21a8440c875d063e0a0c6c44dc58d4204a43958816918719540808d290df60d6c1ac8ced0886329a069c67f1afe1a0c5d386811aa619f406981e113a6230c2e185ef1b12329c03086a1102a0f541068283239231b2461c55f13a616dc87f839b166a329c2f580611b1209ec35093770419034e33f8d7f0abe1a046a9867d0b824bcc1c3839b0b86329c461835113a6018406986a0918736243418ba70d323bb430891c924d231b213cc2791ae5195e8de918905c24252254c39b1d6109e613c85e71b1109e66c48683174e0a343178e130e66361430984a9194e09e41678c6d0506195c32542799216242413c826b027909e633e8683174e242c1628279059112a6309867f1afe1a0c5d386811aa618bc33e86a1102a1be432584a9059e0a0c63644a987560a346e282c900da230c98484a910b537161d589d30b4201b46a6c0611f35250e19f83fc8b2f141c6e744a98952165a117c50714a508ae11790051fe208ac7fe493f8a36359a49acd8f0c36365a499c6650ce60b1a496c0bf03dd24a6315844e818f031c865492788d23d5a48fc6132365246e3148584922f4fb428385031a61244636b86d50836025e06c8096920319c433182c484db09b471c4641a03a051c7eb422f845e460c1199112845f08e411791088c7718ec7188641198523f619e83a091c3113c47084530c5636f247ad2af03dd01060209252916b037c21888b491c3113c287845291b30ec470648d38b5a16d433a45b18b5616c2468c3c50fb5232e14990c721b9231631581ca8dff0ba437f48bd83ae089a45ac3d91a9922c60f6802702451d2e0f2874b02311676078933a80eb01d412c93208b2f16742cb48ad8bde18a4776473788d21cda453c209040644b2452cc7b184e0bdc5df48a39772) (ReplayFast.packedGroup 6 0x26da02cc459113d015e31488da80ab189c10c4053a38e454c2c891d08037188433e400f803e006c007810500931b84997401d9182211c02a80530092244c00e8ec7102e1d44249805900ae02ac26d831d111502ae27a89130a2a237c42940579d8e205c3a8880d0f6a146c22f92a72522421c4248515110901560298493003a01640248913017a02e402a884511320444481852b0a3641b424584da80a7251400e80590092244c479889d0d06488c40787ab00a6146415784c711c60a94484405389ea47ba00ec01f059e3ad48df894500aa007c1678057277a007407f8e8b276601640248913017202ac497930d1d1e203c3d587c311c6145424581b900a502ee22c8f6e80a7015402980c7108a20e441d93591f71016645583d9009202e402c88ab017602f429884891d9d02ee26384071db217da02cc01b148e238c0248945017605dc48984ff031e227402c87d10a71016600f805900ae015428c819f10561a546ef83210399067e00f805900aa136c47982cf1f3105de024891309fe251405d818f0bbe488a086c10d02ee0aaa019c033033d02ee02480bb0346136c489805900ae211c4278edb128a227447185bf0f0218bc804892f03c60f6402c805700aa014c7b59041024e3e2a2dfc5c30b7e4c323c0d223102a1c6c40784ff0f56016402a88510f0224bc348905f0985214632e847a909f012448980bb0a322514427889c86470c8c36d484f8d06421447141a38346211a05dc049003e015402982cf1d6a1a5444480c7108d012600f80bb059e012205dc0bb1139204e33f869e8177211c05d85191026132c26889450d06488c40687b511e64a3c47148138176151c0d1c05700aa014c718818510a206fa05dc0bb03450c76088805500a6237479141a3855e015c02a805311e604440d18f228177007426584d10176488c407831d11de235c2f3844303964374463886f0b2e18a4475431d82220c741ec805900ae0154029904119e607e481a431d80ae014c2e182468177132c02b805500a624f447881110176170c2e885dd1256247487f887904f640dc1008f1a8177015c02a831d01760f64820431d80aa014c1ec8f26817707e402a88808093015c0298ebe803f22ac05d88c90d5e251405d88ab11921abc409930105ea170c45b86a110321d7400f831d116e0a0c4a0401f916e02ec45588c90d5e204c98082f50b861a8440c875d2386211c0ce8913003e012426584d110ea21bc43582830d02116418c86cb117d007e45588c9116e211c0c983d9102602ec45588c90d5e007c00785ff109e157c080830d06fe246a409c92f128222dc14188ab0176232435785c3128a204c49c48c980a623247aa88511f11232647481fd119123a602b90fd10a2451246ec05700aa068e0d1904a9193015c88881f922891bf637e90a91e9207e485948ab80ae014c12348938c624422444c10109b517362e6881291030f6481a4191832243ca272d1e922c6163c8f0400d89ca0032428c05700a6080c46e48138cfe184c3188e288cfb1afc9d6430d812a18ac12542c3893a412a150c621211106f617482e48177211c15088e300aa014c0de80c7054202ec40984db061a230422182c325f24a7c34f880f0f562142161c30d037a3b0c02a805700a63fa405e82c31d6a4ecc33e87c70d3e3e742c888fa90a323a446485051c0d20ae02c805700aa03fc6ef481380a606f445b88c100aa031c2658913033a13fc18687d10a750c3605d8944837b02ec4a281bd1056063c45b830d022223ca0dec0b9015606f440988c0905702e405581bd118220ac409c4cb10260aba415c0b9015606f415088c1103e4be44448885253e203c3d58e070a0a110c440430d9cba22aa150c0b901560a8408081b68543230405d88b7017a02e402a8053018e3b0c26384d10202244c0ce9027054223c424e853111250a8602a8913033a409c0298ec300ae3fa405e82a1061a0b0c75a82f50cfa4a7c415881911261d7424e831b05e22142186d2f9253e205c3a888891092127495342a182220a8442882f11d2102ee77280bb116e02e402b8055061a250444e82831cad480e2ab9202a647184c9f0531f89fa3cda980c05700aa0b5c14693e2a0e312748384f6784063d9a8c0d18120b94bfe2ab85c50ae14be6340868311114bce281869ca4e30bac1768a0885f319c4333866d0ce616f493882f893eb0bac17689f4a58b099489d52b181860c3a951cab505e6283294cd10d0d5e44426fcc5f306e2135435886d50dae37e2908c5cb24211bae7fa86eb0c954a5e35886630b053756331866509aa3752742d3850485330e03d8e848003051c00046e98eaa441a1c7c38f0bc21ba42f58cb0871f4a5c1c78cc2a52f1774374527587060dfc939c6271ded1efe2f387bea1d34f245a94e699cd243a28d9c27705062d4289bc681226d43ce19890f29d9346147645181a3c612748ee50f380a2109c98f47d785da1f5a52fc34b230123fe52e8a6b14be20dc47f4f8ba1e6439c2c890b299f3121c92e40cd89f6157431880cc99e73e2c7e64ccfa36629a42818cf299133224667835919f1460e8c18a36a3e3146c6515193a3f2464c30491f09de73bcc92d51d38a1214145284117a3a6045c8ab523385e62b52715c2ef0c4609dc0ee8e2a9b9b14141ad87df1b992d0e9198cff0c4a2d0a919c6230c42)) (q (ReplayFast.packedGroup 6 0x1a44254494594e625146954dc986f220ea3c3c28b0f0d2e663408683173135b63178dc8903713ec2808d6c8ba7157c3488469098a38cc40d900506d60c1c1cf85d299d318ac3f94a6999d229a427d8a9099d3142427e8ce89da70dac1478a5094cb2a2c27d8a6499c713f46714ecf8fea154a5efcbdf05d20bbc5704bdf95f20bac5ef4eb595920bac5b14eb19e9e0be26c8cac905e6286259ccd9118e22eac59c8ba118353a9e7538cbd0c322c02753c6130c3e2bfa747c5070a0a29a2173c28b05cd38de17482ef15b52e86109854a965713e45d0482b86d620aa58ad0d1162a13e45954e3186d24fba709ce49048934ee07581049a07175469d4cc3a2fe187490a4cb1805a21148c247b78baa1edc6d686171a09322e2388e3694ab084c8c549e58c5236f247bc9e50c3225ca3dbc6130c3a340a378c6f11a5e140466946f189fe486a220c6bd1b6d007656885c31c26110452a801d0de20dc4268890d08d61edc22480a4803b2b44709844114aa157c00c85c311ee1b441468e1708d6040c66181e9003a3ad247bcad10abe1a4c00c85c311ee4e542bf8e3122ca0ddc0f48cb11d1d29562868ad10032170c34a840708d2131471986f11eae37f42af836b108e43ec0058c8b05662952220cec3051a384c56886931d621b4470b8ea70882170c8f9879924b93a9e2e18ea69d632b442e18ef68de7141467446078bce17ac66244418d26170c1cd86f31d621104303401d8abe1a4c75885b907320072035d1f3079a3bdc36c86d523e6154c1dd806a9d9318a41254ec78032170c2c18e2b8ac238aa709ce131d87179c2ea8db0996f02bc06184508de317ac34c86f10baa32da00ec6930e660a8c00e93e299630fec6584eb58abe1a4c00c85c30b0247cc368837b06d6459c6614ea78abe1a4c2c091f30da2189c98b4e8f8abe0dec6614e138b862b44753855f1d1e3eac2288e130de60eec2c14ea7885a10c43794ea588623a460f5863e9d1f170c939844a9cef384c7694e73a6fe294272ecaa709fa14246724e578b8643fa721d105001538de34a93a28f47060c3d14e31a70e161a715c56314a1377e2b08ef29bbb04841634dd3a52603aa657c505235d309e57982eb17b12f6e57a82eb17b514ee281853a93e327c465782ed05e62b3a5a4cb4905d6309a6e5c7db0a7929be27d8a6e944f0bc45134cb38ace32ca17ec13305f9330e2ef88468dd3005c3744cb38aca2942658c00b05664c22528c10314a132be17889f0992b19bc25985b68cfb313433e8a6e992719bc2d684c2991737fc7449309108d321e71984c50702206a642c42d1e992b462f089a891f71b0447d4a55a20216e2528c0fb0059293e22c84668c8f07a49c74107820e4f8a12fc64704bd291e07382c89353179c6d4494594e6141c54b494185e21c3a3bbc8530eed2476074810491833f2445391b6826f04dc48e8a50916f230445b8a5285570aac8e98c84927b322c2848a569273040464e492b88d21434495492f898a206a495c4c52039247609b85031929244e2848f3691f70bac84e489d998e0e3c5bf8683113a23ec1198cb5198a296c30d869d09fa329a484c6e3246d23ee44e88fa92071b8499e489d8202227247dcbeb05da296a44ec38f198e329c64e889d101e23ce3d582a4845f08bc4798a50913b1a6c3418b7e876f0edc44e8cb091e7141c27e8c9291e323c45b488f11e622f32478cbeb05ee2dfa477d05d1f4a049c86942e784260b9a475c1d7044923a633c871491c720a43cb48dda58e38223c3c2130f0d0b9e1f3845f02660b9c27948db82222df2251c1330945235e2348850919319cc6fe480990123712463c133244d230627e8509190d22ae24180fb115522de27d8a4e9157126c33a489d876e184c657417b82f6049244cc0b1018206da019cfc9225a41bc01990ec9117026c9708160830b061485f488985ee06747528e6e8dff084c37f431d863a2f341778ad0910b19bc339922e9103060c0be93d10832398243cc6810d391f860428e2a8ea7077470482770fc21d4c908400f801e330a43ac00f1d911e8600787a081f3003c07c426d801e09b2437c00f1bb921ae0078e7290b3003c79c4853801e3c2a24dc00f0935214600792c88fcf003c3f345d3801e174a427c00f1e092126007930a908f003c9a34845801e372a133c00f04cd20ee00793329073003c801482b801e4002400c00f1f79111e00784468fcb003c98147d1801e374a3c0c00f1ced1ba60078e368357003c0d540c5801e031209ec00f027900b6007802c8bbf003c90c45cf801e48922dfc7ed0fc91676141850b85e2064c18f427985e209e21dbc6150c3632f218dc3b714720bcc57342ab8a0e141452741378a0e13fc52a411385160b9417b82ab1d4e0c6c071814b026e044c28545398c563812150c50506b60a84329865507273eec1c945318b2e390a117c4f9045d14ae144829888e711cc77c44898d061a72239c6e90fc10cc601384728643165c795431d85d60ba457342af85d61a72119c6bd198107362fe85808347326c9688cb2833f065c4d441779002420a0aac17902aa06da043c2b3147d00de01b8233038a021c9aa878e803f003c993401d8b3a0482007c01f003a05dc16a8fdd09a6003a0bbc01d10b2146446093b9091103fe2ae85ce817b0cc41af40b98ca2196c45f40ab8cb6) (q (ReplayFast.packedGroup 6 0x376c20f8e2a953729240ce8a9a9cb703ec081886a9c7b246431493951ce528c6518900f1c7a31ba6efc55f1bbd38c634c889c9927198c6494c958d223252444c2e91111311634091328d8719443614859804621623e8cc450fa137662f79030895317bc2544dd58c364bfa67cc5f31ba932b61a08cf8988b1584718410b809a042a60cc4ff1cb52f7633c8f1e97af1b046ec4b3f8c422cfa5d9c4ff0d39230e3098f208d871b0c4614859802a2162435c91910d503fe34280fe93bf277c30d86131765183e73d860f114128c6522895b033a2a5a512c0470fe127e64fc82ed246527e651282eb13f1281650282f305d628c2540c2ed13dd281656f82ed1409289e6568a2715012d7617782e912c928ae5158aeb05d62f42515c2ef05d22b5222acad70d960bc4174916f08aa28aa56bcad705e20ba44a6498b85d21b2c60c936f13152b5e4a782ed12fd290e52182ed17ad2a066568bd289c7065427149b794ee381c54040bb96ba1a6c406875f101e2ad44f886cb0ab2040456b80bb05d62f444db8bd2817719dc6c88aed01762b3a56bc9f116ba040434d880d0ebe203c55a86cb05de0ba46c88ad7136f11644db4af796de2bdc1758bdc96df0bbc1748ade96bb1a043418b6f05d22d725e7ca3b0a6232e25c0cc4505d22fca51dcb81179e0bb451d4e8198020ba462a4c4185d230125f6c69b101e1f6436586c9119e39fc7408bed05d231026b6c2f105d228c25c0c2f105d2288a049c62b0126092a4dac35906ae26d45c04cc9815635b24dac9b5022233227e6d1f724020ebc7e64feba3be3ea41d791da836302ac4f38aad178a31f40d88c2a9adb35b49ae4fc3907e16ea7ddd12726b93ee633a8799090e4df27a7c9fb12192fb61ac835717d93c8e2348e3301f62142779cb890a12287271bc31f1c6e0c62761ca4d0a12312271bce370dd9306e28184fd0a12306a23bc6770ab2233c23b85209d1f44bc34e4e6f8326138c6b34d8198aa4e345244c6998aa2e4c6a08b1d174230025d1cd8118d22e8c6088ba11661395e696850314ed38de0c991829ba33f0c6c94d039e9e2142233c0ab1a06119a632cc6509ee13f454f4435a4fe10d42614a8b89ee140c5454dad80520e747914b8da68a0c624bdcb8d12f62db487a8abc9b232bac56a8b131b8a25aa6bacd450e1e2ab2233c69d0caa1a0c5cb8467143935b60558d038d82194432d86bd117e2ffa4fdc36314a10b965d082e505ee3fac0a589fb1cde2522503c4910c0f11ac52840ab8c0e02ac5688a071ada18a42e1858706a20dc42f38e371a061a0c6714d6d95a2395c503cec30bce007456880ab0b86281c080912f23e60d44682cce31a9128b661782eb16a5281e2f3801d0c0e2b4405585c31b222f6c7de8a2d2446203c3d58d05140e24545924d0581560bcc5584cfd83661444074816099c71b2c6e84a7994f2381c5414cdb89a22f669e392e8945b29e41798b1c9403280451682f315b5280617582ed14012e6e5cd8a2d05e22f62657d05f0ce90e1e2aa838720e52f065e08a3305d6281a5e0c2ed05e62b825cdc2e905da29124eac9d50a06256a4dec9bd0a0e256a055c5e701552d8e25491f520611bce6a28c0518b23b7458f444189f21bca055c0ab02021102554c99d25d231822eac0290245110622090031f72175474784ff2446178472d87b788b635d22eac6070886338c35e8fb90d06243c6578cfc8883181c2ea8fab15521bc42e187b721fe11048d784410c0e00742e186770ca61a0c5cd8bc115922d8c6b690309553007430385d50d321fdc7dd92e5015606cc2e1801d0c0e175422087b7225e3eac8f9806b06a21a4494f91af101e1eac6a4847d0a0a116466d45d59a062aa435e8e370d06181c2e187b7235e141450f85d48b9f00ac1a385ce99970f3408745d58baa3412055d01d0156181c5edc3711d8d2aa62ea8dac815740743db8607003a44bc0558aa919961af47d58bdb235d02ae00e912f203a1edc7798d030a0e4e34055929e9de740743db86071f562f6c00e912f1de51ede30385c3204e287c3db50279f5643fc58640ab8156203a67ec5e119f940762f08da887371a441cd9004a007178469a500194322aa45038a491dba28ca7ddc0190b863342779c441235d3a3e2f08d8c99c717846d04cd185f20e5c4004ccb8bce3eea532ca650a12338a4a9c50512a523fe41b8ef311fd29be27e8cca94cf29bc53b850514cd29be283850919a123fe36286cb106e29bc47f4bdb9d1e2f6a7ded0311b8612a27ddc5d5154538de00e8e369f7300742f08bb49a5f3ee453c85031a5d3ee627f850715352e6e3408683173538de2ea8bba98372eac638811318352f6e669850914f12e3e5ed82ef05d22b721dec4bd077a130a595cb2b171d309e71b8c26973331bc27f8c4e945f19fc5cc4a03945e280c1768adc945f0bcc1758a2e954f2a9c3878d3e9f3b0bcc5724f998052005c0824f8b8d220e6c2638f6b88d240127abcb890a0a2e5a79ccc4905ee2fe2798c50516d53c8e23792ee9e1719cc9824d61853203f44004ab7a696358457e4ab5956e0bbc1748ab4956f2d5c1758ab69e0b3c1453e850514d93c162838ef38a12335a772d0510a0e141451d4a7385e229ca76dc2f305d628da76cc6c9226e4a7c4078a610f564a0c53e8d2b9c1a3012320c641025129ce1778a0a8953) (ReplayFast.packedGroup 6 0x2a820cdc6830d36205438d81bd18ee3fd463a400d81ca02ac341869b101e1f6435e869905ae185477c8289001a0b6417286f1033607744b5894112910b964e0894112bd0b6630a86bd129e26544ce850709cd003614480ab0d061a6c07288190eba1a6416b82d9001a118c19a400d8c2a1af490f84890a56003216cc28901561a0c34d880f0fb23be4072869905ae0b640ee846327d63b940cd8a2b0a0e2baa16cc2890156185407286bd18aa2924283921f1d1d0a2605586830d361854072804f0a6a20643ae86bd08ea0a2416c811315ae0cd2089c6830d3620643ae880f0ed219dc4af82f11e5a2634244931f02250b66341869b101e1f6477c855910221a6416b8677129e07744b38ad712fe31342ff8993239e3b144624289809e02ac341869b101e1f647418351125e039440c875d05120b641728335850638da16cc6830d36203c3ec8e8306a2156434c82d70cee0cd4497869905ae0b645e943359ede115c486846085cb1a6416b82d9144d0a2602780ab0d061a6c40787d91d060d444978ef90c2a0394406875f0ed21af4144921f091229a40ee82e50c564f7c7378a3285cb0b945704289925e1a6416b82d918c103960728c191b52039405586830d36203c3f687d9101a1af434c82d70c2a3be4741810105320a2419a84550de23c845ae81dd091211dc4b546f18d061a6c40c875d050640f44c18531130111563c581dd1e4225ca19ac0e50156185434c82d702020a6414492690c2a1a0c34d880f0fda1af400691af17be3c845fa400d8d061a6c40787d91d0619dc35e85590e9a0cd477c803b0fda371c406875f08ee30046e2800c81cb039463c41bd93361a6416b81bd18ba0b6666d81111c6217fc82c8061132e3e6a0dec4c51f1621a2072c0ab0d061a6c4078615101a1af434c82d70cee040414c828901ca181423b8c5881cb1a0c34d880f0fb23be434c82d702020a6414488150e3607740728ff5051e19c433386731d060d442ac86150fda06f43078ace837b1a0c34d880f101a1d7c3ec8e8306a21fb45f68e311ba622bc5e88c51003e0e5c1a783e325da36fc31782d9255a1702072c69b101e1f6474183510ab218543f68c470c1e2be205dc4571219013e05586830d36203c3ec88110d7a19dc05d804f13ba03940de8ef912b6275482741bd95ae122456a894d0a062612072c6bd129e2b5c4c3404f8d3202ac16b80bb0376013c0de8a3101c906f635e8615037a49a490f8d2f091106f6341869b101e1f6477c861510321d7435e8475037a0a0c22a8ad522de0c7a0dec6830d3620643ae880f0ed2487c2448ad5183628ca027c0ab01761a0c34d88170ea2013c6378a310a762912027c69901560b5c05d86830d7a18540de804f147a139e28e846393e22f3c0cdc62b0fe2010c125404f8d3202ac16b80bb0d061a6c35e8615101e1f6477c81bd03be076c3f68dc71d0615640cd804f08c338c41cac5ff1d1235320cdc6150d7a19dc5208604809f0eac23a86830d36205c3a8872b101a1d7c40a86f9101e1af433b8a4305320a24027874d066a066c51d835f0fd61e14513846109cd066e84193290c6a18cc327819b02130424101812a837b31c490f8bd91491039686790cb07b217fa05dc69905ae02ac08080bb0bfe364205dc699015604040de86830d3620343af880f0fda1f6435e82d70cee0eac3788b4112de156477c8e831b8e220c0ed81df06a24b9433982890ce2013c05d874d092603941ff851708c640346b08395069e0f8c6df8ba3162a2b6466482d905064f62378c0ab020206f4341869b0de21edc60cc61324d11ede69a8d8d0f6e3062378c0ab0d061a6c40787ed0d7a185479092690de24d745fac2e91d0214c45fa4b99820213820dec0ab0d061af40808e9716822b3c5cc81bc959f0404341869b101e1f6433b85591df2220c5758acf1ede116c9434e9798f20404341869b101e1fb47908dd318b1311e62a8531188d305e0308c1695d32bc40ca93291ce62ba2613c4c5182f3a247cb4adb85163ff24ccc7ff03e525be05586830d3620643ae880f0ed2309c4b7899915b6451c60b4d9189c2473a56ad22310321d74406875f0d060bdc9db81f7063128ae0ee89f28177488c406875f0d06407c30a86bd0176122423b81dd1b21039634188cf2446203c33b86bd0ab21d3419a880d0c2a28ac298847701ca1222515d223101e1fb46e38683119e407c01d85590c2a1af45158489001a077456a4dd38a6231225ecc50326b92eae101850a97531a6416b8bd895830a9455f497b8d42205440c86f90eba25ec27f8ac11756224c5d4497b92f62e4a5b5c60f16d502e628380b90e1d31a66e98104974318643098af8967330bc5d08b52966f1af434180ab167231a45d9861911ee3c7c5704ad38d7a02ac57c8b390c322eca2a5caeb18aa31447928bd0842f199c78541bd8156309c34e40e585d20bbc569400da44620343af880f0ed21a0c33b828b037a152c10b8f6f009e0394006499997420bdc74b8b36930f4bcc4cc496f92de3b744c34f218c2a3c8241dc9190c5220ea801cebd06a2338a7e3c123024a009c05f82268217042c0954f218ab2233c1a8860e92a7141c4a9429f8d0615743188fc7053e165241dc0fd107525fe35e8101129e1f6430a8e8306a22b5c4bf859f1ede140c22b890d13313c7e17b8e969ce7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18409546f18dbe0b542fc86efa7e21aca33ec2d50dbe18be2a7832c8c2f0b5436f832c8bab3db484145d38b8a155c6e643b986aa0ee43c9847e876b0d541c583b48b9b167467684fd14d913de40d8ce509ee33c22cec4fb0a122a5214fc6cb053e29bc52e457194fa13f4694452b8a56142427d89fc8a5727dc27e8b0689cf139c28484fb1451139e5f784fd144512a670c849b108d12265cb8507143911de5858b1b1646484c57f44639cae13fc2838a9888c31a6c40788110fb22f72220c6c30d390d063608488863317bc5b1429f8c2e19f2144c6c711fd06c66b584fd152d066e0578226807b00f4125419192323af414c836506ea20020a6c6bd0ab215c48b6852082970da440040e98c4e3bb46ce40e58f02246a05dc3711cb5013e1a880ba801b00345e280e5009e00346b681b081cb02ac341869b10321d74006804f01ca2dbc9a291c3253a0c62072c04f01561a0c34d880f0f561da4006869905ae0394314891902023af46b093df06a20da45ff8bf30a0a11fa072c00d009e039407441138c363692074c0ab0d061a6c40c875d1b6e0a0c5c640e5801a013c05586830d361b2408080e90226003407286cb0d92205c3a8880f015639fc71884431315039636480e481d300343648101009e03a4089d2691b4103a600680ab0d061a6c40780e90b2e2e02074c00d0d92013c072d2691a81013e63e800d801a25f400680ab009e03a407286a110321d7408982770a162872089c9ef0b3a2b22074c04f001a1af434c82d70156039435088190eba45c4074810102260bbc13b935323864d748d0919f0296053414488f0829b0f7c2658f81024e066a0a5c699053e25ea089c8631592358414187bf0b9a005c56285ef15724afc0308f8081d302ac8b886bd020203a417780b916564d72074c0ab0d4220643ae88150df2203c3ec869910c22b245618abd05061efc7418e3b1ec217348cf85ff07922ad431a8191233903960068b7681731864788404f815602e4027800d0d4220643ae8a1d0a160a0c5e440b9809e00340558677141e2dd43508613101e2d5c98f8b70809f003434c82d70156013c350880f0f5602e408089191d7a35841a8836901ca1b1c23f8cc281cb3af41a886a1101e3d5c3d586bd0cee11fc6208604817302ac027800d13be04045dc86a1101e1fb43ec85591d060d443078b890b2e49a45c9404f801a1a6416b80ab10fe1a84027880f16e61eac0808ebd1ac22db41a883691e6211fa027c5590c2a1a8440787d90fda04047418b6d06a237345b5400d8d7a1a6416b80ab0cee1a0c34d881910221d74006804f017203944cf81130c262584178904f05060c7c0a5814d211e3ffc0748043013e39cc082411381561a0c34d880f0cee257c4b988f712824fa408940b9809e02ac341869b10321d741a080b901ca0a0c4f88e36853f17bc270428790020a6205cc3410c26013c00680ab0d061a6c407876901ca0a1c4f88a4d01721bca143c6830d36205c39588150e361a6416b8461053e3fd414390dd10ce2b9c2e9806108822bb214fc50d0d061a6c40a871b09a20dc420391cf278e37f466d85ef20aa115c14f8c5e88c3184c341869b102e1d4440786bd0cee118457493e918e5118686e89f288ab065457843418682013c07280ab0d061a6c40c875d101e1da480090e90a150d0602780e50f12003405586830d36205c39586bd14922e845ec8c711b021a6416b8341187a01846138c610883044409543418a1a134420393c715510396027800d0d320b5c07282e5944a3af216cc1931535039648c8ebd1da60a62027c0e51832013c4cf40e593d6013e0278c1901c90a260308e891f01039602780e51671074613b8b2483374f1c82340e5809e040400680ab0d061a6c40787ab0ed21a6416b862912323af46b093df06a20da4600844108fd013e0728101001a02ac341869b102a1c6c34c82d7009e32047fa819b03a20a2413d88b9187e35840308017257e3e02144caeb0d3e2bba143c5fd15ea09ec8d041d1899607448cf827b15e9066e34c819b050e137414442878bde4f1c8d0905904f60444576419b98be22cc57a81111ac209ec2ea9046809f003405586830d36205438b869905ae246475e8d6106a20d9402740e58202003405586830d3620643ae88150df21c6c34c82d701ca066c16c861305063fd43df864b233e18bc31a84e109b60f246ec83ab07a60b948ce8931233606461438191063d0b665ef8b3683371a64341869b101e1da416b862912323af407b8d6105324f7c07e833d06820d9433392bf09c24bbc7cb8ba900c22f92072c101001a02ac341869b102a1c6c34c82d701ca066c7fa82d905ca4fac27a900d1ac248ec0148c7b0d22074419ac39d063b138497742e585ae2e3c0e884e1182e0c720e8c5ef09522d8c0e892e485b31a6416b84db05132ea48cf81bd84f62bb20cdcc5517be2b4a072c6830d36203c3d586bd0d320b5c07286130336246475e8d6105320d9419e866709c23c2a0cdc6830d320b5c26d8ba91896316c8018bb281cb31546388ebd09fe1bba027cc3f00c20ee2006c0ab0d061a6c40886bd0cee0394006804f033627744ad899b137a413a0cdc0ab0d061a6c40c875d037a1a0c35e8a45189e31dc283861317361472027c00d01ca013c05589e103361a0c34d88190eba06f66d482830a16) (ReplayFast.packedGroup 6 0x3d2c33b86bd11ee2c34112809d06a215f436d84f51db2167a04ecb0d0d3244dc26e86bd1dda1b6449f818f013a3c1434c84dd1fde02ac34d88170e56203c3d588110fe243244a48e0d12c924fe370855327a210bc849832a91ef246c31493e5049521a607f869904da23dc9eb85fd10d202ac350880f0f560d4449f86c78d8e11fc426493f8d420d4433b86bd14e2203c3d5881108fe24fa4a6c297195d24fe4fc859e91ef03fc34c93d7116703a422548698abe246c433c3510c520b3c07f82451f8e02ac350880f0f761eac89b8a7108fe345c53e88f70c2634aa3f8c6770b3e27d44fc8a21122a2f92136c0ff27ae1a6413685fc8eb702bc3ad478992624aac96084528eb702fc0dc43b588961d6c3e842bd876a464c1d7878884db0a64333866d0ce6157c3f88011002e011c3ed8deb0daa0cb4194826d0579168e2d187f3905249ac7a647938b4620a238bcca723e232aa31ccf791f9618247e041a5819e06922dac3b50c720eb42da46399eea3ed43048fac8b6b3edc7df86091eed0ed67e28f7d0c123f3a1bdc2cf0a1a17fc1bb857d1b7a43ec00592c3010f24c4227407181fe06b41da86e100e23a241bd86390f2609f414b8717245638e48be8087085a3d342da8246810f1b8413e922b1c7214f42a782430656021c13282bf0b751c5e31c837b02a203ec286810310de0a5c16786e11d121e4c13e86db0c5a10fc20587f30e2e1f6c7a6846b0b6a215424847178a7a14fc7e6812313da050403087168fe71b841d3853d0de7153c42a90c50655054616781508c730dec74482cf27ca03ec091863906ee38f4379848d0bd2230231cce89071e123431c47dfa0561f2a1bdce89059e17fc1bd80fb1cb603a40918de50fbe1bca133c6e104ce10c429985528fbf379468a89ed156635a45e58b55022209ec0428fd48f273b1c1c74789a40a47ec30491948e2f3f146798f3509d63542379c9e9155e35945a88bc71a22018404281111dfd18be030808c86f714342be8dbd091a1c9a038c3b50a1a1b8403887db27aa11ac317849080e33a2498486f30dc201c4317853c80e33a2498486f327ca0dec1c791cf2016153c03890ce86f70dac1bd8299103e200417c863c8de71b8428686db0bfe18bc43346ef9b76176c6d543b589be1bbc1678e89076a1bcc2f486398c723f22379c4df076a1bcc2ff855f1bb6112a379d02b079617f42f4920c8ddf137c74486391f2d19061bb844a8b7f189c3f943b59b2a27a45578d65178e06540888061253605ec7a241ad876a06b2291c71319890ee693d832c876b0b542698ec10f1106b636f82d506520b548e486df12622502096c93f1b2d03fe09680ff09ba0ed46508a59193626c448a87b30e5a0ee416781ad16fa044409590330406412a1dcc4dd103e26c465093c725d22df21dac12d01fe13741da83b9059e27b46a581ad1ad2184c22c8523022216fa0d6c6e1024a4ea40d6832a8b7f3a2494d4523943622cc5b243b9876a04b407f84dd07723d2c17282252672461a274cd1d02222e521dcc5e910d10ed609680ff09ba27a45578d651a8e24543d9872d07720b3c1da43b9982e27a21dacbc702221bca07fc0ff0d161b8416a83b481ff03fc38b82d50dc20f2c389862f23a103fe16a86ef05aa1b8407f868b076b1ad4127c6e10c5d03fe38b86e10b7e170c16a91c9278e0f2c2fc8f4b05ca07c41968225036a06b4036813f2612015412780ff0fbe0ee454340ff876a044407f8a0d13de13a452a43b58c8213a482d424f8d7a093c4e689530a460ed2127c67b129625e412789628a47116433d86bd0d120a2c4f1855d0c62148a2dfc5c305aa47249e386e10b7e17b47449309138a1e4c915894c8f270df43c9928d136a01847c9494d938a4f1c4a68bfb1a322c4c13d895b83ba11ca4a6c79302222e5a2dfc5f9129a0b944e28d1f022216fa4a6c3cb1de2416a320c9150f661cb46f286408fbf28543ef8b82877301841dc8f5f03c6336207fc9150f5e1c6c07f8b850fbf01841dc43b593020ed44c4479380c23c722dfcb9116b62af407f85bf1e491c5e66286e11a921c5c54189c90a0e01843ef8d590bc61e4a3efc2d50dc23d2c1728b25044a0cb460381b5042601b47b8479386b21f7c71a4717956235244f582d5122a1ecc39690c9031e0cb2096c95b059e0b544a6812d12de1c5c4f68793156525366508a59193632a44d88b7d032a418c48a471793b22a744a68717122904b648b8a7b138634c40ca89c31a6234740968b9492df272c6aa87931509256e4ad84d91036432c4f6896b9b320654559495b89b21b7c7eb494d93b204445d649419ef60cb249fc93f1b1124c6061934c8a470e2c29148f79a3630049df8d24915731f408988aa91930dc445cc5ef23e5044e6dc82d50dbe217c08992a5278e41544f38bc50222358a089cdb7155a0b5436f885f09aa044c2f986ee822735140898d6308b230ac459c5070d820bb444f424f86aa093a457d2b108a522ae63e867d1b71220e9e38e891e4d0ee628383b890ff32fc2f48db490cf15f4464829890c71edc2ff486185aa1bbe36f86ee908f040c455467d85aa1b7c33e832d103749ec7bd47bf8c221fcc58647b7891a3af23c9c19500c239d4950812e8f171f7c6ea467d8cfa3f723c4c2d50dbe1ad4345866524b214346fe8fdf0db51c5e3d9872d0de7)) (q (ReplayFast.packedGroup 6 0x24422d0c0290705027616a85a109c20b3c7a5809d10cd168640d81ad05aa0cac2ff8469071e09f408180fb052e05444288579849e091a28ec4910db21612133d0df1f66049c834424f84d204520d6ce8900ae093c0d6810109b20b5402441ad80ae06b4127cfdd00ae099c28b851d049e012407b81cf10621f42127c057049e14741338151039e189c6e4426780ae112c087842f04cd147612780570af2012428e85170bfe0da44188d608af3015c12785ff0afa1c9c97a851d01ee095c19284a1861a145c02292ab094115867ec8f5d1fcd147602b85ff049e15f439392f50895093e0e7851d049e015c167804901ee0ed228ec1cf049e015c28e80491d7a02446b0853380520ed228ec1cf049e015c0a8837b8b060d9e2b18561003d093e0e78057049e043c217872700aa099e9e88533021d093e22581cf0c4e3bb210dc42d08a5073e2ff89448383145428b837c835b040426e40579d12015a04ec8690eb607b2038c2bd169d015e0e781c100e2027402b82cf035a009c09182d5110612340138123002a4dfc1bb809f118202ac4d88a591942323c581808511b63f620e7c1c1035a0a3c02b82d5013a17fc2fe857b090e123439388f70ce9070603881ad0382015c1678027002a054416a886f113907060d6805705aa17fc2b185850db202741b384910cca00ac73983fb059e01c42fe88ad03823a9c00a8e0f0b860a3c46893d10896086c0e785a122523fbc31c8b031602080c711421b83b2099c2e041c1927a1472038c071038202742468963118108364538fc88383027402b807105aa17fc1bb844b01470b541bd4071835a00ac2bc8dcb0af2015c16a81ad002a0544013886f071e09f404e82cf051e137c241824f0dc2169403886f30c5609f401381c1005644dc34d8815102e0f5439584190fb6102c05181e1039e16c4115814112ee01840978fb31e263df42da8f3504360832051c5670b76028c0ec45a58af2015c16a81ad002a0544013886f071e09f412785a5039e38e483e45a5848e15e60d6802b002a015c16a82cf013a17fc2fe88ad1ce6027c1b383fb0af2073c2d385a11fde16947d78f790c723f047878f331ea916965ea8061040644a44b8457980ae0b5477686d9013a0d9c24881ad005617fc73985fd0af20a3c0ec87db0cca17049e8826708950d9e02b82d50bfe02740d685fd115a3bb436a86d10af20a3c26f93b50b4a07642a792d7065506b604e8103013a015c0a880fb035a181c16a8965071e09f4167802d06ce4f94225848f1b7a25be1238a3f20f9259604e8057035a05440d34963815601c2303c15105aa069c2ff41ad835a015c167860710c707c412347f1820621ba303c09d00ae054430381ad059e0b543f8876509be1b844314883871e258c7188b7d1942044481a8883040641323f8c057013a054430387f090c7153c45547f1835a015c16a91f3071e09f404e82cf0fe21b5436c849110c622ae434824690c7153c26f47f1813a093c2d1cdfd0895093e02b82d5013a137c2458dbc835b015c16a85fd013a05442ff8eed052e1b442bc81030bbe03ec2d18a51069e39cc8464071862201c445540579d12472404e805701220a641278ed3035a14343368dbd051e29441b3862c849f02740d682990ce6093c6fe46f1a5b60ca20d6c09d05320a3c02b91c90122294437881ac894743344ba8b3315962b8c59d8b27094628220d6c1ad013a0a6433987b78eca112a232d27b08c90c9e3b2841f0bbd069e1b58a5080af02748e482990cda0a3c0d381f100ae1b842868ee90bf2216a02bc299051e472431e8a51064e3f742fe80570fe21bc61b3844a864f1edc37884de834f027408182990cda0c9c370850d24563ba40d384d310c644e4196888704850c9e04e810305320c9c36c86290c5606b40d3c67323923f7424885ff034e3ac20d6c4df035a0272193c2990cce19b43398245258a22f43ad83268a7314e42ff47f18fe2172407f87170a52482a4b1ce311361254e4a9858d0b1e472a4a9d14f0b1645624a2c38f118123de2d2886691db02bc9c9487fa1da3f24093906e90d3387c195486790ce23b47738f5490cf45147b390fc8f27011c69d4477808e3e641c14467808e0e0a231c8330f26234204ece89013909b6517869c813b02741368fdd10d2230404e826d1fba21a48e48727062217fc455886708c601545868a670d42203c3d58477136e0bcc23344638d42203c3d585ff08c622ca433c26d1fba17fc2fe855f0e4e246c433826d1fba17fc2fe855f1236027418888ab10d21a8440787ab08c7118c1a8847f1a8921a6055887e8fe30b5492c4789940a3eea33ec789064d14761198a57197a327c57f8ea716f632fc17986890a3909b633e84dc813b3a2404e40ff906614f204ec26d1e9603fc34c80ab09ba027439391c910d21fc4433c05527551fc607f80ab0d32137404e826d1e9647244348a2510ce08943f84869a3e607c49b047f1a32e48f473b92070c131824906426d8fe203fc34c84dd0e4e09b41be8413043109b607f869909ba027413688691c6109b6167826c8fe303fc34c80ab09ba02748e48e31226e1fc4434c53d1f321f6a3f8c69b101e1eac1a888cf128a4f1c23f928d20dd09b604e80ff0d32137405591ce813b03fc055869904da0b3c89b869b10224f5c26e872710d2015437085fd0abe) (q (ReplayFast.packedGroup 6 0x2a9450d8aab259e0f9c34284f28f1330945b28c1317ee30a40f183e722851e1e13d8e288eb71d6c195439d873a350a279c55d0f0d0b3e0428d0685130a240558a2f161a1a6c407880d0f561eec3af878909e60b3c1528d4107ce334a3c4ca2f01561a6c40a86f90e36203c3d591270f1246bc4fc8a031fea18c49258ac089e713cc4e089d1131a319c4af44f3945e0b3c27982a51a3513ce22f896509e604cc50c8adb15450b3e6a78d25122a2a420d8ca8b036109b68938a2f01560b3c51780ab224e09b43c48dc1140513de67a84f719dd05de0bb9328922f040c46b47d79306292c1768be08e8f1d1c4c187d717c11d1e6c189170b3e1d1c31b47d7922e261452547478f5a1d1c4c587d714f62a143e18a9c8faf264c3eb8d510f8635c24c9cd1d1a4e4efc698498b980630243e18c1c86ab13f45eb41a386aa068a173cc25154a35746be8bbd1a0e0b9c5a3439d9a7a15741ce44e98cf6270c33d8d271a8613a466a83e71c3926266da8d11178e35945a88aaf14d2361c1738c2c8c1718c430549879232211249dca1b174a2ef45e1808507ce24ea4c2cc6b0fae315a4c1c2f105d228d24c0c2971f7120de016885301ce12f214fca67106e203c408829e90d31dac96e886886731e6419c476ba07e03043b5497f808604124bdc5691e19136e26d91ce92f303ec081802d0f32281a4b1c19d12c525d632986f08d8b25d440a86f9101e1b144f893231ae924f62ab85948ae315c4283893c92eb35242838ab08a97152c6294971915e442458f45318d0614c24b2c47b1801258e0c989fe928b19dc22d8efc915b2f8c1768a4c914f229c57d88a711590e4e1ad8392928726e44e282a113b513de83384f69283186c5a9493fa70a3f0a49ec4f9152924c6093906091c3123423b41f5818607d22b0cd6913da04445e542398ac23b8411c818491a3238446849119fd624447cf83b123a924461d983ad1f41220e08188828cfb19f48eb437990d2154a0a5c379029523de79d90bb075e42e2470c2eb05de2f8246dc0c31fd9234657182e915f522ae2c6858b22b5222e44588ab1b4d0bde60f8c7305ee2eba457cd491de23512456c2f1141122ae30d86211a210d564558d3706aa0d6467f48ab86ae0d6466a48a990f6084c45448a785e60bbc525488b8c3a186c67f456d8ada28c2441c5df1e9d1f2633886731da614720cfc19f13211bc633c90128cfb3e941d791dc8a674dec6bc439d94f6349c6018cd50c16347219ad02b16410c766be82a51a790be66cc8d8b0a3635a2116ca0b16a62d146e78ae4836b146c66f41af8cce0f641e28f0a835b2f045008a05045a280a0d4d2c30655021e7448086813b20a425f4087a392021c04e8049013a4e0c043809d035a06a40d7810101ee18a475e891924760a646b0833d0cce0c74702815d0c2d06be0d48087036a1b7c0d741b5810e0274080867c835f0bec22541a98352021c0d786df04ae112a0d7c091010e02740d48d610a660244043809d1ac206b491d81010bfa00a434883348353027414c828f0522199c3398091010e02740d681b503520be418e844b0f920e7400f41a9810e02742ff86df0c2e0ca40d481af115d0be63468e5e836b0404043c09d2706472404e82990cce19cc17c86e1035a08d4194832d0de206d44418055010d220e2ff885a894317fc25042f9a3920be2440d271128628d23e4cdf5085a14b44a084530daa1b5c06c841a8cfb17fc1c78d9085f3027440d867c859f333c5e0869c841b0e7417c409d859e027410687c910df06cc180816712060ea496c802e82cf05940b382db259a0bfa3e4c20d013a0b545cc872689430e3c13e4219852e035a106c09d0f92083410c8903110206cc20c8cfd256e3982106c20d0f920b5404e8257064a03a407b84a0841b0b5404e838f0bfe040427091b70bfe0e3c1064869885e113a3e4c09d059e1f24434844b0202240c97a8d211c3e15f41234869813a1f240a880f701fa211443585850db2112c04e8903036621a23e4c7c905aa027408084e10396240c31693d103660b3c38c80d912622382434c0f701fa222a3e4c09d059e112c0d985110dc2240c2a9818b085e424a379d27f25de00a46fb463987961f2a304d2070c12465a303c48d275516d629187ca8b630bcc0429342839f1a4493e9004814725f40f189e2813b06b404e81cf014601543138e730cd619843348f4b0b0a0de408280e7086a002c2bcd3752041028e0e780a3013a0b3c0d68579098a3d2c9d591f310c515e604e82cf035a16c40d6809d039e028c14b86e102a20cac7438ddf0b0616049d586d108d23c8c2bc41cd873e0732051c1cf05aa027405185fd0abe06b42628f4b059e0a5c9d585850da222342a786e1065621a496c9008814702740d682cf039e028c16a85fd0abe4eac2c286d90b6224fa051c1ad014624ba0e7c09d039e153c0d6809d039e13147a582d50bfe1b8416788aa839f0b540e745b1836a4e6c24b8f07089d16963e48862839b09bc062409d82a20b540d6844b013a39cc2708f4b0e4e189c074836906f2200401680e71bbe3c240e6409d85aa17fc1c7809d09c2230204ec2d5013a1b3c14b8151059e06b407d810311ae169476f92ab0a5a047c92484ba8b4b06b404e86cf01f6040c14b815111ae0b542ff844b059e091c51f81f303e205a4061802b07fa) (ReplayFast.packedGroup 6 0x1a6c40791270cee096c6eb8605154e35d424488651a5d06b658f91c318b1044e048800c80af015c0d6811315a2096c584826d05220a2212dc25b1f3a28da148c08709ea3c1442183511f160e2472e428985121b0434e86530d061bc40ee8acc85132d9c572868303ba1102136cb091402299461083411771044e5848ad104da42945328ec31de63c14341869b10321d74406875f101e1f644f8892f06a215dc0898e3703ee4eda136c9f104da1b04584869d0ca61a0c5c48b77143a2ee43f08acc84db2c244f88c2117c62d9c51b8bf915ca17843f086830cb21a72116c7f70da234ea0d6c057035a0034043822d0d82096c7828f4b0632470458691ae84b70bac1768a0a845b3c145b38a3717f22b9434182f30c4a0b820d6c05708d2003404380fb06e2131c08188450a39044e5f1898f146e3a6c57240578226015c14782251bca4f1c0d64113822608b402b8113001a021c8938673051e3d3c89b82a88227015c006808713060a243388291051e021c3c085850daa160c339851d11060a5c52883c9077209541a7405780ae044c0738013013e009c11281ad956634545aa8561267202147e941339d76495405280af10ad044e08992e5045a021c89b9127015606b42f78b0d23e60d4447f869d19c627e2089c0fb00af044c09982e31bca048c082825b0fee015c13642e38266044c08292e5010e1fdc11642e1a53e46bc40787ab05c108b658491371e0a19dc94f880f0f5608b430282e18d82196c23d8c0484db0c1c16b826c84b72acc68a8b550ac2096c16742a99612429417091ae84db22fc9af91988267048c0a0826d055204ca167c0851fa104ce6188ab31b16158412d813320310aa60898123028209b49728103093644dc0438103059e0b845849137063a3bcc53284e714d20a2c2ec869b101e20343b4875f05c60aa410881e103b2220c85242cfa26e0b3c170cbc111f2203c116c6cb1db608b2167cb09226e0c74779852b14ca139c53485d918ca1a6c4078815059e1d641ea81dd04f6410c10582e11c5d0c7689b9127235d09b608992e51192021a12dcdab03ba2d5211ed235222d084e89e910b03f23dfa0d6cb0d224e44dc0558f050e7e1a72089d2e50426096c58484f70d9a021c893826d035a4d7411e811284db09b4251421384b61a5c18e839d1e96048c109439d8a520c1c0068b4d26be0be47688746863b040c9728845010e0dc42c286d10daa19d418e85df1d42088c96b875a84b7096c1ce8f4b020a07c401f85f7048d0e76972825b020623cc28685f70d9a09f4973425ba5ca048c12d8f4b04273e640f883fb010e0a2458688810226192c1ce898909d2084a12dd2e50dc2021c3f78bdb09a2220c95c91910f7e078448f8087137e044c325898b131240ac12d855d0b2a1e0c3fd93228fdf1fbc7a582248fdf4b9404382111bca1a5c0818bdb06e2134444188450b0a4ae4015861100ce088c1fd80c3250a1fbc48fc8810e7f2f044cb873f14091fbe04389bf0226192c4c589892056096c48f855d0fde1e0c8f58595159624ec5c349bfa24e44dc34e8a691c8e14aa4dec0ad24bd26de0478fda936b02cc4d8c0a9016a02dc7499253048d13de67784f703ba14aa483cf4b1d92241c0cdc19b0e51266e313855f0f2616124c9c0af0e51241e12282430c52010c63448f3859e3a223d7c6270f5e16021cec39d1a8503d607a8907097922fe8d98c7f2366264a1f3ccff1aee0f9c6d1481385e201623d7cea90bf91cee30f87868d0f02ac33f85e705d63ad45a58b1d20462cc22f3cb0d0156449c666869c855f02ac8938ccd161a1a1c15785e716322b1459686830c150abe58680ab199a0abc3d78813158e2aec39d8abe902736bc432880f11e62cba3d7cb1b10ca2af2157c67f055d1a1e3438add21ee2fc2343cb0d0d0e21943d7827b15bd1a1e5af8b590d0e2d823d7c67f015637ba39dc55d1335179e175935c855f179c15746c985162512305c45b117d054e3d781530c16449c53886a126ba203c40a82ed0f561c6c36482a50e751cfe4328a028e772a344328a168d9329d47fa8a128c1729c489386a126ba203c17687ab0c15054e3098a710d42203c3d581530c1729dc1528a8e82a71eac313873f02a60a944e741538f561cec36482a50c1635bc0ca815304951cfe6968d230e7e26fa3d7c81313621a8440788150f561c6c15287ae936330344328b5e9027303c5ff88131845266e31883e71185265e95182eb1501264e13d8afa931b02ec2fe8e3c9317262c54984fb14d5262e28484fd19d51eb633b859f0d3a1eb432a86810d0611ec5c549858bde43fa4c1c7f70bde33424b2cf4b044124560ee86f0873b343469e8d470c620e72432cdaf20d63fd23d7cc0116b63fd45fe42e585ae0b923c4d11b03e11a1e1f388648d0b0eac043464b8c962e743428bbc8c971a1c3448d5c855f1b04157460ba2ee0a94426423d910226245a6825b0ba208f2279d173225a07dc8db431d83e609a43ad42e783e6091a167c44924a508f667a88811312096c2ae8631047a2b2c2ea8b0e84b72204173423d84f618c432587f90ff61fb43c18f251fea2d92109c21312ca2822109c213168e2b8c5938b33161e15743054213a12e2204893827b0f12084c11e87af122a0c745ce8cdd09e508f612d8725047a247c16749659b062a4c5358a85146a)))) (q (q (ReplayFast.packedGroup 6 0x1a7c29240578216021c8e480330cee42940ef814d0d36203c02b8d1314da2fe48e68f3680af00cc08581df2392021c0a6869b102e1d44089880f0ee61f6485280570cee188418e824f05ca1014994819503522ab410888cf1df2042450e42e595623cdc617424f953e3cdc60f4113a14a2a846c788df13c1042e8e4803315a2042c080824f02261a0c5cb83211711044e0198ad10216449c8e48101049e044c5c48cd717f2343c1458559128a33b2089c033010e2b448e4810b0202093c34d880f224e19dc19081131a8a2e5c60280f70ab20a2c3a684571a52117c68f84cb0d224a22127c03315a2042c0e3d1c902020b8a085c087239200cc17281df121e053433b869b0216203c5368bf9263e33b20a6d1c11f1644da085c4d10a1a19dc34d880f102a203440b87d90fda1be4395824f063a0cb46e3814d119e3be40e3835106a60d74497810b173e0a2c605410b9c46192413a8285040618cc085432d9b0a2ab498f8c2a863b2584489898e849f3624558931f185d077e17291c90066093a084c35303b6077c6d788170e56203c3f68dbf0c1a0f9431a8e23050a042218cc69f19d9093e18c824f0d062e5a18ccf0506322e246898a6d17f21a0c8e68e0c86333c14310835b1e010b968e480330cee2ee45508a650d0636a48e688f9101e3cdc61042e397721a0c96541a9848a1b541218729110e06a2048c6c312ea1a7202bd1c900ae178402b80331351015e34c805700662c24171809103ba1a8440787d9119a15cc32982e51c8e3522172c35b2462344a171cb45246236a2048cacd162214c458f40578202024402b429f8cee1a6c14f869c85c3030c95a42cb83d20b32149c29320fd0abe34992d708220894111806711d6075406188cb27c612d44424291a5ee002a136c5011be501ae2f7806a84b73a64415422d83c634fa0d6c7fd11e20e2c4524107a22e452c0fb9198806700cc48c805510760d9c48d8107079e021a0cdc6950cea12fc15a800a820f00cc02a891906ce246c08080ab061a0d440838d4918b2335c30e9268820f1a8440787ab020d054e0cd824480ab00cc0d68e5b1236157c34c86690ce2198c2b1822d2392044c8e0890700aa4a7c40787ab01560a940a98d88845b18a470982e5120e08b416680e7020a010c76441ad806602ac1a881ad010e472405d898506de3c148e0869b101e1eac23f8112849f3c146028cd714fa352436082ed25f906b634c8033008e18a40d686690ce2198c2af89870ac62634073800d1c26241c11682cc835b1a64019891920ae06b42f78e89049e39cc7698487001a43ec70b800b0fa61ca4882424f85ca3d2c9d5869313364bc4207800b045b4dd40b441ad8066415c34c86290bfa09141e983d71c92219a087c3d9021d044e1368d3e820f2c5c23f4033845a040405580330abe044c8e4881f0d26041c2c286110da2189c350880f0f56093c58b894c820f0d441168113051a03dc01991c901fa0404055825b06d20dbc74481070df6115c70b9389075220e49b581e90609041e35088190eba205c395828d193a239c4e281ad00c2007c09582f503d2041a12dc351045a044c1468101006602ac8e486a1101e1eac363824f0df6115c70b86d1243a43ec7449388849f35249348c58822700cc08991f3001a17bc0434113806608b408080ab001a021c90e86111f560d44099811304b6093c6a4425b8df6141422c8cde849f48c458f41338bde3ef2089d127226e1a6c40787ab08fe1eb458f82eb180900ce34c8033045a04040558113239204cc28b86270f5e4d5c1b3413385c6449c09985051a261a8458888150df2312468488931a1d04ce58686a1102a1be49ae8af7171e4f845ef4113845a1a6408983670f5e00cc11681010156161436a813304b63334127800c84b72c34893935d145a47045a4829105d61cec3188c2a849f06cc14b832c826700cc2c286d5161a08b400691c1020202ac14c80fd02661a6c40787ab049e096a148cb49169e2194566424f854a1b4400680870d322c5c4a686650d2e093c1578c110d0e35ea127c9030996093c4334033845a03f407b82e105220dbc01986d10b0243ec1eb938880670d441168033051a02ac8e4881f0d42203c3d5810105c611f422b829101fa03dc170867505760b2a171c6a1102a1be440787ed0a9625c46a442e18af626d442242cb85c21e0405480b3014a26c4165886685c3076411180af014a219c1e98246852308b407b80fd0d3217f414889b50fa10a4611681010d3217f4019828d01563a2413e937d068646141544033845a044c006808706ea0d946b0836f23820d4408080ab0d36203c3d58b0d04b611fc66686e1026621bc019425ba38222bc6a48787163d00ce055822d02020034089808706ea0d94400869901ee21141b783ab06220d440a2825b0dc206cc66592f50266202c2be8291099600ca148c6970671096e8e082af1a0a179a116c2e30abe096c349829105c208b490e42e184b6472434c829113e20c6407482e0863302ac12d829106a247244f886a1101e1eac363857119910b8e148825b239202ac89389f11bae1a84664880f0d8a2a9a170cf05161a3322154c4dd11810a4612d8e73239202ac89385cd161a27c49ae42899892064c4dc426d972e35244328d4484b7044c34c80ab00ae39cc00680871f5647043d7866900aa) (ReplayFast.packedGroup 6 0x4c686d90e3075e3d1207fc56f2471027e098809f01fe021c16b81c1052e040406b837d0d46104c6fd40ff8262027c17381bf1d1204042fc808705ae0a5c9e380ff0d4e136431d854f0472431448886ed100e228c1ac826684733a2411c42e79d1217e404383cb0a461f2c86288f105ce47a220bca3f04850b9e8918205235504c604f82e702610dee36e922a86ef004c2d042e7810e0b5c2fc938708ee123c1bb88ed05cd0dde2fc93871bd2104c2d241bf8bd2175c2f18d9a8263027c09881bf010e0b5c35382971f323d2c4bd42398bf2091a066c3070a5206ec38b88f1019a447c8ec856d23cd06fe04382d702621a9c04f85f91d12120c11c4131813e04c474485f91f320e9429e8f4b03e206fa198c30711e2479488e82071f4906fe2fc83cb0b6904c604f8e89052e17e404382d702621b7435185290c7614f418388f10e2e447c8f382071f4d04c609885f9010e0b5c3588ce90cca168a098ce89278e0a5c2fc808705ae0cc409886650c764a2c29e81bb0e2e14a458280cd146226cc0ee81be86633a242fc8f4b10c504c66fe87b6819b429c7a3820721dd027e04f808705ae033409886ad0d4e095c1b38980844304d47bd4131819a040404f808705ae03dc11087d1270e04c2110c047052e1a9435582571049033604f808705ae03343568213891a181c21284d88263348420d40cd813e4e1c04382d7019a1b7435583b5004e218a066c0cd2756189c76540cd810e4e1c1bb848f08961b6c3b58fdf085e113c05782e6813f021c16b8297278e3a24214809f0202095c07b837b01fa0d9c35286af10d6161433a863b0db2026c06693d108960cc43fa903f0186236c11040cd960a148c22583cb1d120cc40f880cd0262236c47882251122084a066c5530a32033204fce89010e0b5c04f86af0d4e160c3378239a786091a04fc08705ae10a47448239252e1a94419844b1ce6189c36d84171d92117404f44298daa1aac2c3409f9d122c1404f8f4b083707c4433409f820616fc04f85290e2e405211cc297010e0b5c36e92970d4a109411c8e391d9108e636e8425010e106c31d8e891bca117411c4221844210a222ecf9924ba23ac220c307085319f47f7887c84731b7421283cb0a4608e458244258c4e48a211ccde50471106e28685bf10d108e67cc925d11d60c1c4788891231d03367448b05047226b44d589a5134e26bc06689a083a30a0c0e8440fa28206540c98c38880b0a5494a43e5a29e10948aa43d7915224da1e9c5f70d9a09f21dcc5fb0b9208aa1cec5ed0d650e2e314908a861721c4185434f8d2a0d3a1c4c68f0dba1aca1b4c61f1ca6492a1b2c19314fd0bb6176830286bb1b342fb8357917e0c821a9c0fb122d0c861e5902b23710b1634782c50dba39c2162c28d016e02cc34782c50992127c234852f0d6e1b3c36b86750f7a16648b442c580460b14347832085a71b0457242c5851a1a3c36f82d3010e217c2f882c526ce291c9b642c5858e0b144969078869f0a549cf434199f60fea196c42308ba106a195cd1506b6352a142c56b19120d6c142432783ae0912190c28d004202cc3218ddc863b190c2cd890086170c2c4994319801a02e62f0805702920c3405c42fd87b2216a05cc0870886052408086a1101e0bf405c831d06322b3218ec7d9266a23ec61543198d060bf48938ae5169e0a2c2ac8945166902e627f8dd101722cf217ec7d9163e4cd46a242ed89320ea2150c6d506550a7e1e783d90921093e3118914829305240064153a3be16448b041498ad62b4408480870292195434191370fd612247f18b968293054c08480870cf21a6c407880d102e1ed43a882fd0d7a185414f87eb18ca1a7463287bb049e298418c81491e6e305214fc15305fa185435e82a10d96156430a86bd0d36203c33c829f05da28dc53e86c915290bf60a98109010e0bf43f58d93155a2f144f384e31ac50c6650e896124422a5217ecd450d3e3612176cf37182a1a7c60242e58886021a150c69d151229f49798d32853f2e5c3058ba682a7021c2218109806604240a98d00851309dc5a2415382a60a2401981090cee2a844f08d791842064c1aa428980663b320a9c057006631e4084c10905da0b94084410b82a6092a084c1090216015c33b8bf914da0a241aa8cec85271d7409d410b821642941508621003a3eea085c2a102161674310801d05260d444978677224e0a7c34e86550d0244ac60582fd1ac50a7e51b8a870d8221e2085c6210542007414f8a630526042c1ad86bd14fa2f64699429f8542188400e8677224e0a7c32a80d31e0a0a4c301835b0f72301453e88c71a890bb617882e9146d0b9602b88ac8543015c00642938cee118432986510e290a161ab8c98819b117c06642758a1a4e9a10bc377064d0846146821683bf00a464541db8ace0a4a0d4ccf91bf1053e176814e829b141459f4113802226d2086c1dd0121042e6c982a11a890426310917a80af00cc568810b2392015c0808ccd0212250c0868b8919ae1a0c18c410d8202188419088e51a6635245cb8c0524461a0c1458815101a388c8f786f90ebe09d4142908308523514467901f06a60d740ed81f7276104260858057020233348e480331772340449089231b52363c69c89e118421a0c8e68daf0516205471191ef0df209d4142810d210610a438e86e51ec6)) (q (ReplayFast.packedGroup 6 0x32406e8e79028a026411084530896030c20e842d085610c41ff8517229e45448ac8089066e1c34384931d0ede23641f79157112a088c16f853881330f6403980759ebe38fc89f4073800e016e9b990ac806f001c856815b000e42b406e80370372153c8a940378a863d7c02593e5229a001c856816302f205fc0be908122aa452c0398887227e0ffc20680d104a6454419984210722389a003c0dd000e02947af400785320a340038ff300b6063c7f480cf07f21ec407780bf2102051c840914b21f200dc89d9134800f19c4333805b031e454c201915502d63fa407380cf0096037473c80430882061c0c09081051a4f1c0e08007013234ec6ed848d098e1ef444b889c800f0f948a7849300e6452c0218079028a001c0ea802d065e01d41c6931d2642094c89f40758756225c20a93d0800f453c039913504ba1e7403a935b0012001c98e87570f1e0e341148045112d110614683f88877044450743c9879212bc25388e288530f241a283a1094e1e5206ec0dd227e3d7c10190f8884f011c93a441b808e00b2201d3971fd10fe69a78fe8873b26ec0cb895486f309ec0ee88dc866309ec0ee85dd08e50c6e16a8e65010d0c4e9379368814316e42de843b01410b9e34586b083a307444eb426b8cda19a4330866b0c5209ac20a824a82cf059c18042df812a3b2216ccea327b10b2e7b4808684d716143688674833312e425d8471033108c67f78b5482df0ccc2008e2704620222032c67f2406171a028c1950a75000600b92bf2612005c95f802900560144032910125b220fc399829d00160c5495b82db07524f9c39382df116a00041804065802e4afc02883a900ca0aac005406587f20c14334866124fe1704032827d0b5e1c9a028c017257e00a401593851c3e07b418a83a906260a7400580bf018609ac9a883e310724adc12a83f9092a0fa416d83ff00a2109c9f3816f105e0b7a155c087060d0836012820d0eed0a26345917484f31a2c1ce423f8796328c3c885fb0b9232ec65a8cc70d36205438d8e890a4624f40f087ca84730c1c8a5422585a2004210ec49d20dd084e1448212842f19cc33282ca842731dc13d8af2823f007466340cd819a133c03692bf015a004c08f41d19536065416c8c70838312c40914091803a02420dec5331ab5027e04f83ad07663d0209bc985010d04c633d8600822719e431287d90eb218144668403047d03fe183800a819b048c0928013015a494a05bc0b712ce0a0c13b8972816f09ec13b899c812f255c4e3408184f60a0c57e4011810e0b5c008868b010219a4183800b0846025c3578f150b7a10dc135914907f9025e0408e890e4d023e04791212352080c7d4408f812e3e0c103910e811b07440de8c608103021c16b8011052e020404686af0d163a24123808f190a370c78a4097840a08247a9408f8cde1f9c05a8002811b02040808e89052e021c16b80110d16023435886d50dae1b7477b900d01ae1f9c33a85cf1b960cc2046c08705ae004404081011d120a5c34585ed0d56035c04b808d147e169c047844b05f6070491b408f8d163a2408080d7147e021c989808f05f6106451f8440812f3a2404388f1060e469488e82031f49023e31685110486056c0478378811b3a2443340819d12021c16b8081004602d40f6808d0d5e091a046c023016a07b44334081a78e0a5c04382d700221a2c04b86af0d5a023442388e11d12021c7a58f9909b202043ed81cb016e0dec20c8225048e387c48886ed0c5e21f205bcf4b1f321f6c71c862d127e090a04fd0d907623cfa046c21323e5020611984d91d12021c64b81cb0c2203341bd841906362c14123822f016e28fc04f88f10102023409384f0819b3a2471c896e813f08cc4c889a51346204c4a840979d120a5c04382d700221a2c04b86b10daa1b5c36e8ef7013e32cc4bc86750056121c6e580cc813f004404382d70d161ac436a8ef70dba3a2414b8f9901ae372c0dd8e89278e26cc43f8ee1040a061204bc08705ae004414b868b0d56027c07d8103093619d404b80ff010e3a2434580fb0206126c33a84871f4611ac3ed844b083233a42208e77147e404207fc08705ae004414b86ab013e1a2c07d8103093619d404b8fa301f6040c24d867508d612142438e89010e03fc2a987db022633a420c87f5088202fc11141138cea1214043886881ff226440183a1043a037c49482230881025e04380970e2e14a4478830723c5025e2428103010e21a46748097160a23c41838ffa813f021c16b86ab00220a5c2f6868b01ae3e647448087013e06ec07f87db02620c1c33e86ed2306065417b40ff837608cc47886f7192e04dc18390d3223a02dc8eb8fa51462080c07f409f8bda1a2c06b8f991e963a24043809f0226143c92786db044a1f6c0e0c4190881044e06b8e89010e21a47cc8f4b0db249749368e390216117204fcf4b010e23c4183809f0a1e493c58282252319027e04386f7016e325c47882331e960aac04f86db0c2218dc91c873d050629e46468279135d02de1198c3b187a30cc51c8c350c36293a04fc2ab192e08cc36c890f021648e413b8b048023021c0088e89060e002c1f1829d035a1252008c09f0226027c04382d7002202dc05486ab0bf2095c2274011810e0b5c04f80110d5e044a008c09f0046004473580b70152044c2fc8217089d) (q (ReplayFast.packedGroup 6 0x7cc433418982f606242a942e78be637b2078d26701e219d2158c439103a17c493141cd839a1702143c543049507d61d283a7005607d2139c66b1d2a37f2000c00126e109c608092ba8157319489380ab26324e7430c935d05e609b654f8a870a362a5210dc94f1296257c10d895c82d70b441f6816a84bb255c0ca843a84a7331413d92508473132426a8224845b0bc43d3850a84470ba4771421b850620f210ac215043507fe0ff822321560814859422383f607dc86141ffa13e426c0ff90a8843725244b3819712d908564b1845513e5073e1ce8994828b1a3414b82d101ae05140e785f883ab0eac0ea8225099a44420ead29923423e041d9919a83830bbc31187590bca393a03dd1cf092601ec83782b909e501ee03c901700fa465c03d9099239e0a6c08c8723266213cc15991e52656096470d912c8373263c208932a835f1a2c95441a593f6281a0c3c283030d01ce30985d100e5068e97d93ae828b199423482250d69027e04f8144830714240c1411785360c62078c0f1022d06862b38646807f00fc479409d88de02720cfc5d10ba9061e30e864e8307189410a41818a0a0e4a0bfc28d035d05e6359816f85a24b7c0b5c5930021059630e826c82c718ac186897f049505861e5902b064244c40fb917882bf0df40d1902b23f1056e2f690fe82b33e043578f8c828f0b44347828d270e4c2406b4145a1ce437c1d78f48824f472405c40398be600e2091c5ed05cd045e158812281df2acc5aa80851a2903760198cc681a3254c08b40cb8fa20e0a064cc831b32065c559403182c23cbc06c8030817b078c003409b97922efc3188bc481331e24003408b9f5224c486b40738c620a0c375406da05e3d4409390a0806f04cc01b4063848e3dcc02d403780c600e401b4063a6ca0f2c02dc05b00c63f3c101913080c708241028f5880b746e47c782072229012e019902b0c7101061168b968073133c34680390082039c9bc404182861b5402585870b020dd402080a91089012e01c84cf0b26050c36a804b07c20dd41b7842f08a202a44228580809700e426781430daa3ec42c0403982861b541dd8586806f00cc8154031883224a404d4009885a0f143cb4007a2a600dc01c8007229a1234039400781ba00240528f5f00b63fcc01880c90a6a001c2a7853f215a45540b5806322a201b4840804b034a00dc09f818322960c5c89f404b819200c4200816b00961d0c3a093371c82022c138913e80db051c0b74063807210b403680dd014a3d7c0038e79010e018c1d9915708520a34376823880c701b4031800712d2264413b913e80db0f0c01c406381ba002401c8e79085a0f0c49481ca80b7037400480371cf220144628728807300e402d914d006e4f947f9848d008e002429f91550a9e42b40038607123a10248409151028e13ac4ac405b81ba02947af8039229e001c1d789b28073453c06e8009014a3d7c003854f079a14fc1ec90ad229a0f948ab80cf17d216241e58952806f016c8a680391fe6056c85681592102059400481450a6a001c06e8e79006e3d7c01a80cf03421d1438280630756225c8a9842d089e10640e5405b80b648fc7af405ba1f2080c89f403980b600e48a680091cf2454c24683cd0396104c1be857d10b5016e01c923f229900e601c80c90196016c7af40398012454c04c903907b600e41a881450a6a001c06e8f5f0a9e42b40368f5a8133454c01c83510012051429a800701ba039c256915504e63d7c2a790ad02d60684036c7450e861c1499b91031cda022444b915707fe017621687668013002402e83d922a501768a983db10b5002604c800922a602f485684d9092601748a680dd00da3d7c01a821b229e034438092eb0fd2125c1f240d1800e034204cc0dd00da026205ec0dd00da026400380bd010e067c4a840bda2a603741ed8f5f019e03bc84080bd02be1c043b784c10896114c38f9155085a45448a783ff1dd5057e02e914d22a60f6c7af8035000e026403140bd80ba45348a983db1ebe00d40a28007017903be02e914d22a60f6c7af8035028a001c0ac80bd9fe602f4044870d0e0a026488140bd81ba0ffc200844d0ffe21248a8409980ba037404c405da2a6002426c91531d3a112c8a9849301de02f48a78009000e39e47af84150812104c7f9915100ba0ec48ab84e1008e1aa477740efa2a603bc004837709c2037473c868d00da03ac2bd885a81df002426c9152817b002405e80739cd6011c03940bd8012011c19e837f0f3e145c418833d1ac101ce19e8286806f03740524009800e0374004803700e61f548a983db112e26ca039c037017a454403983ab229a0ccc23a80070926210c0af8ff3007210041af87850dce4bac38393c12206453c1e38f5e817b002406e80bc80e7001c2948072817b10ac228407585f20c640de40098012454a02ec05d220500261ff8475000e0f6c2468f5f229a00d40048075229e225c05e86e70e0e034603180d1227d01d61e1842d1ef500268a683db1ebe037485680cf00ea002404cc21b112d00260678075006a001c03187010e061c8435d80bd06be453c1978009085a0e8424984b10f1a40e203ac035000e0eac1e18063229e1c0c35d80bc80e74c6c8aa4037891a454a003d15300e6001c1ec8074800f001c856854f1036001c856854f006e3fcc0398f5f0062) (ReplayFast.packedGroup 6 0x35e40488d29096e135401b86cf0d6e32cc6a98d8901e204442ee906e825f2e9c05c8c6d1afe36140398d88817b2e9c05c80d3017a362a069c0d3025e2cd401e8174825f04bc3418ba7003a44ac32a80d302de329c01b8d2925763f8a097c0d31ae6061c0198d790bc20c6434d91c9102e2064636872b0eba02444e98d29033a04040978bab1529061e0198d790bc21a6c40787d91df23612069c0331af2034c0938c6c81a700cc6bc8d8901a6024414188f91a522064080875d030d05be0b783ab010e31b46c585eb0d42205c39589d300c2066c54a8193025d066e0cd8d790756021c63680912565066e0b780331b1505be1d5808702de066c092c15b0249066e4e980611af21a146368d890bc60a0c1d58e8902b1061e0c38a9482df0eac0438d891afe31b40b8816f174d05660ac8f888123449c6c482830c3602440cd8a94812336242ee8d850506024460a895b061a2cd20cdc2f10e1e1de40c3c50b13a5049605e8b3481233624676907b0c360242071c61f032e4fa407140bd98da362405e8d730c3e09dc4e9819d024a31940dd8e4b1c9a4192092c2ef04ee02f46b98ce10ef2187c0808d29257619ec8938604817b09dc09280bd04c246842f48ca6824b09dc1688ba7024a35fc0b7c0731b0904964e9861f25be05bc65385c30bda01846bc81dd041e1d3c3ec8e890aee0d440ea40bd846a02f46bf85ed1af2077488640bd903e354c4e98ba7022202f4092904681730a6c05c8d8b063605840f18d7e81730a6c05c8175806635e20b0c2d506360262092c125017e22c20a8d3c7099e0b5a072d05701ca17f2086c19d1a6503be21683c908c502ee05d810101de107c43d885d120a23541eb84ee81df0dc408080bb020603ec0868845090648b44648e0f079640ac5aa8dbb01de09ec8034119819206ec45f90c0821b03ec1b8890d0206211473987f11eca147207cc55d0c62174446140e38ef204ea070c67b0fc502c61758368813b0bcc12740918bba0d6c6f087f9030d01fe309920e809b19e473e403b83ba00ea01ec03d0632188c11481dd239227c46328090807b04040938229156e0c6400e92bb0c46043201dc1c126a500de080803706c6131c3f5801308d20f3c1dd923f27ca0844084829901f63e2c97784170cc61a3416b815114a2076410f82bf0fbd00de42186d92749004e080803b2392131c3f5828d08d2042401e84911bfe0d4440f804d006e398c009404d8d2a1b44085824521f6087c0059391056a0ef201bc1711b061fac01b828d0d2a3a342aa83cb205617dc366888b0682262c90487d711d20f9a01ec03b0fd61a5423486d90da601fa01dc037051a1a54234803b0da218ac746803d255e01342b48799125e112a026c03b051a1b447318352807b00ec31586d1006e0a34234803d1c32321c225403d806e00ec0b8862b0b9217d4080810902c100ee081803d124a2944026828d00763a3401e80698ace208a026c0690d2a00ec01e892508d212fc24586db14a2075c9e5403d851a00ec7468069007a02c4497803702e21a542b2809d091601349dd82cd064604049e681bb0bf61bf2026c03b051a3a342b28e12807701a401e80b1125e0a6c23484930da60c0c1f482ff092200ec02680f9065e092c95e80e105b60464071872309da070c0e28305270a0c5207cc46901f205d4932800b085e378a0bac2ff26121a5423484c30e6e0fcc93f8175001600bc1d440f985fe4c2434a829b0926162407c84c324fe002c1599341060a0b6c0e183a904a21d2a07cc6690d2a12ac932800b056610f42e040b1924a00dc146869508d2123425f886d067a10e49b1838100264dc412282651bc6062c223401388d23a3425480f9002501a64928037051a1a54234811b00d21234023803d00ee1e641c0802d03ae39ec9f2824880ef01dc19f8df680d300dc0b8846900d202c43698491096219a401e930904fa0ae49c785c88163040449781710d2a11a403f8ce9010e1b8a03fc327021501de9848749001501a60b88eec806f0a3401b8e8d0c52249471540378cd21b4c74c8407271600dc36984070cd23a64249806900160acc15a826b05364afc1f882ff1c860c1403b9341110e0ea416d8167269209440718e51005e10743e3406984d618a497b4037806e131436984070cd23a6413581710d2a11a42498589257e4c24034807f07f60d14926825500564c5426180c3016210dc11382b91d0e0732034d3090536002c15a82b305fe0c141d482511dbe4d041c582db26ea1d2c0e48314806f1b4c20386691d3209ac314828d08d212441b590fb001600dc02f819b056a0acc1cf886d1bc6062c49292f11c721f9412d821f232100de0058469006e017e9848e6700d100de005866903360ad418440138026046c34a81df26f20efc14a859308e20f0402f803707a6101214ac29523924f3214ac01302361a540ef9379077e0f04238805f239200dc0dd83010809077e1e680138052004c07d8466804328c42ee81d08027004c95f847102360a54014869500421e841a79309203623d2010c013257e11c408d829500520084013869514a24a0419b9379106e077c21c8e1707fa0d7a19bc0210052009c528928105a2004c95f847102361a5476f8435066e0d7e1359388866f189c0e5424f8aae172c12743338d2236b2190cc451ad10ac615887dc862f))))) (q (q (q (ReplayFast.packedGroup 6 0x1b4440f82d10016003c1f583e9075a3bb413e40238016207c16888b3001e002c40f82d100463a242ff853c8047207c168800b001e021c26f84e10202004c0dd8e890046027c225802f81d217fa011c0c900660152005c023001e0a3401786930096157c40f82d1056a0ae40058e170f3200cc7dc84870f260b7c4a3801f055e076a025c02f0d264e1c011828d010e012c02f9309008e039c06b84870cea0c74254405f80960b442ff400b8cd23a54829800a809700bc025800f03421a4c9c38023051a0e3c250879900be0ae42dd82bf016a019a025c693270e0a34168814724ae4c241628481196619d2017c02f0bf24e1c0df827d00460a3402582c105721e6402fc877239d012e01785f9018900be9c38023005e017c40f82b90095017e168838901ce0ed2011c81f05a2008c2fe8023103e0b44007828d0d26017c03793e303d2166c03b40678f32019a03bc047051a17fc73181a7017a03ac658833880df0b440438693056617fc170855f05461702033ca5101ad017e007881f004601bc07b828d0202011c34982d1270e017c3cc80d70066251c00f88cb00ce076a02fc28d0cd60bb402f93e280df011c34982d1270e021c0378477020a00cc2af80eb117e0ea2037c0470d260a3407d848700be0b3432182ed0951017e349828d03d210442cd8839204219d202ac0c9042a00f45184023a70e003c14680230d26068402a827d0f32017c9c38087008e49d4080848d14a201f403c80a9016606dc115887f1069017e3cc90ff01ae42c4528862b12490156011828d0032015487f804700be11dc07d848727ca4bc4254405fa1fe040407b816306f9015600e80230d26207c1689387010e0e3c45f8ef70abe0ea431389808047008c2468023103e0b449c3800f051a216426e8695002a09f402f82cd03de02d402a405f90b2021c321805585a2137434a84e1051a011c42984c30a82035c21293168047207c168800f051a008c15b82b300aa017c9c3872701ad015602a8ed500dd015608080870c86011c07d8845068619a404393870b9242c4209882710fe0152037c10127ca4e1c91e8e43195a19d2011c0230189017e0198db3079640ac2eb920c8047207c14682bb00de07bc011802b03a6017c2438675247a002a037ce49103e0aec168828d016a030c0f38e950f32007c52893e508ce4714019823080d33aac0f7402f82e217f200ac01d0bae36ca007c069002a003c19e808700ee00bc321841a805f003c19e8087051a1cc400a8069015a024c1d19387005e0b3403d85ad00de0cf421383a2815b01dc19e9387005e1cc414680470fe501de19e87db067a1cc4146808700ee024e06182e1073e212a03bc33d270e00bc99283a30abe024a017c731051a021c98481a3059a0b840174069801e0cf4398828d010e01a403b811b01e623f4211867505c2002a03bd387067a1cc405684b51d1612c403b4069801e01a407380ac80d3003c00a811b00d2166419e83a3051a19bc33488d3018b4e1c1234069867a011c9354015801e0cf40348027270e0cf4398828d002a02b425a84b100ee19d2056c8fd0182048200ac015067a0a34056848d1a420e0c40f82d109ba223493f835e815b008c19e828d015a031408080871132200c0dd83a307424c441398f22818b009c6908163067a008c00a83831a42189c02f8f4b248a05741968823073e076c96b807a815b02b40638015067a1cc41468e210cea121c1c1803305a23ee401380870196058c45f40ad867a1cc41468087018a0e8c0f482c9005e02b2062c015067a1cc4146808708660b8400582cd058e07a406240cb802a0cf4398828d010e0ea40c28675015a0304170830b042e031616883a513da3a340198382815b009c0118015067a1cc414683a3074207a446b82c907060b4401989ec812703ec1bb405f804e00540658d20801f0a34007802b004a00a400b8345068e0d2402f800b0159017e0078349068e005c014802500560a3495f809300be02b643a84a91065024e1a2802b051a0adc2bc882880f70e8c9b8807a801f207c398828d010e10b43ed88231d1202b401780d900f6031400780b503d64f8c25a811b1c1616a4016826f089e024c47540c5851a12c444685ad27c501ee146926d0b4e12d49f1400f815a10b422980f10fb624bc40f8823015a021c2168e89005e036407782d1051a1b5436c807b018a047429393e324b6154c2d9800f0356259493f858301a503c63ed80ad085a03c4062807b803201ea078c81f0fb6208c043842d1d1200bc06c828d016604749f181e90b5a234c99287770966021c07e882702820632077c42d051a24a449280c5023a4f8c0f485ad0eee010c07740d381a618249958c2a81b3207c216808705663a2401780d910cd03be494824a80ab27b412380550bfd0366159828d01de2152017c3fd26e2390c15a83a905fe036416d816d054600ba06cc1570f46059c01740ad9d1210b406c80ad220a4dc2069c01d0ddd02b60568e8910461f6c043828d0fa64f8c25a8009048d02b606f80d9015a02bc0548e8910461f6c40f82d10e620a340f485a70b5a16cc46982b305721ddc037888d192a03f407a8e8512ca3fbc5aa801d10fe06e205ec62904d60a4205cc2790daa4f3a048c0d31b1605c409780bd166a274c5d380b918da034c6c5816f194e242c2f8868b024a) (ReplayFast.packedGroup 6 0x360178055015601540a4803b001a27cc05e84431dc9003601d800d156e282c0a4803110321d7440a83d5101e1d643ec801d0c46077446691c31c124d4c13b8077111e1b0c2b981130476082c01a80cf0112156c12c871103c900ee0a4803110321d74407801d018a00ec0a480c90a0e2c7a064c2d300aa00c44078ab70ad619dc30284431611031662c850715fa02f6018880f11f62f8a056c109001e0152055c00f0211029e221805480af1b4412585430da209149c280a68093021c024851113ca18a4055921d00660cd405e4049807e240c024818b010e1db429f813d04d2219a024c0870156012448181b31996043c37082751d0e0b9402b89ed1b5636ec19585dd04cd02ae26b8fdc815319e439740a58ff2193a04fc2830625024e96f8d5e80ab002c049400f80aa13547ee809f0886003c3f593c7020206a404880a5015209b40de812d0a364f3433c861b06aa302a054c307037602a43769183032a43aa054c1bb0151029618381bb05ee0294054d3cd21a9029698d936511dd027e3f584430a5101d63448ff880ab003c2218055063204043f591371ce606c403a91ef1b1d015622181010122003c3f590cd13da02ec17c8d991ad2117c29b87cd0f9e2f1c5db8a1b1b9e2d92007c1710fd6110c05591c9020202a40568055037611140528301013e003a054c5290151027e07d81030a520f6424180c5109e006404f8946818b14a4366809f06b902d6853907509d6428a056c36d245a0f646ce40ab88861114080810324a605c48e481bb0dc633a49e6830081530be408c409f815643ba049c03306321a64043801f05ae27841c7839481031a2c36e817880974b7c025407d83ba044a008c00b002101ee1ac801e80ef07749c040658016004411c8065125d01c62fb84da801b0a6c006406f8176002a032c2250d56051200fc08114b6021c61f807100ca01dc662807d196a007c36e806f1d124c2436d84f5136608cc00a4071810e002c478808700160194112806f003e1a3426680931c0226cc04380810dee01c4119822f193a19ec03d8bcd17ce288403e8193076e1e6a03dc08701021bdc03d80a9013d01ee043808100e208cc6528c3714a601f40c9807b196902a60408087187e1ce452d409f8102002c0438b6914222de40c9814e812719ac37980fe8103002c043801f00de019498988f1060e3a2414e401f8016021c61f801f010232d433c8b7f198a0a0c30d93db17d5007e138801e810301dc03ec06f279e019200fccab062201dc032823314b6065c00f8cb502b63314582825301c606ec725401f832e007c281823300f7331403ccee30eba013203bc0711975007e178801e80e3002c5bf8cc1198a021c0398c3e80df3314043806f050630fa037c06f0c52021c00588f1196a19e43158611003e32445f593d90a0a24e445b406f960a01bc65a808704a6077400588f1060e443a037c62708960194662808704a6002c478830700960f2c38991aa80cb331c06e800b1c61018e35f84fd0c09017e8c08d5f09ca22ac0a9404b8bda1b742c9822504f1010e287826b13c900c600e86a0805f00f459e4023810243a2007c0ab0a5243aa005c00b103e0b4400780dd0bfd007e0438c3e802b186c33c82830459003e00780151d12007c01182471c2647140f7862b1325008e00f800f002a05c4005937f1e96004c11f401f8016003c00a8171261e3a24080883b196a007c42c824703c2384c31585230796057c8fc80650509007e007801f1d12002c011866f0cc6148c0314023802a20ec14680fd0016003c0b88e63003e21d411f400f803e0a3400a8e8902e243fc731838f001e040407e87e7004621d415440238d2607a405081da801f00540b890ff071e3a2400589b3010e008c00781bb081e13848764023801600540b8828d198e042400f86e91cc61a4c74480231e4629440f4856722c9008e315824b008604140768169048e098c45e401f9d1205c4005811f04f900560b8800b010e094c663801d0066444c65a81dd1609003e00589b3051a05c414c80870026040426f81bb09e60ae443f400b801e002c40f82d10046012c02f8e890396153400f8015005e4f442fe80870a92153c14683cb00de01c408486a1020203dc40784dd0f561a541a092b70e3200c412080c3057a091c02d81ef115e074c673894c80e30f2c2fe902b00b501be316803306ad00be20c840b084a48ac017806f0822091a037c3cb077201c200fc04b103e017c01181cb0a9a14fc74482d10016003c00f843f0832102c212922b005e0abc1c781a1045601bc2b280770b760af415c8c9310e6294426e40778b56091a037c693271e3a442db401f8d26012c40f805f0046072c30880870a9e3a24168800b001e0a340378675276a115c26e86f5224e01dc2ff80330c520abc4f688bf128e4b4c46881db11ee007c44f8a7b0326315a03bc04b0d26003c40f82d100be008c0e5806f271e3a942db406f8ace15942af862d0bfe398c49f801f1c72090a033c1dd1b55017e744881f00160b44025800f0a7a017c0378eed010e1b5436c80671f0901be005800f0a7a012c40f82d1010e3bb436a86d917aa019e2ff80331dd222fa02fc00b001e207c168805f0a7a021c77685ff0c5200cc45f8bd51f0d017e005800f0a7a207c16883af010e3bb42ff8629006622fc7c4404b9d12)) (q (ReplayFast.packedGroup 6 0x19ec01d80ed00fe1de401e80ab01ba042200dc025006e02a400d8071014e02240558083005e141433d8085007601fc3bc813b031e033c098872501c21d5413f91071e4a03cc349802f0016019c03580fd20ca01da041c0ab0112033c17485050cf6011c722401b811202a401b800b0106035c1e5830d01c603bc75b801a8107002c7d5800d061a00ec198802e8037189c00d4037811200dc05540478b86177441d800c806f00c401b804700cb019406484f90121019627d8090808f0c1c069802505ae3ae406e93d8806f0c1c0698025006e0c3407182d8806f0c1c06992bb006e0b7c16b84430bfe0e3c8de403781c600bc37f803a804b02a4309803a80270a841254009801200940098087060e034c07e82d71d1201847c8402da69e020a012c4c7002611a41cd8009006e003c07980bb001a17dc36681011bca009408d802f013a00f2012c14f1c05002626480130d1a3dac004800f004a040c84a91690dae0f146f34009805a1324009868d1ed611a4004833d017a1f02004c4c91fba004c016868d1ed637d407f846922d21b5c24f8de7052e20a4004402d8992004c3468f6b08d20e6c199839f005a45a436b86d3093e379c14b8796805b1324009868d1ed60e7c234839b01f6040c0128fdd060e3a5468180b31caa12f4297928b00ca08d2012c02d124e06a434684c91fba004c234810301f63dac02390c70cea0a3c3e480251c4902f6060934f274100b649381a90d1a132414481230bda157c36a86cf130215fa00cc925064e00b2009c013003206a4005401980de004e0b891c9001a004c080817101d6004c0b88067012219e4005810108d2004c08181710236003c06c80fb0d7e167c3ba80bd1d1615543788019109e03c205ec6d3007615d442140ad827a193a042c2ef0155010e0568449010a18a40218049017a0e2c08540bd8c5205cc12540ad8bfa021431480d707960a1c02d406780ce00ba042c5f701ae0f2c01f805a80ab116c0c0404787ea03fa022c5c301ce0114345928b02ae0404023804501ce0eec00785c30d164a2c65b8019057e32cc78a4047808e10bc2e1804501ce1a2c9459246808f011c2e1804501ce1a2c945801900aa0cf49ea84c908d2379c41b924325561b3c705934e80ab170c02280e70d1648fc94580ad0122021402a84650a26104c70281ba810b48f41404055810a021c2e1804501ce1a2c9458054810b02b491f8091247a021405e814921c213ac83b40bd9e5213ac7a140ad8b860114073868b25164aac09f40859e8e05248724055946204bc0e84045808a0dc4043800b02a6170c16b80c6808b00342ee80e70032170c1c783d10776011401b80cb010a081410389fb03424f1c07e805502223c6a042c0e7079a0eec0228037019600642e189fb03424f1c07e8055022240ca022c00f018a0f440068351008a02b40ee8085020202f2042c183010a1e943aa85b104123c0a0a9c0a902ae1774006414f814e00f4042802e818f123406340e781ce055c0a9814e82af0dc43204153827a0dc40a940e781ce0dc40a781538bba17446cf414f9b52172c6d841478b861b341f6868f028e2eec2ee8bb0828f17442e58bb481cf170c0738593044a1ae2073c14701e5031e91f9309029e006435c80fd1f2e05248e3842d067a4f543e092791c6611a40a980c701ce340a0a9c4691c66151c2a8892b1c1620da0a7c48d239d007e1d7801e82930ec400f406180c2007a0a3c5d7003d05162f1801e827b17a400f412f8bb6007a096c2e91079049e30d8384824b10b441040bb835202ea090c5d106f1047e00580d2823b07e478e411b812213f401e4119823604642c5821c823741c48ff4119a2d616348fe4117a346424427591a6822744748d281f722b9043e86190252156163c6af41098a1603f2006c00d1b550416006896a80df00340374067801a019a05dc00d017503f600689ec81eb003419040f3801a36ca078c00d0a3d03be006835c81db00343eb40eb801a229a074c00d11150396006856081c7003445f40dd801a462206cc00d1685035e006902a81a700349af40cf801a360a065c00d1ac903260068cd4818b003468840bd801a2aba056c00d16a102ae0068c82815300346dd40a7801a3452044c00d186101f60068d6880ef00346cc4071801a352a02ac00d178d00f60068ab2807700346dc4033801a0d441ad8dab130a0e2c1b380e4806300345e5402f801a2d5200dc44312110036019801b007600c440787ab001a00bc69c403b801a0b8c00dc0ad003600340e3401b801a369463c8c191b510036006810902020c64018880f003600d63d5802f854a024200dc00d19ae006c8e48c4118b1006e01888110cee006c048401d869a005c015828d2612297c43a8070801b00bc18c8031101e185435e867700aa003c22192bb0c0a1eac04882a506320074018880f0fb247243f68615001a156474183510c1e01540078cb8805f0154006830d08860c648e480311022015400792bb224e2ab46db80a918f90036093802f007a029c017803d0a6a0032017c5e116a6008c30d8e22801b003401781010062205437c880f0bc200d462c8597189100d62f080351a26165c6a44035806a485c5884035956e165c8f68b1f004601f2017c5e102023cac017869905ae2adc33b80350c0a008c74f4035822e3d5a017c6231281) (q (ReplayFast.packedGroup 6 0xa46404067805231e2032c02918f9015e0148c7a80a700a463940518d5a0032027c4d3001901369578068804700a4011402180520082024c00d0b26024a023c0291059010e00480418022001a005c029001a365c003800b1d120aac17b89db027a01847d486af1f4900f630e80ac803700a40188b9718b200f4699801b138a2224602403d805200340188b970036124c62c82f1000e00444e292df0222010401d82a70ec61dec9b48d48807700a44034037801a18a436e80070022135c173401b803613f4048401b806e34e40068d1f0072002c00680291a3e00e462c82f10556201c6a48283027a4da43be86f90036012c457864c803700a400d81bb216d00de0148c591a92271404886bf002900be03d878a805b2d9c0888c0a805300dc0064003801a07cc001866f1e29001e40f800d000e00ec0168029060e0c3c7ee82cb0636058443093c702fa357c1ef8bbf13c6044408e806c800f00a400381f3005e041a003c00d007600bc2f88029267e010c003403b85563a24017915e805b00b41558e89005216240f9802f047900b6006802d05960c1c0068589005a00ec11b802903e6001c01783c5237500b62c4802d007700a470a402d805216240f98007005a00ec8e8858d078a473a01dc589024900b6014858903e603441ec8052805300340149399005a0aac7ee861700760bf2016c3070053030c057802908a6003405f802f005200f4345831b0be23bec35991bd005a1b548cc80b704120a1c7c84043a37a07ec88b403d801a00f436f8328807b00a405f8efb005a028c04c402d805e4d94016403b801a3f7406d8860805f00340178037810e3f741ec8860805f00bc018c171001900be0068031005e3a242f980370f121dc201bc00d04f21b5490e402f801a1bb4018802f00c217cc42d80b90f1100be018802f1d7a064414c8919029600da017c87d005e3e0201bc029089500c60188101006e1bb40308e8900520bdc8c181bb032a3cf2018c029006e00c474486ed09b201847cb4031806e00ec00688a3006e0024403807b1d124c240a28f9b1f2e3e4c354837d11c20bec018403b80c21bb201bc00d006e17c43c48ebf07be446201bc00d046e1ff401482f705ea00dc01d81010dda4f1c40387c30f521ecc3af872d007a010c5bb819d219e2d9c96a86568087010c451403d8222411482c8129025606741008be305ba01d201dc00d046e00a417b9183008e012401d803c80931ff445180290bba1bb49e381bb03a240ea023d183114600a417b803b007a010e2ee8bc8807b00a40dd90ce807706543764037947e1dc2019d2e31c11007e8eb91dd003e3e92014c00d0dba00a426b8fd68063228c43e81dd221a00be13d93c88053003436e808700163a24984802f0d1609e435a84d30052201c37688a300c201ec7a88f9303ba0df4915887c805f0034744800b010e08d401481ad0dda01847ca81f51d7d00a60438e8900160c1c8af401da302023408b401b98b204340e74013801a13d436b8fdd0012144c286851501221afc00d86b10cca1a2c29481bb003a004c65b8e15279a00bc01480310a3627c46398d8f167a0a4c0264031a1de430432290f0805300347ee81bb0052365a017c6bf18c6357c6b38a731ab62ca466f8d570cf2171413f8164804b008c889401b801a1b5c7eb801b07ba0092015c00d1fba008a014c51b21d50096006850d00361b5c0d785130da6121465b811510cd006e00686d700361ad4347868b0a1a144c744899910cd007624784910db21d9406a8e390495005e0dd93cd0df9004e00681a9089500360098009001a005c48c80bb1cb63b4c0088298802f004c00680bb00de005c07182d7003a3f8200dc0090021003600981010036009401e801701da03a400686790236033c32f875d01fa005c0c980dd063d009600b80aa803b005c08f401b80360034009800f0289006e00d8013001e17fa00dc0170026003c004800b01a60c1c00891bc802f47240098087001e02ec0748017001a19e407e8101019e046c01e810500ee0cec044401780260024370808709a214340c4810101ea02ec006800f01fa03940188017015200fc71c85dd003600ec009800900fa0224145801d004a1d8403a81f91e3500962ac86790fb23dbc0278e82803b07dc1018243270a3c6200dcf17205a090c0fe93852051005e0098101007a021c00780a7017637940178067059d004e00d80a9010e005c03880130ba21774079800d01fa4724018813301ea01f40728e070f521ecc3af872d02560804156828b0111004e01280710cf6004c0178017003a02a2012c0250036021c01480d7026617bc45c93c701ca0f34837402980260034054802f04f602244ad803a804b472400d401d819e02c4044401780364aec17280648027006c8e48017002601c4053801b026e003405485dd003a116c048401d829a00ea00bc01b008603cc31e80d70062006c04380fd257602a42e8801300e2029c03b9083033e05dc3fc865d020a1eac23c80f70065004e009867b00e1004e00d8089002600f408d8087004a110c03b8f370f9e014407e40138c56006c04380a90092015c17d809505be145c00989251ac200ac014801701220d84450844507c60d341a59253007601dc02380f91a160074079807d041a05fc428401380ae0c8c1928012803702a4038801b0236) (ReplayFast.packedGroup 6 0x2b92010c11101290076009801d003f3a24011800e803b00240188013007200740498095004604740358111003e03a400c401f8012024c01c84f5257614140588443009602f404681890ba241ba00ec0e9002600e40188023003a2b3459480d710122b9200ec0390c3e007401c8a1f224e00849e3801e804300245cb8f5700b1007e004808902224124040803b0a0a006200ecb9f18161bfc6b140198222116444f8eaf01a23842009c031011200449b2808e80234c1c034400f80c204f408640098062004429a811b0022003c004870a801f010c0518013001e004429a80890012006400e801f053e26f4048846b08da146c1fd81171ace0a0c04a401d8032004400480eb0a36024200cc0430112006406c80430022002405193c721d641b40ce810101f1006605191e280230024020801901da007402780110012008405b8665278e243402283d110fe0362010c0190012004406080ed0a1a007402783dd1d9e02fc18b401d803203b40278001007e040407083168033002402080a30026002400c800f011200841e283dd053e355c048846b278e11241fd802511de03942a38887003a105c0894025803200244e640198112002400c8043278e003c051800900420f142a291808043028c00fc013002202dc3328491008a479200cc08900120064022801f079e010200fc04f23c90066027850d0112006408c8021002200246fe8665016e3b3c05f8025003e0f7418b4025809e0044060801f9d12007a010c04f002200249ea810708d637f200cc04f0002151c05980252301004602180a900a2008400883e1020637c2008c0090162010c00785450d9e02b41b98363002202ac07d84870cea159c24d926b11350046018801901f6010c1b986cf015a121c02880a902020d8c0088009278e0084058804d0056031404b8026803300a4021836306e61b3c05686d501f6121c00c40298042010c05486d500a20a1c1f04027821e42ea010c0510042009621680288043010c00780b10732226c0218399072e000400780bb00621b3c05480b1015a00240508cb301be009c1478675012214a41fb8487020237940128a3f0282008405a806d040a42e485e8fe5108242d2036c52921de39a40364021804208ac07b4025800207fc01080e7004a03da06fc0430dae01440d240a1806202a405686d51966091451f80a0815f01847d480771f49005e05780cf1d664dfc41d8e9d03e2005a02fc0611f490046000852d00bd001e008800681ab086400340d18216001a067c0ff000d02be0578006815b02b400340ab852e001a03bc077000d0146028800680bf010c1e7800f019e02ac92080091c5a00041e5810101c207cc02f40cf819e03ca02ec0310555000e7fb89768003000c03f8043000e037c001807f092e01dc053800100ba00c40cc80408003000c03f80d1085a3dec06a803101de0aac00040d5800e000c03f808300ee008c06a8031055601ec8d240d58046001c001807f24ee0ea40418077014e08648d640d1800e000c03f849700ee029c068803103310346001807f008103168d882c32369000e01880030a9e03c41e180c902121cd40f6863f0ace0312036c1b519ed000e05380b70162021c001830d01e5000e00180a7016e02c408d40479d5a3abc89240038006029c05b80b101aa00c40368069014e02dc058804704f6034406e91a481a309ec038c1dd0bba444a036c04700e201b42ee80d723c9000e05380b70162035495d818f00062c7c17793530ef234e46a4884d03ba17747274003814e02dc00180b101a24aec0c780e9014e02dc06a811f01ea19ec011812281eb2d4c30d825f01ea46da08fc67b04ee0c7c3bc91270c0a427430f811e81ab1b5406a411f961a3eac6d440d1814e02dc05892bb031e34cc33d80d1023e2cf413b8d970c3e048e8939124823f0bbc59e40d1814e02dc0588052800700c405380b701621b3c7bd88ed086210b400185ba812f025404b80d106c904763098064823302c42a940b3801205ea023d2c3008d017e044805e8037006c53e405f80be036c07581191dad02060408b88815302cc00340118152004203dc03b00f6037208dc101010d00a6009800902721f142358490804b0774012401d80520072012c0290049005e0148016810300a479c400d81020032025c04b001904560ad800c821b0564006410b80520542084c0291df5041e158800c820b06bc00640ff82d6003207ec029043503e6014825c81ef00a410a40398072003207ac029042503ce014926081e300a411040cd819a0032077c37b0019025e014809681db00a417b40eb80521ff2074c029156d039e0148a3081cb00a40aa40e38052460a070c0291005037601488a281b700a445240d980521bb206bc02910f903569e7800c81a700a49e640d18052255a067c3ed0019032e2c9800c819300a409a40c7a5be0032062cf150019030e0a1800c818312dc00640bd89ae003205cc4cf001902de358800c81671aac00640b18dba0032057c6a7001902b6351800c81571a3c00640a98d1a0032053c68b0019028e26a800c813b00a4624409980522f8a04ac02918c5024e0148c58811b00a4621408980520c1a043c02903750216014899e810717b4006407f8be2003203ec5f3001901de357800c80e300a4579406f80522bf2036c02915f101ae0148b7680d3)))) (q (q (ReplayFast.packedGroup 5 0xc400580d90e4e01842e18007010600bc0048036801700fc042803f131e00e414182e926d21df437c803d137200e4000803b0bf200fc4c782e9004219ec360805d1d120a74018802b01fa141c1268041001603bc4bb40418042141c01c803f131e0ba49b4877f0ea222ea01dc0390002170c04180410c3600ea020c03f131e0ba401c80010b86027a010c021007f0174744800100ee017a01dc05d1d1200c406e80af13c100e602e8e8900620004008807700be27aa01bcfb300ee3eba004c00901a900be004807a80330064082402d80124aea015c01904ad009e0048f4a804b006417d40238012024a010c0091389007e0048d3e803b00245cb401b8012352200cc0a90001005e2fc8000800701f4000c0010062005c51f80d9011200642a1824300050066018800101b202240474017a6ca091a009c009003500360398da48003004c00c80310002001c744800d022a00240448061027a3ea413e80d500f63eca006c0090002001c06792bb1d1200c40448013003204f40308fc91f5200ec06d802f002e0372000c0010032033c33080ef019600dc05e800d00620224009801d23ca4f1c0a38ff100490076004803b01b603742e980808003002401880890026006400e80930cf6014c03580990d820a2c000801f0042029c011809508b21f0c08886890f521d7c3da852100ea0e1c25240218032004c0188089003a000400f806b01b6078c0108027278a016c014c63100c9009e00c8031003a01ac00980890002007c06d81e3048e00862a1841722e6033405c802120810006018806b0002015c2e881e322c2023c2a18416800300c4000811500ce17740119365278e022a011c0b901861b5414388c0803f00c42ee85d101ba43fc06d401d8062004c00e8c1f01da0ba400f8baf1aae0a0c404401f80720024699867b257600c45d7893527b9007600492bb0026067400e91ed003e00e46028d3905d201e200fc0310012347c6028889172d00760ce80310026007400f87c30f661d743968223005a04a200ec0390172030c36b80090cf6067495d80310112004c00c80231842177477a91e521da005400e80e280470a0c04486c105d2449403c825f01ba479200fc0090cf64aec0188013173e302c14193db0c26358a00ed2d501920c344db84508033004c00e801f0032032c05e80c7004646dc0a38025022202f401893c7205a009c01f8184804f4dcc1038f1a804b17440244019803a00640378067004601c200cc01f003a008c00480191a7219e4012401980124aec018867b004a363c5a28bb9033a187c1778019008e02e46ad402580124aec018861b0bba444c0ee8acd27b6) (ReplayFast.packedGroup 3 0x1bc01285d3013900662e58283003200cc0188acd025a2b9200cc5cb0062009400c801d1712165c3fc809b024d00661418073025a30aa00bc97d00e6279a008c00f0b96155c0188009000a01a400d8bc90ea62d4c012809100aa344a007cdb10006015c6cf861b050617740528035003d00260048077000100264338007001200c400c90c5278a3e947e580db005201a2004c007003200247d28031218a219a005c03117910026018801105063e22001c003000f00c474480390016036400380090506003a003c007002d002600080830062002c06d803901b2018400080771d120f2c03286311f95001e744800100ee)) (q (ReplayFast.packedGroup 2 0x240028011003200c401381f1002e0a0c30d80130cf200542e9801a802b000403b8031005a034c04390af1cb2078c00a8a1c8037001c2218a6d05e2142c04880630ef10066018802703e200c4035812100de078c00080770026174c04e80ef01a6021c8574011801e00c4004800500220064011806b0242) (q (ReplayFast.packedGroup 1 0x1a400a89eb002a003c0088031004e07c45e4800b0b96155c0f18ab1001200140c9800100ee004c6e690af1a2603bc043400b80161d4c5a94015801e) (ReplayFast.packedGroup 0 0x4d94003800300fe0002001c00f000a000c0188bb900ce00346d44005802a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32626 : (runProg 6 (evenMask 217) (s32626,get4 s32626 0) p32626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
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
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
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
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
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
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h44 h63 h64 h74 h76 h82 h84 h88 h90 h93 h94 h104 h109 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s32626 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3831,(R Z6983 u88 88),(R u1 Z5 1)⟩,⟨(R u20 Z980 20),Z4931,Z7830,(R u20 Z980 20)⟩,⟨Z1931,(R (R Z5548 u93 93) u120 120),Z1931,Z1931⟩,⟨Z2722,Z6092,Z2722,Z2722⟩⟩,⟨⟨Z247,Z4326,(R Z7322 u28 28),Z247⟩,⟨(R u20 Z1199 20),(R Z5025 u117 117),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2164,(R (R (R Z5651 u63 63) u120 120) u127 127),Z2164,Z2164⟩,⟨(R u57 Z3021 57),Z6428,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R (R Z4640 u109 109) u120 120),(R Z7500 u82 82),(R u90 (R u74 Z485 74) 90)⟩,⟨(R Z1577 u63 63),(R Z5255 u120 120),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u62 Z2362 62),(R (R Z5742 u63 63) u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3351,Z6715,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4815 u76 76) u93 93),(R (R Z7639 u44 44) u88 88),(R u71 Z742 71)⟩,⟨Z1761,Z5454,Z1761,Z1761⟩,⟨(R (R Z2608 u82 82) u122 122),(R (R (R Z5832 u109 109) u117 117) u120 120),(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩,⟨Z3619,(R (R Z6829 u28 28) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3874,(R Z7184 u44 44),(R u65 Z28 65)⟩,⟨(R Z1072 u117 117),(R Z4967 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1992 7),(R (R (R Z5576 u63 63) u93 93) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2789 62),(R Z6220 u44 44),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4369 u93 93),(R (R Z7401 u28 28) u82 82),(R u7 Z305 7)⟩,⟨Z1358,(R (R Z5046 u63 63) u127 127),Z1358,Z1358⟩,⟨(R Z2210 u44 44),Z5678,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R Z6496 u28 28) u88 88),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4689 u63 63) u127 127),(R Z7537 u82 82),(R Z541 u76 76)⟩,⟨Z1638,(R Z5277 u109 109),Z1638,Z1638⟩,⟨(R Z2425 u63 63),(R Z5761 u109 109),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3422,Z6756,Z3422,Z3422⟩⟩,⟨⟨Z780,(R Z4838 u76 76),(R (R Z7695 u28 28) u88 88),Z780⟩,⟨Z1813,(R Z5482 u109 109),Z1813,Z1813⟩,⟨Z2646,(R (R Z5857 u117 117) u120 120),Z2646,Z2646⟩,⟨Z3672,Z6849,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4037 u76 76) u120 120),Z7225,(R u65 Z65 65)⟩,⟨Z1112,(R Z4983 u109 109),Z1112,Z1112⟩,⟨(R u104 Z2061 104),Z5598,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6288,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4510 u63 63) u127 127),(R Z7441 u88 88),(R u71 Z331 71)⟩,⟨Z1387,Z5215,Z1387,Z1387⟩,⟨Z2240,(R (R (R Z5704 u63 63) u117 117) u127 127),Z2240,Z2240⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z6556 u28 28) u44 44),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R (R Z4726 u63 63) u120 120) u127 127),(R Z7579 u88 88),(R (R Z650 u93 93) u109 109)⟩,⟨(R u65 Z1694 65),(R Z5300 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2486,(R (R Z5783 u117 117) u120 120),Z2486,Z2486⟩,⟨Z3469,Z6786,Z3469,Z3469⟩⟩,⟨⟨Z811,(R (R Z4865 u76 76) u120 120),(R Z7741 u28 28),Z811⟩,⟨Z1848,(R (R Z5503 u117 117) u120 120),Z1848,Z1848⟩,⟨Z2665,(R Z5910 u88 88),Z2665,Z2665⟩,⟨Z3739,(R Z6870 u44 44),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4195,Z7263,(R u20 Z161 20)⟩,⟨(R u7 Z1149 7),(R Z5004 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2099 57),(R Z5622 u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2954 121),(R Z6352 u82 82),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z387,(R Z4580 u120 120),Z7468,Z387⟩,⟨Z1461,(R (R Z5232 u93 93) u120 120),Z1461,Z1461⟩,⟨(R Z2294 u76 76),(R Z5725 u109 109),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u126 Z3306 126),Z6632,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4750 u63 63) u76 76) u127 127),Z7603,(R Z702 u94 94)⟩,⟨Z1739,(R (R Z5427 u93 93) u117 117),Z1739,Z1739⟩,⟨(R u121 Z2541 121),(R Z5812 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3574,Z6810,Z3574,Z3574⟩⟩,⟨⟨Z917,(R (R (R Z4893 u63 63) u76 76) u127 127),Z7781,Z917⟩,⟨Z1868,(R Z5519 u93 93),Z1868,Z1868⟩,⟨(R u20 Z2681 20),Z6020,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3783,(R Z6921 u88 88),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3839,(R Z6994 u28 28),(R u1 Z16 1)⟩,⟨(R u20 Z989 20),Z4935,Z7842,(R u20 Z989 20)⟩,⟨(R u104 Z1951 104),(R Z5557 u93 93),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2735,Z6176,Z2735,Z2735⟩⟩,⟨⟨Z269,Z4334,Z7329,Z269⟩,⟨Z1235,(R Z5029 u109 109),Z1235,Z1235⟩,⟨Z2173,Z5658,Z2173,Z2173⟩,⟨(R u57 Z3034 57),Z6448,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z496,(R (R (R Z4646 u63 63) u109 109) u127 127),(R Z7510 u82 82),Z496⟩,⟨(R (R Z1602 u93 93) u127 127),Z5262,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u62 Z2368 62),(R (R Z5746 u63 63) u127 127),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3372,(R Z6721 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4821 u76 76) u93 93),(R Z7650 u28 28),(R u71 Z749 71)⟩,⟨Z1770,(R (R Z5463 u63 63) u127 127),Z1770,Z1770⟩,⟨Z2613,(R (R (R (R Z5836 u63 63) u109 109) u120 120) u127 127),Z2613,Z2613⟩,⟨Z3641,(R (R Z6835 u44 44) u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,(R Z7202 u82 82),(R u65 Z32 65)⟩,⟨Z1076,(R (R Z4971 u93 93) u109 109),Z1076,Z1076⟩,⟨(R u7 Z1997 7),(R (R Z5582 u93 93) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2816 126),Z6236,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4416 u93 93),(R Z7409 u82 82),(R u71 Z318 71)⟩,⟨(R Z1363 u28 28),(R (R Z5051 u117 117) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2219,Z5691,Z2219,Z2219⟩,⟨Z3114,(R Z6508 u88 88),Z3114,Z3114⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R Z4700 u120 120),(R (R Z7553 u44 44) u82 82),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R Z5284 u63 63) u127 127),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R (R Z2448 u109 109) u127 127),(R (R (R Z5767 u63 63) u109 109) u127 127),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3430,Z6764,Z3430,Z3430⟩⟩,⟨⟨Z787,(R Z4842 u76 76),(R Z7703 u88 88),Z787⟩,⟨Z1817,Z5489,Z1817,Z1817⟩,⟨Z2651,(R (R (R Z5861 u63 63) u120 120) u127 127),Z2651,Z2651⟩,⟨Z3707,Z6854,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z88,Z4062,(R Z7239 u88 88),Z88⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z4988 u120 120),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u104 Z2074 104),(R (R Z5607 u63 63) u127 127),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R Z2899 u40 40) u64 64),Z6304,(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4522 u109 109),(R Z7446 u28 28),(R u7 Z335 7)⟩,⟨Z1391,(R Z5219 u120 120),Z1391,Z1391⟩,⟨Z2271,Z5708,Z2271,Z2271⟩,⟨(R u62 Z3192 62),Z6572,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z655,(R Z4734 u76 76),(R Z7586 u88 88),Z655⟩,⟨(R u65 Z1701 65),(R (R Z5306 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u104 Z2491 104),(R (R (R Z5787 u63 63) u120 120) u127 127),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3501,Z6791,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4873 u76 76) u120 120),(R Z7752 u28 28),(R u1 Z823 1)⟩,⟨Z1852,(R (R (R Z5507 u63 63) u120 120) u127 127),Z1852,Z1852⟩,⟨Z2669,Z5968,Z2669,Z2669⟩,⟨Z3756,(R Z6879 u44 44),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4206,Z7270,(R Z190 u84 84)⟩,⟨(R u71 Z1172 71),(R Z5009 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2112 121),(R (R Z5629 u109 109) u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2958 121),(R Z6368 u82 82),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4590 u109 109),Z7477,(R u74 (R u65 Z418 65) 74)⟩,⟨(R u62 Z1504 62),Z5236,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2308,(R (R Z5729 u109 109) u120 120),Z2308,Z2308⟩,⟨Z3319,Z6652,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z713 7),(R Z4772 u76 76),Z7609,(R u7 Z713 7)⟩,⟨Z1744,Z5431,Z1744,Z1744⟩,⟨(R Z2556 u117 117),(R (R Z5816 u63 63) u127 127),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3591,Z6815,Z3591,Z3591⟩⟩,⟨⟨Z958,(R (R Z4901 u76 76) u120 120),Z7796,Z958⟩,⟨Z1885,(R (R Z5529 u93 93) u120 120),Z1885,Z1885⟩,⟨(R u20 Z2685 20),Z6028,(R u20 Z2685 20),(R u20 Z2685 20)⟩,⟨Z3789,Z6944,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,Z7016,(R u65 Z20 65)⟩,⟨Z1023,Z4954,Z1023,Z1023⟩,⟨(R u104 Z1961 104),(R (R (R Z5563 u93 93) u109 109) u120 120),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2772,(R Z6191 u88 88),Z2772,Z2772⟩⟩,⟨⟨Z288,Z4348,(R Z7344 u88 88),Z288⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5033 u109 109) u120 120),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2183 u122 122),(R (R Z5662 u63 63) u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z3058 121),Z6464,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z503,(R Z4664 u120 120),(R (R (R Z7518 u44 44) u82 82) u88 88),Z503⟩,⟨Z1606,(R (R Z5267 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u126 Z2390 126),(R Z5750 u120 120),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3378,Z6728,Z3378,Z3378⟩⟩,⟨⟨Z764,(R Z4826 u76 76),(R Z7663 u44 44),Z764⟩,⟨Z1790,Z5468,Z1790,Z1790⟩,⟨Z2632,(R (R Z5847 u117 117) u120 120),Z2632,Z2632⟩,⟨Z3651,(R Z6839 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3966,(R Z7207 u82 82),(R u1 Z36 1)⟩,⟨Z1081,(R (R Z4975 u93 93) u117 117),Z1081,Z1081⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z2826,Z6248,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z322 71),(R Z4440 u109 109),Z7420,(R u71 Z322 71)⟩,⟨Z1370,(R (R (R Z5055 u63 63) u120 120) u127 127),Z1370,Z1370⟩,⟨Z2224,(R Z5695 u120 120),Z2224,Z2224⟩,⟨(R Z3118 u122 122),(R (R Z6520 u44 44) u88 88),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z599,(R (R Z4707 u63 63) u127 127),(R Z7566 u82 82),Z599⟩,⟨(R u1 Z1663 1),(R (R Z5289 u109 109) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2452 u127 127),Z5772,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3443,Z6772,Z3443,Z3443⟩⟩,⟨⟨Z799,(R Z4847 u76 76),(R (R Z7714 u44 44) u88 88),Z799⟩,⟨Z1828,Z5494,Z1828,Z1828⟩,⟨Z2657,(R (R (R Z5867 u63 63) u120 120) u127 127),Z2657,Z2657⟩,⟨Z3713,Z6860,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4086,(R Z7249 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1135 7),Z4992,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R u104 Z2080 104) u120 120),Z5612,(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨(R u57 Z2938 57),(R Z6312 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4540 u117 117),(R Z7452 u28 28),(R u7 Z340 7)⟩,⟨(R u90 Z1424 90),(R Z5223 u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2279,(R Z5713 u117 117),Z2279,Z2279⟩,⟨(R u126 Z3197 126),Z6589,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z677 u10 10),(R Z4739 u76 76),(R Z7591 u28 28),(R Z677 u10 10)⟩,⟨Z1712,(R Z5310 u120 120),Z1712,Z1712⟩,⟨(R u104 Z2500 104),(R Z5794 u109 109),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3512,(R (R Z6796 u28 28) u82 82),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4880 u76 76) u109 109) u120 120),(R (R Z7765 u28 28) u44 44),(R u65 Z851 65)⟩,⟨(R u104 Z1857 104),(R Z5511 u93 93),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u20 Z2673 20),Z5984,(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z3760,(R Z6903 u82 82),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4224 u109 109),(R Z7289 u44 44),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z1183 20),Z5014,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u121 Z2125 121),(R Z5635 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2962 121),(R Z6392 u82 82),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4614,Z7487,(R u65 Z427 65)⟩,⟨(R u62 Z1516 62),Z5240,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2318,Z5733,Z2318,Z2318⟩,⟨Z3325,Z6672,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4780 u76 76) u117 117),(R Z7627 u44 44),(R u7 Z720 7)⟩,⟨Z1752,(R Z5435 u109 109),Z1752,Z1752⟩,⟨Z2581,(R Z5821 u109 109),Z2581,Z2581⟩,⟨Z3608,(R Z6819 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R Z967 u84 84),(R Z4923 u93 93),Z7806,(R Z967 u84 84)⟩,⟨Z1895,(R Z5537 u93 93),Z1895,Z1895⟩,⟨Z2700,(R Z6048 u82 82),Z2700,Z2700⟩,⟨Z3806,(R Z6957 u82 82),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3864,(R Z7174 u82 82),(R u65 Z24 65)⟩,⟨Z1044,(R Z4963 u120 120),Z1044,Z1044⟩,⟨(R u104 Z1966 104),(R (R Z5568 u93 93) u117 117),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u62 Z2781 62),Z6204,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z295,Z4362,(R Z7393 u44 44),Z295⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R Z5038 u117 117),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2204,Z5667,Z2204,Z2204⟩,⟨Z3071,Z6484,Z3071,Z3071⟩⟩,⟨⟨Z519,(R Z4680 u117 117),(R (R (R Z7527 u28 28) u44 44) u82 82),Z519⟩,⟨(R (R Z1628 u28 28) u64 64),Z5272,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2401,Z5755,Z2401,Z2401⟩,⟨Z3385,Z6751,Z3385,Z3385⟩⟩,⟨⟨Z775,(R Z4831 u76 76),(R (R Z7688 u28 28) u88 88),Z775⟩,⟨Z1797,Z5476,Z1797,Z1797⟩,⟨Z2642,(R (R Z5852 u63 63) u127 127),Z2642,Z2642⟩,⟨Z3661,(R Z6845 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4014 u76 76),(R Z7217 u28 28),(R u1 Z42 1)⟩,⟨Z1088,Z4979,Z1088,Z1088⟩,⟨(R u71 Z2021 71),Z5591,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6264,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4468 u63 63) u127 127),(R Z7436 u88 88),(R u71 Z327 71)⟩,⟨Z1375,Z5210,Z1375,Z1375⟩,⟨Z2236,Z5700,Z2236,Z2236⟩,⟨(R Z3123 u122 122),(R Z6533 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z625,(R (R (R Z4718 u63 63) u117 117) u127 127),Z7572,Z625⟩,⟨(R u1 Z1674 1),(R Z5295 u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2477 u44 44) u64 64),(R (R Z5778 u63 63) u127 127),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3451,Z6780,Z3451,Z3451⟩⟩,⟨⟨(R Z806 u76 76),(R (R (R Z4858 u63 63) u76 76) u127 127),(R Z7732 u88 88),(R Z806 u76 76)⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z5498 u63 63) u127 127),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2661,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2661,Z2661⟩,⟨Z3733,(R Z6865 u44 44),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4108 u117 117),(R Z7255 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1143 7),Z5000,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2086 57),(R (R Z5616 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2942 57),(R Z6335 u44 44),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4560 u109 109),Z7461,(R u104 (R u71 Z364 71) 104)⟩,⟨Z1449,(R (R Z5227 u93 93) u109 109),Z1449,Z1449⟩,⟨(R Z2290 u76 76),Z5720,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u126 Z3207 126),(R Z6616 u44 44),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u74 Z683 74),(R (R Z4743 u76 76) u109 109),(R Z7596 u28 28),(R u74 Z683 74)⟩,⟨Z1726,(R Z5420 u93 93),Z1726,Z1726⟩,⟨(R u57 Z2512 57),(R Z5804 u120 120),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3528,(R Z6805 u82 82),Z3528,Z3528⟩⟩,⟨⟨(R Z859 u82 82),(R Z4887 u76 76),Z7773,(R Z859 u82 82)⟩,⟨(R u104 Z1861 104),(R Z5515 u93 93),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2677,Z6000,Z2677,Z2677⟩,⟨Z3776,(R Z6913 u44 44),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4246,(R Z7308 u82 82),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z1194 20),(R Z5018 u120 120),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R Z2157 u44 44),(R (R Z5642 u63 63) u127 127),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6412 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u74 Z473 74),(R Z4628 u109 109),(R (R Z7491 u28 28) u82 82),(R u74 Z473 74)⟩,⟨Z1555,(R Z5244 u120 120),Z1555,Z1555⟩,⟨(R u62 Z2354 62),Z5738,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3335,Z6704,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z733 71),(R Z4802 u76 76),Z7632,(R u71 Z733 71)⟩,⟨Z1757,(R Z5446 u109 109),Z1757,Z1757⟩,⟨Z2587,(R (R (R Z5827 u63 63) u109 109) u127 127),Z2587,Z2587⟩,⟨Z3615,(R Z6825 u44 44),Z3615,Z3615⟩⟩,⟨⟨(R u20 Z973 20),Z4927,Z7817,(R u20 Z973 20)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R (R Z5541 u63 63) u93 93) u127 127),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6064 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3827,Z6976,Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,(R (R Z6988 u44 44) u88 88),(R u1 Z6 1)⟩,⟨(R u20 Z982 20),Z4932,Z7831,(R u20 Z982 20)⟩,⟨Z1942,(R Z5549 u93 93),Z1942,Z1942⟩,⟨Z2723,Z6095,Z2723,Z2723⟩⟩,⟨⟨Z265,Z4328,Z7323,Z265⟩,⟨(R u20 Z1200 20),(R Z5026 u120 120),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u74 Z2166 74),(R (R Z5652 u63 63) u127 127),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u57 Z3022 57),(R Z6436 u44 44),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R Z4642 u109 109),(R (R Z7501 u82 82) u88 88),(R u90 (R u74 Z486 74) 90)⟩,⟨(R Z1578 u63 63),Z5256,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u62 Z2364 62),(R Z5743 u117 117),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3352,(R Z6717 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4816 u76 76) u93 93),(R Z7641 u88 88),(R u71 Z745 71)⟩,⟨Z1762,Z5455,Z1762,Z1762⟩,⟨(R (R Z2610 u82 82) u122 122),(R (R Z5833 u109 109) u117 117),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,⟨Z3620,(R Z6830 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,Z7185,(R u65 Z29 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4968 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1993 7),(R (R Z5577 u93 93) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2790 62),Z6224,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4392 u93 93) u109 109),(R Z7405 u82 82),(R u7 Z306 7)⟩,⟨Z1360,(R Z5048 u120 120),Z1360,Z1360⟩,⟨(R Z2212 u44 44),(R (R Z5679 u63 63) u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3104,(R Z6497 u88 88),Z3104,Z3104⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4691 u63 63) u127 127),(R Z7538 u82 82),(R Z543 u76 76)⟩,⟨Z1639,(R Z5281 u117 117),Z1639,Z1639⟩,⟨(R Z2426 u63 63),(R (R Z5764 u109 109) u117 117),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3424,(R Z6760 u44 44),Z3424,Z3424⟩⟩,⟨⟨Z782,(R Z4839 u76 76),(R Z7699 u88 88),Z782⟩,⟨Z1814,(R (R Z5485 u109 109) u120 120),Z1814,Z1814⟩,⟨Z2647,(R Z5858 u117 117),Z2647,Z2647⟩,⟨Z3675,Z6850,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4038 u76 76) u120 120),(R Z7227 u88 88),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),Z4984,(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨(R u104 Z2067 104),Z5603,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6292,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4514,(R Z7442 u88 88),(R u71 Z332 71)⟩,⟨Z1388,Z5216,Z1388,Z1388⟩,⟨Z2241,(R Z5705 u120 120),Z2241,Z2241⟩,⟨(R u62 Z3181 62),(R Z6560 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R (R Z4728 u63 63) u120 120) u127 127),(R Z7582 u88 88),(R (R Z651 u93 93) u109 109)⟩,⟨(R u65 Z1695 65),Z5301,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2487,(R Z5784 u117 117),Z2487,Z2487⟩,⟨Z3470,Z6787,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z814 1),(R Z4866 u76 76),(R Z7745 u28 28),(R u1 Z814 1)⟩,⟨(R u104 Z1849 104),(R Z5504 u117 117),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2666,Z5930,Z2666,Z2666⟩,⟨Z3742,Z6871,Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z163,Z4196,Z7265,Z163⟩,⟨(R u71 Z1167 71),Z5005,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2100 57),(R (R Z5624 u63 63) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2955 121),(R Z6356 u82 82),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4586 u63 63) u127 127),(R Z7470 u44 44),(R u1 Z398 1)⟩,⟨Z1469,(R Z5233 u93 93),Z1469,Z1469⟩,⟨Z2299,(R Z5726 u109 109),Z2299,Z2299⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6640 u44 44),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z705,(R Z4769 u76 76),Z7604,Z705⟩,⟨Z1740,(R (R Z5428 u93 93) u120 120),Z1740,Z1740⟩,⟨(R u121 Z2542 121),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3575,Z6811,Z3575,Z3575⟩⟩,⟨⟨(R u20 Z926 20),(R (R (R Z4897 u63 63) u76 76) u127 127),(R Z7791 u44 44),(R u20 Z926 20)⟩,⟨Z1871,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1871,Z1871⟩,⟨(R u20 Z2682 20),Z6021,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3784,(R Z6922 u28 28),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R Z6999 u28 28),(R u1 Z17 1)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z4936 u63 63) u127 127),(R Z7849 u44 44),(R (R u20 Z992 20) u28 28)⟩,⟨(R u104 Z1953 104),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2740,(R Z6180 u82 82),Z2740,Z2740⟩⟩,⟨⟨Z270,(R Z4338 u109 109),(R Z7332 u88 88),Z270⟩,⟨(R u57 Z1248 57),(R Z5030 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u74 Z2175 74),(R Z5659 u117 117),(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R u121 Z3046 121),(R Z6452 u88 88),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z497,(R (R (R Z4648 u63 63) u109 109) u127 127),(R Z7511 u82 82),Z497⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5264 u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2370,(R (R Z5747 u117 117) u120 120),Z2370,Z2370⟩,⟨Z3373,Z6722,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4822 u76 76) u93 93) u117 117),(R Z7651 u28 28),(R u71 Z751 71)⟩,⟨Z1773,Z5464,Z1773,Z1773⟩,⟨Z2619,(R (R (R Z5837 u63 63) u109 109) u127 127),Z2619,Z2619⟩,⟨Z3642,(R Z6836 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3879,(R Z7203 u82 82),(R u65 Z33 65)⟩,⟨Z1077,(R Z4972 u93 93),Z1077,Z1077⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 Z2818 126),(R Z6240 u82 82),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4418 u63 63) u93 93) u127 127),(R Z7412 u88 88),(R u71 Z319 71)⟩,⟨(R Z1364 u28 28),(R Z5052 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2220,(R (R Z5692 u63 63) u127 127),Z2220,Z2220⟩,⟨Z3115,(R Z6512 u88 88),Z3115,Z3115⟩⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z4702,(R (R Z7561 u44 44) u82 82),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5285 u109 109),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R Z2449 u109 109),Z5768,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3437,Z6767,Z3437,Z3437⟩⟩,⟨⟨Z788,(R Z4844 u76 76),(R Z7704 u88 88),Z788⟩,⟨Z1818,(R Z5491 u120 120),Z1818,Z1818⟩,⟨Z2652,(R (R Z5862 u63 63) u127 127),Z2652,Z2652⟩,⟨Z3708,Z6856,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4064,(R (R Z7244 u44 44) u88 88),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),Z4989,(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨(R (R u104 Z2077 104) u120 120),Z5608,(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨(R Z2900 u64 64),(R Z6305 u88 88),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4524 u109 109),(R (R Z7449 u28 28) u44 44),(R u7 Z336 7)⟩,⟨Z1392,Z5220,Z1392,Z1392⟩,⟨Z2273,(R Z5709 u109 109),Z2273,Z2273⟩,⟨(R u62 Z3193 62),Z6576,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z656,(R Z4736 u76 76),(R Z7588 u28 28),Z656⟩,⟨(R u65 Z1703 65),(R (R Z5307 u117 117) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u104 Z2495 104),(R (R Z5788 u63 63) u127 127),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3503,(R Z6793 u82 82),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z825 1),(R Z4874 u76 76),(R Z7753 u28 28),(R u1 Z825 1)⟩,⟨Z1853,(R (R Z5508 u63 63) u127 127),Z1853,Z1853⟩,⟨(R u20 Z2670 20),Z5972,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3757,(R Z6880 u44 44),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4214,Z7275,(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1174 71),Z5010,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),(R Z5630 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2959 121),(R Z6372 u82 82),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4598,(R Z7483 u44 44),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u62 Z1509 62),Z5237,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2310,(R Z5730 u109 109),Z2310,Z2310⟩,⟨Z3320,(R Z6660 u44 44),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z714 7),(R Z4774 u76 76),(R Z7614 u44 44),(R u7 Z714 7)⟩,⟨Z1746,Z5432,Z1746,Z1746⟩,⟨Z2560,(R Z5817 u109 109),Z2560,Z2560⟩,⟨Z3593,Z6816,Z3593,Z3593⟩⟩,⟨⟨Z961,(R (R (R (R Z4902 u63 63) u76 76) u120 120) u127 127),(R Z7799 u44 44),Z961⟩,⟨Z1888,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1888,Z1888⟩,⟨(R u20 Z2686 20),Z6036,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3801,(R Z6947 u82 82),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,Z7026,(R u65 Z21 65)⟩,⟨Z1032,Z4956,Z1032,Z1032⟩,⟨(R u104 Z1962 104),(R (R Z5564 u93 93) u109 109),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u62 Z2774 62),(R Z6192 u88 88),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z292,Z4350,(R (R Z7349 u44 44) u88 88),Z292⟩,⟨(R u121 Z1276 121),(R Z5034 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2189,(R Z5664 u109 109),Z2189,Z2189⟩,⟨(R u121 Z3059 121),Z6468,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z514,(R (R Z4670 u63 63) u127 127),(R (R Z7520 u82 82) u88 88),Z514⟩,⟨Z1608,Z5268,Z1608,Z1608⟩,⟨(R u126 Z2391 126),(R (R (R Z5751 u63 63) u120 120) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3380,Z6729,Z3380,Z3380⟩⟩,⟨⟨Z770,(R Z4827 u76 76),Z7665,Z770⟩,⟨Z1791,(R Z5470 u120 120),Z1791,Z1791⟩,⟨Z2634,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2634,Z2634⟩,⟨Z3653,(R Z6840 u28 28),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3976 u76 76),(R (R Z7211 u44 44) u82 82),(R u1 Z38 1)⟩,⟨Z1082,(R (R Z4976 u93 93) u120 120),Z1082,Z1082⟩,⟨(R u71 Z2016 71),Z5588,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2828,(R Z6252 u88 88),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z324 71),Z4452,Z7421,(R u71 Z324 71)⟩,⟨Z1372,(R (R Z5056 u63 63) u127 127),Z1372,Z1372⟩,⟨Z2226,Z5696,Z2226,Z2226⟩,⟨(R Z3119 u122 122),(R Z6524 u88 88),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z609,(R (R Z4708 u63 63) u127 127),(R Z7567 u88 88),Z609⟩,⟨(R u1 Z1666 1),(R Z5290 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2453 u109 109) u127 127),(R (R Z5773 u63 63) u127 127),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3445,(R Z6775 u44 44),Z3445,Z3445⟩⟩,⟨⟨Z800,(R (R (R Z4848 u63 63) u76 76) u127 127),(R Z7715 u88 88),Z800⟩,⟨Z1834,(R Z5495 u117 117),Z1834,Z1834⟩,⟨Z2658,(R (R Z5868 u63 63) u127 127),Z2658,Z2658⟩,⟨Z3715,Z6861,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4090 u109 109),(R Z7250 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1137 7),(R Z4994 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R u104 Z2081 104) u120 120),(R Z5613 u117 117),(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R u57 Z2939 57),Z6316,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4544 u120 120),(R Z7457 u44 44),(R u7 Z342 7)⟩,⟨Z1427,(R Z5224 u93 93),Z1427,Z1427⟩,⟨Z2280,(R Z5714 u120 120),Z2280,Z2280⟩,⟨(R u126 Z3198 126),Z6592,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z678 u10 10),(R Z4740 u76 76),(R (R Z7593 u28 28) u44 44),(R Z678 u10 10)⟩,⟨Z1718,(R (R (R Z5311 u63 63) u120 120) u127 127),Z1718,Z1718⟩,⟨Z2503,(R (R (R Z5795 u63 63) u109 109) u127 127),Z2503,Z2503⟩,⟨Z3515,(R Z6797 u82 82),Z3515,Z3515⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R (R Z4882 u63 63) u76 76) u109 109) u127 127),(R Z7768 u28 28),(R u65 Z853 65)⟩,⟨Z1858,(R Z5512 u93 93),Z1858,Z1858⟩,⟨Z2674,(R Z5988 u88 88),Z2674,Z2674⟩,⟨Z3762,Z6905,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4240 u117 117),Z7290,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z1187 20),Z5015,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2131 u109 109),(R (R Z5637 u63 63) u127 127),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2963 121),(R Z6400 u82 82),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4618 u63 63) u127 127),Z7488,(R u65 Z428 65)⟩,⟨(R u62 Z1520 62),Z5241,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2320,(R Z5735 u120 120),Z2320,Z2320⟩,⟨Z3326,(R Z6692 u44 44),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4781 u76 76) u120 120),(R Z7628 u44 44),(R u7 Z722 7)⟩,⟨Z1753,Z5437,Z1753,Z1753⟩,⟨Z2582,(R (R (R Z5822 u63 63) u109 109) u127 127),Z2582,Z2582⟩,⟨Z3610,Z6820,Z3610,Z3610⟩⟩,⟨⟨(R Z968 u84 84),Z4924,(R Z7812 u44 44),(R Z968 u84 84)⟩,⟨Z1897,(R (R Z5538 u93 93) u117 117),Z1897,Z1897⟩,⟨Z2706,Z6052,Z2706,Z2706⟩,⟨Z3823,(R Z6961 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,Z7175,(R u65 Z25 65)⟩,⟨Z1046,Z4964,Z1046,Z1046⟩,⟨Z1975,(R (R Z5569 u93 93) u120 120),Z1975,Z1975⟩,⟨(R u62 Z2783 62),Z6208,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z296,Z4364,(R Z7398 u82 82),Z296⟩,⟨Z1341,(R Z5039 u120 120),Z1341,Z1341⟩,⟨Z2206,Z5670,Z2206,Z2206⟩,⟨(R (R Z3092 u44 44) u64 64),Z6488,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z535,(R Z4684 u120 120),(R (R Z7529 u28 28) u82 82),Z535⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5273 u117 117),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2402,(R Z5758 u120 120),Z2402,Z2402⟩,⟨Z3386,(R Z6753 u88 88),Z3386,Z3386⟩⟩,⟨⟨Z776,(R Z4832 u76 76),(R (R Z7689 u28 28) u88 88),Z776⟩,⟨Z1799,(R Z5478 u120 120),Z1799,Z1799⟩,⟨Z2643,(R Z5854 u120 120),Z2643,Z2643⟩,⟨Z3663,(R Z6846 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4018 u76 76) u109 109),Z7219,(R u1 Z45 1)⟩,⟨Z1098,Z4980,Z1098,Z1098⟩,⟨(R u71 Z2022 71),Z5592,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6268,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4470,(R Z7437 u88 88),(R u71 Z328 71)⟩,⟨Z1376,Z5211,Z1376,Z1376⟩,⟨Z2237,(R (R Z5701 u63 63) u127 127),Z2237,Z2237⟩,⟨Z3124,(R Z6536 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z4720 u63 63) u117 117) u127 127),Z7575,(R Z646 u93 93)⟩,⟨(R u1 Z1675 1),Z5296,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R Z2480 u40 40) u44 44) u64 64),(R Z5780 u120 120),(R (R (R Z2480 u40 40) u44 44) u64 64),(R (R (R Z2480 u40 40) u44 44) u64 64)⟩,⟨Z3452,(R Z6782 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R Z807 u76 76),(R Z4861 u76 76),(R Z7734 u28 28),(R Z807 u76 76)⟩,⟨(R u104 Z1845 104),(R Z5500 u120 120),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2662,(R (R (R Z5872 u63 63) u120 120) u127 127),Z2662,Z2662⟩,⟨Z3735,Z6866,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z141,(R Z4112 u120 120),(R Z7256 u28 28),Z141⟩,⟨(R u7 Z1145 7),(R (R Z5001 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),Z5618,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2943 57),(R Z6336 u44 44),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4564,(R Z7464 u44 44),(R u71 Z365 71)⟩,⟨Z1450,(R Z5229 u93 93),Z1450,Z1450⟩,⟨(R Z2291 u76 76),(R Z5722 u120 120),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6617,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u74 Z689 74),(R Z4745 u76 76),Z7598,(R u74 Z689 74)⟩,⟨Z1729,(R Z5421 u93 93),Z1729,Z1729⟩,⟨(R u57 Z2516 57),(R (R Z5806 u63 63) u127 127),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3531,Z6806,Z3531,Z3531⟩⟩,⟨⟨(R u20 Z868 20),(R (R (R Z4888 u63 63) u76 76) u127 127),Z7774,(R u20 Z868 20)⟩,⟨(R u104 Z1862 104),(R Z5516 u93 93),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2678,Z6004,Z2678,Z2678⟩,⟨Z3778,(R Z6918 u82 82),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4248,(R (R Z7309 u82 82) u88 88),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z1195 20),Z5019,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R (R Z2159 u10 10) u44 44),(R (R Z5646 u63 63) u127 127),(R (R Z2159 u10 10) u44 44),(R (R Z2159 u10 10) u44 44)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6416,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R Z4630 u109 109),(R Z7492 u82 82),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1556,Z5245,Z1556,Z1556⟩,⟨(R u62 Z2356 62),(R Z5739 u117 117),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3337,Z6708,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z736 71),(R Z4803 u76 76),(R Z7634 u88 88),(R u71 Z736 71)⟩,⟨Z1758,(R Z5450 u117 117),Z1758,Z1758⟩,⟨Z2589,(R (R Z5829 u109 109) u120 120),Z2589,Z2589⟩,⟨Z3616,Z6826,Z3616,Z3616⟩⟩,⟨⟨(R u20 Z974 20),Z4928,Z7821,(R u20 Z974 20)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5542 u93 93),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R Z2716 u84 84),Z6068,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3828,(R Z6978 u44 44),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3835,(R Z6990 u88 88),(R u1 Z11 1)⟩,⟨(R u20 Z983 20),(R Z4933 u117 117),Z7832,(R u20 Z983 20)⟩,⟨(R Z1948 u40 40),(R (R (R Z5550 u63 63) u93 93) u127 127),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2731,Z6100,Z2731,Z2731⟩⟩,⟨⟨Z267,Z4330,Z7325,Z267⟩,⟨(R u20 Z1201 20),Z5027,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u74 Z2169 74),Z5653,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u57 Z3032 57),Z6440,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z4644 u109 109),(R Z7503 u82 82),(R (R u74 Z488 74) u76 76)⟩,⟨(R Z1579 u63 63),(R (R Z5257 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u62 Z2365 62),(R Z5744 u120 120),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3353,Z6719,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4819 u76 76) u93 93),(R Z7645 u28 28),(R u71 Z746 71)⟩,⟨Z1764,Z5459,Z1764,Z1764⟩,⟨(R (R Z2611 u82 82) u122 122),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3632,(R Z6831 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3876,(R Z7191 u88 88),(R u65 Z30 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4969 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1995 7),(R Z5579 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2792 62),Z6228,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4408 u93 93) u117 117),(R (R Z7407 u44 44) u82 82),(R u7 Z310 7)⟩,⟨Z1361,Z5049,Z1361,Z1361⟩,⟨(R Z2213 u44 44),(R Z5682 u109 109),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3106,(R Z6500 u88 88),Z3106,Z3106⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4692 u63 63) u127 127),(R (R Z7548 u44 44) u82 82),(R Z544 u76 76)⟩,⟨Z1651,(R Z5282 u120 120),Z1651,Z1651⟩,⟨(R Z2427 u63 63),(R (R Z5765 u109 109) u120 120),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3425,Z6761,Z3425,Z3425⟩⟩,⟨⟨Z783,(R Z4840 u76 76),(R (R Z7701 u44 44) u88 88),Z783⟩,⟨Z1815,(R Z5486 u109 109),Z1815,Z1815⟩,⟨Z2648,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2648,Z2648⟩,⟨Z3679,(R Z6852 u44 44),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4042 u76 76),(R Z7228 u28 28),(R u65 Z68 65)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),Z4985,(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨(R u104 Z2069 104),(R Z5604 u117 117),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z2885,(R Z6296 u82 82),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z333 71),Z4516,(R Z7444 u28 28),(R u71 Z333 71)⟩,⟨Z1389,Z5217,Z1389,Z1389⟩,⟨Z2269,(R (R (R Z5706 u63 63) u120 120) u127 127),Z2269,Z2269⟩,⟨(R u62 Z3182 62),(R Z6564 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z652,(R (R Z4730 u63 63) u127 127),(R (R Z7584 u44 44) u88 88),Z652⟩,⟨(R u65 Z1698 65),(R (R Z5302 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u104 Z2488 104),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3471,(R Z6789 u44 44),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4867 u63 63) u76 76) u127 127),(R Z7748 u28 28),(R u1 Z817 1)⟩,⟨(R u104 Z1850 104),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2667,Z5956,Z2667,Z2667⟩,⟨Z3753,Z6872,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4197 u93 93),(R Z7268 u44 44),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1169 71),Z5006,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2102 57),(R Z5625 u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2956 121),(R (R Z6360 u82 82) u88 88),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4587 u63 63) u127 127),Z7471,(R u1 Z405 1)⟩,⟨Z1470,(R (R (R Z5234 u63 63) u93 93) u127 127),Z1470,Z1470⟩,⟨Z2302,(R Z5727 u109 109),Z2302,Z2302⟩,⟨Z3317,Z6644,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4770 u76 76) u93 93),Z7605,(R u7 Z707 7)⟩,⟨Z1741,(R Z5429 u93 93),Z1741,Z1741⟩,⟨(R u121 Z2547 121),(R Z5814 u120 120),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3579,Z6812,Z3579,Z3579⟩⟩,⟨⟨Z943,(R (R (R Z4898 u76 76) u117 117) u120 120),(R Z7792 u44 44),Z943⟩,⟨Z1874,(R Z5523 u93 93),Z1874,Z1874⟩,⟨Z2683,Z6023,Z2683,Z2683⟩,⟨Z3786,(R Z6935 u88 88),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R Z7005 u44 44),(R u1 Z18 1)⟩,⟨(R (R u20 Z995 20) u28 28),(R Z4952 u93 93),(R Z7851 u44 44),(R (R u20 Z995 20) u28 28)⟩,⟨(R u104 Z1954 104),(R (R Z5561 u93 93) u109 109),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2741,Z6184,Z2741,Z2741⟩⟩,⟨⟨Z271,(R Z4340 u109 109),(R Z7333 u28 28),Z271⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5031 u109 109),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u74 Z2177 74),(R Z5660 u120 120),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u121 Z3047 121),(R Z6456 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z499,Z4652,(R (R (R Z7512 u28 28) u82 82) u88 88),Z499⟩,⟨(R Z1604 u127 127),(R Z5265 u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2386 126),(R Z5748 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3375,Z6724,Z3375,Z3375⟩⟩,⟨⟨Z754,(R (R (R Z4823 u76 76) u93 93) u120 120),(R Z7656 u44 44),Z754⟩,⟨Z1787,Z5466,Z1787,Z1787⟩,⟨Z2620,(R Z5840 u120 120),Z2620,Z2620⟩,⟨Z3645,(R Z6837 u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R (R Z7204 u82 82) u88 88),(R u65 Z34 65)⟩,⟨Z1078,(R Z4973 u93 93),Z1078,Z1078⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z5584 u93 93) u120 120),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6244,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4420 u63 63) u93 93) u127 127),(R Z7413 u28 28),(R u71 Z320 71)⟩,⟨(R Z1365 u28 28),(R (R (R Z5053 u63 63) u117 117) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2222,Z5693,Z2222,Z2222⟩,⟨Z3116,(R (R Z6517 u44 44) u88 88),Z3116,Z3116⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4704,(R (R Z7562 u44 44) u82 82),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R Z1658 u88 88) u94 94),(R Z5287 u109 109),(R (R Z1658 u88 88) u94 94),(R (R Z1658 u88 88) u94 94)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z5770 u117 117),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3439,(R Z6769 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z794,(R (R Z4845 u76 76) u117 117),(R (R Z7708 u44 44) u88 88),Z794⟩,⟨Z1821,Z5492,Z1821,Z1821⟩,⟨Z2655,(R (R Z5863 u117 117) u120 120),Z2655,Z2655⟩,⟨Z3710,Z6857,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4069,(R Z7246 u88 88),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1129,(R (R Z4990 u63 63) u127 127),Z1129,Z1129⟩,⟨(R u104 Z2078 104),Z5610,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R (R Z2903 u40 40) u64 64),(R Z6307 u88 88),(R (R Z2903 u40 40) u64 64),(R (R Z2903 u40 40) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4528,(R Z7450 u28 28),(R u7 Z337 7)⟩,⟨Z1393,(R (R Z5221 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2274,Z5710,Z2274,Z2274⟩,⟨(R (R u62 Z3194 62) u64 64),Z6580,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z667,(R (R Z4737 u76 76) u93 93),(R Z7589 u28 28),Z667⟩,⟨(R u65 Z1704 65),(R Z5308 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u104 Z2497 104),(R (R Z5792 u109 109) u117 117),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3505,(R Z6794 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4875 u63 63) u76 76) u127 127),(R Z7757 u28 28),(R u1 Z827 1)⟩,⟨(R u104 Z1855 104),(R Z5509 u93 93),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2671,(R Z5976 u82 82),Z2671,Z2671⟩,⟨Z3758,Z6881,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4216,(R Z7287 u44 44),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1175 71),(R (R Z5011 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2960 121),(R Z6376 u82 82),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4602,(R Z7484 u44 44),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u62 Z1510 62),Z5238,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2313,(R (R (R Z5731 u63 63) u109 109) u127 127),Z2313,Z2313⟩,⟨Z3322,Z6664,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z716 7),(R Z4777 u76 76),Z7615,(R u7 Z716 7)⟩,⟨Z1749,Z5433,Z1749,Z1749⟩,⟨Z2576,(R Z5818 u109 109),Z2576,Z2576⟩,⟨Z3595,Z6817,Z3595,Z3595⟩⟩,⟨⟨(R Z964 u84 84),(R (R (R Z4903 u63 63) u76 76) u127 127),Z7801,(R Z964 u84 84)⟩,⟨Z1893,(R Z5532 u93 93),Z1893,Z1893⟩,⟨Z2694,Z6040,Z2694,Z2694⟩,⟨Z3803,(R Z6950 u82 82),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R Z7031 u44 44),(R u65 Z22 65)⟩,⟨Z1038,Z4957,Z1038,Z1038⟩,⟨(R u104 Z1963 104),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u62 Z2777 62),(R Z6196 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z293,(R Z4356 u117 117),(R Z7360 u28 28),Z293⟩,⟨(R u121 Z1277 121),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2200,Z5665,Z2200,Z2200⟩,⟨(R u121 Z3060 121),Z6472,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z515,(R (R Z4672 u63 63) u127 127),(R (R Z7521 u82 82) u88 88),Z515⟩,⟨Z1609,(R Z5269 u109 109),Z1609,Z1609⟩,⟨(R u126 Z2393 126),(R (R Z5752 u63 63) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3382,Z6748,Z3382,Z3382⟩⟩,⟨⟨Z771,(R Z4828 u76 76),Z7671,Z771⟩,⟨Z1793,Z5471,Z1793,Z1793⟩,⟨Z2635,(R Z5850 u120 120),Z2635,Z2635⟩,⟨Z3656,(R Z6841 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3984 u76 76),(R Z7213 u82 82),(R u1 Z39 1)⟩,⟨Z1086,(R Z4977 u93 93),Z1086,Z1086⟩,⟨(R u71 Z2018 71),Z5589,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2829,(R Z6256 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z325 71),Z4464,(R Z7423 u88 88),(R u71 Z325 71)⟩,⟨Z1373,(R Z5208 u93 93),Z1373,Z1373⟩,⟨Z2230,(R (R Z5697 u63 63) u127 127),Z2230,Z2230⟩,⟨(R Z3120 u122 122),(R Z6528 u88 88),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z620,(R (R Z4712 u117 117) u120 120),(R Z7568 u28 28),Z620⟩,⟨(R u1 Z1668 1),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2454,(R Z5776 u120 120),Z2454,Z2454⟩,⟨Z3446,Z6777,Z3446,Z3446⟩⟩,⟨⟨Z804,(R Z4849 u76 76),(R (R Z7727 u44 44) u88 88),Z804⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5496 u120 120),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2659,(R (R Z5869 u117 117) u120 120),Z2659,Z2659⟩,⟨Z3716,Z6862,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4092 u109 109),(R (R Z7253 u28 28) u44 44),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1139 7),Z4995,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R u104 Z2082 104) u120 120),(R Z5614 u120 120),(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R u57 Z2940 57),Z6324,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4548,Z7458,(R u71 Z361 71)⟩,⟨(R u90 Z1433 90),(R Z5225 u93 93),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2282,Z5715,Z2282,Z2282⟩,⟨(R u126 Z3201 126),Z6596,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u74 Z679 74),(R Z4741 u76 76),(R Z7594 u28 28),(R u74 Z679 74)⟩,⟨Z1723,(R (R Z5312 u63 63) u127 127),Z1723,Z1723⟩,⟨Z2507,Z5800,Z2507,Z2507⟩,⟨Z3519,(R (R Z6802 u44 44) u82 82),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z854 65),(R Z4883 u76 76),Z7769,(R u65 Z854 65)⟩,⟨Z1859,(R (R Z5513 u93 93) u109 109),Z1859,Z1859⟩,⟨(R u20 Z2675 20),(R Z5992 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3763,(R Z6906 u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4242 u120 120),(R Z7293 u82 82),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z1189 20),Z5016,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2136,Z5638,Z2136,Z2136⟩,⟨(R (R u121 Z2964 121) u122 122),Z6404,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4620 u63 63) u127 127),(R Z7489 u82 82),(R u65 Z431 65)⟩,⟨Z1553,Z5242,Z1553,Z1553⟩,⟨Z2348,Z5736,Z2348,Z2348⟩,⟨Z3327,(R Z6695 u44 44),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z723 7),(R Z4782 u76 76),Z7630,(R u7 Z723 7)⟩,⟨Z1754,(R Z5440 u120 120),Z1754,Z1754⟩,⟨Z2585,(R (R Z5825 u109 109) u120 120),Z2585,Z2585⟩,⟨Z3613,Z6821,Z3613,Z3613⟩⟩,⟨⟨Z969,Z4925,(R Z7813 u44 44),Z969⟩,⟨(R Z1919 u109 109),(R (R Z5539 u93 93) u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R Z2713 u120 120),Z6056,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3824,(R Z6971 u88 88),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R Z7178 u28 28),(R u65 Z26 65)⟩,⟨Z1049,(R (R Z4965 u63 63) u127 127),Z1049,Z1049⟩,⟨Z1977,(R Z5570 u93 93),Z1977,Z1977⟩,⟨(R u62 Z2786 62),Z6209,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z297,(R (R Z4366 u63 63) u127 127),(R Z7399 u82 82),Z297⟩,⟨Z1353,Z5040,Z1353,Z1353⟩,⟨Z2207,(R (R Z5671 u63 63) u127 127),Z2207,Z2207⟩,⟨(R (R Z3093 u28 28) u64 64),Z6492,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z538,Z4686,(R (R Z7535 u44 44) u82 82),Z538⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5274 u120 120),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2412,Z5759,Z2412,Z2412⟩,⟨Z3388,(R Z6754 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z777,(R (R Z4835 u76 76) u120 120),(R (R Z7690 u28 28) u88 88),Z777⟩,⟨Z1805,Z5479,Z1805,Z1805⟩,⟨Z2644,Z5855,Z2644,Z2644⟩,⟨Z3666,(R Z6847 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4025 u76 76),(R Z7223 u44 44),(R u65 Z62 65)⟩,⟨Z1100,Z4981,Z1100,Z1100⟩,⟨(R u71 Z2023 71),(R Z5595 u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6272,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4484 u109 109),(R Z7438 u88 88),(R u71 Z329 71)⟩,⟨Z1378,Z5212,Z1378,Z1378⟩,⟨Z2238,(R (R Z5702 u117 117) u120 120),Z2238,Z2238⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6544 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z647 u109 109),(R Z4722 u120 120),Z7577,(R Z647 u109 109)⟩,⟨(R u65 Z1689 65),(R (R Z5297 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u104 Z2482 104),Z5781,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3456,(R Z6783 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R Z809 u76 76),(R Z4862 u76 76),(R Z7739 u28 28),(R Z809 u76 76)⟩,⟨Z1846,Z5501,Z1846,Z1846⟩,⟨Z2663,Z5902,Z2663,Z2663⟩,⟨Z3737,Z6867,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4116,(R Z7261 u44 44),(R u20 Z158 20)⟩,⟨(R u7 Z1146 7),Z5002,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2093 57),Z5619,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2945 57),Z6340,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4566,Z7465,(R u104 (R u71 Z367 71) 104)⟩,⟨Z1458,(R Z5230 u93 93),Z1458,Z1458⟩,⟨(R Z2292 u76 76),Z5723,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨(R u126 Z3302 126),Z6619,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u74 Z691 74),(R Z4746 u76 76),(R Z7601 u44 44),(R u74 Z691 74)⟩,⟨Z1731,(R Z5422 u93 93),Z1731,Z1731⟩,⟨(R u57 Z2518 57),Z5809,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3534,(R Z6807 u88 88),Z3534,Z3534⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z4890 u76 76) u117 117),(R Z7778 u44 44),(R u20 Z877 20)⟩,⟨(R u104 Z1863 104),(R (R Z5517 u93 93) u117 117),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u20 Z2679 20),Z6008,(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨Z3780,Z6919,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4252 u63 63) u127 127),(R (R Z7316 u44 44) u82 82),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1196,(R (R Z5020 u63 63) u127 127),Z1196,Z1196⟩,⟨(R (R Z2160 u10 10) u44 44),(R (R (R Z5649 u63 63) u117 117) u127 127),(R (R Z2160 u10 10) u44 44),(R (R Z2160 u10 10) u44 44)⟩,⟨Z3018,Z6420,Z3018,Z3018⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R Z4632 u109 109),(R (R Z7497 u44 44) u82 82),(R u90 (R u74 Z483 74) 90)⟩,⟨Z1564,(R (R Z5246 u63 63) u127 127),Z1564,Z1564⟩,⟨(R u62 Z2358 62),(R Z5740 u120 120),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3339,Z6712,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4812 u63 63) u76 76) u127 127),(R Z7636 u88 88),(R u71 Z739 71)⟩,⟨Z1759,Z5452,Z1759,Z1759⟩,⟨Z2598,(R Z5830 u109 109),Z2598,Z2598⟩,⟨Z3617,Z6827,Z3617,Z3617⟩⟩,⟨⟨(R u20 Z976 20),(R Z4929 u109 109),(R Z7828 u44 44),(R u20 Z976 20)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5546 u93 93),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6076,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3829,Z6980,Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3837,(R Z6991 u88 88),(R u1 Z15 1)⟩,⟨(R u20 Z986 20),(R Z4934 u120 120),(R Z7838 u44 44),(R u20 Z986 20)⟩,⟨(R Z1950 u40 40),(R (R Z5556 u93 93) u120 120),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2732,Z6172,Z2732,Z2732⟩⟩,⟨⟨Z268,Z4332,Z7326,Z268⟩,⟨Z1202,(R (R Z5028 u63 63) u127 127),Z1202,Z1202⟩,⟨(R u74 Z2171 74),(R Z5655 u109 109),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u57 Z3033 57),Z6444,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z493,(R (R (R Z4645 u63 63) u109 109) u127 127),(R (R Z7508 u44 44) u82 82),Z493⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5260 u109 109),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u62 Z2367 62),Z5745,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3359,(R Z6720 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4820 u76 76) u93 93),(R (R Z7648 u28 28) u44 44),(R u71 Z748 71)⟩,⟨Z1765,Z5462,Z1765,Z1765⟩,⟨(R (R Z2612 u82 82) u122 122),(R (R Z5835 u109 109) u120 120),(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩,⟨Z3633,(R Z6832 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3877,(R Z7192 u28 28),(R u65 Z31 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4970 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1996 7),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2815 126),Z6232,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4412 u93 93) u120 120),(R Z7408 u82 82),(R u7 Z317 7)⟩,⟨(R Z1362 u28 28),(R (R Z5050 u63 63) u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2217,(R (R (R Z5686 u63 63) u109 109) u127 127),Z2217,Z2217⟩,⟨Z3107,(R Z6504 u88 88),Z3107,Z3107⟩⟩,⟨⟨Z551,(R Z4696 u117 117),(R Z7550 u82 82),Z551⟩,⟨(R (R Z1653 u88 88) u94 94),Z5283,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨Z2434,(R Z5766 u109 109),Z2434,Z2434⟩,⟨Z3427,Z6762,Z3427,Z3427⟩⟩,⟨⟨Z784,(R (R Z4841 u76 76) u109 109),(R Z7702 u88 88),Z784⟩,⟨Z1816,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1816,Z1816⟩,⟨Z2649,(R Z5860 u120 120),Z2649,Z2649⟩,⟨Z3706,Z6853,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R (R Z4046 u63 63) u76 76) u127 127),(R (R Z7238 u28 28) u88 88),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z4987 u117 117),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u104 Z2071 104),(R Z5605 u120 120),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2891,Z6300,Z2891,Z2891⟩⟩,⟨⟨Z334,Z4518,(R Z7445 u28 28),Z334⟩,⟨Z1390,(R Z5218 u117 117),Z1390,Z1390⟩,⟨Z2270,(R (R Z5707 u63 63) u127 127),Z2270,Z2270⟩,⟨(R u62 Z3191 62),(R Z6568 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z654,(R (R Z4732 u63 63) u127 127),(R Z7585 u88 88),Z654⟩,⟨(R u65 Z1700 65),Z5305,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u104 Z2489 104),(R Z5786 u120 120),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3472,Z6790,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z819 1),(R Z4869 u76 76),(R (R Z7750 u28 28) u44 44),(R u1 Z819 1)⟩,⟨(R u104 Z1851 104),(R Z5506 u120 120),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2668,Z5964,Z2668,Z2668⟩,⟨Z3754,(R Z6878 u44 44),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4204,Z7269,(R Z189 u76 76)⟩,⟨(R u71 Z1171 71),(R Z5008 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2105,(R (R Z5628 u109 109) u117 117),Z2105,Z2105⟩,⟨(R u121 Z2957 121),(R (R Z6364 u28 28) u82 82),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4588 u63 63) u127 127),Z7472,(R u74 (R u65 Z415 65) 74)⟩,⟨Z1472,Z5235,Z1472,Z1472⟩,⟨Z2304,(R (R Z5728 u109 109) u117 117),Z2304,Z2304⟩,⟨Z3318,Z6648,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z710 7),(R Z4771 u76 76),(R Z7608 u44 44),(R u7 Z710 7)⟩,⟨Z1743,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1743,Z1743⟩,⟨(R u121 Z2548 121),(R (R (R Z5815 u63 63) u120 120) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3589,(R Z6814 u44 44),Z3589,Z3589⟩⟩,⟨⟨Z954,(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),Z7794,Z954⟩,⟨Z1879,(R Z5527 u93 93),Z1879,Z1879⟩,⟨(R u20 Z2684 20),Z6024,(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨Z3787,(R Z6942 u44 44),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R Z7012 u44 44),(R u65 Z19 65)⟩,⟨(R (R u20 Z996 20) u28 28),Z4953,Z7852,(R (R u20 Z996 20) u28 28)⟩,⟨Z1957,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1957,Z1957⟩,⟨Z2744,Z6188,Z2744,Z2744⟩⟩,⟨⟨Z287,Z4344,(R (R Z7343 u28 28) u88 88),Z287⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5032 u109 109) u117 117),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u74 Z2180 74),Z5661,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u121 Z3048 121),Z6460,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z500,(R Z4662 u120 120),(R (R Z7513 u82 82) u88 88),Z500⟩,⟨(R (R Z1605 u93 93) u127 127),Z5266,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u126 Z2388 126),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3376,(R Z6727 u44 44),Z3376,Z3376⟩⟩,⟨⟨Z758,(R (R (R (R Z4825 u63 63) u76 76) u93 93) u127 127),Z7659,Z758⟩,⟨Z1788,Z5467,Z1788,Z1788⟩,⟨Z2623,(R (R Z5842 u63 63) u127 127),Z2623,Z2623⟩,⟨Z3647,(R Z6838 u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z35,(R Z3895 u76 76),(R (R Z7205 u28 28) u82 82),Z35⟩,⟨Z1079,(R Z4974 u93 93),Z1079,Z1079⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R (R (R Z5585 u63 63) u93 93) u120 120) u127 127),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2825,Z6245,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z321 71),Z4432,(R Z7419 u44 44),(R u71 Z321 71)⟩,⟨(R Z1366 u28 28),(R Z5054 u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2223,(R Z5694 u117 117),Z2223,Z2223⟩,⟨Z3117,(R (R Z6519 u44 44) u88 88),Z3117,Z3117⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R (R Z4706 u63 63) u127 127),(R (R Z7563 u44 44) u82 82),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨Z1659,(R (R Z5288 u109 109) u117 117),Z1659,Z1659⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5771 u120 120),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3441,Z6770,Z3441,Z3441⟩⟩,⟨⟨Z798,(R (R Z4846 u76 76) u120 120),(R Z7709 u88 88),Z798⟩,⟨Z1822,(R (R Z5493 u63 63) u127 127),Z1822,Z1822⟩,⟨Z2656,(R Z5866 u120 120),Z2656,Z2656⟩,⟨Z3712,(R Z6859 u44 44),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4074,(R Z7248 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1132 7),Z4991,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R u104 Z2079 104) u120 120),Z5611,(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨(R (R Z2904 u40 40) u64 64),(R Z6308 u88 88),(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4530,(R Z7451 u28 28),(R u7 Z339 7)⟩,⟨(R u90 Z1421 90),(R Z5222 u93 93),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2276,Z5712,Z2276,Z2276⟩,⟨(R u126 Z3195 126),(R Z6588 u44 44),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z675 u10 10),(R Z4738 u76 76),(R Z7590 u28 28),(R Z675 u10 10)⟩,⟨Z1706,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1706,Z1706⟩,⟨(R u104 Z2498 104),(R (R Z5793 u109 109) u120 120),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3509,(R (R Z6795 u82 82) u88 88),Z3509,Z3509⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4879 u76 76) u109 109) u117 117),(R (R Z7764 u28 28) u44 44),(R u65 Z849 65)⟩,⟨(R u104 Z1856 104),(R Z5510 u93 93),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2672,Z5980,Z2672,Z2672⟩,⟨Z3759,Z6883,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z194,Z4218,(R Z7288 u44 44),Z194⟩,⟨(R Z1177 u88 88),(R Z5013 u109 109),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u121 Z2123 121),Z5632,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2961 121),(R Z6380 u82 82),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4610 u120 120),Z7486,(R u65 Z424 65)⟩,⟨(R u62 Z1515 62),(R Z5239 u109 109),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2316,Z5732,Z2316,Z2316⟩,⟨Z3324,Z6668,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z719 7),(R Z4778 u76 76),Z7616,(R u7 Z719 7)⟩,⟨Z1750,Z5434,Z1750,Z1750⟩,⟨Z2579,(R (R Z5819 u109 109) u117 117),Z2579,Z2579⟩,⟨Z3596,(R Z6818 u88 88),Z3596,Z3596⟩⟩,⟨⟨(R Z966 u84 84),Z4922,(R Z7804 u44 44),(R Z966 u84 84)⟩,⟨Z1894,(R (R Z5534 u93 93) u109 109),Z1894,Z1894⟩,⟨Z2695,Z6044,Z2695,Z2695⟩,⟨Z3805,(R (R Z6955 u44 44) u82 82),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R Z7032 u44 44),(R u65 Z23 65)⟩,⟨Z1041,(R Z4958 u109 109),Z1041,Z1041⟩,⟨(R u104 Z1965 104),(R Z5566 u93 93),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u62 Z2780 62),Z6200,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z294,(R Z4360 u120 120),Z7367,Z294⟩,⟨(R u90 (R u74 Z1317 74) 90),Z5036,(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨Z2202,Z5666,Z2202,Z2202⟩,⟨(R Z3069 u127 127),(R Z6480 u44 44),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z518,Z4676,(R (R Z7522 u28 28) u82 82),Z518⟩,⟨Z1614,Z5270,Z1614,Z1614⟩,⟨(R u126 Z2394 126),Z5754,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3384,(R Z6750 u82 82),Z3384,Z3384⟩⟩,⟨⟨Z774,(R Z4829 u76 76),(R Z7683 u44 44),Z774⟩,⟨Z1794,(R (R Z5472 u63 63) u127 127),Z1794,Z1794⟩,⟨Z2640,(R (R (R Z5851 u63 63) u120 120) u127 127),Z2640,Z2640⟩,⟨Z3658,(R (R Z6844 u28 28) u44 44),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4010 u76 76),(R Z7216 u88 88),(R u1 Z41 1)⟩,⟨Z1087,(R (R (R Z4978 u63 63) u93 93) u127 127),Z1087,Z1087⟩,⟨(R u71 Z2019 71),(R Z5590 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2850 u63 63),Z6260,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4466 u63 63) u127 127),(R Z7435 u88 88),(R u71 Z326 71)⟩,⟨Z1374,Z5209,Z1374,Z1374⟩,⟨Z2233,(R Z5699 u120 120),Z2233,Z2233⟩,⟨(R Z3121 u122 122),(R Z6532 u88 88),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z621,(R Z4716 u117 117),Z7569,Z621⟩,⟨(R u1 Z1672 1),Z5292,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u64 64),Z5777,(R (R (R Z2475 u40 40) u44 44) u64 64),(R (R (R Z2475 u40 40) u44 44) u64 64)⟩,⟨Z3447,(R Z6779 u82 82),Z3447,Z3447⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4856 u76 76) u120 120),(R (R Z7728 u44 44) u88 88),(R Z805 u76 76)⟩,⟨(R Z1842 u44 44),Z5497,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2660,(R (R (R (R Z5870 u63 63) u117 117) u120 120) u127 127),Z2660,Z2660⟩,⟨Z3719,Z6863,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4100,(R Z7254 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),(R Z4998 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,Z5615,Z2083,Z2083⟩,⟨(R u57 Z2941 57),Z6328,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4554,Z7459,(R u71 Z362 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5226 u93 93),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2285,(R (R Z5716 u63 63) u127 127),Z2285,Z2285⟩,⟨(R u126 Z3202 126),Z6600,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z680,(R Z4742 u76 76),(R Z7595 u28 28),Z680⟩,⟨Z1724,(R Z5418 u93 93),Z1724,Z1724⟩,⟨(R u57 Z2509 57),(R (R Z5801 u63 63) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3524,(R Z6804 u82 82),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4886 u76 76) u120 120),(R Z7772 u44 44),(R u65 Z856 65)⟩,⟨Z1860,(R Z5514 u93 93),Z1860,Z1860⟩,⟨(R u20 Z2676 20),Z5996,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3764,(R Z6907 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4244 u120 120),Z7300,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z1193 20),(R Z5017 u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2141,(R Z5640 u120 120),Z2141,Z2141⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6408 u88 88),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R Z4624 u109 109),(R (R Z7490 u82 82) u88 88),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1554,(R Z5243 u117 117),Z1554,Z1554⟩,⟨(R u62 Z2351 62),(R (R Z5737 u63 63) u127 127),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3328,(R Z6700 u44 44),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4783 u63 63) u76 76) u127 127),Z7631,(R u7 Z725 7)⟩,⟨Z1755,(R (R Z5442 u63 63) u127 127),Z1755,Z1755⟩,⟨Z2586,(R Z5826 u109 109),Z2586,Z2586⟩,⟨Z3614,Z6822,Z3614,Z3614⟩⟩,⟨⟨(R u20 Z971 20),Z4926,Z7815,(R u20 Z971 20)⟩,⟨(R Z1920 u117 117),(R Z5540 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6060 u88 88),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3826,Z6973,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3873,Z7179,(R u65 Z27 65)⟩,⟨Z1050,(R Z4966 u93 93),Z1050,Z1050⟩,⟨(R u7 Z1990 7),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2787 62),Z6212,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z298,(R (R Z4368 u63 63) u127 127),(R (R Z7400 u82 82) u88 88),Z298⟩,⟨Z1355,(R (R Z5041 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2208,(R Z5676 u117 117),Z2208,Z2208⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z6495 u28 28) u88 88),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),Z4688,(R Z7536 u82 82),(R Z540 u76 76)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5276 u63 63) u127 127),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2423,(R (R Z5760 u63 63) u127 127),Z2423,Z2423⟩,⟨Z3390,Z6755,Z3390,Z3390⟩⟩,⟨⟨Z779,(R (R (R Z4837 u63 63) u76 76) u127 127),(R (R (R Z7693 u28 28) u44 44) u88 88),Z779⟩,⟨Z1808,(R (R Z5480 u63 63) u127 127),Z1808,Z1808⟩,⟨Z2645,(R (R Z5856 u63 63) u127 127),Z2645,Z2645⟩,⟨Z3670,Z6848,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4026 u76 76),Z7224,(R u74 (R u65 Z63 65) 74)⟩,⟨Z1102,Z4982,Z1102,Z1102⟩,⟨(R u104 Z2058 104),(R (R Z5597 u63 63) u127 127),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6284,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4490,(R (R Z7440 u44 44) u88 88),(R u71 Z330 71)⟩,⟨Z1384,(R Z5214 u109 109),Z1384,Z1384⟩,⟨Z2239,(R Z5703 u117 117),Z2239,Z2239⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6548 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4724 u120 120),(R (R Z7578 u28 28) u88 88),(R (R Z649 u93 93) u109 109)⟩,⟨(R u65 Z1692 65),(R Z5299 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u104 Z2485 104),(R (R Z5782 u63 63) u127 127),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3458,Z6785,Z3458,Z3458⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4864 u76 76) u117 117),(R Z7740 u28 28),(R Z810 u76 76)⟩,⟨Z1847,(R (R Z5502 u63 63) u127 127),Z1847,Z1847⟩,⟨Z2664,Z5906,Z2664,Z2664⟩,⟨Z3738,Z6868,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4120 u63 63) u127 127),Z7262,Z159⟩,⟨(R u7 Z1148 7),Z5003,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),Z5620,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2948 57),Z6348,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4568,Z7466,(R u104 (R u71 Z369 71) 104)⟩,⟨Z1459,(R (R Z5231 u93 93) u117 117),Z1459,Z1459⟩,⟨(R Z2293 u76 76),(R (R Z5724 u63 63) u127 127),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u126 Z3303 126),Z6628,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u74 Z696 74),(R (R Z4748 u76 76) u120 120),Z7602,(R u74 Z696 74)⟩,⟨Z1734,(R (R Z5423 u93 93) u109 109),Z1734,Z1734⟩,⟨(R u121 Z2535 121),(R (R Z5810 u63 63) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3572,(R Z6808 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u20 Z880 20),(R (R Z4891 u76 76) u120 120),Z7780,(R u20 Z880 20)⟩,⟨Z1864,(R (R Z5518 u93 93) u120 120),Z1864,Z1864⟩,⟨Z2680,(R Z6016 u44 44),Z2680,Z2680⟩,⟨Z3782,Z6920,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4320,Z7320,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1197,Z5022,Z1197,Z1197⟩,⟨(R (R Z2162 u10 10) u44 44),(R Z5650 u120 120),(R (R Z2162 u10 10) u44 44),(R (R Z2162 u10 10) u44 44)⟩,⟨(R u57 Z3020 57),Z6424,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u74 Z484 74),(R (R Z4636 u109 109) u117 117),(R Z7499 u82 82),(R u74 Z484 74)⟩,⟨Z1574,(R Z5254 u117 117),Z1574,Z1574⟩,⟨(R u62 Z2360 62),Z5741,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3341,Z6714,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4813 u76 76) u93 93),(R Z7637 u88 88),(R u71 Z740 71)⟩,⟨Z1760,(R (R Z5453 u63 63) u127 127),Z1760,Z1760⟩,⟨(R Z2607 u122 122),(R (R (R Z5831 u63 63) u109 109) u127 127),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3618,Z6828,Z3618,Z3618⟩⟩,⟨⟨(R u20 Z977 20),Z4930,(R Z7829 u44 44),(R u20 Z977 20)⟩,⟨Z1924,(R (R Z5547 u93 93) u117 117),Z1924,Z1924⟩,⟨(R (R Z2718 u84 84) u120 120),Z6080,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3830,(R (R Z6982 u28 28) u88 88),Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32626 ok32626)
