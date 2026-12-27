import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s32913 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408241) (lf 891820491110137924) (lf 57349)) (node (lf 55528357437477) (lf 7896071240443822080028) (lf 55528357437477) (lf 55528357437477)) (node (lf 12175256455500754599946) (lf 1117012562409111610) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584211023) (lf 828753600296828940) (lf 7584211023) (lf 7584211023))) (node (node (lf 13490069641) (lf 1116978477548142603) (lf 13490069641) (lf 13490069641)) (node (lf 1433647) (lf 136347495383080) (lf 1433647) (lf 1433647)) (node (lf 51132995510293) (lf 9150548940839411433544) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986798679) (lf 1071957876451164182) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812111379) (lf 12886040640) (lf 1812111379) (lf 1812111379)) (node (lf 1396180759362191382) (lf 8265006130714777223212) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 999920078253801626) (lf 9150611998930776129622) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293453) (lf 108863999754272) (lf 3293453) (lf 3293453))) (node (node (lf 120407194820755) (lf 1080987063388209163) (lf 120407194820755) (lf 120407194820755)) (node (lf 15235375299) (lf 125356540198966) (lf 15235375299) (lf 15235375299)) (node (lf 1876195) (lf 7674593206973476683784) (lf 1876195) (lf 1876195)) (node (lf 3522875) (lf 8191246172719034187814) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597573) (lf 3219847) (lf 891820484265033796) (lf 1597573)) (node (lf 56628540137507) (lf 117658213859356) (lf 56628540137507) (lf 56628540137507)) (node (lf 14966989007) (lf 116561118134336) (lf 14966989007) (lf 14966989007)) (node (lf 1657386792527724592) (lf 127552744783884) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 95118293049477) (lf 136347495235595) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040583343) (lf 16107044904) (lf 16040583343) (lf 16040583343)) (node (lf 65426915254343) (lf 131955623329876) (lf 65426915254343) (lf 65426915254343)) (node (lf 140754200477880) (lf 104463939665946) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 46731190509573) (lf 14630469639) (lf 46731190509573) (lf 46731190509573)) (node (lf 16711622839) (lf 7896161321232462676012) (lf 16711622839) (lf 16711622839)) (node (lf 1008927827197329564) (lf 1080987063388258400) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3277079) (lf 999913472794427424) (lf 3277079) (lf 3277079))) (node (node (lf 85837127663781805736280076) (lf 85765799608348) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 954873085387358340) (lf 8412697182392592056374) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 128108474179749) (lf 127555697967112) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342663) (lf 127555698294832) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483134469) (lf 117656804573195) (lf 1071984267951456326) (lf 2483134469)) (node (lf 1333091880732491784) (lf 9150548916650155622428) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 123709085573321) (lf 9150548936441364922432) (lf 123709085573321) (lf 123709085573321)) (node (lf 9445818464107210014928) (lf 855774099086278676) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1433745) (lf 864791188308672523) (lf 1433745) (lf 1433745)) (node (lf 106114751766673) (lf 1117012562409111592) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108007568553853078) (lf 15301656676) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 25636487262) (lf 8191147086930162090010) (lf 25636487262) (lf 25636487262))) (node (node (lf 10537312389) (lf 16644137080) (lf 10537312389) (lf 10537312389)) (node (lf 106115691372719) (lf 8855464070661142249516) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025162911) (lf 5682227753418909384712) (lf 123710025162911) (lf 123710025162911)) (node (lf 3277089) (lf 792723700276658212) (lf 3277089) (lf 3277089))) (node (node (lf 6375596055) (lf 7895981168451274506268) (lf 6375596055) (lf 6375596055)) (node (lf 963880284776317062) (lf 981890277923356730) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1117024664621449416) (lf 1044943974328483848) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3178841) (lf 1071953475720118320) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1105927) (lf 954848888546885643) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651620) (lf 1026915279751708712) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5704933443) (lf 119860189937736) (lf 5704933443) (lf 5704933443)) (node (lf 2023603) (lf 891794095985967124) (lf 2023603) (lf 2023603))) (node (node (lf 5435957261) (lf 1080963975456096310) (lf 5435957261) (lf 5435957261)) (node (lf 12282388643) (lf 9150404810258172526636) (lf 12282388643) (lf 12282388643)) (node (lf 52232909905947) (lf 8412724220483030745172) (lf 52232909905947) (lf 52232909905947)) (node (lf 3318163) (lf 8781650062872800903194) (lf 3318163) (lf 3318163))) (node (node (lf 12416376981) (lf 1026938369496236043) (lf 12416376981) (lf 12416376981)) (node (lf 1153027620231119024) (lf 8412580088802280210486) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 53332287299617) (lf 792708304429383688) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391789) (lf 1044931881713664038) (lf 3391789) (lf 3391789))) (node (node (lf 10625756967207516225552) (lf 8855256896282189807644) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 110514274869385) (lf 15033172026) (lf 110514274869385) (lf 110514274869385)) (node (lf 129757540335786) (lf 693631310576697356) (lf 129757540335786) (lf 129757540335786)) (node (lf 3375461) (lf 108863999901766) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548869) (lf 3359091) (lf 127556503715908) (lf 548869)) (node (lf 125905692565667) (lf 864776897207730204) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436465227) (lf 125351171489850) (lf 5436465227) (lf 5436465227)) (node (lf 13503521126143398363182) (lf 855777397084340236) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 221195) (lf 1105960) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 1026926274868150312) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726248130400518164) (lf 8855419050058031251528) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16712130743) (lf 999903580947988502) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659219) (lf 1008911876090232843) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322647) (lf 109962706092076) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510321755) (lf 1008926170144309338) (lf 6510321755) (lf 6510321755)) (node (lf 3244303) (lf 130854232637472) (lf 3244303) (lf 3244303))) (node (node (lf 981870491076804746) (lf 125353654534244) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 55531042054213) (lf 8043735279319965663286) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859747) (lf 828759097586614280) (lf 1859747) (lf 1859747)) (node (lf 3440961) (lf 104465954062378) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335435) (lf 3441021) (lf 1044949475913236548) (lf 1335435)) (node (lf 100617059360931) (lf 10469818396) (lf 100617059360931) (lf 100617059360931)) (node (lf 16040714443) (lf 125357211287616) (lf 16040714443) (lf 16040714443)) (node (lf 132507192074449) (lf 855766402504769556) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 774704907479523466) (lf 94561892663307) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 62126769446959) (lf 1008922871206674472) (lf 62126769446959) (lf 62126769446959)) (node (lf 103367511432038939215151174) (lf 14362132566) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958525) (lf 1071941381091754010) (lf 958525) (lf 958525))) (node (node (lf 1243039678521843716) (lf 15033171979) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 16711688377) (lf 9150539918246993887276) (lf 16711688377) (lf 16711688377)) (node (lf 6510338139) (lf 1117018059967348836) (lf 6510338139) (lf 6510338139)) (node (lf 3195163) (lf 130849266401312) (lf 3195163) (lf 3195163))) (node (node (lf 121506572181645) (lf 963856087935942684) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026937276696404100) (lf 1008906378935009334) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1044961022799544484) (lf 104462732165128) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3178833) (lf 1071961176730878000) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630814725) (lf 85770966990876) (lf 1071971067906162768) (lf 4630814725)) (node (lf 10994466657705893576714) (lf 8412724189696705167388) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 123709085524113) (lf 9150566950839874437184) (lf 123709085524113) (lf 123709085524113)) (node (lf 9445818464106941382832) (lf 7674593213570546450452) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1695883) (lf 12214255627) (lf 1695883) (lf 1695883)) (node (lf 864788446912544912) (lf 125351171489832) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882133) (lf 16643981414) (lf 66526426882133) (lf 66526426882133)) (node (lf 17248952545) (lf 936849887898239002) (lf 17248952545) (lf 17248952545))) (node (node (lf 1237015) (lf 981901276328181844) (lf 1237015) (lf 1237015)) (node (lf 105565935550622) (lf 9150666019036560490540) (lf 105565935550622) (lf 105565935550622)) (node (lf 8265145767599913156766) (lf 666607513789169672) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3162407) (lf 882809991575666724) (lf 3162407) (lf 3162407))) (node (node (lf 12819095703) (lf 774704904660156444) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453701) (lf 1116998268757737530) (lf 44535120453701) (lf 44535120453701)) (node (lf 136355549880520) (lf 999873890375893000) (lf 136355549880520) (lf 136355549880520)) (node (lf 3359067) (lf 114361961480272) (lf 3359067) (lf 3359067)))) (node (node (node (lf 581639) (lf 981870486713761803) (lf 581639) (lf 581639)) (node (lf 90673421238059478307602444) (lf 12214255656) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14295916739) (lf 131954818023496) (lf 14295916739) (lf 14295916739)) (node (lf 135255098540210) (lf 855768601662275606) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 3288604689) (lf 109960223064122) (lf 3288604689) (lf 3288604689)) (node (lf 12013838485) (lf 954857684640153644) (lf 12013838485) (lf 12013838485)) (node (lf 12765570287955624935450) (lf 8855464092651374805076) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3547567) (lf 792724797103849504) (lf 3547567) (lf 3547567))) (node (node (lf 10067542152) (lf 1117010364392734806) (lf 10067542152) (lf 10067542152)) (node (lf 1597507) (lf 109963377180726) (lf 1597507) (lf 1597507)) (node (lf 12986944728738332016672) (lf 936823494652723208) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3178801) (lf 909828290939273254) (lf 3178801) (lf 3178801))) (node (node (lf 2886000675) (lf 10469457948) (lf 2886000675) (lf 2886000675)) (node (lf 128107132035269) (lf 16643981370) (lf 128107132035269) (lf 128107132035269)) (node (lf 7584194605) (lf 828747003226963980) (lf 7584194605) (lf 7584194605)) (node (lf 3506533) (lf 999910180299456586) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 286739) (lf 3375481) (lf 127556637933638) (lf 286739)) (node (lf 125905692565637) (lf 7822320292945868685340) (lf 125905692565637) (lf 125905692565637)) (node (lf 5302214727) (lf 109964048269376) (lf 5302214727) (lf 5302214727)) (node (lf 1974385) (lf 127555697999884) (lf 1974385) (lf 1974385))) (node (node (lf 1269899) (lf 119852807553035) (lf 1269899) (lf 1269899)) (node (lf 11879702695) (lf 1008916274136809512) (lf 11879702695) (lf 11879702695)) (node (lf 120960574963860) (lf 9150593976835685220424) (lf 120960574963860) (lf 120960574963860)) (node (lf 1693419988264583256) (lf 891795195497594902) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10403111059) (lf 1008916274136809479) (lf 10403111059) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 116559775957036) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321693) (lf 8855464095949909688410) (lf 6510321693) (lf 6510321693)) (node (lf 3178773) (lf 114361960628256) (lf 3178773) (lf 3178773))) (node (node (lf 18143888236557) (lf 131950724382822) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111478853827) (lf 9150539923744552026166) (lf 117111478853827) (lf 117111478853827)) (node (lf 13134604257418382426148) (lf 792708307113869320) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3547567) (lf 104465013866538) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 3359103) (lf 8781560015069509140550) (lf 1597603)) (node (lf 100067236438150) (lf 8265096193911231774748) (lf 100067236438150) (lf 100067236438150)) (node (lf 1712209) (lf 7896161332227578953792) (lf 1712209) (lf 1712209)) (node (lf 132507191877809) (lf 855768601528057876) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 385041) (lf 11543085067) (lf 385041) (lf 385041)) (node (lf 35737416572945) (lf 981902372551442472) (lf 35737416572945) (lf 35737416572945)) (node (lf 135804653068487) (lf 125358956118106) (lf 135804653068487) (lf 135804653068487)) (node (lf 1711431637323710524) (lf 7305676349792728727578) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 117108525670547) (lf 15301959780) (lf 117108525670547) (lf 117108525670547)) (node (lf 11584825526706189451290) (lf 8265123224305089069100) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6376087639) (lf 693631316280950796) (lf 6376087639) (lf 6376087639)) (node (lf 3375389) (lf 828753601907441700) (lf 3375389) (lf 3375389))) (node (node (lf 990878240020267148) (lf 85768752398364) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98530627489893313900199942) (lf 9150611981338590085174) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 56631493189671) (lf 7305793433487435923464) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342673) (lf 8191246178216592326704) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221568645) (lf 819740897712504843) (lf 13221568645) (lf 13221568645)) (node (lf 783720904639398026) (lf 1026906483793362972) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1008921229322158224) (lf 1026926275002662976) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 974931) (lf 127555698065428) (lf 974931) (lf 974931))) (node (node (lf 1433759) (lf 981884780365135883) (lf 1433759) (lf 1433759)) (node (lf 1080969475564880016) (lf 7084369473998944649260) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 53332287332425) (lf 8412679184486756958292) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162371) (lf 999903581216423962) (lf 3162371) (lf 3162371))) (node (node (lf 10671546515) (lf 1026937272601968724) (lf 10671546515) (lf 10671546515)) (node (lf 1581121) (lf 981884780365168694) (lf 1581121) (lf 1581121)) (node (lf 1004422578034032798) (lf 666607517547266056) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3424553) (lf 7674737337554715590692) (lf 3424553) (lf 3424553))) (node (node (lf 53328528793629) (lf 7084369465202851627036) (lf 53328528793629) (lf 53328528793629)) (node (lf 44535120453641) (lf 981894675969933370) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906463915) (lf 6051198665889813790732) (lf 15906463915) (lf 15906463915)) (node (lf 3211615) (lf 130854635896942) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1630343) (lf 1026906483658555403) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 100062403674152) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 8265096218100487585864) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 6494001593950499291158) (lf 2023543) (lf 2023543))) (node (node (lf 11879456909) (lf 125351036928011) (lf 11879456909) (lf 11879456909)) (node (lf 101167016476820) (lf 1026915279751823404) (lf 101167016476820) (lf 101167016476820)) (node (lf 121510733439179) (lf 8412697199984778100822) (lf 121510733439179) (lf 121510733439179)) (node (lf 3227913) (lf 91265370996768) (lf 3227913) (lf 3227913))) (node (node (lf 12349243528) (lf 1026940568519524363) (lf 12349243528) (lf 12349243528)) (node (lf 13356277955) (lf 8265042165009354391606) (lf 13356277955) (lf 13356277955)) (node (lf 1153045214564942032) (lf 7305649318299359805448) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3408183) (lf 127555698212902) (lf 3408183) (lf 3408183))) (node (node (lf 15235063971) (lf 1008892084880883740) (lf 15235063971) (lf 15235063971)) (node (lf 1044949476249747652) (lf 116555078336570) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1941733) (lf 8191048000041778364428) (lf 1941733) (lf 1941733)) (node (lf 3457383) (lf 127557308973136) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1106053) (lf 3473785) (lf 122058542137432) (lf 1106053)) (node (lf 30239321546787) (lf 8412616103305648078876) (lf 30239321546787) (lf 30239321546787)) (node (lf 7449731143) (lf 8265042170506912530496) (lf 7449731143) (lf 7449731143)) (node (lf 62129722499121) (lf 999903580276899852) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 80999653353768227677749252) (lf 125353654517800) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 14630469672) (lf 12819226795) (lf 12819226795)) (node (lf 1761367) (lf 119860995244116) (lf 1761367) (lf 1761367)) (node (lf 141303956300009) (lf 747682203089240090) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14161240211) (lf 1117002667811340360) (lf 14161240211) (lf 14161240211)) (node (lf 1515703) (lf 125355869110316) (lf 1515703) (lf 1515703)) (node (lf 14832853149) (lf 9150666044325327929434) (lf 14832853149) (lf 14832853149)) (node (lf 3326229) (lf 936856480001851424) (lf 3326229) (lf 3326229))) (node (node (lf 18143888187405) (lf 1117024657037197323) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111478853765) (lf 963870382661222454) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108474425509) (lf 891813890416492552) (lf 128108474425509) (lf 128108474425509)) (node (lf 3211591) (lf 104465954111536) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409359877) (lf 3473791) (lf 999907975236354118) (lf 1409359877)) (node (lf 26940786663433) (lf 9150539909450900865052) (lf 26940786663433) (lf 26940786663433)) (node (lf 12396644407632502259728) (lf 9150539929242110165056) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 141303419314385) (lf 747678904554356756) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 81605370723245044590002182) (lf 1008900880973791243) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91882494649641645491191824) (lf 1008926169741606952) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1108007568553951430) (lf 125359358771296) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17181802716) (lf 1044928582373425178) (lf 17181802716) (lf 17181802716))) (node (node (lf 14295474325) (lf 16107233392) (lf 14295474325) (lf 14295474325)) (node (lf 4094124061) (lf 8412724198492798189612) (lf 4094124061) (lf 4094124061)) (node (lf 123710025195735) (lf 12752191605) (lf 123710025195735) (lf 123710025195735)) (node (lf 3522845) (lf 1044926384021225508) (lf 3522845) (lf 3522845))) (node (node (lf 2214846487) (lf 7084324429206577840156) (lf 2214846487) (lf 2214846487)) (node (lf 118210990497987) (lf 900825483422728250) (lf 118210990497987) (lf 118210990497987)) (node (lf 136905372803301) (lf 1044942874816839688) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473749) (lf 8191291214212866113584) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11074183301) (lf 864776899690758172) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416811) (lf 864785690750451752) (lf 59926672416811) (lf 59926672416811)) (node (lf 1080987069898621072) (lf 1116998268758048832) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 679987) (lf 999903580813770772) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 1026920777309929483) (lf 1187857) (lf 1187857)) (node (lf 3691405331) (lf 8264961094718503436332) (lf 3691405331) (lf 3691405331)) (node (lf 12691792317210438565960) (lf 8265123246295321624660) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3227907) (lf 8781541976481743814682) (lf 3227907) (lf 3227907))) (node (node (lf 14429905047) (lf 981902375839809622) (lf 14429905047) (lf 14429905047)) (node (lf 1441187618913386528) (lf 105565330604086) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 53332690018385) (lf 693629111553441800) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244331) (lf 828759099599880230) (lf 3244331) (lf 3244331))) (node (node (lf 53330676293649) (lf 7896026204447548293148) (lf 53330676293649) (lf 53330676293649)) (node (lf 48933166948361) (lf 1117002666804314170) (lf 48933166948361) (lf 48933166948361)) (node (lf 15235375275) (lf 7305577262904345001996) (lf 15235375275) (lf 15235375275)) (node (lf 3408225) (lf 107764488273988) (lf 3408225) (lf 3408225)))) (node (node (node (lf 79791760605864921497911300) (lf 1080949681536499740) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062946280693907620) (lf 119852807700520) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1744981) (lf 8043744296414825070664) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 104465953898518) (lf 8121147447) (lf 8121147447))) (node (node (lf 14027202705) (lf 900825483422728203) (lf 14027202705) (lf 14027202705)) (node (lf 1396146124410372118) (lf 7379562415175108132908) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 122610245001371) (lf 1008923971121053782) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178765) (lf 96762929217568) (lf 3178765) (lf 3178765))) (node (node (lf 85231410240267290920763402) (lf 1026943867054456839) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13624729795) (lf 116560447045686) (lf 13624729795) (lf 13624729795)) (node (lf 140752589668560) (lf 6494001586253917896712) (lf 140752589668560) (lf 140752589668560)) (node (lf 3391803) (lf 127556100866086) (lf 3391803) (lf 3391803))) (node (node (lf 12013887651) (lf 1116978477548388380) (lf 12013887651) (lf 12013887651)) (node (lf 1044949476249747592) (lf 1117010363385823290) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906676909) (lf 101164465258508) (lf 15906676909) (lf 15906676909)) (node (lf 3285391) (lf 130854232637528) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 90117) (lf 3441009) (lf 936856487383924804) (lf 90117)) (node (lf 88255274378863047984037892) (lf 8043645193033766928412) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14698537163) (lf 1026943867054456890) (lf 14698537163) (lf 14698537163)) (node (lf 7584210991) (lf 7231871351402665394188) (lf 7584210991) (lf 7584210991))) (node (node (lf 900799099506311300) (lf 1116978478823964700) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719403) (lf 12885426216) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726248130400632900) (lf 8265123239698251857992) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986798647) (lf 891817189890899990) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812127763) (lf 963875882433953856) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669463) (lf 8412580083304722071596) (lf 135802102669463) (lf 135802102669463)) (node (lf 990912328639266970) (lf 1117010363385954390) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326221) (lf 114361557975072) (lf 3326221) (lf 3326221))) (node (node (lf 711654513434574986) (lf 1117015861950873696) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 8338874188302428700867) (lf 12214648886) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789635) (lf 747672310840082440) (lf 15369789635) (lf 15369789635)) (node (lf 3350935) (lf 936839987864404006) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335431) (lf 3375485) (lf 8191246189211708604484) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 119857237147676) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040730831) (lf 117660629778496) (lf 16040730831) (lf 16040730831)) (node (lf 132507192107241) (lf 1071933684510818316) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6346382602072256233604) (lf 136348770959400) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450033) (lf 16643981352) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 136353669906516) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905708339384) (lf 891797393312579610) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1243008891726479364) (lf 14630469643) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1581241) (lf 8265096202707324796972) (lf 1581241) (lf 1581241)) (node (lf 1826911) (lf 1117015860944093280) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 127557308121120) (lf 3293463) (lf 3293463))) (node (node (lf 85837127663780156267462668) (lf 864776894657396764) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1026930679425286276) (lf 8855419040162426601526) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 130307497435301) (lf 882809989696618504) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162443) (lf 104465416519728) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630618117) (lf 123154362793995) (lf 8191291228506517274698) (lf 4630618117)) (node (lf 1400875) (lf 8412697168098940895260) (lf 1400875) (lf 1400875)) (node (lf 132505178595529) (lf 8412697187890150195264) (lf 132505178595529) (lf 132505178595529)) (node (lf 9445818464107210014896) (lf 7674584206371291693076) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1695889) (lf 864791193341919286) (lf 1695889) (lf 1695889)) (node (lf 132504104607917) (lf 1026943867054456872) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076798001593970114710) (lf 131956697071716) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018097) (lf 104465953931290) (lf 17249018097) (lf 17249018097))) (node (node (lf 117108525670533) (lf 963886877550231636) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115691372703) (lf 9150611975841031946284) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610245099727) (lf 630578716770140168) (lf 122610245099727) (lf 122610245099727)) (node (lf 3326241) (lf 1044931881579446308) (lf 3326241) (lf 3326241))) (node (node (lf 10671579287) (lf 8043555121041219354652) (lf 10671579287) (lf 10671579287)) (node (lf 963883583378350214) (lf 1008911876090232890) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 136355549880548) (lf 936823495189987336) (lf 136355549880548) (lf 136355549880548)) (node (lf 3227993) (lf 107764891713604) (lf 3227993) (lf 3227993)))) (node (node (node (lf 73735) (lf 954848892238331932) (lf 73735) (lf 73735)) (node (lf 90673421184014633310388236) (lf 94564845453352) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6107619411) (lf 123158724870216) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 936830092259754004) (lf 1859795) (lf 1859795))) (node (node (lf 2214731785) (lf 1116992772206690358) (lf 2214731785) (lf 2214731785)) (node (lf 12282388627) (lf 864785690750566444) (lf 12282388627) (lf 12282388627)) (node (lf 52232909840411) (lf 8855446078252865290324) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 747687700647411744) (lf 3449251) (lf 3449251))) (node (node (lf 12416376969) (lf 1026938372113596502) (lf 12416376969) (lf 12416376969)) (node (lf 140750441922744) (lf 864791190858891318) (lf 140750441922744) (lf 140750441922744)) (node (lf 12986944728738600517712) (lf 101164196823048) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457325) (lf 104465954029606) (lf 3457325) (lf 3457325))) (node (node (lf 10625756967207516209168) (lf 9150404801462079504412) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 128107132035271) (lf 15301640250) (lf 128107132035271) (lf 128107132035271)) (node (lf 130857051963562) (lf 6051225687487578062860) (lf 130857051963562) (lf 130857051963562)) (node (lf 3391845) (lf 999907981276201030) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286727) (lf 3391859) (lf 936857586895552582) (lf 286727)) (node (lf 15369281699) (lf 8855301932278463594524) (lf 15369281699) (lf 15369281699)) (node (lf 5436465223) (lf 1080989262411497530) (lf 5436465223) (lf 5436465223)) (node (lf 16175194319) (lf 104465953816588) (lf 16175194319) (lf 16175194319))) (node (node (lf 352267) (lf 327691) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 105559961894952) (lf 7449468971) (lf 7449468971)) (node (lf 117112149942421) (lf 9150566955237920948296) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577650871) (lf 127556100734998) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403094675) (lf 1080969471201902603) (lf 10403094675) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 7822320301741961707564) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869909) (lf 8855446081551400173658) (lf 6241869909) (lf 6241869909)) (node (lf 3260687) (lf 107764890763296) (lf 3260687) (lf 3260687))) (node (node (lf 981871590588432522) (lf 1080989262411497483) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55531042021381) (lf 8265096208204882935862) (lf 55531042021381) (lf 55531042021381)) (node (lf 1876069) (lf 855780695350837256) (lf 1876069) (lf 1876069)) (node (lf 3473729) (lf 936849888971980842) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597579) (lf 3473789) (lf 999906875724726340) (lf 1597579)) (node (lf 819750800901554310) (lf 131951865233436) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966972615) (lf 12885737536) (lf 14966972615) (lf 14966972615)) (node (lf 132507192074417) (lf 6051225691885624573972) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 774704907278172292) (lf 864785690750451723) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737416605737) (lf 1026937269984591912) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511432038939215151126) (lf 131955757547606) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 893021) (lf 828753601236353050) (lf 893021) (lf 893021))) (node (node (lf 1220755) (lf 15033524320) (lf 1220755) (lf 1220755)) (node (lf 1414163272303001642) (lf 8265105209906579554348) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 6510338135) (lf 9150666049822886068324) (lf 6510338135) (lf 6510338135)) (node (lf 3244315) (lf 127558247759904) (lf 3244315) (lf 3244315))) (node (node (lf 86321998758028) (lf 981870486713860124) (lf 86321998758028) (lf 86321998758028)) (node (lf 1630279) (lf 8855446061760190873654) (lf 1630279) (lf 1630279)) (node (lf 1062975421309026468) (lf 999903580008464392) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3211601) (lf 882802289893998640) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9463472261) (lf 85764591550475) (lf 1044957173300052048) (lf 9463472261)) (node (lf 11745468587) (lf 1008892085283848220) (lf 11745468587) (lf 11745468587)) (node (lf 132505178546321) (lf 8412724209487914467392) (lf 132505178546321) (lf 132505178546321)) (node (lf 9445818463007429755056) (lf 104465953882132) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1302663) (lf 12214951990) (lf 1302663) (lf 1302663)) (node (lf 1080969475564880044) (lf 1080989262411497512) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 53332287348809) (lf 136355548954736) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248952513) (lf 127555698114586) (lf 17248952513) (lf 17248952513))) (node (node (lf 10256632915856606773254) (lf 1008922873824018516) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105565935485086) (lf 864791188308705334) (lf 105565935485086) (lf 105565935485086)) (node (lf 1008928926708973726) (lf 855765302187819016) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3211559) (lf 936853187104210980) (lf 3211559) (lf 3211559))) (node (node (lf 14966579351) (lf 8855211860285916020764) (lf 14966579351) (lf 14966579351)) (node (lf 48933166964805) (lf 13422362682) (lf 48933166964805) (lf 48933166964805)) (node (lf 1117024664621449416) (lf 127552476348424) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3391835) (lf 12752191576) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122439) (lf 981870490002604060) (lf 1122439) (lf 1122439)) (node (lf 97318390292645) (lf 981884780365135912) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916691) (lf 136352864600136) (lf 14295916691) (lf 14295916691)) (node (lf 991349) (lf 792716001010778134) (lf 991349) (lf 991349))) (node (node (lf 5436088337) (lf 475147) (lf 5436088337) (lf 5436088337)) (node (lf 12416491669) (lf 963864884029112364) (lf 12416491669) (lf 12416491669)) (node (lf 12765561280206010400794) (lf 9150611997831264501844) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3383707) (lf 101166210138144) (lf 3383707) (lf 3383707))) (node (node (lf 12349259924) (lf 1117010364661170262) (lf 12349259924) (lf 12349259924)) (node (lf 4765294659) (lf 7822320307239519846454) (lf 4765294659) (lf 4765294659)) (node (lf 12986944727638820388896) (lf 74772696530952) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3211569) (lf 936849888703545382) (lf 3211569) (lf 3211569))) (node (node (lf 11208532131) (lf 954848888547131420) (lf 11208532131) (lf 11208532131)) (node (lf 114912455598217) (lf 963886874261880890) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693613) (lf 855768600991186956) (lf 7315693613) (lf 7315693613)) (node (lf 3539301) (lf 127556906319946) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548883) (lf 3408249) (lf 114361960693840) (lf 548883)) (node (lf 15369281669) (lf 7896107269240841109532) (lf 15369281669) (lf 15369281669)) (node (lf 6375989323) (lf 7822320312737077985344) (lf 6375989323) (lf 6375989323)) (node (lf 62129856946257) (lf 909831587729326092) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1400971) (lf 123154362794024) (lf 1400971) (lf 1400971)) (node (lf 12819243183) (lf 1117002666804314152) (lf 12819243183) (lf 12819243183)) (node (lf 117112082825364) (lf 9150611991234194735176) (lf 117112082825364) (lf 117112082825364)) (node (lf 206716307161204) (lf 936831191771381782) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12013723795) (lf 1008916276754251848) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 117659287601196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820701) (lf 9150612001129799385178) (lf 6241820701) (lf 6241820701)) (node (lf 3195157) (lf 12751405088) (lf 3195157) (lf 3195157))) (node (node (lf 51129505521691) (lf 136348502524006) (lf 51129505521691) (lf 51129505521691)) (node (lf 125907571876035) (lf 8043744286519220420662) (lf 125907571876035) (lf 125907571876035)) (node (lf 13134604253569890156580) (lf 1044931879700398088) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3195205) (lf 999903582290165802) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 936857580050448454) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 8412670146501176623132) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 53331750412361) (lf 8265096213702441074752) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057856721) (lf 7305604288900155785236) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 647185) (lf 11543863340) (lf 647185) (lf 647185)) (node (lf 62126769446953) (lf 1008923970718318632) (lf 62126769446953) (lf 62126769446953)) (node (lf 122609976533143) (lf 14630568026) (lf 122609976533143) (lf 122609976533143)) (node (lf 2105581) (lf 7674611231267590848538) (lf 2105581) (lf 2105581))) (node (node (lf 14295408787) (lf 1106022) (lf 14295408787) (lf 14295408787)) (node (lf 1414162721943142426) (lf 8412697176895033917484) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6376087631) (lf 936833392740794394) (lf 6376087631) (lf 6376087631)) (node (lf 3391773) (lf 855775199671664676) (lf 3391773) (lf 3391773))) (node (node (lf 120956816359564) (lf 1116978477548240924) (lf 120956816359564) (lf 120956816359564)) (node (lf 98531217785703672605851654) (lf 1080963973644075062) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808136231) (lf 7674728314962298044424) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375445) (lf 1044943977012838448) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10000375941) (lf 819740903416971292) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 9150611967044938924060) (lf 1417261) (lf 1417261)) (node (lf 1080978823360086160) (lf 8855464081656258527296) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 974899) (lf 882809990501924884) (lf 974899) (lf 974899))) (node (node (lf 1695903) (lf 1008906378532012043) (lf 1695903) (lf 1695903)) (node (lf 1080969475564863632) (lf 100067101294636) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 66526963769429) (lf 963886875335639124) (lf 66526963769429) (lf 66526963769429)) (node (lf 3187075) (lf 127556100767770) (lf 3187075) (lf 3187075))) (node (node (lf 14429642899) (lf 1117009264881107028) (lf 14429642899) (lf 14429642899)) (node (lf 175926223011888) (lf 1026920777309962294) (lf 175926223011888) (lf 175926223011888)) (node (lf 1843297) (lf 855766401699463176) (lf 1843297) (lf 1843297)) (node (lf 3457321) (lf 891802892078989348) (lf 3457321) (lf 3457321))) (node (node (lf 53330676293663) (lf 7379517370382741323804) (lf 53330676293663) (lf 53330676293663)) (node (lf 48933166964745) (lf 1008916274136809530) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040878283) (lf 6124985642184786214924) (lf 16040878283) (lf 16040878283)) (node (lf 3277151) (lf 891820490707484740) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1122313) (lf 1026906486276390940) (lf 1122313) (lf 1122313)) (node (lf 130304007577765) (lf 1116992771199516712) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569923) (lf 8412670170690432434248) (lf 14698569923) (lf 14698569923)) (node (lf 991351) (lf 828753600967917590) (lf 991351) (lf 991351))) (node (node (lf 14026940557) (lf 131948912001035) (lf 14026940557) (lf 14026940557)) (node (lf 11946721428) (lf 94564845568044) (lf 11946721428) (lf 11946721428)) (node (lf 121510733373595) (lf 981902373356781654) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260681) (lf 101166881308704) (lf 3260681) (lf 3260681))) (node (node (lf 1269787) (lf 1026940571136852058) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 8412616117599299239990) (lf 13624713411) (lf 13624713411)) (node (lf 123709958095056) (lf 7674584199774221926408) (lf 123709958095056) (lf 123709958095056)) (node (lf 3424567) (lf 1071957877524906022) (lf 3424567) (lf 3424567))) (node (node (lf 11476983971) (lf 1026906483658801180) (lf 11476983971) (lf 11476983971)) (node (lf 936859236700815496) (lf 1117009263874179130) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1941677) (lf 1044919785340747788) (lf 1941677) (lf 1941677)) (node (lf 3195245) (lf 1071971072872398928) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 15570813016) (lf 1138821)) (node (lf 30239724216359) (lf 8855337961075482624028) (lf 30239724216359) (lf 30239724216359)) (node (lf 7449862223) (lf 8412616123096857378880) (lf 7449862223) (lf 7449862223)) (node (lf 1657386792662171728) (lf 127556100653068) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 9887580933094851559428) (lf 131950455947304) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16040452267) (lf 15033172008) (lf 16040452267) (lf 16040452267)) (node (lf 48934106587207) (lf 123159530176596) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956185273) (lf 765696601867157530) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7748434236364146507923) (lf 14228185172) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 11543560236) (lf 16711622839) (lf 16711622839)) (node (lf 15101305045) (lf 1026943867188707424) (lf 15101305045) (lf 15101305045)) (node (lf 3162391) (lf 127556502716448) (lf 3162391) (lf 3162391))) (node (node (lf 51129505521677) (lf 1117024658312331376) (lf 51129505521677) (lf 51129505521677)) (node (lf 125907571875973) (lf 8855401025763917086774) (lf 125907571875973) (lf 125907571875973)) (node (lf 125909316706469) (lf 936849886690279432) (lf 125909316706469) (lf 125909316706469)) (node (lf 3227975) (lf 936849889374634032) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483101701) (lf 3506559) (lf 127556637098054) (lf 2483101701)) (node (lf 26940786647049) (lf 8265105201110486532124) (lf 26940786647049) (lf 26940786647049)) (node (lf 12396716465226540187664) (lf 8043744292016778559552) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 141303419314353) (lf 101165002129428) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1187979) (lf 1026915279751708683) (lf 1187979) (lf 1187979)) (node (lf 106114751783085) (lf 1026940568519524392) (lf 106114751783085) (lf 106114751783085)) (node (lf 999917328870719638) (lf 15033221216) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 210014640652382) (lf 8781415875692177211418) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1220741) (lf 16107044875) (lf 1220741) (lf 1220741)) (node (lf 4362575917) (lf 1008900881376870444) (lf 4362575917) (lf 4362575917)) (node (lf 123710025195727) (lf 111063426048074) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178785) (lf 828759099465662500) (lf 3178785) (lf 3178785))) (node (node (lf 6375612447) (lf 7379472334386467536924) (lf 6375612447) (lf 6375612447)) (node (lf 118211393167559) (lf 12885426234) (lf 118211393167559) (lf 118211393167559)) (node (lf 132506789388489) (lf 7674737322161552801800) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490133) (lf 1044949474571059248) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221666949) (lf 10470088732) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 11543085096) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 9150666030031676768320) (lf 1728595) (lf 1728595)) (node (lf 13651122103079349665842) (lf 127556100718612) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1140957193) (lf 1026920779927552054) (lf 1140957193) (lf 1140957193)) (node (lf 1499315) (lf 8412535047308448284716) (lf 1499315) (lf 1499315)) (node (lf 12691900403601495457864) (lf 8412697198885266473044) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3252619) (lf 936833390794637338) (lf 3252619) (lf 3252619))) (node (node (lf 118209782145171) (lf 1008923973335646294) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115691389105) (lf 7896071254737473241142) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690018337) (lf 828747002958528520) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260715) (lf 855780697364103206) (lf 3260715) (lf 3260715))) (node (node (lf 10625612834976808796176) (lf 8043600157037493141532) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48933703852041) (lf 14227767354) (lf 48933703852041) (lf 48933703852041)) (node (lf 130857723248842) (lf 675616912067182604) (lf 130857723248842) (lf 130857723248842)) (node (lf 3440993) (lf 999906881764573252) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9740205152083120300038) (lf 1080949679992307723) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1062946280693907596) (lf 123151745237032) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 51133264076869) (lf 8265105225299742343240) (lf 51133264076869) (lf 51133264076869)) (node (lf 974951) (lf 891813891356016662) (lf 974951) (lf 974951))) (node (node (lf 936845489248239752) (lf 12885426183) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1396180759362289702) (lf 105564659515436) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 120410684874907) (lf 8855446079352376918102) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195149) (lf 999895880608120864) (lf 3195149) (lf 3195149))) (node (node (lf 85232590831888008332066826) (lf 1026943867054456843) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161600707) (lf 117659958689846) (lf 14161600707) (lf 14161600707)) (node (lf 140752589652176) (lf 828753600028393480) (lf 140752589652176) (lf 140752589652176)) (node (lf 3440955) (lf 882796792335859750) (lf 3440955) (lf 3440955))) (node (node (lf 15235113123) (lf 7379562406379015110684) (lf 15235113123) (lf 15235113123)) (node (lf 1044949476249731208) (lf 1026940568519524410) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1957999) (lf 104463000141836) (lf 1957999) (lf 1957999)) (node (lf 3309935) (lf 127558248497246) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 107764890927172) (lf 155653)) (node (lf 10773348923200854310916) (lf 8265006121918684200988) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14698504387) (lf 1080987063388209210) (lf 14698504387) (lf 14698504387)) (node (lf 7449927759) (lf 8191102043237306908684) (lf 7449927759) (lf 7449927759))) (node (node (lf 1138699) (lf 3892641803) (lf 1138699) (lf 1138699)) (node (lf 3288719399) (lf 981890277923356712) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726248130400632852) (lf 8412697192288196706376) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986667575) (lf 936853186164686870) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422740499) (lf 963875879145439243) (lf 3422740499) (lf 3422740499)) (node (lf 105015642841239) (lf 864785693300752428) (lf 105015642841239) (lf 105015642841239)) (node (lf 999919527894007962) (lf 9150666042126304673878) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162383) (lf 122058139484192) (lf 3162383) (lf 3162383))) (node (node (lf 8043492070650799079562) (lf 1117015860944044043) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1613893) (lf 131953610063926) (lf 1613893) (lf 1613893)) (node (lf 15369789603) (lf 1044926382142177288) (lf 15369789603) (lf 15369789603)) (node (lf 3375425) (lf 999890383050309670) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597575) (lf 3391869) (lf 1044943978355015748) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 123155772080156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893198023) (lf 119859653066816) (lf 13893198023) (lf 13893198023)) (node (lf 132507192107185) (lf 1044957168736649228) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 702640716170477700) (lf 819749693805658119) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35737416622121) (lf 963886874261880872) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232641470487) (lf 123159664394326) (lf 52232641470487) (lf 52232641470487)) (node (lf 140754200363192) (lf 936833390257373210) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 10182981046450943836164) (lf 15033171975) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711688377) (lf 954857685848326188) (lf 16711688377) (lf 16711688377)) (node (lf 53332690034775) (lf 9150666047623862812768) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326231) (lf 1071971067906097184) (lf 3326231) (lf 3326231))) (node (node (lf 86322065875085) (lf 10469310492) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670170696942895236) (lf 9150566945342316298294) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1062977070778040516) (lf 891817188951375880) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3195211) (lf 999903582692818992) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483200005) (lf 131950455947275) (lf 999913472794493008) (lf 2483200005)) (node (lf 32438747504683) (lf 981870487519576092) (lf 32438747504683) (lf 32438747504683)) (node (lf 132506252353743) (lf 981890278728876096) (lf 132506252353743) (lf 132506252353743)) (node (lf 8892402629997261095088) (lf 828753600833699860) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1302667) (lf 900819990092513334) (lf 1302667) (lf 1302667)) (node (lf 132503030833297) (lf 123152148201512) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287348821) (lf 136354743648356) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249018081) (lf 882806692369694746) (lf 17249018081) (lf 17249018081))) (node (node (lf 14295474325) (lf 963886877818667092) (lf 14295474325) (lf 14295474325)) (node (lf 864796144030826654) (lf 1080958476085936172) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610245099679) (lf 855760904141242376) (lf 122610245099679) (lf 122610245099679)) (node (lf 3178789) (lf 104465954013220) (lf 3178789) (lf 3178789))) (node (node (lf 12819095707) (lf 8264916049926136627228) (lf 12819095707) (lf 12819095707)) (node (lf 963883583311200390) (lf 1026926274868150330) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131957033566408) (lf 8191291192222633558024) (lf 131957033566408) (lf 131957033566408)) (node (lf 3277145) (lf 108864403341382) (lf 3277145) (lf 3277145)))) (node (node (node (lf 188423) (lf 963856091224653852) (lf 188423) (lf 188423)) (node (lf 90673421238059478307651596) (lf 1116987273641295912) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430150867) (lf 125357748158536) (lf 14430150867) (lf 14430150867)) (node (lf 1859763) (lf 1044949472692011028) (lf 1859763) (lf 1859763))) (node (node (lf 3288473609) (lf 1116992772475125814) (lf 3288473609) (lf 3288473609)) (node (lf 12416606373) (lf 900814488306401324) (lf 12416606373) (lf 12416606373)) (node (lf 12765570287955625001034) (lf 9150593983432754987092) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3482023) (lf 792723697592205344) (lf 3482023) (lf 3482023))) (node (node (lf 12416360585) (lf 1080981567373705302) (lf 12416360585) (lf 12416360585)) (node (lf 140750441922736) (lf 8855301946572114755638) (lf 140750441922736) (lf 140750441922736)) (node (lf 12986944728738600517664) (lf 104462731706376) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3506477) (lf 882806693175001126) (lf 3506477) (lf 3506477))) (node (node (lf 2617548835) (lf 864776894657544220) (lf 2617548835) (lf 2617548835)) (node (lf 114912455614601) (lf 835642) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941613) (lf 6125012663782550487052) (lf 1941613) (lf 1941613)) (node (lf 3424613) (lf 127556637884486) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 155659) (lf 3424627) (lf 108864402554950) (lf 155659)) (node (lf 11611185285) (lf 9150449837458353291292) (lf 11611185285) (lf 11611185285)) (node (lf 6376005711) (lf 1117018059967332410) (lf 6376005711) (lf 6376005711)) (node (lf 16175194287) (lf 909828289194442764) (lf 16175194287) (lf 16175194287))) (node (node (lf 614411) (lf 116553870016523) (lf 614411) (lf 614411)) (node (lf 7449468967) (lf 1116998268757737512) (lf 7449468967) (lf 7449468967)) (node (lf 121510330671253) (lf 8412724213885960978504) (lf 121510330671253) (lf 121510330671253)) (node (lf 136356019486902) (lf 1071961174986047510) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 12013707411) (lf 1116998268757737483) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 8265042159511796252716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869853) (lf 9150593986731289870426) (lf 6241869853) (lf 6241869853)) (node (lf 3293455) (lf 108864402407456) (lf 3293455) (lf 3293455))) (node (node (lf 1286173) (lf 1117018059967332363) (lf 1286173) (lf 1286173)) (node (lf 11953868501719538221060) (lf 8412670160794827784246) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 59930162520133) (lf 7305703361494888349704) (lf 59930162520133) (lf 59930162520133)) (node (lf 3506497) (lf 127555698245674) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335443) (lf 3506557) (lf 127556502880324) (lf 1335443)) (node (lf 95668720124038) (lf 136349911810076) (lf 95668720124038) (lf 95668720124038)) (node (lf 16040714439) (lf 131954281152576) (lf 16040714439) (lf 16040714439)) (node (lf 141303419363537) (lf 6125012668180596998164) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 139275) (lf 900814492534374444) (lf 139275) (lf 139275)) (node (lf 62125695672361) (lf 116555078336552) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609976631495) (lf 136353804124246) (lf 122609976631495) (lf 122609976631495)) (node (lf 892989) (lf 828755800259641370) (lf 892989) (lf 892989))) (node (node (lf 14295408787) (lf 15301640199) (lf 14295408787) (lf 14295408787)) (node (lf 1414163272303001626) (lf 8855401020266358947884) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 6510338127) (lf 1117024657037197414) (lf 6510338127) (lf 6510338127)) (node (lf 3277083) (lf 1071978764487606304) (lf 3277083) (lf 3277083))) (node (node (lf 120956816408724) (lf 1008892084880736284) (lf 120956816408724) (lf 120956816408724)) (node (lf 56630687899719) (lf 9150593966940080570422) (lf 56630687899719) (lf 56630687899719)) (node (lf 1062977070777794724) (lf 127556100620296) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3244369) (lf 7674737344151785357360) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10000343173) (lf 774704900767711243) (lf 127558247759960) (lf 10000343173)) (node (lf 11611234467) (lf 8855446047466539712540) (lf 11611234467) (lf 11611234467)) (node (lf 132506252353681) (lf 1008911876493148224) (lf 132506252353681) (lf 132506252353681)) (node (lf 958547) (lf 936849887495585812) (lf 958547) (lf 958547))) (node (node (lf 1433735) (lf 954863185889493046) (lf 1433735) (lf 1433735)) (node (lf 1080961229026328720) (lf 1117024657037197352) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526963769431) (lf 8043744303011894837332) (lf 66526963769431) (lf 66526963769431)) (node (lf 17248821441) (lf 909831588668850202) (lf 17248821441) (lf 17248821441))) (node (node (lf 10256777031044682629126) (lf 1008922874092453972) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 864796144030826654) (lf 900819985864540214) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926708908190) (lf 7305577260705321746440) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227943) (lf 104464611213348) (lf 3227943) (lf 3227943))) (node (node (lf 14966841503) (lf 9150359765465805717532) (lf 14966841503) (lf 14966841503)) (node (lf 40136939708425) (lf 954873077803057210) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960227) (lf 1071931485487562760) (lf 16040960227) (lf 16040960227)) (node (lf 3490139) (lf 122058542874718) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1237127) (lf 1008892084880637963) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 1008906378532012072) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698602707) (lf 7896161336625625464904) (lf 14698602707) (lf 14698602707)) (node (lf 958565) (lf 101165136347158) (lf 958565) (lf 958565))) (node (node (lf 5436219409) (lf 1138746) (lf 5436219409) (lf 5436219409)) (node (lf 12349489316) (lf 981879282807029804) (lf 12349489316) (lf 12349489316)) (node (lf 12765570287405265141786) (lf 1080980466318491732) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178761) (lf 104464745021472) (lf 3178761) (lf 3178761))) (node (node (lf 101165137297544) (lf 1008926169741606923) (lf 101165137297544) (lf 101165137297544)) (node (lf 5033730115) (lf 7896107283534492270646) (lf 5033730115) (lf 5033730115)) (node (lf 123710025212113) (lf 828752500516749320) (lf 123710025212113) (lf 123710025212113)) (node (lf 3309873) (lf 101166210547750) (lf 3309873) (lf 3309873))) (node (node (lf 11476967587) (lf 963856087936090140) (lf 11476967587) (lf 11476967587)) (node (lf 128106595131529) (lf 1008922871206674490) (lf 128106595131529) (lf 128106595131529)) (node (lf 1639371844329701420) (lf 7305604284502109274124) (lf 1639371844329701420) (lf 1639371844329701420)) (node (lf 3359079) (lf 114361558040656) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548899) (lf 3424633) (lf 999913479236993104) (lf 548899)) (node (lf 1026915284114751620) (lf 8043681221830785957916) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731147) (lf 7896107289032050409536) (lf 7449731147) (lf 7449731147)) (node (lf 62129856946225) (lf 936853185493598220) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1663115) (lf 123151745089547) (lf 1663115) (lf 1663115)) (node (lf 16040468655) (lf 14227767336) (lf 16040468655) (lf 16040468655)) (node (lf 990909030104334484) (lf 9150666034429723279432) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1693419988264583256) (lf 127553415872534) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14161207443) (lf 109960223309896) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 119858310889516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305051) (lf 1080983764853375066) (lf 15101305051) (lf 15101305051)) (node (lf 3227925) (lf 122058542137376) (lf 3227925) (lf 3227925))) (node (node (lf 15944730714125) (lf 136348770959462) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377182403) (lf 8265105215404137693238) (lf 125908377182403) (lf 125908377182403)) (node (lf 13134604257418382180388) (lf 104465953783816) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3227973) (lf 891806190613872682) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1089541) (lf 3408255) (lf 8191291226307494019142) (lf 1089541)) (node (lf 26940786663461) (lf 954848889755303964) (lf 26940786663461) (lf 26940786663461)) (node (lf 62128917192777) (lf 8412670166292385923136) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057856689) (lf 693635712381304852) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 385031) (lf 963864884028997643) (lf 385031) (lf 385031)) (node (lf 91880723694654925561987088) (lf 1026938369496236072) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 135804653068439) (lf 131956025983066) (lf 135804653068439) (lf 135804653068439)) (node (lf 2105565) (lf 765696604954247194) (lf 2105565) (lf 2105565))) (node (node (lf 10537312389) (lf 835595) (lf 10537312389) (lf 10537312389)) (node (lf 4362575931) (lf 8855419034664868462636) (lf 4362575931) (lf 4362575931)) (node (lf 6376087583) (lf 999883787524096026) (lf 6376087583) (lf 6376087583)) (node (lf 3473693) (lf 7305658340891777351716) (lf 3473693) (lf 3473693))) (node (node (lf 1302559) (lf 6715389547731715719196) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768226848774) (lf 1116992771199909942) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13208400242012121219110) (lf 882780299661443080) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391829) (lf 8781541988576371720240) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074117765) (lf 85765799510027) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 819749693805658152) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080987069898670224) (lf 9150611986836148224064) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 811091) (lf 909831588266197012) (lf 811091) (lf 811091))) (node (node (lf 1695919) (lf 1008906381418037302) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 7822239236948668891180) (lf 1466419) (lf 1466419)) (node (lf 66526426865737) (lf 8855401042256591503444) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195139) (lf 1044942876024799258) (lf 3195139) (lf 3195139))) (node (node (lf 12282224791) (lf 1117009263874179083) (lf 12282224791) (lf 12282224791)) (node (lf 175926223011872) (lf 1080963973643714614) (lf 175926223011872) (lf 175926223011872)) (node (lf 53332690051161) (lf 7305586267904576503816) (lf 53332690051161) (lf 53332690051161)) (node (lf 3162411) (lf 936838888352776228) (lf 3162411) (lf 3162411))) (node (node (lf 35736342732817) (lf 100066027552796) (lf 35736342732817) (lf 35736342732817)) (node (lf 48933703852101) (lf 1026930672914726970) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040878251) (lf 828743704692031500) (lf 16040878251) (lf 16040878251)) (node (lf 3318163) (lf 909834889216999492) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740061023700435124228) (lf 85770967498780) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130304007577741) (lf 105557411708968) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569875) (lf 8855392028460266979400) (lf 14698569875) (lf 14698569875)) (node (lf 8121147495) (lf 855775198732140566) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456905) (lf 136347495383051) (lf 11879456905) (lf 11879456905)) (node (lf 12349374612) (lf 1080958476085575724) (lf 12349374612) (lf 12349374612)) (node (lf 122610245066955) (lf 9150566962934502342742) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293449) (lf 882802288551657504) (lf 3293449) (lf 3293449))) (node (node (lf 32437539397651) (lf 1080983764853276683) (lf 32437539397651) (lf 32437539397651)) (node (lf 14161584323) (lf 8855337975369133785142) (lf 14161584323) (lf 14161584323)) (node (lf 140752589668572) (lf 738665111585325064) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522871) (lf 104464745431078) (lf 3522871) (lf 3522871))) (node (node (lf 12013854883) (lf 85768752545820) (lf 12013854883) (lf 12013854883)) (node (lf 8560226109437932765320) (lf 1026938369496236090) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175177957) (lf 738667307118886924) (lf 16175177957) (lf 16175177957)) (node (lf 3342701) (lf 122058139484248) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 1071978769856446558) (lf 1204357)) (node (lf 56628003282983) (lf 9150485866255372320796) (lf 56628003282983) (lf 56628003282983)) (node (lf 14027448523) (lf 8855337980866691924032) (lf 14027448523) (lf 14027448523)) (node (lf 1657386792662171696) (lf 1044942875085275148) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 9887652990688889487364) (lf 131950724382760) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819226791) (lf 15301640232) (lf 12819226791) (lf 12819226791)) (node (lf 52232775721031) (lf 125358553464916) (lf 52232775721031) (lf 52232775721031)) (node (lf 140754200477928) (lf 792718200034033690) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1220629) (lf 14227767307) (lf 1220629) (lf 1220629)) (node (lf 12953526455) (lf 131952938975276) (lf 12953526455) (lf 12953526455)) (node (lf 15101304989) (lf 8855464099248444571744) (lf 15101304989) (lf 15101304989)) (node (lf 3211543) (lf 108857557303328) (lf 3211543) (lf 3211543))) (node (node (lf 85835946946058649289785356) (lf 774704900767809564) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 125908377182341) (lf 9150548930943806783542) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307766132933) (lf 101164197281800) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260743) (lf 101166881636400) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630585349) (lf 3539327) (lf 1044957172628963398) (lf 4630585349)) (node (lf 1333091880732508196) (lf 8412679153700431380508) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 12396716473473078771728) (lf 8265105220901695832128) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132506789224625) (lf 104463537012756) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1187975) (lf 1116987273641295883) (lf 1187975) (lf 1187975)) (node (lf 132503030849709) (lf 119853613269032) (lf 132503030849709) (lf 132503030849709)) (node (lf 1108007568553951382) (lf 131956428636256) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 25636552814) (lf 7305703371390492999706) (lf 25636552814) (lf 25636552814))) (node (node (lf 14295408773) (lf 16644104312) (lf 14295408773) (lf 14295408773)) (node (lf 4362575901) (lf 8855446056262632734764) (lf 4362575901) (lf 4362575901)) (node (lf 123710025195679) (lf 15570813045) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211553) (lf 855780697229885476) (lf 3211553) (lf 3211553))) (node (node (lf 2080595991) (lf 94568469331996) (lf 2080595991) (lf 2080595991)) (node (lf 7896134315035445444742) (lf 954868679756480570) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835899593) (lf 891787498916200456) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424599) (lf 999895880608448560) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221798021) (lf 10469212171) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416781) (lf 981879282806915112) (lf 59926672416781) (lf 59926672416781)) (node (lf 5839167571) (lf 116561655005256) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 7674728321559367811092) (lf 2023651) (lf 2023651))) (node (node (lf 2214731789) (lf 100064887095350) (lf 2214731789) (lf 2214731789)) (node (lf 1466531) (lf 819749697026965548) (lf 1466531) (lf 1466531)) (node (lf 12691900407449987498056) (lf 981901273845153876) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3260675) (lf 8191291202118238208026) (lf 3260675) (lf 3260675))) (node (node (lf 7896026205551422750854) (lf 1008923970718318603) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 141300197695665) (lf 8043645207327418089526) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332689952801) (lf 738665108095631368) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309867) (lf 7305703377987562766374) (lf 3309867) (lf 3309867))) (node (node (lf 10625756950164884652048) (lf 8264961085922410414108) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 114912455614661) (lf 14362001466) (lf 114912455614661) (lf 114912455614661)) (node (lf 130857723248810) (lf 6493929530858903093260) (lf 130857723248810) (lf 130857723248810)) (node (lf 3490145) (lf 127556503666756) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9731907717) (lf 1116978477548142599) (lf 9731907717) (lf 9731907717)) (node (lf 1062944631225090188) (lf 125351036928040) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 51133264076821) (lf 8412679177889687191624) (lf 51133264076821) (lf 51133264076821)) (node (lf 974935) (lf 936849887629803542) (lf 974935) (lf 974935))) (node (node (lf 1204243) (lf 12886007872) (lf 1204243) (lf 1204243)) (node (lf 1396180759362289686) (lf 7822284272944942678060) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 999920078253867210) (lf 9150593984532266614870) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244301) (lf 1071953475719790624) (lf 3244301) (lf 3244301))) (node (node (lf 120407194837147) (lf 1026943869671735392) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235342531) (lf 119858981978166) (lf 15235342531) (lf 15235342531)) (node (lf 1859683) (lf 855775197792616456) (lf 1859683) (lf 1859683)) (node (lf 3473723) (lf 7674737338654227218470) (lf 3473723) (lf 3473723))) (node (node (lf 1351717) (lf 105563585773596) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 119853613269050) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 891789696731185164) (lf 7584211047) (lf 7584211047)) (node (lf 3342703) (lf 1071978769453793374) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 999906882167226436) (lf 286725)) (node (lf 11611185315) (lf 8412580074508629049372) (lf 11611185315) (lf 11611185315)) (node (lf 981897982089117834) (lf 1117015860944044090) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449927727) (lf 828755799320117260) (lf 7449927727) (lf 7449927727))) (node (node (lf 106507) (lf 109960223064104) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 1008911876090232872) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726246480931749908) (lf 981894676775387208) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16712130775) (lf 104463671689238) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570224147) (lf 981890277923356683) (lf 5570224147) (lf 5570224147)) (node (lf 135802505322663) (lf 9150449846254446313516) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810525) (lf 8412724223781565628506) (lf 1810525) (lf 1810525)) (node (lf 3211535) (lf 15570763808) (lf 3211535) (lf 3211535))) (node (node (lf 981871590655615114) (lf 1117015862219309152) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 55531042021443) (lf 136351656640566) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859779) (lf 855777396815904776) (lf 1859779) (lf 1859779)) (node (lf 3408193) (lf 8781650069469870669862) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1204363) (lf 3416479) (lf 936856480538820676) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 125354795368476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972619) (lf 123158187999296) (lf 14966972619) (lf 14966972619)) (node (lf 141303419363561) (lf 8781650055176219508748) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 774698310208405636) (lf 819749693805658123) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62125695688745) (lf 981901273039798312) (lf 62125695688745) (lf 62125695688745)) (node (lf 52232641372183) (lf 125358687682646) (lf 52232641372183) (lf 52232641372183)) (node (lf 958573) (lf 84668301180954) (lf 958573) (lf 958573))) (node (node (lf 1243039678052057092) (lf 15033491552) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 2039993) (lf 8855392013067104190508) (lf 2039993) (lf 2039993)) (node (lf 53332690034767) (lf 1080989262411513956) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162395) (lf 15569977376) (lf 3162395) (lf 3162395))) (node (node (lf 121506572230797) (lf 954848888546983964) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026937276495052932) (lf 8412724203990356328502) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1062977070778040484) (lf 936853185225162760) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3342667) (lf 127556100948016) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630683653) (lf 136348502523915) (lf 127557308186704) (lf 4630683653)) (node (lf 32438613270563) (lf 9150566931048665137180) (lf 32438613270563) (lf 32438613270563)) (node (lf 132506252353737) (lf 8855419045659984740416) (lf 132506252353737) (lf 132506252353737)) (node (lf 9445818464107209818288) (lf 855775198597922836) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1433739) (lf 12214919222) (lf 1433739) (lf 1433739)) (node (lf 132504104607889) (lf 1117015860944044072) (lf 132504104607889) (lf 132504104607889)) (node (lf 48934106603593) (lf 16107044966) (lf 48934106603593) (lf 48934106603593)) (node (lf 17249018049) (lf 909828290133966874) (lf 17249018049) (lf 17249018049))) (node (node (lf 14295408773) (lf 981901276059746388) (lf 14295408773) (lf 14295408773)) (node (lf 105565935550638) (lf 1116987273641771052) (lf 105565935550638) (lf 105565935550638)) (node (lf 1008928926708973774) (lf 5682263782215928414216) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3195173) (lf 127555698196516) (lf 3195173) (lf 3195173))) (node (node (lf 14966579355) (lf 8412490002516081475612) (lf 14966579355) (lf 14966579355)) (node (lf 1646665) (lf 1080969471201902650) (lf 1646665) (lf 1646665)) (node (lf 136355080077512) (lf 1044949471886704648) (lf 136355080077512) (lf 136355080077512)) (node (lf 3342681) (lf 111063426596938) (lf 3342681) (lf 3342681)))) (node (node (node (lf 319495) (lf 963856087935844363) (lf 319495) (lf 319495)) (node (lf 90673421238057828838834188) (lf 864791188308672552) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698586323) (lf 13422608456) (lf 14698586323) (lf 14698586323)) (node (lf 1728691) (lf 127553281654804) (lf 1728691) (lf 1728691))) (node (node (lf 5435957257) (lf 105557411708939) (lf 5435957257) (lf 5435957257)) (node (lf 12416606357) (lf 11543199788) (lf 12416606357) (lf 12416606357)) (node (lf 12765570287955625000986) (lf 1026937270118940756) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3514795) (lf 104464610787360) (lf 3514795) (lf 3514795))) (node (node (lf 101165137297544) (lf 1080981565829988363) (lf 101165137297544) (lf 101165137297544)) (node (lf 140750441873584) (lf 9150449851752004452406) (lf 140750441873584) (lf 140750441873584)) (node (lf 12986944728738600452128) (lf 891787497707929608) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522861) (lf 891813892429758502) (lf 3522861) (lf 3522861))) (node (node (lf 2885984291) (lf 900805692213379100) (lf 2885984291) (lf 2885984291)) (node (lf 128106595147913) (lf 16107044922) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584194661) (lf 6272586616372495335436) (lf 7584194661) (lf 7584194661)) (node (lf 3457381) (lf 1071965575314260038) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548875) (lf 3252619) (lf 999907981678854214) (lf 548875)) (node (lf 15369347237) (lf 109961632350236) (lf 15369347237) (lf 15369347237)) (node (lf 7449747535) (lf 1117024657037197370) (lf 7449747535) (lf 7449747535)) (node (lf 131957436039342) (lf 936849886958714892) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1155211) (lf 117656804573224) (lf 1155211) (lf 1155211)) (node (lf 11879702699) (lf 13422362664) (lf 11879702699) (lf 11879702699)) (node (lf 120960574963908) (lf 8855446071655795523656) (lf 120960574963908) (lf 120960574963908)) (node (lf 2039929) (lf 7674737329858134196246) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 963880280480464968) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 9150485875051465343020) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321749) (lf 1026940568653824090) (lf 6510321749) (lf 6510321749)) (node (lf 3326223) (lf 111063425695776) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236565) (lf 1117018061242564708) (lf 18143888236565) (lf 18143888236565)) (node (lf 11953940559313576148996) (lf 954863183406465078) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13134604257418382426180) (lf 7674638242969750470664) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3522881) (lf 909831589742592042) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597587) (lf 3539325) (lf 1044946177512521798) (lf 1597587)) (node (lf 100066766635142) (lf 7896161312436369653788) (lf 100066766635142) (lf 100066766635142)) (node (lf 16040845519) (lf 136352327729216) (lf 16040845519) (lf 16040845519)) (node (lf 141303419363505) (lf 828747003763834900) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 253969) (lf 11543085063) (lf 253969) (lf 253969)) (node (lf 62126769446957) (lf 1117009263874179112) (lf 62126769446957) (lf 62126769446957)) (node (lf 122609976631447) (lf 123159932829786) (lf 122609976631447) (lf 122609976631447)) (node (lf 761917) (lf 855777398023864346) (lf 761917) (lf 761917))) (node (node (lf 10537312403) (lf 15301640203) (lf 10537312403) (lf 10537312403)) (node (lf 1414163272302936090) (lf 9150548925446248644652) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 6510338079) (lf 891787500862357512) (lf 6510338079) (lf 6510338079)) (node (lf 3326235) (lf 6494001601647080685604) (lf 3326235) (lf 3326235))) (node (node (lf 120956816408716) (lf 1026906483658653724) (lf 120956816408716) (lf 120956816408716)) (node (lf 56630687883331) (lf 8855464076158700388406) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029808365607) (lf 1071961174046523400) (lf 61029808365607) (lf 61029808365607)) (node (lf 3260753) (lf 891809489148756016) (lf 3260753) (lf 3260753)))) (node (node (node (lf 11074084997) (lf 774704907143184412) (lf 11074084997) (lf 11074084997)) (node (lf 11745452195) (lf 9150593952646429409308) (lf 11745452195) (lf 11745452195)) (node (lf 1080987069898670280) (lf 9150593972437638709312) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 974947) (lf 101165002588180) (lf 974947) (lf 974947))) (node (node (lf 1695879) (lf 963870381587218443) (lf 1695879) (lf 1695879)) (node (lf 8855301943827497320592) (lf 819749694074175532) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526426882121) (lf 8265105231896812109908) (lf 66526426882121) (lf 66526426882121)) (node (lf 1157561459784024256) (lf 104463940124698) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10256777044239291965446) (lf 1026937269984591883) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015575691422) (lf 12214288438) (lf 105015575691422) (lf 105015575691422)) (node (lf 1008928926440472734) (lf 7674512142180183867400) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3309863) (lf 127556100849700) (lf 3309863) (lf 3309863))) (node (node (lf 35736342749213) (lf 819740897981153308) (lf 35736342749213) (lf 35736342749213)) (node (lf 48933703852103) (lf 963880277192015930) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040960171) (lf 1044957168468213768) (lf 16040960171) (lf 16040960171)) (node (lf 3539291) (lf 15570813112) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1368199) (lf 1008892087766876188) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 1026920777309929512) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134467) (lf 8043735289215570313288) (lf 14430134467) (lf 14430134467)) (node (lf 958549) (lf 104463671230486) (lf 958549) (lf 958549))) (node (node (lf 9731940489) (lf 119852807700491) (lf 9731940489) (lf 9731940489)) (node (lf 12349489300) (lf 1008900880973905964) (lf 12349489300) (lf 12349489300)) (node (lf 122610379350219) (lf 9150666041026793046100) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211529) (lf 936839987327189024) (lf 3211529) (lf 3211529))) (node (node (lf 12349259912) (lf 1008926172627337306) (lf 12349259912) (lf 12349259912)) (node (lf 5033746499) (lf 8043681236124437119030) (lf 5033746499) (lf 5033746499)) (node (lf 141302345490641) (lf 855774098280972296) (lf 141302345490641) (lf 141302345490641)) (node (lf 3359031) (lf 999900283486847014) (lf 3359031) (lf 3359031))) (node (node (lf 12013838499) (lf 981870486714007580) (lf 12013838499) (lf 12013838499)) (node (lf 128107132035209) (lf 1026937269984591930) (lf 128107132035209) (lf 128107132035209)) (node (lf 1974509) (lf 693631314334793740) (lf 1974509) (lf 1974509)) (node (lf 3424615) (lf 999913478834339920) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 127557309022288) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 8265042150715703230492) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 8043681241621995257920) (lf 6375989319) (lf 6375989319)) (node (lf 62129856716849) (lf 104463000600588) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1155085) (lf 125351036780555) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 14362001448) (lf 11745452199) (lf 11745452199)) (node (lf 120960574849172) (lf 117661971955796) (lf 120960574849172) (lf 120960574849172)) (node (lf 206716307144792) (lf 738675003700281370) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 12013756563) (lf 1080973870792310856) (lf 12013756563) (lf 12013756563)) (node (lf 12953526455) (lf 123156845821996) (lf 12953526455) (lf 12953526455)) (node (lf 14832853205) (lf 1117012562409209946) (lf 14832853205) (lf 14832853205)) (node (lf 3277077) (lf 130854635290656) (lf 3277077) (lf 3277077))) (node (node (lf 33537051025429) (lf 1117024658043895920) (lf 33537051025429) (lf 33537051025429)) (node (lf 125908377215173) (lf 8412679167994082541622) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108474425541) (lf 882806691161735176) (lf 128108474425541) (lf 128108474425541)) (node (lf 3162439) (lf 1044943976610185258) (lf 3162439) (lf 3162439)))) (node (node (node (lf 872488965) (lf 3441023) (lf 1044949476047454278) (lf 872488965)) (node (lf 22542605918217) (lf 8855392004271011168284) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750363153) (lf 8855392024062220468288) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057660081) (lf 738671705165398036) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 647199) (lf 981879282806915083) (lf 647199) (lf 647199)) (node (lf 91882494582086001678942224) (lf 1117010363385823272) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804116066455) (lf 136354072559706) (lf 135804116066455) (lf 135804116066455)) (node (lf 1941725) (lf 8191120065332397817882) (lf 1941725) (lf 1941725))) (node (node (lf 1286293) (lf 16107044871) (lf 1286293) (lf 1286293)) (node (lf 4094124077) (lf 9150566939844758159404) (lf 4094124077) (lf 4094124077)) (node (lf 105784551419033653416149022) (lf 104465416757296) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3490077) (lf 747687704002871332) (lf 3490077) (lf 3490077))) (node (node (lf 2214846491) (lf 774704901707366428) (lf 2214846491) (lf 2214846491)) (node (lf 113812943986883) (lf 9150666024534118629430) (lf 113812943986883) (lf 113812943986883)) (node (lf 13208400238163494748198) (lf 8191237149027105013768) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3424597) (lf 936845485422542896) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221601413) (lf 864776894657298443) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 94561892663336) (lf 26941055131661) (lf 26941055131661)) (node (lf 8855446076609906933904) (lf 1080969471202213952) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 811059) (lf 104463537471508) (lf 811059) (lf 811059))) (node (node (lf 7600842271574581133446) (lf 1026920777309929479) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959873587) (lf 8043600165833586163756) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769417) (lf 9150548947436481200212) (lf 66526963769417) (lf 66526963769417)) (node (lf 3219847) (lf 1044943975536443418) (lf 3219847) (lf 3219847))) (node (node (lf 14429708439) (lf 1117009265149542484) (lf 14429708439) (lf 14429708439)) (node (lf 1441187618913386528) (lf 1116992771199549494) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 53332690051105) (lf 675614716802023432) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195179) (lf 828755801064947750) (lf 3195179) (lf 3195179))) (node (node (lf 53330676293661) (lf 7822239228152575868956) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535120437257) (lf 1080973869248479290) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040681643) (lf 855765302456254476) (lf 16040681643) (lf 16040681643)) (node (lf 3342687) (lf 936856486981271620) (lf 3342687) (lf 3342687)))) (node (node (node (lf 9740205138888510980100) (lf 85771235934236) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130303739076749) (lf 475176) (lf 130303739076749) (lf 130303739076749)) (node (lf 8043744303020015894674) (lf 9150539933640156676168) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147479) (lf 855780696290361366) (lf 8121147479) (lf 8121147479))) (node (node (lf 14026940553) (lf 900825483422728199) (lf 14026940553) (lf 14026940553)) (node (lf 1499191) (lf 1116987273641410604) (lf 1499191) (lf 1499191)) (node (lf 122610245066907) (lf 8412724221582542372950) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326217) (lf 891809487940616224) (lf 3326217) (lf 3326217))) (node (node (lf 50031738724379) (lf 1117012562409111563) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235326147) (lf 9150485880549023481910) (lf 15235326147) (lf 15235326147)) (node (lf 1153045214564942032) (lf 1044925282630533128) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3359035) (lf 999903582021730342) (lf 3359035) (lf 3359035))) (node (node (lf 15235080355) (lf 1080949679992553500) (lf 15235080355) (lf 15235080355)) (node (lf 1044945627757707400) (lf 1080981565829988410) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175177901) (lf 747674506507845644) (lf 16175177901) (lf 16175177901)) (node (lf 3162479) (lf 15570763864) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 7674737355146901635140) (lf 1335429)) (node (lf 56628540153895) (lf 116558702215196) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027448519) (lf 9150485886046581620800) (lf 14027448519) (lf 14027448519)) (node (lf 1657386792661942320) (lf 8191246158425383026700) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 95118293082253) (lf 136348502523944) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452263) (lf 835624) (lf 16040452263) (lf 16040452263)) (node (lf 52232775720983) (lf 14227914836) (lf 52232775720983) (lf 52232775720983)) (node (lf 1153058410315186360) (lf 101165404782618) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 46731190509587) (lf 14362402902) (lf 46731190509587) (lf 46731190509587)) (node (lf 136902151184567) (lf 136350985551916) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832803997) (lf 9150612004428334268512) (lf 14832803997) (lf 14832803997)) (node (lf 3227927) (lf 114355115524128) (lf 3227927) (lf 3227927))) (node (node (lf 85837127663781805736280084) (lf 819740897712603164) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1026937276696404162) (lf 8265123229802647207990) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 130307766132901) (lf 999900281473581064) (lf 130307766132901) (lf 130307766132901)) (node (lf 3293511) (lf 999900284157935664) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409392645) (lf 85771235328007) (lf 8781650087062056714310) (lf 1409392645)) (node (lf 1333088032240467976) (lf 8855401011470265925660) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 101553901350691461298454544) (lf 8412679173491640680512) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 141303419117745) (lf 891794094777696276) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1302673) (lf 100059450884107) (lf 1302673) (lf 1302673)) (node (lf 132504104607919) (lf 1080983764853276712) (lf 132504104607919) (lf 132504104607919)) (node (lf 1108003719927611542) (lf 136354475212896) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 25636552798) (lf 792718202718519322) (lf 25636552798) (lf 25636552798))) (node (node (lf 1745045) (lf 16643981323) (lf 1745045) (lf 1745045)) (node (lf 4094009373) (lf 9150593961442522431532) (lf 4094009373) (lf 4094009373)) (node (lf 123710025162959) (lf 5460866824533992112136) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244321) (lf 7305703376888051138596) (lf 3244321) (lf 3244321))) (node (node (lf 6375596059) (lf 7822194192156302082076) (lf 6375596059) (lf 6375596059)) (node (lf 927851487757353094) (lf 963875879145439290) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 136905372803273) (lf 8191246156226359771144) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490135) (lf 127555160703024) (lf 3490135) (lf 3490135)))) (node (node (node (lf 7231862348606289805445) (lf 10470121500) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90671650296583557193433100) (lf 1008900880973791272) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6107603027) (lf 117661166649416) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 7674737328758622568468) (lf 2023635) (lf 2023635))) (node (node (lf 3288473613) (lf 1080963973643681803) (lf 3288473613) (lf 3288473613)) (node (lf 1466515) (lf 8855256905078282829868) (lf 1466515) (lf 1466515)) (node (lf 1794139) (lf 9150566961834990714964) (lf 1794139) (lf 1794139)) (node (lf 3285391) (lf 127553684307994) (lf 3285391) (lf 3285391))) (node (node (lf 10134659209) (lf 1008923973604081750) (lf 10134659209) (lf 10134659209)) (node (lf 106115624272048) (lf 8265006136212335362102) (lf 106115624272048) (lf 106115624272048)) (node (lf 53332555800609) (lf 747672307484590088) (lf 53332555800609) (lf 53332555800609)) (node (lf 3326251) (lf 792724799788285990) (lf 3326251) (lf 3326251))) (node (node (lf 10625756967207516225564) (lf 8412535038512355262492) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 128106595147973) (lf 14630469690) (lf 128106595147973) (lf 128106595147973)) (node (lf 130857723052202) (lf 855766401967898636) (lf 130857723052202) (lf 130857723052202)) (node (lf 3514795) (lf 936857586492899398) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13490004101) (lf 1116978478555529244) (lf 13490004101) (lf 13490004101)) (node (lf 1062946280693858444) (lf 6845579304) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48933972254741) (lf 8855401035659521736776) (lf 48933972254741) (lf 48933972254741)) (node (lf 974903) (lf 127555698081814) (lf 974903) (lf 974903))) (node (node (lf 1543675923) (lf 12885426187) (lf 1543675923) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 8043645201829859950636) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999920078253867162) (lf 8855464093750886432854) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260685) (lf 12752191520) (lf 3260685) (lf 3260685))) (node (node (lf 120407060603027) (lf 123154362843232) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161633475) (lf 123157516910646) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 7305658325498614562824) (lf 6913040483) (lf 6913040483)) (node (lf 3506491) (lf 891803991590617126) (lf 3506491) (lf 3506491))) (node (node (lf 55528088969251) (lf 7822284264148849655836) (lf 55528088969251) (lf 55528088969251)) (node (lf 1486230763019452426) (lf 1080983764853276730) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 62129856897071) (lf 1071933684510359564) (lf 62129856897071) (lf 62129856897071)) (node (lf 3375473) (lf 130857454469230) (lf 3375473) (lf 3375473)))))))
set_option maxRecDepth 524288 in
private def p32913 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x461e3d48438a30b0f5c21c5183a26607828c0c8350d7545fe2108550a2fb030c168517b806e02728bcc6f10eb11c1605c8705103e1ea421d470f8e1e02e28bbc063029945a62ae9168a2eb1bc43d651738e0a02e287ed0fd044945c60a284949017209c405865aa2df18f4168511d80c608dc01d80748e47038c11c82850e45442618c830e8e9f157421f472380c61c8c3ea874f0446004400391088e47018c37a8723223945b631e82cca2d71c7c395475d8faa1d723cac80f0f291e863c187a08f3f1e7c05c47078e0e02e2844c0b9211210e28b4c0b9087e42268448704a2cf00e403180e3031e01dc3898122a2cb45441ac516381e20b228b0d13303b5457e37886fca2bb1424231852509cd41fe037907e862b071418a515ba28e08f43a98818a28f19ac8a350cf86760aac1ac4751a19e1d428acc33506a5455e41a8779904e1de28aac7f90eb5454e3d887830e051c063ae87d50e01448e04780f104e2448a8a8c8150f11453e0fe82f284570a44115514d8d26452e3588813104e20923a9c8070ea545260b083628dcf1b9c3dd507f852241fa8a3c6730d25451619182eca28720d43e5c8270f9545061f18452a27f0acc1a950f18e3e1d623bbd1370eee20cc8784815902e2052386c70d017144f608e82ee8f7f1efc3ef883a8f6b209c3da513b826e0bba375c3530dd61dda89cc67d0a561afa89bc2d7065920c6419883121d51c4e38988210ddd44d621180d6a21b10bc2a646e181de1b8287bc0bf018a43da3abc249017244343ab4755903e1d523a6c80f0e9944ce39f86f1901e1bc2896c067047244b2898c8330eed44be069834e8ed71d5c3b582b6a25b00e403a46fb90421bea3b4c769056d41c632d86b120e22022895d1270d7d44a633590eb224f1ac48388830a24b418c3f051018b22196c88087e0a247015405151218116019c0f4912104921d2e3a588210ead44560db81910172026c3cfc705103e1be23a4c0df04b60ada370c08f0096028a369c7490e9e1b4c37086ed0f3e4452384c7090171445688a80788f37203c3cd512183d2089288fc1030dbd447603a80050295446e027909285730ae405c476b90421daa88cc095083a035a36fc6df01711c7e407871ea22f1c7c40787088dbf1b7c38542b98e1a0ae43b6c6e10ed9445600483b28e37207c38d46d780ca1b5a889c0650076038c03a90f9817243e437651118ff21cb2390c3dd07451b7e36f87210295443e40f87488e5320843944797903e1e5a886c8210e0d442e39d81dc830f02440c346db817e0b2236bc10301721c1438387090da61b5c36d873b0e521c7c0ee817b0a4a0532884c14b00ea441e38d881f0dd9441639e910390421c4a880c833101143fe370874ea1fb1d3c05c86e10e1943ee37e86db0e2a048a0c5c0910222062a3b4c0b90ed243e640f8704a1ef014c05150f5817e03041a750f380de0a7483fc1eb04552016037829d03d608b2372c6e51009419633986bd20ca1a42833c05120fd1dd6048818a869319cc8334347869203441a346e981a60d2a0fbc6e90ee907d60fa81f70cd11b9e373881aa1e31e141aa50ef82b20c42876c177033d43ae33986bea187430c3bb46e3902a1b8c3c48352a1d3191c1518352a1cf0b6c17750e5839a43641a54cd58d123352871c6890d8e0c7c35050e1a14600ca375c6eb0f092d061598b40a1bf07b402a8214a1bb19fc35f50db8f0a1dbe419876ea1b303542a750d7839a0d3286ac32705dd434e23290d18a3e04e424850cf8dc61e22866c323219704fc17750c98d0e1b1c19286a0901b203432d47b7902e1eda863c059042943163e687df0efd1f2641987c8a18720cc40850c18b7e1a7285fc6e30ee60bf285ec2c7057e035a311c6230d7142ee14c82508fff1aec30d883110661ffa3edc69108b3158c40a88170fb5113e22780c308b142e62d286b7091d42de33f82faa16b19bc263845d090542ce00e802f0741420e1bc9082a1631b1435250af817e030c2a650ad879e37021dfc071077d000600480050002102c1e784a3076205343ce90ab8ff21c82854c0c9019e00ca853c66d0b2a429635887e5102e20a2851c1ef03e219a225dc4bb214301c421283bea13f01c421283bca13b1a1c2a3509b8c82192c14a9099885e035a84bc65d0cc612f284ac6c70d4910f6204843ca12701ac1f78082a123108422b508f80d603d4041508d80d60fb4041508b88721e5c844c81f0f51421e09582070065421614a860ea107025421284068983130432f84baa10315bc2b686b8a0fb02541b9907c8a97107c03883dd06e20efa2a3c54b01a6151a83dc41f20f541fe03580f707d6020a83ec41d080d41ee1f28456a0f311bc238866720ea0bb283bc6b106a620944138786a0eb084c1058032a0e7139435887c920e320cc411506f83e60942836c66b0d261644835c8130fc7209c3f150698a12139a220c4410892035a833c6930d7a41964089063906620c2671c6c519ab0c843504bc7978e338c2648cfa978f13342698cd48d2b19ac33c86949417282c19a833d13ed282e5058339178d4186234846b0065417e16b905d866a0caa80ed01d201e16cc7bb505b83e60a5c119505988c6139282bd057099a133c60c5057982a135c61e50559882313c2658c1ea0a70abc2f48260a0a3087c11e46918cd61a42827c435197d) (ReplayFast.packedGroup 6 0x49b6408926ba0c61afa934c2990695499e36586b8a4cb16142c18032a4af144492b518b857a462a928c50b24a145468a88354a4c705141795261855e099292fc7630ef949761918366a4b71ce435852598b02169a8a5d14b0d21495e0448087067a075c0d052558d9a1ae2929c2d70665494622f84eaa49f015c052524da49e06f4926524f9cd207047685233a4663b42926c1bf1d11492e0e08e7687670ecc8ca8078a493066404c523581be48d2923c51d0365491601e83cd0766490e8ca80769f570f341e98faaa483150c23684fca47f070c08881828af315e435a8572a3df02648f781dca47b045c0c1508d81ea0144846523b86320572856c0e504720a240f490aca47311b428a853909f948de10a82dd05dd47761b884b323b948d6021809ca3cf17c48f352338306061c08c84fca46307342a7522f8d6e15d28d6c589235948b626f8550a457023c0d852298a3e1ae2913c37d06f619a2912d0870741488e06a8454a443107c1df427584ea029a90fc0bf0689149629281dca43b03c48fd521b85b60bb290cc2cd242f1b2c1b1516f81f245ba90ac42b0789484e1ef83bea42310343ef520f80da072406b520d806e0f5c31f520b8dee1ec421f52098c761ae286dd0db06a5442e38d910aa40f16042d252058096029231fd1db00ed18de31f86370d71480e06a8450a3f701548fd520180a602928ffc5f704f947f614981cd232d47ee13880a6a3f3073484c51f786d60ec28fac60b01ad47ce084815ca26b07240369134a3e3077404d91ef8df61cf28f6d087074947ae01b819122c147a621791b8a1330a8484c51e78b0217828f2c7150df9478e2f785e0a3c345d421c51df87b6158403d913303b9477621583bca37f46fc091470181d2066401f8700a3b71bbc37d809aa12703dc849470184ae1c028ecc03700e9475e20f83bca3ab15840ee51d3829a42ac00b51d1883e11428e7c6390c661ae28e6c0c1017e0d2a8e5c0f3035202928e4d1311011471e18b834ea38b0dc41d051c380620e8a8e0d0a3042946fe38d8710a37b1f7c88551bb88fe04928dcc2a10c1d45ae0a6916b02f546de1b883c4a15b095c01b90aca36b1bc403c51b3885a46c61b883bea3330dac1d951858be609e28bdc5e7214145e63c786b0a2ef111c325476b85061dac12451738bce1fc28b3c2a1069544861b883df0749445602a80a6a2271c4409150fba1f6026287ec0f3014d42b6124917900e91c0604c870104914286358878f06a9421e1bb83750cd1415e02a8277014d41560df87dea0a70a841a648338d861a92189c3e70e150c2e185866106251b5e0df86d68f3f021c3cf482f80ce43f2416c0dd22291b4e03486d2905706e4889482986f24282413c13b210d208e07391848e9f10343a748218202459a40fd05720a9052e0dc814a902f01c48cc480f837245da391c1b90e452036043917a900f0a2489047fd87b642b203cc06300f101d6031807480ef018c03b407b80c601ea2c9c66d0b25088e0338222813b021c04e4249811609220bdc08902f50ece03483b28133021c04c43ff811a0ffa1d8c06907610ed603483b4844f019c113422580ce08920a6c0650299053e032814e8137021c04d44898cde1222243c66f090d121633784848803023420046938cd61a4a34bc66b0d2d120e33784828ff70cec82945958cda16522c7c66d0b1d164633685908fef205c40647ef902e1fba3dec8170f791dce40b87728fcb205c3f247f1904e208a3b0c8270ec11cce41387328db3203c36c47c3901e1f0a38ac80f0e291f7e40f91728da3207c36847a3903e1fda3c8c81f0f451e3e3c8878e8f031e443c047678f221d9a39cc7910e711f763ef87dc8f9b1f7c3e647bb8fbe1eea39bc7df0e6d1fb640387f08fcf201c3f3465b9066196a3c1c8330fd917b63c185ec8ff31e0c3fe47d78f061f5a3e3c7830f8d1ec63c187b08fab1f543fd47d38ff21f4a3e2c7f90f891d063fc87408dbb208436e46d590421b523c9c8210f251d1e41087468d6320bc3584825905a1ac2411c8250d61202641186b08feb20ac35847f390521ac232dc8090cb517b63fa85ec8dbb1fcc2f640178dba005a36cc6d9002d1b5636a80168da31b4400b516181c6018c8b04179836e05e2115c06f045546be34386a0a177024c85d50c18d86430283dc0f720f5101e04a84068157023c05540a7811e029a119c06f046508be037822e845b01bc116423180de08c2128c09304a141be049906e82bb01b40ae40a5811e0292051c08f014502a604780a8810701ac0414185812206120c1c091030506260488188878301c41e043c380e20f0a1dec0710779427e1bc909ea11f013c847511b81ee446a82dc06f20b544d61509134a2c3458403a4179811204040c78178a35b161c0194763900e1d8a896c0e5225946ae343869c878b01c41e251a98a9a153c8d3c46d0a0545562f9827a8e5b455439651a582be0bba3d3c7830f4d1c9e40f8726a347021c06f825b008202620a5c0ff0295468601783a6a33f158421c519d821600ca8cdc1eb04291c2e035804f010502e638580b8a33303e420f80d6a32f03e421080d68f3f1e7c04e47178ff21c5a8cac7970dd9464e1f48452a323185c21d518f8cd60d228c6c7990f4b20843d2518b858a035a8c4c0632311445e05c91170299462603b80090761)) (q (ReplayFast.packedGroup 6 0x218c42981771c61218e0a4886302ee3a9e04780911c61218e33c82d70cd60254049886310b2117c285833505fa1dc440587f10afa17942f0486f91da052443786cd0aea148c465867905ae43ac85f88369c6338c47504e358f0244da4b7c67905ae4caa437c0c5004e05740cf9285264a23b44378853264e05dc4b7486f818a009c0ae9285029221ba4b7c08f012225bc71a486f8cf20b5c7678ea710dd3b3e16b8ecf0cf2218c269932b85fa1a44994c1f71039472684783669d9f19e416b8ea7867205dc19690bf0ef525be75381991bdd067e06280c7069e067a46ac7bb10361a52466c17723920cb2461c095012617ac4b7419f833e1acc767419f82c21ae41b185e5027e0314013815d234e4ca40b0811d0cd64c94476932b10a6233446183390a1a05dc22f88250e6e1f340cf84e703ae148c2ba88d4a65719ac0a482d70cf24c4c43188590a160cd485f87f2a253148c894532982c24c949954ecf9d9e4ca2995d31310d54ca60b093250192031c04a8093262621bc36492338c1e177a767c027018a05840ae932511da04fc767515f8a52139a767c553234e023c048915f129221ac7678f130322385a8d3c0950122469a8afd15f02ee218c2698fcaa2bf154c04a80c9018a02447678ea10ab646a4919480d806e01dc8af880c92df479c46d49499292134c4b75327919a134c46a5325811e0244991c13703551b9e3738484a6431fdc41b531f818e02ec166531d8dca1fd2938d2710fe54a9e9538482a63719ac8a553198d0e4c5e36386a0a62b375c718ce31033237aa6ebc18f0322375a989c08f261f4c3c988ce0b03223bfa987c0911d8507ce14b81f304594c361489304a617015c053530983f207ec334530781160a0c386530583d608b2981c0f908a9484e1b89212a603040c5a552ff81be03a46a152fd8ab615846e252fb82760bd297cc0f104da029a97bc1c503054bd633d86bca5e710b41e152f1883e114a977c28f04d64bb60f68250a5d7384401f8e50a5d3179c400483190622042973c59520d61a4a180c06d06014b9619d82af20ed4b8e30e92e18dca2062921d24307614b7e8a184e6a5b713743e386f6860301c426042f985f2194c18052d3806e026a936c4e3080146ee3fc875ea3731bfc04d511785260b227c3c2930699301602391ba97ef024c14c80d68e270f6423f80770e2604925aac1170ee92d2e032911695d701740194a7b81aa030c116801f010529d60e1811102b928fe21583c285a703c405342cb85a603041654a0ba4da1a52354c6610d5243524ecc293069d27062628fca90ef1abc51e852b0f661fa683186ba8d5321dc08e86890d0e19c4330832725aa04fc17681fd0fd2270419a8339066e27fc4e88a0113720b5c22e820f0d52281a4e0c347064e27044ec89e5139e0cec4db8207134208bc10f8f6293b307f419386ad067a0cfc5a58bbf17862b8c858820f14ea2f1410f857f10021f843c185b70b6a0eb42fe8bb90b7e282a4e0c9a90d5e154c96d833d177e1abc51e87b320c614ac19e90dd169526a64f5833d17791fa6330832705da04fc43b811d0d0e1abc4d4833f067227044ec87e90f6e2baa3f4c68710ee0c9c09f866105da1b1c4d4833f067227044ec81fd041e0d9c08e86ad05460b0c96e8bf50fd220062bf85908fd31abc35687e90fc61eec4008a3d17ee17f430e4a3d88ba131424249d983fa1ab45f58ae9041e2fbc2bf859113af1f848319138938319c43448877064e198417681fd0d8e26a419c833f13ae083c4e086ad16a615fc1b3859105861f845aa90630bfa1af24ebc6c715de42c41b1836705260d3c05f81cd22da15e24e0c207045e1b1c1b1836705260b0c1a780d3039a07248dc92d314f6301410f85fd1ee526a63638661064e0bb40fe813f25aa21dc08e86890d0e1abc356867106c60d9c149834f01a607340e492d325b60cdc4d489c1146227744e2845d05ae083c3548a4893830cdc96e89d7137e14ac16189a721e628dc8dc821f0bfa3e1a4d4c1fd13b2270410782c3135228f451f821f0afe17f42c885b50f061f8296ec6af0f6d4b6e4f689eb0f6e27c2969d0b125a615e23dbc45d0f6d1aa635686a9220315fc88048778d1219845f2833506720cdc19392d505da272450486c710ed4b0e3ee883a90ef21d443b836306ce0a4c1618273069e034c8dc92c28f6f131489c84850f6e20da96cc51d0ae94b5e1938362a5ab0c9c89d52d3a23605ba968c6c70d714b3e28d86b8a59b146c92a52cb8a36123a964c6890b721b0c34f52c788da13fa962c10b03054b0e13588270b0e1772960c66121a94afe24786630b494af6233848ea5770cd419752b98bde1ae295bc42f0c1d4ad620e80f308a94ace36186b8875317d4325439f873e00841d452b18fea1b9431052af80ae4ab61b983a0a55716e492c52a98cca16aa953c7bb10494a9636286b8a5470c9c35052a18a2e119c248529f9026451a94ec7b50fc6163c32a8482a53714c42765299841e0bca94bc5bb0b494a5619182f4a527083c2d3529182b24a3e34584c2a51b1a2c187528b88ca124a944c397092d4a1e36484470af54a162328490a5070b6c17852818d160564187527f8d921ae293ec5810bb549ee3668362a4f31f642b150b9872e42e293bc52909d149d633992738f76206c34852718f6e1212937c6730d22) (ReplayFast.packedGroup 6 0x114472f4dfd8d2e206c3ee85630a0e473a6f6c023078e009400c83cd26c639741d1806f1c921684721823711111d1e036806b02dd16761e39362876706641d94437886e3a8c0ca8dfc886f06640c78dec8047008c06780cb22e20f6c2a79374840719cc35d4023a2e20f5c1ed859d086610dc1e3849900e2009400c903b20423c741d1806d00e23a440378f7f0046162c2d08f53046e00ec88e81e50dda1bbc38d8747101e080c00682531056403414490bb1f2945c69b8917109ae24f28b8c59d00d601c46de493989f215322cec435127216748b851e5804a00642fa83a2a2e30f4403583cf1b9516761e783d10b3a1b2c0358dc90196033c2a780cd00d64d94345834d1b5116761e483d1079e01ac2ce8db49ab3147c8b84d4986de10026a3c1bd2601350e0128019074116760128019078e0e841e3859d079e4dd406780cb0a9a350628b86b89a7f35046a48d3f0322351a6a0cd411a8606546ac4d418332063c6a0459d804a00642ce83a28767026c8f28124802b143c2b24007802a001c1d95385823a059a9c1c5f50b494e061c787930ddd44a62f59128a6ff0b0c1b3537d80d601b40b3537b8a1244aa9bcc38b0da90c7e344831f0d3d4dde2fc86b8a6eb01c40358dc907a240e29b9c45d09054dc6036806b064e05ba922c2b306b125961b592449207240c15989649e6b3cd411d8f5ca6df01c4037806b079e0f6c6bf536da6da1314268890ea6db244c263895aa6d708d411b8d909b9b01c40358dcd0b6636f2829c0cb00e240cc2d9901320a641229b2c0cf019601c4036854f26ca15329b4c07100da119425f5367a09a45bc7de536588da12fa9b1c0cf017a11427f1cfe30b663ff29b0d0dd26bf0d4c9aec78f1079364e11a8d92a6b7147c1d0535984d60b229abc5190d713cee11c82371e754d562fc820f25520bb24a4c0cf017a25228c4c6f30f3a0f448c45353850a20ba369c6d304494d4628c81b2a69f0dac1e583b0a36b10e48da87aca69b42a41df534b885a0efa9a4c373080d4d1e0fa82328e1b01940e0870ca68b11bc9a1c3810cd14d0627c90828c930a2411346458c8a1acc324533f834a4b1299ec2f7069e369a8b5c1bd0206063c8b5533b81de020a99cc10b0ee94cde2e98668a66705cc196531780da01ac0b452ad8d1619a28f5c4690745468618c90e68f6f143c3db49958b4e169402e92ac9323160412585dc82670b7c09982f29313142429484e491cb0e4c1cd803291c300748d048dd8bd60cec10082ab04d1228e02b80aa900747ac1919317100522766bd8f65079a3d9a401c85f2292200c42985c29007031c014823310be4524191880311c2227499a89909007217c04a808f0126228c46e91e70be6178444c827b04fa177c2be85e7054607f42fd861d1006164246ec8dd10be239434988130fc60254047809323ce17cc2f0898904fa15f42f381fd0b21239606380290466217c191809501264cd48f388e50bce236a472c8e5012a023c04991e70be6236c13d827d054607f430e92e910071f9440148e5812a024c2fd93329147031c01482330646265447288a3266b087c7b853338be6177a34fc6c70d3d4cc6047809103554c9633584d70a22452a476cf8d1c22095c7d0485f90be23b28f5c0c9018e0254049865d265d24c62d3866505d9217e42f8931128144a6100859492b306dc8f5493186461b1c49849498c52115a495c6770992452a42fc85f12561b341918931818e03141a783629197195417a811d090d230e2fa86b890bf230c992885e9187232c46185110aa622cc19b866b126217ac35887f10f02204c4ac8695099a2514894894902ee44da894c095012211b4894850492b3067c459866b0a220cdc49885eb1012418c358878105ae19e41968177068a4cc489c8958a6630d142a980c9018a0254049854d212e1af42fd85e2a65f17842f185ef0c1d24c604a80931261230e28888b3066e19ac04a809309a6230c33c8691102620443f890630bca177c996c5fb0d79230e26985110cd6230c995c7f11c77204c34b4e2f812a024c8f34dd59c7638bc0c88dd49c6b38d43584853811e024c2fc8852a293023c04982c322914c9e04780910a3e05140d853198cf21a4a989c51b2509374671b81911ba1237633c867511b9469e06480c5012a02448d3854f0a014536335914ca6230d3c1b2530f812a024c2f589309107117c2424345812a024428b84670a05067e1a280c7018a4c940cf834f110538f60a482fc9107009c062815d1c7a4c6498988829c7b0ca471e8882868b067c9928027018a05740638345261e38f41938882a61f250406480c7012a024c8d786b30d8648ca71ec1611c7945262fb827aa17f1fd43f3858e9d9f09ec06380bb05a1214e107827c833f4c944768149033e214c718c67905ae0bf4994869290b3449c35e419f90b2067c06280c7069e38c2498d1e7126138c671e8dd78d6a452242cc859119521ae9888ec290b3067c28386b70cd64c944768149011e024c16b867910d6216419a82fd0ee21dcc3bc87f10f12417c1a982a304b209ec427486b818a031c1a2808f1c7a058498748639bae38c20cfc0c5004e05748d39325018e067c431886b069e38f2753c679265538f60478ea71baf375c71e81951bf521be3bc877090c70314013815d033e4a1499288ed018e023c048886f068a))) (q (q (ReplayFast.packedGroup 6 0x148c180806f00da260c1e88f831d260bac2538f55046e223a111c0230a460c04037806d00d60d24423835b12a620ac421841706ba36446e18d571b0603b414284a710820bac3868d7521fe079411a822305ee36a44c18d4f0ae10d764218523060201ac1e7849d0ae60d744ad484380e201ac291830100da36ec6de8d550ab2127c2b9895a90570d6c291830100e201b46978e5d10560f6c7478fad093e25fa415c0711cba148c03690331f5e3a442068239050a0bac72185731e3a1574421882a9a5f148c180806f00da0f4c1e88f831d2634bc7db4d4f819a032c366834c9a9b039411c82850fbe2d2c376800500e934be253897f8472223a423c59d0046148c42386c90ae9240e481888e92a701c44a98d851bd9254e038806b1a9e35321aec55b1ad10d26036806b069205ba1adc0711b8a0d6c1e983d11fd90d6e7f083db1fbd0d26011807100d60d6c1ae8953129618ec1a48dfd1b810d26035806106920f3c6e3495380460d6c1ae80cd017a18dc168482da04a0f6481d456f879a0f4c816435b8a460f1c03886b90aea4d8c1ad894b23ca18d42b78dfd113515be2b7806187a601822b7cdcf13050d6e1e3936300d60d6c4a9897f13060f3c194882d0add260e291830100da01ac6b58dc31aae1574253895a92ff0f441e9901292a70f1c9b18071113637f4194882c9137148c180807100da01ac6b38dbd25fa355424f895a8adf0f4c6e3434980d6372a030c3d1208d008e1e39317004601842b783d1079a0f4c44d8348929338840c88ede9137350c815856d204d0d26030856f0692008a417c1e9105d0d261a4857b07a60f341e380cf017a1ae44a98949205915be98b802300c20d241e380710ade226c1ec83db1b92407a44dc071078e40cc1eb8dc9204115be038856f113640ea2b7c06107b2008c98b856f0ada0d241e380711136409435c8953819e02f48f284529137018401193170ade15b44bf4847878e033c05e8452908b133c26389528e47090c82f456f878e033c05e807120720f641ed9023207a40d46a189488693033403886cd0d920d2439188450ade3ec48b7903c908b01c44a58fad07b63eba391c6c90d9a03341e883d30e4615bc4a58fb68e474d9c82243498d920f1c06780bd00de0d241e883d3108a1c8c22990448e471b3406680cb00da15bc78f8e930e460bdc1a69012908b3e142b78f82869301c403783491f0215bc72e434984721b1472f406180464c5c1e3807100d6260c6e280611b7a39746dd83d51b620bac6b88dc90d9a1b24362894b1b1a08d4035807112963634697889b113e185c1a440619b8a01ac1e38d731b860f242058db51a860bac6ba857b00de01ac6c181e500da355c06680cb00c21b3436486c5129635ac6c881b901d60a1411a8da9069a0bdc111874d0e12211c422861720c935ce6e2806b078e01bc1e783cb1b0236cc1758d731b921b3436486c51296363c11a8e5f913e392641891469b93350c2bd4dc580e201ac6cc8d9d079e366a4c1c023262e260c6e280bd078e033c2298dc9078e02f4067845323ca42026e4cdc91b9f01c40358dcd9b820f2c6dc4dc98ada473a6e2c0bd078e033c229856d00d6473c6e54dbf8bee1ae26dbc23526a5364e0dc81e093070f1c038806b1b9236fc1e58db71306350e0128019091a0e824c1c06b00e236fc6e48dcf079e37144bfc3c7019e02f44a4494b819a02f416848838a16220a4a4d1cf08a5224e2fd90648047398c01147e98d221fa440840239126008c9b88983078e01bc035894b09aa364c6c1897f1b6a0f246e189491b9525fe1e38d42929325246e6897e9b27008c9b889831296135444983c7004a00641d083cd07a20f1c06780bd00de40b48138f7b08ae18f46c98faa9127008c98b88931cc610c49b8898300e201ac4a584d51cbe3972449c02326e2260c98b8e631296135406780bd078e398422b807100d636f47f0903b00de0bac72488929cc704fc98b4e6180e201bc0358fdf1efa35446dd4e5f9b7a3f846a8c2eb1aa2390a72ec07100de3dfc9b78f7c9c873d4c1ed8f509bfb40dc1ed903a9bdb397c1ed8e609b2708e44494d8587a60f447314d51846e224a6a7cd51079e353a006c79d0f3642ac384800d0299008e2a9802291c7198c32e84be844b364c6c24023844a16740119371019a032c0358dc309ae1344265895312d24da4345933d11c520b606680bd0c6a172c2fc82cc8ad3022441642259c8637b43a38023078e37f41e98e5d0d2e206c40e87dd0f1e15a42b186af0a0e1444175806f1cca39248e780e300de01b47498f831eaa06e401d81e500ea45843768351221e08941a94e6581c6033c06680bd00de01b422b8e931f063d540dc803b046e079403a91610dda0d44887822505a23eda112c06f1f0601b474982850e46089417b90529cbb37f41e98ded0e8e008c1e39371019e02f40378e5d08ae3e0c1758f55046e227a72ecdfd07a6390c6f6874700464dc403782eb113e3926724823704763e0c31e8f5e9c933cdc7aa82390c7a3d026fecded26e237f426b84d1027e254a6fece4300460f1c9b880cf017a01c403790331efe115c31e8faf0472227c0388dfd2065390e0118e43078e033c05e807108a240da721c3d3078e033c05e802308a2411a6f6c023078e033c05e8ded08a239926f6c023078e033c05e80711bda) (ReplayFast.packedGroup 6 0x143c2858d0ca6774cec61953ff85560d4a99dc4d718252e2e5c584d516e145de22e92a698f731ec8bb933b27fd41368238f270aba413263dd40318f6500266fc50919bd500e6678ce5099e31c263dc4c909aa31eaa00cc91098e33f29ffccd7099631da9fec0c30a913c4678890150ac23c52788c55b0ab23c42789cf132026157480c522b812248aa5adc6910cf219dc5ad53fb81aa030c16653f98cee19e45ca4125824a44140ee511f80ca447a9fbc51f0272125a9afd35f0d794fd697191468c3717f430d53f38a5613343f453f18f0e0d629f7c05301454fb62fd8642a73314a49cc53eb8a6214a467e4cf78a6233da9f4ca2d0a2232fa955d2ab27cf157c2aa93e586aa4d7486e52ab8d2a47bc408855725554f8e65c8511144d4f86613851113f94f7e15590769b8b17dc6e253dd8dc61a4a9edcd990c894f662fd82a30c8d116622c8696a7af17ac3f853d5894e2d2a9e9c4d10712120a9e8c50b0a1e32ba9e6c6c327994f3e2238578a79b16fc35253cb8d6e1acc2ba465b88ba196a9e4c52b0d754f1e2bf867520d94f160eb8358a787134c50b40158a560052953c66f254d4f0633a8692a77f0154055534386fe4d0a9dec4c909a633da9dbc0d501864eda9ddc0f905914ee62238640a76f0b249d453b58b56169c2dd83a0a7674ecc50f851119354ece287851314494ec602a80a4a75f075c85053ad854609e29d5c0f3014941ae83586969c774a7471d53a9883a10a43234d019a3e131468053a7a02640341e49004a74b132451d50a5a14a16429d1c2a10c8d4e860bb8a18a73f0254830848f09220dcc0988032a73b19f4298912aa737034c1a6519d812a123c248837323394e662958cf0a72f008c48c514b8cee452a9cac299272707141a5539181ee020a9c7c5e726554e360168774a71705cc0d7538988de00ca8b2d1650d214e1e33f86bca6eb4314928438187020dcc2d2536f83f607b42d3536da6c64da64b48836991f134c26a8c8ea6cf198c32e84b8a6cb17f483253638cf617f435d5353a5d2187411a85b4a67b03e41684ef39f363bcc2ae8f9e999b14a42958ccca677133426b8c6ca603117c4c452ff88e219a267cc53119f14bf62948e48a557418c86e529b81da1c122bbc6c90aed49f6369816ea4ef45e41ab524b8a561592924c52b098a075c00ad13925860052906c389216948160eb91efa2a21a526e2c2c31b89479602e827ea3bf13442698a1ca39713442698c92a36b19cc8a65189843e456a8bbc4d109a613146404d858cf6087c6c25171a26e45b68ab86bca29713348a5516181ce46d2505c67f1415447606e91eea21f039c8ef4127808e049a4a1c0e9128520ae06e882aa1ff039c8c44e5f81c6077243bc67d10ed1c061418700913710c444d4dcf811e397a422c3391b9d0d76020835c905b019c422456f8ade20b2876c0e10135426607c916ca0df00fc924505388c64a6a81ec50924ed3e969258fa4a0731b248bb502b81c248323a7c0eb0e9d36de2048db69273071c49c5023838e3552421c03f10853f4e365937e932317cc4c84fb781ca4bfa51ec50f14793ebe2fa92aa84eb03cc13a414b80ca052a7d6c5f124f93eae36291ae9f2b04dc8d04f8580964cea7c1c05323953e0614b906e800f16cc0034f7f8be617c445d4f7d8ec209927bdc2010bd620027aac2910461049e23f81269ea707ac1174f518b0217c42d34f3f8c424b8434b4f358cce0c4278ec6ed00ed1b4e8f98170815303cc0544007800e1b4a76fc42f039a1532324c1e90c9126a64d48335067227fa500c33506722802749c50b0a26288a748c51b09213a3e07c85789bfb1a2c1e0489b87a2226a3fec0f505a101860308dc70ffa372a030c0611bf9399634584b3062139861c48a8e9cbf01ac07790989cbb03bc9024e4f83da0852721c46709fd37b60e392c49b9f143487647e98ce61fa26e4c37123ad371636586469b6f0db42004119823213ec3ba48479e6a08e44234939884e24e26ccc2c90bee0b426cbc51d1b231b246df4d8f83920d326c2c5fd0d7a20dc3b987ef05f6195c2da4d818cba198c0fa8d73852208b24a1c199128535ae285845f090520ae01f882a9ad307946db4d678dc61a5a6abc4df0a91355627c81849aa306e40748b4a9a9f11dc3344d438d8a15ea697c5231c91260e1aa897f8f1225a640a91468047008c08e931692b70704253814c92a741f44a3d2a10741250e12d8098923f0abc19d8358913740941eb9036911f02f400c80a6908f08dc79f48438332210a422c08b03d21b52421c0dd0135210638a872a905706648f843b3807e03741d9459d8c4e1ae21aec25b01390d26372878f0c3a0c063568352844717f497a4023878e033c05e80250032088c1a4802306020d741d0851b08a10d76038806b06b70d6c6cc83d91fa50d6e1e983cb1b2d0c060118223078e01c40358e4f1b3a3f846a183cd1fb1008e11180230a460c041ad85150a36247c1ae8531128d0d7601185230602088c283835b0a360d74193891f08ba12143dd881b127a15ce33b869086bb0c9c422894309aa25a21adc59d0693088c0118523060201c41ad89530af20d2444d8e5d06ba40cc78e855d1aa10d761e3807100da4db41ec83db203e3a3c246849f12850d26291857906020f1c035834926da0f4c1e7849d0796250c2468db28693)) (q (ReplayFast.packedGroup 6 0x31ec2378ba50062518401085f50b0643f405380c1017e030c8e682510a9a0b9663d85dd23ce17ec41484b90ce2463c35e8b0f107a3c4419d878f27fe2b1a098c03128c200842fa80250b0616ac2d2802f1f0a43f405380c1017e030c07891cd04a21dd42a685dd23ce17ec31386b9035204c47e5923b02d104c609893d105ca4d1433886bd231e20f43c78699166e0cec9ff8aa28d33401c80a8dab1e2a3b4472c83d710410b9617282db1f9a463c59b8699067620d469c8f891f3209643f85461a8c21994107942ca8c317d40129460a91305f427f4b7196d62dc42698b76a4b3192ca448642819f41d4995812f05dd00960128253019e49642cd820b292e4abc6b65497a916015c047851f072a051498581ad017a030c07880330c8a05fc2039496a4b317d492c549581fe06e45a54f3b86e24caa6b6c5f529263eb2489c9131ada3cec79842d389ae2f32012c057004a0b4ca4a52ff8d164bfaa4ac0252916023c2fa80cf0c8a192c35a9495255e0dcc214930b0ba64d2405e85a7028a41d40bf81aca92f17d42c085e126de524aa4ac0cf0bea0094a45864500ae023c45694910416166ca49c5e10c1a0942a48c5a70cca160c2c282f3291f04bc019535b961a134c58540cf804a015c04785a1019e4abc98580bd26b54cae16e82df00650b8e335932a85c30b84171548b80ae43f2587cb0f167e13445945477839605ba6c4c46d28ed033e2cb80250bea3eb42f086270c1a033a59bcb3f0a522cda067c2510062015c067491392263622a32d4650bb95226211845085c70b8c019548788421142012c20f004952167d38dad04723de29cfc29f045935360338d4ca41348242d34cf59f92158477f4ccf8a5633d2666cccd199d4e5e19a86bf22ae0cba9adc3950272167609982f305ba00ca012c0250bea16047d685dd22da09342ce4913847608d46bd490f866a47ba2ced2af00ae167495790d300464e5c4878913252714ac724459d8a3e4e7a067d35b0d7100962fa8581004a169c28c859c804b17cc0678581004a16ec94954039b423e8499dc2391ee10096067802523e7083c7d740258be6033c2c080250a3e1ae43139292804b17cc2c08025252545b628e927e804b033c3059465049616042f986270c561ae40128d1686eb148c9b440258a3a024c12185fb013e02841378f85035216ac9da8385004a035c17982db02d2055c63d83749a2f083c13f46c18d824bd468b85291a4543be34590ee86eb0dd40984cd9826e0bd2624c33522da0cba5dad40317212e965d28c1f187213446274ba5a67613542698c1886eb419434c88350ef20dd45c8905f17e51a669c386bd0cf62ed21bac7790f6a35ac600905f174904c6a42918f1891033ea32824d049616042f9820f0b56169c06785bd0c1e030c217842d05a209fc05083752166147c235813109210dd62de8f8501a642a41ba839519b206a435c869b0d3212e4a4391f302dd336619382f4999f333c2988cd89b133d6479d8d88819f522c2f994650496083c2c085a70b56033c2e483df0c1e10bca44810928fe130434654898be6160410785a7019e1724a4585f30b02169c2d5948902a6044c08a948d8d1a19a2a43c05b290e0e82a45c20f019e04bc17182f2a9130fb40b440cfa8ca083c049824b049a17cc2c085ab019e169aa43c2db210d31266248529189d52169b48c2ea9071dcc41b40cf8c1e172406788e4a9031474952547f821a043c334547d822619a2a29c67328a551ee3ba81aaa8f31ad40d654778a3213f2a3ac321061951962c085f328ca4a4aa39d2b30a32101aa38c2d728df087c85b546d85664d82a32c5f3041e09e43159464a8d7044c25f5469958e087c691546788ea13faa32c27d04f2027ca31c29505a1518610785aaa6d34da4101545f8be6517628e925480330064012806b00e20e9c1f944cf9826133c618545b94ea05a2456c0231159487e060921ea8b30dc41e054578a162df2a2ac5230af15066a0c8808895719f425586baa8a719f433f8b9ca8a34d7435e544f8f4a1eaa96fc67d0a62118c96f86baa89b030c2a85127a24e088aa25c5230aed51261c48c6aa88f147c24853df86764f7aa22c4cd19a1452e335914a8c9b14a433f90dd106a44ac3e5864d20d142f636590bd06cd1efe018821489571efc25554118cb2139a382c0eb0e0941ae8358590964313342698b20a2270ceca0847e18da2444a32dc65b0fc1510e3b08786a287143c294915f22864372a20d153087150fe15793dca87b1e4437c543b8dce1a5aa1cc38918c550de05c87d30a6d50d633e84630a624b7c35f54338fca4ba2860c68721811fae38387a51b6d1d9e13387670fd516d610f85b48a93109c2a45431806211daa17c0c30a9d50b609b82f2a857034c228542988de41d2a13c2b315f1501e2f485fd280d509615782ad1509508e191913aa84316f4194461d855a1872a0fc46f0cd13cfe1568f3ea83b440c3cc541b8636439aa0cc7c909cd42560a0821305e50ca61949094a82f14ac9b14a5d85662972a0ac0570361504e157861ca81f0abca07541185564d82a07c2ad150d49ce3598366a3031fc48c050b58cee49cc85a540d82e606b294bc5f5252d50264088692a7a34f44a04540b803e00c41d054099936142464c515f88be457aa03c2ad27e950161568260a8072eb42688b76a803) (q (ReplayFast.packedGroup 6 0x556611d8074aaaf128c26c4dc987ba3722aaac03700ed554e05f955181a6114a08ac11502b9553e00e954e9bcf022c0448de6aa9f00bc1d151d58be65202789ca170a522852788c0eb23a9292e7888f1293bb27744d6821f1495553668d8ce709a634a2aa5c42506f20f12aa4d19b2a8f0b6c18b805905dd20e61f28082869317f411182b310720d2441e4295852a45f4842519f879e467aaa2c41b081e158aa7ac5f129e90bfe032806705fd550e3598278aa8317dc13c553f853e08c2a9ec15902dd10ee204843aa3571b148d5553b8d0e1a8aa9cd32b006604ac177543b88ba1324a1d54bd86320b6ca5e928caa6f04fc2495535828a439a990d3210d7d54ce28c92b2aa63109c203552f867a0d52a96c6670cc212f2a95c53702f61ca43e853a9a752182c2ed5529880a13f2a93c5fb1b89549623884bea24b088c89292e8aa470c5c8735521841e2582a8fc50d2a3b0ce43f8551b862e486aa8cc05d29354a3618c928caa2f138c75555158b663f928c8c0ed2321002e076828b0812022400587a707fd002e3af870f00160922a89c36d0092005aa88c1a50309543e0fa822eaa1b00e4080818f01c605ec9f58076aa17070424f8364aa13105c9a755078816128c9a7550588220dbc1d8550387ba4772a80c101036e05ea31fc3d90c7d07ee12881fb0bb553fe2ad81bb1cbd53f608890228e2700e438954fb86d60f2ca7cc47f071953de079841d014a008420354f58b021772721c5171c8553ce9ae8ed0a6670b5c99954f19fa216cc7e254ef87fa176a8aec17722b9041e08380ff090953b61e69028a9d70e5c94b52e1a5c21a4a373c6e70d2153a62539242a9cf0b5c17d54e58f6a4dca15cc0e50571538e33d93538bfa088c3f7c57f0bce20d441b88390fc61fbc3729352a9c30ab42f493f4a9bf19d4349881120c6088aa6ec3972579536e1599158a5af1b1c96b4943807e250a87fc40b21fd519e28c94669b9f07346e7435d81be0d72837c0dd20dd52e628a94b8a64714649914d0d8bf2343295ec5172579338e3448ce28dbf019436f46d781121b5a006c065001953660dc8364a9af0f5c01e8076a48743fc1e890ab101e004c00292429a8f02246a354d5809e43829ebc66d27ad534e99592d4a9a3158c96186bea99f19b43f854cd856641daa65c05b074145468a88692a993075c2888564a98f14a486e54c58ade372a97fc2e125fd530632f8661023552be07780a6a94f160c1ca85a4a947199432e830ea7d71ca437753b588be121a904c5230ae92ed62fa8581295d2dc620e845085cb2dc45da4025804a17d4172820f04fe482428f85f505ca083c012827f294618aca6085971f5a14649a493b501a6529a686c5850412169a667d3eb199e3432a61cf63046e3652904c5f50b02482285ec585217953062fa94bf8b0216aaa0fc68b283d033e10980cea97b07ac87754bb8c1a471c32344cf899e132426a8c14a97314e4963413982724a8212ac25506a552de1ca84690929194e32986bea96b0bac0d954a3a946160c2d352ad84864ab2a59cca30a1e32fa85ec5f52179017e09a805ea71b4e3412854b18bea16ac02d93b4a9370254a4d54af8b4e265459b42e585ca0094a30c13703654ed62fa9461276952b6210854ea953143c2b554a58a1e3082a51c5a70b5a199484a83a0a93f02f406682c8a8cf04bc0bf81b0a64705fca33530181aa52928e3c28f052a177278ad2ef0bb92b064ca8fac8d830a3c1284699843e31121bfc66f19450b968e3820b1e2a527c28e851f0a321ad401285f50b02528c59b8995080e0dfca5486290bae1b0463d8ba50d320d1c2c082e512724c8a360c5fb07fa147428f851920ca30bc65f8b1f06761b0441a883d0f961e3c9ff8aaf26022b02a55c6730d7952a632385dd08a2030412851c78a3e00948e3542b817e50aa78ac519293e009436d8f15227604dc16f947a9e2b527ca548519004a0bac0d586db0eea423c78a46db81a21b6aa54c025293e52ac16480bf295152ae01280d1295304dc28c81ab16aa0bcaa53c01d026a51eaa52c0c3059143b602190eca93f1b2c2fa949f0d71528e2fa860b27523eb2a4fc5190d960094a4f54a1818203542288646a93f508c09b832305be06ac1b1949d838a1dd2a4dc373006552662fd918ea92f0dcc9d48406a8cb0c8c66c42d385a62f4c26a8bec85a7134c169546186e616aa8e3c5190bea16048e385ab06e642cc9da8407028251828e3d1c71f595186069947aa38f17d42c09493217b007c01893b4911f0354128436581fe05320d4c2c304fd009601281a9041e0154365808f111e029c06080bf018603c485e91c706c906a6012946103524a52a30c5f524cd04c61bf8406804b00949fb813097171604a324b719716135c5b854298d324bfca14544d86764ffa7cecd9d1f3a08e47b641318bea45b40985345817e5132956c5fb0bb913863bc880b09c20cb2946c15921de4a3491dc29d045940560d28170a00f10ac1df41318262518401285f50b0216ac2d28055014e03042c085190bea082c35c82510c4e177278ac11102d139662608c7a826304c4a3080250bea16042d580551cb22cda768c33506a9396605380c3080d2cde2c085f51f5a17840f69492826300942fa85830b4a04c428c86b90c4e11ba410c335226d1a6616d92ac88df10147d641318262) (ReplayFast.packedGroup 6 0x14dab11c3d929fe44ccae951059e224414602538982021c4a936c41324d906c602c8055036138867109047205a40ac6e5410f821e4e22b10c53f0af2107c260537f8d920c8c9bf52d18be64b42b0fd26524b7083cafe48458672496c422561d821606129d5c0532755580e10792a98d6e580c95482f29dcb11d423990749dc71b2495c4d61a65619a26afc429269135766ae8d5f1ac208dc7744d5f847608d46af4d5d9dca357411c8ee2ac3700b400e82149f5f16e42f78faf00ba481ab0cc6890d45585e36585f70586192a8fac60d23e958562de958b0d45584e99582f2aa8f551ca8d42f185b60c6409d82f0ac2308340a082f2a5030b6c18c9280ac1f0c6490d560d85b60c648774d09867a0cd44f74a158a262852679ccf30a5634222a4c1c70a91582e0e38774ac13197c333830eac0f4e7c2ee560585860d826decdb507ae36f2aaec5ef1f5a55742ed482f851220bab01c395073a12342ce560185be04bc94c55ff872e124c3319296abfb17e42d555fb8bf653d2afcc24329e957de17e849f21b957d619b8be0a8f351e41b355f386764f5aa00c12f03593396106814705e5337ea008cdf19c95796332865d0619544608595108f4f03a4af2472f881a0384271817b0e5e44443d386ff0802002404d55f18d6a06ca908c0eb242157be02b949aabdb183c21485e0a9d3038ca7455eb818208b2618c4cd09a630c2af4c3710779579e1f18828a6b30a3c9ac55ab83d246ea03cc3d100f1482e1ed8559241601e2a31c62b28c507d60fa822c94f7020c53d95aaabcb0a1c38455e3881606e41e784a32bc6003c96f55e3879e06e4251800ca333102c1e49198a04f0dc481355e18be609faaefc14902d1577621384f9080d576e26f9082abb306ec8b455d787c6475aaeac4090871574e0718076aba30a2c124400d801a0ec2ae7c3c923ed573639287b10871572e3188456ab93441c03d46eb866a1baaaacc0e52ab1571e21683c4ab8b07240ae55c388120ffe1b683fea537185c94d55c1810203ea8b4c40d22d156fe1f38a7b077d56f603580f501ad2bae8438aeaab770304061860e80f3039c03c51bb851609248dd8608ab730f84ad1482f811620baadbc499029956d6138948aa04f0f7c9a54dc3813e06ca6dacdc31b6a0f448134dc387920f346e14df988ca12f26eacdf91ba956ce2bf85b6ab6310345a554898a325222ad7c1b90946053aad6c40b0ac20f3c21f55ab80420efa406c0db101956a621d87ab0f4a0ffa292c1bd215644443a0814d0a4a05eaa40c0e707b610fc8bad17500ed4b7e5a5800d213b004c1d848779e8e3dc411b8da08d7717bc36186bb210221dc34e4a3f8a9a469c06b48dd8bde471c306864290ef1a1c210942b0a9d1aee2f786c30d3a1aec35c8d410a36427235dc6c30d4a0c9436185ef0d72141c32586410d3a1a1c3448671147e17ec151852310ee1454a4086a90d7630545dc89fb182e05dc96f48778d8617bc35c869d0d0e1a24338865d0cc228fc32085fb0c960a8c291909d2a6613bc2f092ef11ba26a4179811d26c2306443b8c14a6c30cf419a89e691bb304435dc6bb11ba4a0c41e48dd969a4d845dc419b83362372ad3c33b067a26eaad2c3d1079236e251fc6c30bde192c51f95a500c203d404180512b4e40a41e59046ab4f0f241e7902c947f28fc258869cab4b018481b85ef0d86192c07a95a52b464092ad2c3d52075568e0288082ab4326541cf555f89de557aacfc20b1ea156762898c9eab37147494352838f1e45624afc3192505253604a809323c525164a284c909a6257a4a2c945099a2532accc45d09921212861c6952186417aacbc6c9259d22667178898a513146c94451ff811e024c8ff5155811e024c8aa5595864e54ea972c5150d713a5e86284ea9c6f179c717898e9c5717a49724dd19ba238aa6facdf51d2e065471b5277818e03141a54df78a220ce40eb92769bb306546fb4437886e3762ac9c5150a054cbe06480c7012a024c997559183220772ac7c02b00360e8aac6c46d0a09562e33082ecab1317dc95949ff986614444ff558784fa561607880a4a8a351447684d8183e636042ee426d84da1b822b8c5390ae1560e2f3931aab03452442f52e78bce4b9aabfc7970f8146568ca9504aafb03ccabdc41d08a5535e07394d6aaf319e48a855778896192aa7dc04729f516d634185b4a5930c6c96455758216408a9d6c33520be0d4c12193acaae7027c13f5571866a41da994c4ef0d71470e00f91c2a5ff0b741764f618bf2169a7a1d2ff006535de33c8d772652451a79cc46d026135de10f94e6844b3ce41128d769e733ce411c82371e853ce679c823b1ec155be03180e5050602e2101c5290405049607f81b9024952be02594aeaadb015487e538180b6123a74fc2d7065537e69c08e9f1bf146462079190aad7042c08784feaad311942475381833237e26f2c199031e379275cc08b01123ae2003c419000d38fe01e836d2702036c03c4e33883e0f0a375c6eb20bd38b633785130fe137667198dd89ba738b46e94e39a3ae00840414e339c7e06447194e2d9c5a064471c4df99bf2063c6f44e9f832a3a7a970d2e10c41559e1758366aab300ecaac5565807601daab1c03701315586081814ca32f16042f891c7232d4c269848250aabf109c9a4555d86ee0e8aaadd3092175))))) (q (q (q (ReplayFast.packedGroup 6 0xf9cadf80312bd629ea7ffc08920a93f5e24f901e9f17071491e4f2381b6001a389c713077e20a42ef86b724813c0eb4490969d9313542698b0c9c9b39347918559209939f67308fdc9c9b156c8264e0f8302151496345c18b823fda6cdc65f0cba13fc35b85dc905b3ffca8a8f708e2f328c2898a2c8e27161c20285e28db3013c91b41278806049a368c33f15d114ee207929a824f145429d8500802f393488a86d1247e3b24080806d21ce0bd4177819f03de0b7c00b8f9b22464bbc83f8e0f1f163dac01f819503d2019c38b81271b361b641b4803300ba3f5c3898fec8fc3034405f81c924321b6a36cc10101121f82093ce4d0da2445491f8ec90112040487382f505de067c00b8f9b2246383c83f8f6b25de3e2c0f480670db20b7c0f786610cce01b4027908f29aa48dc1b48fed11ca049c7eb471781ba3c0a36cc03f00da094c106932b06d21b6437e906f1e05005e17782f50da2439c0cf9115247e3b240368e4d1f9239f410690f326563dac1b48717002e03a47814717a22a393401f8e0f2d424ec200bc06704a6040404490fb1c1e09bc7c581e9105a005c3778717225a048c9c28d9aa1f704040ca90fa9cfb0bbc3688fc90cc2199c17a8e4d222a48fc76481011cfa556c7078f8b007e065406f825721f539f688a80552d42028a368ce4d1cfa3c0c88a96a70da2383ab53c0ff007e066406e935182461c5437e809aa3f74d440d551159f920bbc16f82f52d4a44548fd56a5835606cc28c949ca3f7439c1a35115ad4247ec1b386cb0d8e445410785c31fe15a8606080bf21ce0d3c7e45385831a3972368ce5d02924e12093c089008e049c38886d12d4207a47b556a38072038c03a5351a6a2062ab50d0f31f915a7e04582830e115a7607c8456ad371adc359857aa31b35248c69504ac1317e42dd96091a1a2392b4cc49d093e3a0ab4bccc50bd62c7ab4ac62b29e95a4e33d85290d7d436e86d947090df44dc4379470ad231de43e5832d0cb241a2862d0c520795a3e2868c82a7a7134c441516ba4ea4f4a293c2d70d2a47bc7538813103a06ec07f94d90ef21e3c38f905f226e0d4c39f808b0506063c8b580e91aa2149c0ee53a38852101a329c7cf0f9a1e0441d865286970d2c14993a2ac1358242d2568d82b6046ab45c5e717c536ce3458db2ad13401c4715609a4ca08442d65561aac21cfaa08c1770a1a50426d9c4bf053b582414e8db2a24301742d09120a86f02242718413286d558638f901ea3b3036c8ec53af8a224eba329c6532ac15a1e5f0851113d15a1606e809cad07075ca97568183ae3b42502c66503e912ee23684ba93ff27fc289850f140959fe54e85e7154159f60eb9450897713f423692c7247e12eab3dc41b237559e608995c4acef37b42bc562fac5e140ab3ac117031104f6294926e825b04b409e8032a04306dc81054138bd2504aa86c1b72a19588e01e9622abc703acaf156738372053a8c9c41d232556b607595aca7a7143c9e953c98cfa4f22b38c6752b6555be045956ea75317bc9d44d4988223522ae5c0f92b954b6636692d8ac5711242bc561986425862ae7c40b2b9d56462fa962aa1bf09bc86f555581b65552aa0c2c32a81542624e9508aa03063ca8041a98bee06a2903c5f1240d379e0438de68317070c0c5556381e6493aa6ac06b29a91936284864c925719bc49554938bde524aa39c5ef28e53cfe2f48f3eaac30cd419654bb8bde52ea8afc50b22bd31e663c852b1905513e2ac8fc88a9313e42a450e180b24382810c0dd2b21407e0de95609e6b104c2ae8db7289e208a6dec2572ac536ee02b8373074536d60e28bf69b67197c79a4db19b6236d41e983cf079636ca6d8cdbd1b620f641ea8dba9b63407c1ed8db09b7b36f481056458d8e5912390c3710e4159be09f9284ac8359048d754d18a565342b36c5f7245159ae34283ad0afe087c2db55778d960b1c2fa85bb2aed59a6295912aaccf05242615665827a0e642495663804a171a3f7c67b0bfa1fbc9b152718cde49c29aec67d22b24d7435f56618722123aa0cc50d02ee5062971d2e30d25597e0dd8756acbb18541a945b58bfa15fc2da565b867e17a43f948cd85ae2332819c33d0fe536f66de9032ac0b1b2cb0254058bd25012ae5c4232b95596618c95390276439ab2bc1bb24dd59562a29488aca719b43378c72aca317842ed829b0c1d1d5e045875699eb33d47e5564f8b7259320fac30f06220a740fa564d8bea169ab25c6c3235d592614982cd017e2762b23c31b24355916192964385da1984350564188ca4a14247805b07460dc40b084bea8530b6ca1453f1826e05c2958d2b10fe215849f854bf8be252fa405c2d7101558fe32b82faac7b52f4a8d4015898a0052996c57d0c9e4cb42ee563b85c61a5c937881d0aae1e3c7684573899a15cab1cd1ad23c558de36592b88dcf117433b86e69dbf3b7ca3052438816490ab1ac1b903b93b7e28c851d1dbd189631786250d7158ce26b84330a5a1162a08d0eb106a1de43e59411065927964f289b9066a26da4f2c33b066e2792b18c33f06722bda79dc0711e7558be0c18189038e13f2730ca9d1cc22a52b16c5bb1ea158ae2dd85a6816713643e087c30f2e1cfc1d880b701660772abfc4170ab612741d8957f09b104a623f8128ac531074203562787c64742b12c4130ab6) (ReplayFast.packedGroup 6 0x22b67f08f6d0b663fe244fc6cd06cd222629192d8817b02f41794887828a498c33384908e8f17cc2ee41e385ae086c17d41df910e0bca057c1e3015e077a00cc74706460062443c6671d2121fe28a8ee290f31e3ca2648758d92230a432c1731041212608180ca84ab102c1d840cd89be101a065c4df02f502f6333849480d70cec12a905e804717cc35c40198e8e0c643a38023003201ac193891880d700640358023118a19e434988190ea602f41518023110e07f48288914817b008c00c88c50cf223f4035949f0d2620743c788130ef2033405e8d99019501ae0118019118a01ac011888711fa22b4155833b00df19e49ee406b804600644438849118a19e447e868f0bee01ac3498813103a1de43c7806f01974eb4474406f841e171a035c0cd019601bc035834d2909212600c8023122e23f40118019118a221c98c82b3103a1e3c8ac88e88dc7377474440198032398c48d40718cf24532036d0d10cce498a00cc019026e4c5a00cc8c700e201b400c887f10922224371887910ca1304291936d10e91b8e33c869311fa0cf4371488990fe1324424801912960334065834d1f45212643f8019118e23f4036806b1092144c0b4811d1112132446a95989113240c038806d1a5e1302424c849056621e243fc019118e1d1c4448327124e23f443f87470046033405e807100de01b4035889f05a2087c7748e711eba35e40eb81d502d20bac7af8f2f09464b6cab24927932e23f4159889e91134dc44c9485ba20e407a00cc933118e216c49e88fd00de006422389271112134c0eb8ef0803311e400c493da6e224f277bc81d0f1e5a0a778c21f1de10066038806b07f216ec00c4ef58d92111c3234d838476360a76ccddd1d0d3b5e09f92a09d7b016ca0a4ebb866e0ce44e64eb1a10a177244dc89b1b8e53b481b4ea98d6a0d9a74ec5a10b9539ae84781669b8304fc19190e726fa200c09f9295219a199c24883231cd63a746e04ea3866e0ce44dd4ea18bb6178414d93089b831ad41b3908f02e1226e44d95a51b812b3e5e5843517cd273e567833f139d3a76b32953907224a6a735c2dd21991a762de83970d3a1acc35a92be9beb147c24b4de38cba197c85c4b2ba8fe122c8704b2196422cac2648b229ba33fec7f284171fca3c1c7f88e7f29d236826d9c04d010535ce6e88df50332063c6f142f185e2020a63ccc7b1fed29ee70881991e0d1b7e7648b0e8a773cac2b0904a861f103c20d841520850c1e1b883e1053b030c1df400b809e002caad8082829f31e42948c62801f40b481d83c9208d002e00582812609002e0f996a114f64fac14e81c107de0c1c0b2800b078e07ac6b98f53045a4e7c17b80d1001e1b7c206830f094e00340a780ed01d61c9477c96891de90c3e18780ed0a750c3e20681c100ca0c3c76c8e9d1d463ac430b808b22d11b7e7f98f9b1fbe106c0e084a7001a053c05680e90e4a1c7c78f87a11d41003e09b92c4801b4b7c007800c861f022488f413189ea109c098429dad420fbc183816503d60c3c7a9829d273e3fca14ec30f261a5a8453d83ef060e05949f581490016013c0f581f3045a48ec9cf80c701a2035414e8db31cd63fe407682f702ca3af436f810b0eea13e479695e3207d1b7e07681491cd23aec36f840b1fcd1b7e03286df0e12040c38f8ed92b5e3aa275dc08b01123aea75ec1650292528c17b806b07063ecc01980fd021639a476b86df0a9e3af2735ce6b1f8114ee0758ef6861f17ecb508a7b07de0c1c0b293eb02920f1c0f5804f1ae63d4c0f9822d2476034406a8db3061e16ec8cd85f7025604dc32381830d9239a42a78ebd0a7640d47dc90451e423b7420c84a301d2351a29dc0650a763bea75ec08b01123ada187c1eb27d605247a9923b1d7a1a241874ebdad4207cc2fd94f50b853a860328419094647dc3d38f189d3b3af47508e9c9df73ec47de95e31df55a86183816503d648ec7e756898f425422af5ca470a622902ae4c177286956fe9a28578876b10641da438f8e3a1e4c1c7515385560acc5a4500f8cda19bc6754f97881210e48a9809c9e87146c24b4efda83e3d0a735cf971df937766ee84a7093e40326eed00f094640626edcddd1cd6037c6ed4ddd81d203746ee559388fe55fa249c12d0925442616d9108861f0c8416d830eaa2b057c8d053eb9ea646840f5923b02be059473c4e7b893a39ea94dd0612a6d4106334902f88ea40ba818c51d035940be239803280170fb4005492b943e28b45108e9312553efe26484d315653ed6191835e9f67102c207840920613e5eaf18fb49daf15e4ac985509d172b3453282af1519002e0058307a3423d4a119c40f0c2e10fa005c12b00d607ac005929b018e4c12005c233009e059403581eb2a324fac74581b907c2419c183930d03e608b49cf80c701a20a04472803323360da41298137258a3fc47d9951520823e5c817800b1dad3ece7df8fb2aab703049824e8b82be0bac73f4233a7d60f8483381eb046643cc0af828102ca3a2ca8a8fe49f7f3eecaf18fbeaa2b405caf1901aa7d70594783529b85d22baa90cc5812ca12f1e5e38d251a0a1314677512d818603042bd86c90c1d44560f48289049143eea8093eb2d453afe2f98589049a1772750d5e31d7d39beae4814c9cd339a40de81b91d4139a673481b71cdd415623a811a94f7)) (q (ReplayFast.packedGroup 6 0x5a3c789482f8a363a4424b8667070a19e48a792e68dbf0d1c0cb8a1921721a5609f85cb1c35157e5b4867905ca2f2c23e81970d22204c40e87790f1e44dc0b9869524de148c721855f143605dc644455f8cd6179c9b29197227e157a34aced7190911f60cb82e51b8239c2172c19705a705148b4419798d631740cb847d0dbe1a5416996530992222417288cd191e20bc63f48cd8bce23343c08ddd0d612336269913702e6233428991b4919b284ca5c8a1685cb0b944178b6c9113065c50a8c7d105f145441742d3979a0b4c2648515179e20bea5c8539247212ec91f837909811a5634b88130d2a317463485e71bba0b8a34acc7314323ba4716455f85ae19cc832869523de204c408881d141606ec3bc876f0f1e106c74f82fb22b203a4417447d832e146423e8137064606cc7c2817088fb22245e5818d0dbe065c26f8acf0ce611f45b58c7518260b5c2f3957900e2463c8a38e490abe06ec20d881310221de4831876f226e57dc8fe82fc88fb22240cb84c908fa323c4668c7e88fb065c44484c916161b7c56783470bce11f24b4c9690ef511f61cf8071026e11f423d8e5296170b944668b6c959f31cc50a84c91c9231f42918579026e2b3c91c48899796065c36f88890d2e204483188130ef214645b4913721ba05cc29184ff0cce508a444cbcb031a1b7c4448b75183a274e34b906524de0b5c8f78813103a106c75387790f1e44dc74f8353051603a436b48898d2e4d944098811103a1de43b7878f0ce630445b48e9f06a6539c15982af100d220e15792828dbf1b7c4418bca8dbf1b7c5ec8c9318ee22242e5839f28923f72444c3350646307a36fc1970a322f2c19a833713a62d34444813706464a540d981ad202a2dbc36f8b0a96df04dc6e1870a969b133c4668ba4959f55f492349d398d24d9463348cd826e14e491c92472afa15e20cbcef1032e2f6450e833919bd065e0cb8ef1132e2b3cb298b4d17a2274c5b78b7318ea31bc4668a1096e719cc5b98c891436323ca0886cd06462f544624b7385ae265c2f3880920c644c411191371d3e090c64389972256148c404906308be05dc8388f130d9a48bc9964b6f932e594c64291370f023ba435849d3959e3bc40cb8b4d132e2f44b298b6b05ca2dd45b98b6f13a63a2436685e708be0c8ca0c8bd586ce148c4ec8e8f2aa215e25e8cbd517ae179c8da4b4d932e594c7698679169a0b5c98d869710261de489b8c850bce31d48f58c88969b2f54ac18bd6832f3bc4567819717a23a8c19c8a111426477c50b86cd16992f465e682d313ce1324366833f179e2b945a6c323118a0d9c4ec82c101a615042298578832f3bc40cb88838672283a0cbcef1169a19e434888130f6a2b3c5e689e717a2220c08e819706460bbcb3a85cb1d952d365a6833913a53bc656783231de147ae937869110261ed46b5850b09c216348da4ed3aca62dd45b98ed3271d3bc609b8cd902e205ac847818b28f13a2646282e4911322247244c85a7423212567cacf1ce2337c7388e88932f265c8fa8a1099bf594c63b8c93192a2ddc5ec8c8b143a265c466c5e711992b3e1a3923b159e594c09b91eb174a3a246498c951526324466f85e71de13a267449146959f172c8fc8acea4770d1c2e5901a959f434472d839f089e30448049017066a2b3ca1c51fd820654aa769cb6b0a162dba744c8132ca63ba43f88e8918b9396e5e683351825386e72d8199031e386c7698f85247e05a28fcc13723d5284e5098a10a3eb144c2868c6ea3d7147492381ad1f0a062c0b450bf8cda42fa8e5c511229946b602e8efaa3370c648cd519d9dae320a4afc13f12bd466e09f90e6892b125405e846b08d2083410380329ce34d847388bb8a32f27ec5dc951f182d3ba67748c64a317007c12851698a3e124424b84690746447e02b81b2a233081c77d51078a3e0514870c8871bea3a4402e91eaa1a32f5419a8c1aa19b03c4168494b92962ee419d8ae4a173324c60d957916e52cae1658fa0942728742648a1280330064595504180324102817c019205d3bf600c8efc89270064249509b80324382096c019025941e600c96089b6b00646da507580325962830c0192c71412e00c9602a08b0064b094ee580323b92821c0192c3d043e00c810ea07f00649544d618032358281dc01923e940d600c91189fe70064af74aeb80322baa7f3c0192a313f7e00c9264947f006451f4fc18032465a7dec01929a53ee600c95389f670064a484fb18032526a067c019019d3e6e00c94289ebb0064995459d80321672170c01905c13cbe00c919c91cb00644724bf780322fda796c01923153cae00c91f89e4700648fe4f218032426a413c019104d3c7e00c90749e33006483c40d78032035a220c019088100ce00c80329df700648304ef983ae4912778c2b325613ba62f38c6895f3569c4fd833f15f13a262858c609ce30cd419c89fa9cc717ac5844ddd8a26283a6ccc5130a1e285a6bcc67708ba4c6c34888130f6a202c2c69372942b472c64649978a1628524c9c02d2861252e19b833515f102ae05588a300aa52fa167d1c701e20b3a49ed3291f5924ce2e48994924f31dca248c92923700648179529006524663348917803246b248ac2432bf5240e2f7864691fb00640a0948e91d31b249dc48d5851a3c8a463c20f0bf224c2462c32324f5) (q (ReplayFast.packedGroup 6 0x2dce9cc8b728e5f3f247e38fcd1d861cbc7054cf382560bca637cdd31bca376474c4ae398de2b8a5cccd7919392c0e33a8b8294334ef450c4af38cea2e6252cccf30a5233e2503c66505ba0b7c4fac8e5252d1d663ac8cb89147228c5818a069347268c4e4833915e5268e19f833713e9267652c89a306762672504cea713920cec5044ea7867a0cfc5824b8f9752134c5c74ea39f160714744d2c505dd2f0e19b8bc29ce30e641c88f5c9cb72dfc2878b7889871f841b181cd0985050617682f502823d7247ec8fd05e538b647e8f5d05dd386e0e681c9098137764ea851116fd370e610851313f9366e35792aa9b332a6c28889a49af3144c5134d1782763d7267bcb790a262752670ca950a2626921fdc0a907f5337e0eb90ce973319dc33c8b98992b00bc7dc447d8a7211f2649c15317712f465e88278991f146cb3748878a3e0514a5b8887092211ac78f41078d1e041a646c80920c643742ad90a0991328ac2868cb4990f03cc9d84c858a1a2df2581c33f1605320e2868cb098ff135c9024c7d8a4610c42bc4c778a2628aa52cc33f067a296263ac5152c5d31ce19c8337133931be19a833b15e131b608494a2845b07cc1164c6180aa01640d94c5d8bd22c6a505ca0b197530f6650850f1979306677d8c1898671adc359831d113e0d8c2ba8f230af530c62fc8d168523082c1098efb2a6d08b6116829104f130760609222942f3efc50b4c1b979a583a60cc12d1d21305e2868cb2888b1134222920e982b134c2648ca4982707ccb034bed872e4fda5f5c60b26912f5e0aa830a97ab2fac2668bec97a730c461e84c9186528c69d28a3097a34ec413d4bcf82563c7a5e6c20b20e92f2e2c2812c9773160c78148a386760cf44e343fb914652bc1fd4ae396060cdc5e24a0b8a1e327a4f2c9e514160ce419f8ae296eb00c4010821496e733dc6834b6f88da59525b6c03104a12dae0fd85de969b05ac0b7804d27212c2e2878a9a95df02fca174acf99ca44624f6c33d13d92aa62338668954b110c22580d69437539441a4a19a88a338250bcaa5099a2aa250ac33b15dd284e4ff8f2e9423568c0b44a0b867a27924ffd381092127ee220857a93cf042c0c449d3862e54d24cbc11d234123de15591588a7b14542bd85750a7a1102413c50d2b911d7e289850b14851d662878c9c8e270d0c06b46d985b6468418c882705d90e1e9c393d906a5096619e8e2c84930ce4a63852902ee5a4441a4197820e31aa0bac52308f9041e1248dc116d209240838175032e0e1c62e4197941e2f2c0cb851318b9065e335929f2a3a09640cb44a58a2a49520cbc3390ef244dc0bb8c6082eb2da433c8249020e065c3088697102620443bc90630ede283c5e582d714160ce48328ea705f6148c89b8e9f029205d436c8713094a36642888c70894b07a420d81c10cf219ac172911523761d642bf871f101612940a647138ef20ce474f8243226e05cc2fd8c8d190a44e463e846d1b361c4c26146d98d2e204c3bc83391d3e090c89b817702e60b5c408876f0cf20bec505906508363a9c0e0852320c619ac2a986d90ebe145427f845b101617bc996475f867219ac4cb8c6f05ca35e488a85370fae1d7a36cc33918e6321471682598a2a179492a4249820e065c738824916d223dc36c8bcb1822274c4c181d704b2148ca08919c84b3260c0eb825902e605dc7218c8293a7285c4b4c9830ab6392236cce710d2e49bc36c8813102220743bc88cd0f1e44dc7898177182e5a0464148f78a361b2469785748ebb148c364847d8a3615d2124c1071ce209245b4847d174a260c3ae81d718c51d769e18a1088fb39c45e58a0f18ba132462f825902e605dca5c8c6084b325a489b4249820e39c45b4867908fa1a444098811103a1de43da876f0f1e49bc832841b0db20b5c89b8e9f1d4e0bfc17d8089037a040c0f4828904b209248f789d306a65a040c781931aa2566463842498cf21a44409866b13fe304c9eb8d79049243c480f46d99ce22ee44f3920517a511f65b486791ce21a5c93790651026204440e841b0ef21dbc3c78bcb05ae44dc74f8ea705fe0bec0de81e90512096423e91ef13a60d4c0ea8193260e4f5c3ae824888fb05cc33589fb182605dc2898c171af252e460a42598d2e20743c7926f20ca106c4098c731432306c71691ef06a609640ea8756820f065c083813706464a547e986d902e10b9619b93d685a710142ed410785a62da433c818d17960b9423e810711ee2e9460c8a0b0d224a4c29185291026305460b87790a3223e699992c691ef063447b8c712526274c6368e490a46156c294877718de05cc28c92c691ef06344e9838789a6318a083c2d70cf21ab43578e5b066a23e447b8ba51832282c3488ea72526148c294852f1026204460a8c170ef21ed43b78519258e041c17d8173066607a40a6871d253a0e1c9bc447d98e6434460d8a1513a50b965e5819716d20b9428e86c91b7e252a172c51d0d9204dc0d68173226e1e0441e920921d5065e0cb847d192632545bb8bd90cda179c1728a1d0672157c76b8c8a919b418c89890dd0a461b7c89b48898a524dea417d3e50eee148c36fc1731c851a560c7913688fb065c6e0847c8abf05dc2868e3488fb2da4172847d032e0d1c2af86df105e286c60e86952af120be09f85e7254220bc72491b50aaa) (ReplayFast.packedGroup 6 0x28a63ccc79073e563c8e1814500da46b42484d9d86464fc26b9d02d208e0f5c6e54c798a3e0e7a051cdc1014531be19f91b4958335cc11b8c6e8bc7427c2f146bba0b654fca7a469f9bb235ea305cf5d26b50d6e1ad8d9c8bc74bcc2f140a38146182c36583232391182e05183230c164e9483f83232831182e051907f0b910e967f68fe107923f6218fcbb5032d028e1d286cb0bde0d441918c79285e04ec18f951b228a3d4476a836706c6199c330866505ba560475182c704563a847dc80a310ee0dcc70e431f874a31e4a17812b02760c8c36585ef1fa60d9c1b182c7063e1a7c305863107864bbc35d8095271e40ec903889b0686065a35dd1e323ce162410a469f9e82024c727891715810c7e1d286cb06460d9c1638c79285e04ac95c86bb063e4ca434f8dd70cba388431892f31ba138862f7864116e2176a63cc323074a31e48a2929505be0b7409d86cb0bde3f4c1b3862b0d823d0263cc3230d9617bc9be836700b204ac31592ef1e8125667278f40874b0e94a8d83510646451494a82dd027638847588f51282208ac43b8c79118a0e7cac28e611d462562758c5c91c430e94b224dd99ece0f447b54c33abda17724a4d07117010a6e14d8250874b0c8c78d8eb1282a05bc91f8f1b1d62448c9778f5f25de05c402c8dd925ae4e441d28215005216244a491c72bda3d024a4cc33089e31ec71089491e4d4b5e97780590be6081c15d8f839e824214af6858721513d7e2c085f1132a479a7a0c5dd0bbe025448b4f379136065a758c3250d3e0c7c32e86c7064a4b5c79b9317225e4bbc2f98eb09e6f0c9436383669e371724191937b25ad3b56365961703523e0c6df4d83864a562c34f4d759b064dac6ba82391e81360e7af8d831e6d387673089599e363b5470e89591b7150be365937d86464df41b151c9a3924e926ebd5c51bad4e061918fd2a1e736cc17a507f86464e023dfcef106c50e963df83a49e070ce47814361a0fe43cc1b054299e4615d2a0cd08f282b227c63c541186463bc47da53eb8526554c1a753c38af214549a253919de24e441af53bd8d9a4c5a9dcc41f2d394e9690d93a185ea01349ccc083018202fc07a834f1f694e460b787e124f94e3e7f3837304160e929c0c6c7239259129bec2ef233e059a9bdc6c719aa3bc29bcc0e303c1373602d805d05e915be2b78dcca6e33fc46d083d71fb94d866d08ff107a23f929adc12d05dd36766ce8fd8a6571e0c3d953298646227c3668ce32c86423c994512f81aa44ba342c6852cd14ca61918ef1118936766ce83cd1fc14a9e22e92dd24e1163e33787f50fce0e242c78655254d4c5e1b3964906c54b9e6598509197530d69738c34a60f146c94352e7899230fa96fc9bd0a1a2c5296ccbdf0a1a27a2519cc250a1a27f23afc75f19b614345194973868a21cc2868972a57f143451252b183fa164a8b4c40d22d147aea2b8b7896a70cd45a949d1a3d62742955c86503591b5e20d86d69d9f024c0478ecea553075cabc529f9f0a35ea902c4d324093a2691e8e889787141cb374a1597860cd450a529d866a2f8a94dcc211ad630928ffd1ff1e5a55cc06b4bd5982a2f522cec51d026e491c2ce81aca51b04fc099492b8d5624aa941d13916251676a57945a817b52dc05e839d0b392ce6a268b38992f326c2668c969e873e14846827e9d93083c429935505da0e4c1cd8f5c8a7b58ac29e934482673b24429820f02664a64a5b839d1eb9077e7a18399040e077a5e1cbc3160149eeacc8c229b2314546c8526580b2393a931c2192cf549161218e9ea4873d74176523b9302495c43d522f841650b2911c3951eb948462dd8024a41708e47cc4bbf977e2082904c353054630c28fec435162d47e619a833b15cd47d657d91ef866e2eea84ac8530bf2169c3328fb3a12a3eca83cc8532c0241e2642cc8513a947ae19e833b13693a9e7538a22977f063c487413382662efcafe866519c918fe06d863e90df0cd4437423381da08ca6dec0db1b79410e0759042a3bf038c9214887a64e221a8ddc5410af1378e2de8de2a01f19ac807519f860a59e28cec4092b51465e34396408a4b040c292516981ce482a31fc0430c7d453e0df952a8253011c094511983765892825c1bb2421001e1468006a087102c8cf4fc1811a544a5c5c2db25192c3e2f98b8a946328c45874ec990a6412a5dfc85320852c8e7178fc0819f033c0a04a31a6b63b2426b8b22945f28c426984cd145d1b465df83390da12efe4f58337137d280619c89b493db28044f68bbe977b446457e83371779446619d833515d127464e8833f15a12efe5008bbea1e343c45dd833913f943c619e833513d143462fb9596891719a4843848b299542e61cc92caa0e30e245bc439987320e4460c4c739df63a4224bc48f092e11a40964af198e6268419f8a56938f271c4f9833f15e1271e19b8339138d3efe7df89f7066e272a7dfc339067e2bd2797cc29067a289a585cb0b15293c4e0e689d89e07118c29894189de305bc6ec95c49dd351ac3344c839906289a769c6cd0af524ae749892b0a1a326274cce9913493a9e2848a249d33143454c4cffab3a28a2495c6af125531de63b8ca08abf0ce42af4ce999d2132467f4dd982e204240b74dd38a3e051424a8399072216741038cf99df633e26bcc13f05e533e624896610259)))) (q (q (ReplayFast.packedGroup 6 0x32fc65184c519592efe5468bbf15991e8ea5f83ed1ae91b9e33593b317a62f1c37390328e8b1e8c3a24df7947227e43379570977f2b1c55789b314ca2a04745866f0bd237da590ca4f1472131452046e7a76617a457d8b2115a62b9c5898b11137a2efc3734db982ee21ba4acd61b12b10fde15692e287e30fc41fb841d1b71372e6e58b1ea04b4fa481293e2a0b317a452d4d2b836634ac0d64f379e6e283419c8bc899a333442d548458a1a2112710d4330fe5249e7108926a09f034c0c34c03978a300c0eb89f2a08f26a4019503780a23ec2816c24d1c593cde19e833513f13ac62ee85df0b0e101a6e5c5e9199501e601d8078872b0e540964d4fa5b2417c5194cd1a10e353a632d03b0bb926a681789a893db27b46324bd7a68a15447958bd6971f00cc202906085a73d04049891705a600ca581c5eb1379193e3278d3e95d310bcb2849b7936e144c57444e589ca416422f8cd080e301c4581914c8ceb19d433c8b8e9a57015c79b4d29a7ae2b9a396c1b7020605ec3969114981f0a8c9f647e9aa8a14b43f44b4996b23a7c5dd4b478bd62c5a5a1c353110717ac57d47e59b962c1c6e58eb08e473b44a2887870bf61de439194f4857f14645aa406b857e34ac336806a857f01ac3368d29181a2d0c62a8883107901ae73e82bf1e4e2d1c3f887f30d621e1c41a87e50f02088c5a48c5b176e303c0358800a053463c696ccff0bfa31da5a3cc591a5a38ac5a35025a78e4b9a793cf271685400e41491b30bb53c9e6958e2b18a90afe15f8b490bce2d0a73ecf271cf940069798e330c813d7e4148b6b1dab00c476a4da3828e36a22d4c5890b51223e6d18f5f111d368e8008da307a640127f0d47724f93e0e1ce92229ebf0f641e58da49e774e9c79d9003079e400279dc3cb07aa402a2d4c9170b52024c7a04f379e6e06ca79cccb3278e32c2397d24d1cf23b0c081872e9e6f029c05f87749e4f0cdc19d8bc89e3703549cd4e7d95ee0cd45834db981ee11522e6cdb91cfa34aa2d4c9170baa173406385a89dab161c63a4ebba3f247d2758c33d139927b6b4b84d51cc5003e00789ed20520f3c8124e63993a17ac5884c659cc631924f6c3d5079640da4d4c40507050ede1bc83b72ca113264d484c913d939f62f38cca9c5b561c13c4e219c4238b46754e6b8a7212ea694cd2b044634a2730c02f0c6d22ce98788b29c5b0e246624e218712328a70ed04f18d5386ea5f85f11f623a826ebc4911b9b1ad43504dcb867e0cec5064dc78bce449a6dcc5e7198936a677d90b89a47245ca464d039a4614ac6814d9da02636a41e8900c9ae714446574d3f8cda42925b5c3bf269620a406a8b6a98eb17bca4985da928b00bc28b84052c5d223e6d483cd2019178e1e1888f0bc524c665e84d31941226e4a28957130e13144b54803a5de3e0a3f0c251186518de2028c748c6b4cbc77e45a98b0e3d04854860e8a7f0ee41fb44b7ac52420c1f8444588064902163c2c70bd2179c58c42c7998617ac58e42bf8bd217ac69540178646005a051c5f50b55005e00b80a3057e546c005960c857f005c15f804f27310afe9d080179b3a005a139c141040e08347164017802e0c8ca9e80a2802f005c191889f04e60b0c42f82c7057e005c366832301460d8c0b78445241e14fc2bc4273802e0c8c44f83230146005c7d584b70c6a083c2e586cd04e64b341cf8363032e4fac9b844b7802e1b341918367002e1b3431a832305da028c7d582bb0b5212dc31b935510a6376470d834e8c6f0c8c2e5839f113639f231ac323277a005a2d4c8c5002d12de28d8636863f3aecb1889f885d316842e34017814658f405190c9002e0c7c1918dc105d20bd417792ef05be12dc41491e70646200c1778dd90b92113c6b98196896f4bbc31a821312624e3c8f342e9802e0c7c6e085a900b20ba469f8829025612dc9fd87e1210a3eb225bc3230146081c9a69227096e05ba69fc059025618d410793fb210a34fc9c78fac9a7f18d4498c5c9240d18d61cf8db88b531724227832305da226c40186650c6a16a45478dcd1e764d8244dc2ed10ee0b7411547e1a7f62dd41df4017863e113c19187e105ea17247a99403002e2a3a3f0c31f1b820c8c09d87e10b923d4ca01844f1b8e2a3a3f0c5c906460bb433386612a1e500c31a9273126118d6227839f032e39846e59028802f372c00b44c39e3e529c35b94b6863f028c8648323014654f4365832306c60c7c06989d91bad0c7e6eb82c310be0b1c15f832301ae1f8418f8e6b05e90c7e1919217063e375c15f82c70586217c06b8dc11a7e1b2c05181cd038a20a4ac685211186499c0cb839f0c6a35ca18fcdd7057e0b1c161885f01ae370469f86cb0646028c90b81cd038a0c7cac685211186499c0cb839f0c6a226a18fc32301461b2c16182bf10be0b1c06b8f390986198417680590cba04ac9c792ef0bde1774315889b063d37666e68f3a9a7f375c1638323014650ac69f8451290e10746e085211d1256326ebc6cb24b918de2bd857501f218dc21084529ba34a6410786651ec134fe31b844e95832b0469f4dc780c247146b9456f8ade53126dcc5c7089e3cda6b9cd731b720f641ea8dc69b7336e41ed9028817b40fc05e4dcb953610d455040a3814604dc1918dcb2a460bd4177908f05be0d7cae2816a869f546c1a74dcb9b3a) (ReplayFast.packedGroup 6 0x463c7248813103a106c3bc878f0cb6220c2f58b4315ce2b4c15282b11c62351c89b465ba28e20743c78be30cb61b7e6bb8cc08cb72d6431bd44d15b50dfe1bf85072cde33821bfc9e503ef451c4098a9d27ae296a0c1c9cf1aee268a093c127002e52fc1c9839b1eba4512093c06b024e07dc1bf89e50ce61a4c8c78e49102617ec291877929ea060c1218e9f19ee46d462c8b8486ff2794670918f1c9246d42fd852303061a0a0fbca7713ca19cc349918f1c9220742fd85230f1e060c03891b51b864ffc4db4183a9ea52fc2c090bd2b2240cc23b90b30182034406a846d030652e427f84510d6a52ea093c06b027e40fcb37406b824e0dfc31b806b0cb60c7c80796970e2e2fa435881f728a6178c5518b8728e2340c895465b8e2e0c7cb4b900f28a644ac29183470cb61b9c9e78717063e403cb4b86b10f020b541cf892715523f0c54f8a5305ce394c5df832d031e3c2a31bcdc106fe049c03582d50cce18dc76b90b88c6f5a5ca29831f027e3a4431b866d1762303462a8d130f4620ba31bc6b12256301c3c08523199e1b7c196437f80d60b7c16e837f002e2394a5f44f58d825a521bfc1270c6e514c03582df05ba1994330866709ea1c5c4f6837f28a619942fa85ab05ba0b5418f86b110b21e042fd94f508ee090c43f832b180d2a7e55b8aaf1526131c68f49ed868e0c7c66844f5868e17942d58e1b0d7604ec0288aa309ea24ce7238d4b046e390227acb87145a33245f48c2f09ea063c4374637987201aa2f1c323002e227c46293bd09033c4c9e741278bc6120494a811d024e18da495c3230a0e4ecc76986cd113e50a446246d1aa3a288231bc0170ce618dc368850727662e649438d248da3451c40987e3236a1b444e38af1134650ec7bd8b128c6f1aac63a8e62890301ac33281270bc6199c16a8933068e279416f82dd228e46d44098811103a4ecc6708cf71b862e6449587e30ede1e3c31b90b706a6513496b8235162216542408e4092670d1c3398933058e1aac2f289e50d26463c72488130bf6148c3bc85dd04862d241958983279e34a460149338b8e27b480d45e3824e01ac16e86650cce370409f8e91153e19cc11785e313ca24cc67791b492671a4c40e878f0b8e0d1c4998f4f1ef208d41a99152953f199c83849338b8e40447bc918f0b662a7a093c06b1bee0b7c16e86650cc2199ca5f85f111ca3a842f88933231e39242fd852329ea11dc8198403018203440c184ff0d6a14540934d79a9863d12692c69310321fb4692914d19fe338467b85b518ed34964e78af1134616d47df4cf39aee2b4a677d0251bba5a1c466940899a30b2c62d8dcb1a6e45da035ccf300d531d6a1d8cee959b27948da4aa9873e249c7a446e78dce30ba32dd00f068e0b2c7938acd18b63cf483b8201160d11dea7a8fad04a203549a4412788a252ea038d1f515cd01ae8a282f30d1a01c4554812700d611dc32d887f0dcf1c5cb4b89e5201e31d223bc9e50ce6047443f93b31a4a4532035c9e500d5049e8a2868d00e20bcc5548581297e19a4245962d297e3d441f485f10b021b9cb3b8579024e11da554c147122e2aa263acaa320c20aac8d6406b98ea1c5c0354c75858e403c3398693102640a43f844f5970e2fa43918c2e88ef13d4b284071a28a31d4179868d1af201c409d891708ed01c616389e5125601c40354c7585e61a3409f8cd088ef19a423b8993268631d262dcc5b1d1533462f8858119a115be2b786291b613f7e7ef9040a04b36649f1902504024b7a98dc0bb018e0b448aa530f9c5e3c7ca5f50398bea16ec81c44c989923cda97fc4470b8d363605f93fc8e971d2c88a4a53939a08045294d7f908e35fc11a8d8ca5cf0cf49d751ada01e45de83b8c2ea2a7220c5ac821f18a1316e8a98c5b22a646b2566ca65155e2b348bb8a8c84c30cec13092e3a886513296bc12b027600ca926c5e904c70ab413143f78bd20fda920c519245f05fca00522385ba48ba90bc50f162147fea11813706464a5416f836706c64874b5251f98bee47fa8fac5e917cd47265c68d7719cd1dde19a8776a2ef19bc71546758cea0b8a463cec90b92231a603cf37179227e49d78c068ceb19d48a64a01998e51c48bb49cf939e0cdc50051ad855a2c1a8bbd085175d416610f8bfc97a30cd419e89a0857b17dc06082bd05322f4268fcab722ee2aba689cd1f14a62ec46898dc102ee416462a50b9945a143465b50a596522cbc2628b3e9a7f080469f45ad858617dc00b820f2aee16ec618924f0b5934061178f5325fd33ae6808ceaa10b179c5c2507f8bce2f9a838ce712a6d182e67282ed040e182a82cc1d70eed37de7178c399f0652fa32dd00f18aa2a3432d8c389a4b398c60a869110261ed4acc8cef962617ac6534bbf95ee08046064af3841627d23d1cd1f14a6075c62a46e793ca4ecc3738bbf199634946778a0c8dcf3d442e486bb05962bcc3498813102a1de46fb87a30dce28ba6fbd3b313ca285c341931a8cb7196c5834cef8566372c9d98cef1bed316662e85e918832b4c6bb8ae68d074164550465b96ce31646208bc905ae1a0c2bf865b1ef541864f289cd160e4ebc59f4a17942e2b1c55b84c5155d27d67ef89f4a0674bb485e82509a4b30bc677cdcb206633bc692866f275d40ce6e582b3197e075c1ac8ca30f0e19bca8e8be8978f)) (q (ReplayFast.packedGroup 6 0x7f425b892b0ce641b48a3881120c6238403545e3945254745f244b780d624ac106868f0bc6005c2f284a51786227c13584b7231d24ae6e085e3058e005c1e385530cd6451c409881512561abc7df8bb1125a0cfca8e8ae6925b01ac0fe82c7228e204c3f1859510321d4c3398a1f137a0e2c1fb82ad0c024b84120882301ce45d2495c06b03fa178c163885f1256193a2f1d37f0bc512de2fd84b691c317cc49644b78be617747a085df0b0e170c47084b6925b227c135932c80d7583c0d4818300d61b9e6148a9d144e0cf4497892d228e2e5c3738810972f0cf48da833d228e260c8c78e49103a073c0ea841b0f1e0d4ca268615054a17b43874a69824a0bf24fbcb9725262e9a4dbc5e50d5a204440e90630f1e1af46078352862b075c4c1422d845a0c5247cc523279d213e61084d51821196e4fe89e9134a451c40e878f22b223dc15989bd0be649fc515448b8cd645e20c9d147236a20746e18ce10a1a144c3c78c9903262f6a035d60f00d5064e8ac88f7056630e46c88c7680d706a48788a69109e196c4db86790d26204c40e87790f1e06a46cd835300d60d54a2682b30326122c89b88f925b236445f349b799ee3b5c642465b909e29a48a391b5102620743bc878f136e0d4c1aa82a3228e204483190dd0a4620743c788130ef217940c1868f0cb657849d682791cba41fc4f4905b03ae08945f089f1a79e171a4dbc5e70bca2e144ea837f169e0d4cb4082a316fe09e46c88243136e2df2427c1a916b229a45dd8d77185501ae2838353289a0acc03585f30d724eb44f886c913ed01ae347884f00d531d609f928a98b3090c82e4a6998b229a433c81a915061a4c40e878f10261de44d291b52a5e064c89b8a7698b329a433c81a915061a4c0c185e5169220743c788130ef24eb453b476b8cc613fa110c2210ed531562f38cbc988332ec2888a289263179c4984aa987122aa261ccb110a2626f24a2c46712890fd62f883f48ae31b242b84c0d8a124afa603c20f21291a766f1869c976b18a45da4c038a2a44b25f5c1bf286d149e19a852696870cd4b1d4acd81d65762500c36d2339246e35793e68e8b221c88346df9686246a1fac0d524310fc6269916a869f19f4a6842c18a463932115c5e714022f9a0d4c6df29321a3c0c18acd035208ac75f85f3002e4a548a2812b0276199416985db21063ec42e183f08457526456685f3094a517c0d4801703061a3c75f8745058208ac90083f505e508ae5668ebf2a361a3c0c181a90e8a08ac16082bb054617cc13e8093048606a48a388130ef245141a782d50d5a179c1958be6869f06a400b951b0ce6060c3478323118a0d3c897920f039a15e48c7816f0862170c1f292e11fca3dc42d98cc68e8b3afca2f85f3094a1b3400b951b2bc209e412583f505e61d1490043f59cba199416f85db21063fcca7b85c307e9227e191889e83532b34a4c82c30d9617dc323946503524eac94a46dfaa36060c5c08a9d0dbe2f8a5e1c5f32599193e327914c959b546c5664bbf8fc62efc5058b1b05ca2f925dfcf7b18812ec64d2965b14b51e8e07b92588cb71e8c32d4449889257025a4c1f715392d0e04880950a012b3642f868f252a04dc0354571888e14542b84aa989aa42d254fd24f2ac656fa0fac2d1268a3a3a0adc15b03e9017e050805e94a703847cb4135826a447a502c5e915f527b62fd94ee8927119424949cf8b0217c42f08beb29e926de0bb92ba8dd303543744847908e35fc6b8453d8cc62812166d31f0a7a0b320a1c51f028606ca47ec54f295a10bc3234893863a227a114c2291865133e2678b848e8b02fc98844cf8bd22b4a264c5e9162d122e5bf8c2710422f821cdcf451ec608d47cc43758d9218f42bd420582a61a320f2cd4f1909060e022868f0306214c47e8927212a5804afe922311ca1722022c1830bf2214c1cd83750cce19843328a072bfa3e0c8018045002e1a3c8a3918f1c9220742fd85230f1e3eb425c92af099e1324904404586ea060c42986652bfa3e0c1cd80452962224c7d6404583060dd41cd8853140e1994afe82db002e17e480183470cce1984a87861104a6162c72b8f751e9a40348c781e5051a011420c85b3040a1d14304437583060e6c17982ed0bf2214c3478581297e58b44db848b2962016c80190b30cbe3eb4b0781610bf6348c1ba84c0936f52fc02d85f910a640b41ca439b8306214c1cd95fd0cca160c2c292d705e50c5691f83152589268e00b83231d910e6e2c081831ec217e4429868f0b920e6c1c990451c5a093496b41838d1e060c09b8e2f05e6488c47e82df297e3d4447285c9124f564401248fd8cca160c2c288fc91f32b4c89b8ae68307583c0c148cd8d924b92417d3010c8d11f6314907d1f59060e717868f00d5049e26a8d6a80d701ac093818286ff17ac56941f78bd6296a0c1c37f03ee11f40c18ae7067e27a223ec65b228e204c3f186730f46453441788cd190a33dc6ee86cd08f92336339914d0a0e451c40987790fc644dc6bb8e4902e6148c96392df22520e14ab48cfe905f4b64b438ae70d9a11f47bd8cfe8f4717ac5738ad31aee2c6a32dcbe30dbe2e020fbcaf103ee3704670437f86fe196c28389e5228e204c40e8e490ef21e3c2918bc319ee370ca2692df11f226da373cc8317c62e644668b808cb72b3424c89e5228e) (q (ReplayFast.packedGroup 6 0x4a84a238df508d634aa311c6270c4517562ea847688931b2495c84470d6e35cc2dd8e4f00ba013c1f9805516ea111c36493bf01264bbc2248647207646ecae349039b3e138c6ad40559206393c02a851918c101564818e4f00aa016400e81ed04a20344a3d444388862ec262cc9031c9e015402c95f11261240e62c8903012607b42dd920711ca2cdc920907c98b3240c2dd81ed25de1754322490398b2240cb314d738d9224c26b8cb471971321e9a592210c81316649886b5120600946308e4e92071b0c48185b9126307b412892ef0c1a17bc321490398b224c400b86c303da4d64128860d12053166727805900aa24c492381ed24060942498c0c125d91ef62f38e208957245c2ed44a988ba24c21d7c65718b24cb21c7d1e707ea4bb213dc5f7058609ecaa08c871b89052e22e867b0a1e14ac26293c9135212ac41a883710761ed43de87dd147a12a42b2804702960ebc1c74a73840229ca13bd56d04ee42026b6d08b233107de40988110f96418c0fb40df81be5a7a114c1f30452304a6b2c4091045353e38d8797094e105c84e895a9a9700f403b94d701c63bba61bc0d11a952bf661b82b3055a2bf261bcb27055630da371d6990dc5352e05f82d09a7f092c13e4d2993960acc4dc4d259b4a0f3c6d3426185560982691c0d522f9347e10f89c89a2f19b43378aaa83eb471c0fa4d13817e48f2681c0c12405334694c820f0cca57f25a0d1fd1639266e211860e931f3d9c20b8f6e92c704fc944495192c625444c78873287525ce71b899a90e721cc289897312a12b2e8738059041633447cd4a6194c20aac5a04a6194c20abc5654cff854253d21dbc3b7208d20be71983c325e620ba67bc20f243514f632e853c99df07a4144875699a3198c2c1815b8d160b840ad8032999f17e42c282090b5511668a593f3099a184c22c4a05940a30b264bc5f128b92f2e2fa85bb29d657fca538bca8bab17542eb8d6c990b1d841344c198bd217f460c4c6f8b7a5862620c5e918334c7430e4c158a56158c96193628fff17f43ff41eb83d6304a607c5a50b4e017477e48e183d62382606c5f3080a178c32d4bc3a4e609ea5dfc9b306722a025d8c5ef207619025cbc529057205dc3294ae98a2214240bd4a1b87fa41ca4f8c6890d861a824f6c52b0cfa44aa340c66d0bce1a022c7c5e70b1d26a650d93c88d031a042fe852b2301262690b8b1682ab05540b748d59aca37ec7768f0d11aa3c5a4a4ce1d199524c63369100925f305464b492d9d4e30346b948fb849a196a0a1c0a1028523869cf930d0c8d21e61c48c2090bb4494505484f8cce3bf23f4c5930b2a15fc36fc5e7198d178e57485da8327064c36591ff0209064e0828193096f1b348ff41939b8206a425b81fd020a064c4988673228e41b4409857d0fc616541c285e283271a5c40d87dd096e094c2c586df0d5a1aac2f38c552cfe421483f87e903251b7e25b85f30352083410381fd020a41ac2be86df0cb6148c9b485fb0bba0b4c13794668dbf06a40fe906b0caa15f49e384b70be61a5c408906310261f2c2c58f3903ee32ea32dc51926461b7a2f1c5f3041a081c00b8137064647fca11933104e61ad4af882df076e06b413889a9293a3ed225bc58b020a06a409b832323fe48dc35a8c60865717ac69f42b982ee457a115d1451a2e4a52101c791230d07de10189ed131107961c292b08327451c408876f10261de4339918f1d3e0b5c6bb95ab05f504160f281f70be6162c0c9806b03fa19cc8a3881310221de4831810520da195c996824321e20cacb43864e820b179c356914710321d4c03581f703ca463c724841b04a607f4115852f020a0c5454188fb11fe2d64615821f0c0e08f415c823e820b39242979293228e20443b788190ea6463c20d806b03fa275442e89a5145227f4828821f0c0e51bc15882f9020a2d2a115d14710221dbc40c87ed0ea601ac2c581f7231e392420d81fd032624a454d8a2516fe32ec6139051043e181cabc946f056259c417c81cf020a4f520fbc66d03ee451c409806b03fa1ab435793c70bc507de2c581930456162c0358f530bce079434781f706463f4c66385c3266a42120fbc58b03ca4e04b3f41e58b1601ac0fe819303ca07dc4f284b70c9e37749f091471b36207443c8b16896f162c4f281930bd62d1c1bf8883255226f20fbc58b03ed0e1e977864283ef37040fb422b80d607f48da93c7188107de0c981e5228e2efc40941e5934a366452d81f718dd064e25b806b03fa23842f983870ce6451c0c9881310221de4831876f0456213c836932d04860792115c22b2cfd064e03588e1040e083425b8387263640bc28a85f3228e204c8c78e490ef217ec29182d309fe00bc0b990f10cb630640c99085226e41fa1c3c8e100d612dc3648dbf0a0e0e1c427d0f12369049e1c48126870f1ab42f995971b221b240fe91471026204440e87b520c61e3c8c785fb125a213c22383870c8e30ac54182a32311213e40987b50ce617ccacb86c90d1e213c2e389b6909f30444278c2107124a6a496c6ad0d922d645be892d16d2111c874492d96f2252409348e180d607f447082c7096e27943278673125a3b5c51992df287e3222496cdc3187250fc63b48e1896e23844f2892ba36a141c77148e1896e1b24347888306fe19e48a38e49136e148c4f844b780d6) (ReplayFast.packedGroup 6 0x12cc2ad8f6e8c434b147554247855a48d200cc0191ed90906aaa8d7a803300647b280f91eb20a1c07b8d7b00c603cc7008037010e3bac06c83d92ba61bb41208f6f083606ec3ef424181b203e407b80f31c023bac00c8f651af600dc1ec95d304821bbc37d8f590182091c75581911b7a026415acf5704a64bb2123c6ef0df61bb407c8f59050e03dc6bd806301e6380401b80871dd6036412387df1ec606e4739811105690fde27c818a856b026c0c692f6848f106420a8f6726823da2120c6ef0df63d641ae8f30803303e47ac828701ee35ec03180f31c0200dc0438eeb01b2152c7b384191eda0f4cae986ed0dde1bd43cb87df0df61db47b181bb036e06e47b78eab1ce6006479891a304b6073c48982b4803303dc0b881110176006424c84b5095e0ec41b4909a8033044407b80bf01761b4c8cf830915d6421c0f890a3003213dc4c9423d8cda179c40442278f1e44fa104c209044e361c58582ab27661abc7ca8e5b1b3e436c505422791f630f442e82090d5e2c2c11381931cb61d6433c83f72632060c2fd881303fa1d84afc9404844f23ec61e820916160ab442e868f2766063435586af05ee1cb40d48d9f102620640fe87610ea61b94a02824104d208f430e86210516091c073803701361bf43a685fd044d23ee283963690bb52cc9d986c723fd082610489890a0e4b44a59885d0d5612eca8d875903fa4f1c505485d832612ec3ac420990ba0822396d147296508269e884df1b0e0824a5993b3031a1abc72d86790d26204c40887790ede367c718905f1042539c3969578841308244c4485d9f2a4eca104d3d11aa60822108c68928e908265858c3d0412396c6c28a0a841321743ac85072766469c16d868904224ddc47d817f04123f7c05094bf00b657c2108cccf1a1a16f4a054209841208447ef48fb8d1223ec10481b10b02410247dc68911f652fc9128da78b7a3d4247dcebd297d217661e88fb2c8e07f442e4d9f97c2143c5ed4d87a94a309a47dce5b187a2c2c505867f26a509fe2f9827f230a028447d4d539312141cac440459e3e01126a2c3db22c11cbe435872e9a4b16f400b44958a3e051424a4c918b76273c90345ad802e41e42d648898cfe2222640c0e3237931967e68fc5093a3f2a62cc5a1073d2ec61e3801705b62cd61a38b239b3a26564ca8d24853f0a7c9824b218de25552371c6e31db12afe24e8abe94a73fc49758feb14a6384255fc3cb2a121e743e284dc945f03340bd4a13a87a026a4cac3db07a6402a4c8cdcf1dbd235639e87290e7e1c7c081901f02f6126426f85468b8331ec2e048cd86e2481a461c4e3229d20ce0c88e108d1b33249b18cca80ab01544934645802e0d1a317c13f040a375a312c6c50d4118762f4861c8c1b14c462f45d3a9e644e225dc20f03050fe64f885c487031b0c32142c98a3a3b8a102c66721a9060659a82ab157d04b68278406800f02542fa8007070204b420392071ea2035406180d30852273c5d8864504d61b2c164412d8bea001c10286450ba6169c0f585f5000e081432285d30b4e4e0c02e838107521b0c04a818109760fe42338e430416358478f812d0d1a12d4a6043f9897606042fa8381000e081432285d30852183412780950bea169c9c1805d07420ea436186b51dca358478f84ff0d1a383c2588a3f01020fe225dc5f5000e081432285d30b4e02541c08bcc8303001c10286450bea0e042e985a7030202545e64181849e001c10283a90d6a1b0c0c080250c8a17d41c085d30b4e4e0c27d81310d1a24e425d4181800e081432285f507020ea436185d30b4e4e0c27d81310d1a126412789390bae1ad404a8611078e189407e93232ad60604088903b01b2083c9df8081290a18bc46688331b563ddc70c90ad1f2520ce41988c2919b39dc6c58fa51cdd230e6a28ddf038239ba419c8331c52354c742803f22d120ce03281c1029a39bc38f8da71b0e103406f462f9c2e3e8c74390131f2240640438283038256c2312c5f51e3e169a225c211041200ca102cf5125de0814279862529e90fee6408c91183e2f64295935c840b17d42c085a70b02081214bca2f1641081614b862f0bea0e046a089950c4a13c49c1805d012a0fec0168d61140e0814181d2d72981081608482ef06060c9c10243fb812a3c7a14bc5f50b023c52127c0070bea1b2432084290ba64e0c466934882a317d44664007a40e0dcc04a80072b3e41d2003c095083a16047a8920726920dcc02e80071dca3582003c24f0b02481c7a8800704160f7432f841d269202547f3829709fe1ad446e8aa502a21304a60868d05d620ca14bc18102222a9426088dd0d861a32127c5f5240e10742c08f512692568423380071c86145c1058a12826319a485181171fcd001e20e9207269217d42c080072b424a8490385f50b02001cad0955f1186481c04a85810bea17749b78394800f367c591841d240e4d2427c8f510b0204c404a85f5078e0f741f5844708962a94a56903b18ca0a5c12789911fce31641fd8007096a51f2003c0fd093239a4a4280071f5236bc7468fb71cdd001ea4288d5000e053485586f31b5a3696071807a800f354c7418e751bb6001a6cfd2072abe367c461c62d1185367e0688f510b0217d42ee8d9b841e4bb26bfd11b211e191a6b9c109210e426a6adc4bf098211b48574d2b8a3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3db473985610372037c72283050dfa1bfc38f8741203e58d4755818d24790c1600c8f6b21da06340c88ded1d55091e1708f6501de380402180191ed61264ae787990f4a1bec12342e180323dac170840b1ece103c39642e19eda3d8c183803b0cc2199c05d8051060a12fc1b882e121e90c16182803a860f3d8c01d8d7b060e39cc182c30521e90c1e00c8f6b1dd6158431680d92b9a08ce77581b9093218b400c8f6b01b259cc40782f7000a0d1c1a880798ac2460cae9403b80323dac03c8309046600ec7b14233881e102c2048f731ece3da425684b1266d00ee07c8e011eda0c1c6bd8eeb00323dac2b080f11eb201e401d94810c22185c8f48f7280770c2424c874d1eca3bac1838d7b00f200647b580bb000a00e401d8e451e6208cc7b984f71ece477c73984b5095e35ca27bc30909321d347b280f91c023bac07883071af601e431680d90966409c7399403037239ba119c0050012000c18484991eda03e47008eeb00323dac2b080f11eb201e43168287046635443d68e730f3612cc1d88f6686131d347b28f6d060e35ec07c8e011dd600647b5856101e23d6403180790c5a036405f80bb10ba3d9c20589111ee60a1c30b82332bc652043d48e73000600e401d87df0da639147988f63036e04241848eab210e426c27b95109223006403c8f63018602fc9a292310a2a15ec366916690bb1d347b280c306e20ef4421c3df1ee11d367b683071af603e47008eeb00323dac2b080f11eb201e431682411a961bcc37b87410f6235947b483790e9a02dc9bc83511ec6487c732921481f33bac1838d7b006e3db403c862d00323dac2b095d30dde1bdc37d87b10c5a00647b580d9017e210c04d84391c8a102407c460386ba3912183cf6d00f218b400c8f6b01b202fc0778e011dd615841838f650c0606340cc81911c8a3aac1ae961d04073da426f8409040636da301c0ef1c0200647b583071eca3db477585610c5a036487686ff0e061d043d88439016e3c42183c603060e3d9a406c37107c20efa357c1030b9d180e00c8f6b08163bac0778e011eda01e431690430f5a1eac3cd87a50df6210c722824700120ec425185cf82be39ca123c0ef1c023bac4218e4501b202fc04d8247031a15260c884df08775874755424781b202fc421809b1a92173a120c0f11eb203bc6bd80191ed63d9c31680d9007a01dc37686f70de21ec412086110c2e3dcc8f48f62848300647b587972b9e126477580f11eb2102c034862d01b210ec21f8f690aa615247558089036e1e9cb4f824680f301e47b780191ed6157477540799ede09047b380791c023bac043806900323dac206862d01b2180c82591868c07180c00c8f6b081a18b442e8d7b01ea3d641418f57101a1eb43d5879b0f4a175c7b4836f2a0a49b420084a71d56137c0c58e728c073dcc3578f5901ea35ec77580690c5a00647b589110c061d3c4a187ac9313137c9a449438c5a2c82488cd7b1dd6021c00c8f6b0c5a412c37695548d5f021c03480191ed618b41438617159a3baa03cc2411ece01a47b7862d00323dac0788f591dd61abc7b4808d00f23dcc1438617159901e67b480ef1af600647b58f6f11f601e47b248fb9aca1eac3d295c280f33da40468eeb01e23d6403480191ed618b403c8f57050623ec566407980ae03c407780191ed6244403c826f1c9e16847b840799af6244c03c8f30922300647b5840d0c5a036437b87b112211abe357862d00323dac0788f5904663dcc20680d9122310fc47dc6112b751abe77580ef1af600647b5862d01b223ec3ac42419ede1abc1208f691222380447dc0f111f524467b786af04823da442e8d7b01ea23ee7ac82870506091e1238f7290bb00647b5840d0c5a03648f0862d2aa9090600c8f6b081a18b440687ad0f561bc43d2885d1eb203c407a82411c0121761438f711ee600647b590272b863d92406c62d00323dac06c84388d5f00647b58f6f081a1abc70080ef01e23d643a68d7b1dd600647b5862d01b21d6603187ad0f521bc4825800300ed1d3631680191ed6036421f82330c2256ec7b946af8d5e3baa396cf73204e3dc2357cf6f0376021c00c8f6b081a18b406c90890c5a00640318d7b010215e4488462d80323dac06183c71eda0f541e78f6523623d9a2e7ce4501f30d747b440df8332442ca6c401981b203e407980f71c0235ec01b80191ee6037c03b91d9056a3e7206fc0191ee603dc6bd80df1eda0ad61ec83d31eca3dc48138f6681bf00647b980f31dd6037c0dd81b703723dbc7b18eab1ce63b7c91f40df8dde1bec07b8d7b1dd603cc70080f91eb2030406f8e450332250c8378dbd056a3cc21aec18d03223aac0858d5481bf03e47ac80f31c0203dc6bd80191ee6037c4068257048f175c7ab40df8dde1bec07b8d7b01e6380407c8f591ed2037c7b3824707c60f74a018f65246a38fc1ae825304ae162c79892651ead091e7b480df1ece00647b98247005e4d2a06fcf6d0dda1e5c37880191ee603dc6bd806301e6380407c8f59017e1044a8280df093212747b18f571ede47a42e7862d089a23f2123c6f30e821bbc37d80191ee603dc6bd8eeb01e6380407c8f59017e091c3578553089a408472f937918d23aac0c682af030a48d491c8dc91ec9091e99d90270c523d941238c688d5f00647b980f725e63db4775816f1522) (ReplayFast.packedGroup 6 0x3dac7b680df04063d9404f8079000101ee3fe8f5880271e5c38d83b100260532000cf6b1dd603ac0008f6f013e0f1c6bd813705c23804aaa803702de1bdc0e587b106ba57547b4403781d6555437786fb25a500061018f651eda3dac04f83c7006e06340008e7302be35ec0738eeb037653fc887807b0e7e12743788f672aaa55941ef8e011e624874a01407ba9fe1d0487f807a80033dac7b682031eca027c07880011af503c601b818d1ed6080c7b2809f078e0f847b381ef1dd500de01b8eea80030f1c000807b90863d9a000c0e7038200046a78f1c806f080c7b2809f006e05bc03cc3ed1ee100de0dd8f6b01d63db42ac82031eca027c1e3801902be35ec031807b0e9e18449278e01010e00dcaaa80790dda0d44078904a80f706ec07587ad0f5e1d6437887412aaa01ecab293791c020a9479891231eb1080e7b68f6b013e0f1c1018f6f0ab2103477582411ce6057c6bd94d70dee1ec44114241837603ac2068559093e090429b84df04ae3aacae68fd684af042c12b8185060f07147b14257831a06940868e00848303ac3e987af0871080e7758385013e080c73981cb02be0fcc21584b30a9d080e7b58f6d0ac203ac04f83c704ae0904755810b038e408c10181848483095c1208f6b1eda158481083059c020b8600c920084833dac04f82411af63db439f879b2a0e3d9c1f38f7084af06e47b58f6d031a3c4439e86fb21da38040d288d51d5509060a4823380e605ba0fcd21d10ed07be075855d1a9e1cecb1a4117a4023802078c28105520b447ac409f9eda045c04f8f6501e235ec1ec81ef032e04fc08b8f6d2c1a31ea0f7c1ef027e027c08b80f11eca3db46bd83d918f6082400c8137002e4d54b0693ef174a28c47008f63222e3d64155825d0cea2a4a0f7c09f1eca3db40788d7b07b204dc00b935515f1045e04f8f650032045c0f781f91ed636cc2a384df1af6535c37687911b6e3da421394770a9d07be08b868f1eda027c7b28019093246bc36190911ed60f540788d7b29ae1bcc3e280df09b9045e34780191ede045c0f78db31af507be7b68f6f0932027c7b2803d07b23bac2ad92db2ba5045e3478f6d013e3d9400c8eeb0ab6045c55f86c31ece0f041e186a10042034c344808324f9045e04f8f650032156c55f8f67213e3da408b8d7b07b2053c26f8f3523a23daa08bc09f1eca057c83d8e731ed6127c1ea8c5e813f006402d81171ece07bc7b682331ede127404f4233827e07bc7b681171ece0e14104811d0a4607e47b583cf18be128424d8eeb0ac231c4243926b0f6507e6a5681cb169907be24c8f6d03de35ec08b8f6707a604fc00c94cb06e63da402095051c021e7492781a50e823bac0c68eab29fe06dc7b78f11290e3daa0f7c05b0032020a04fcc5f07a6027a08bc05b027e4712089d5a302dd03e624c849f077a10ac7b740f1803236ca077c15f1af5037e2b08eea813f020c6bd404187a600ee8ca9554803303e470080ef1af6018c0788f5900823dbc77581bb00323dac2ae809f081a00ec31680d9017e044c7ab80df04de244c6d286ed0de61bdc3a087b116aa07843a78eab05523ffa089c06303761574206808b050655bcb4f8acd0e821bc40f082b31b49037e01d80c103f2094204fc4df013e037c75581131c0206447754113808200ec33384df01be1414755809f01763bac0c78e4500a610147ae40df8076027c0c68d12813f3bac00c8f6b00823dbc206803b01b215740dd8f6301be39cc04f80411ede127c7b6410da88243b206fc1bb233e126404fc5370fae1d0c0ee4041807618b400c80d901be3bac08680411eca044c6bd8d4b0dda1bcc3938741013e3aac17080df268a07bc7008eeb013e3aac0c78e4500a600ec0208f650226090431680191af6352c37687911ed602ec26f8db71ed20de47ae409f80823d943168019022635ec6a586ed0f22027c01d8f6b017e045c0c29023046507be0208f650c5a00640898d7b1a961bb43c8809f1dd600ec7b580bf0322095c7558f69022e061426f8db68227027c775803b017e03bc70081ef00823d9400c8f6b01de380404f803b01be3bac08690ed0df21c9c7b1919f1f164d1473988491d55027e0208f650c5a00647b5818d0226027c755818d00823d9401d80df1dd60434316801901b235ec6a586ed0de61c9c3a082e183ba154c6c68f6309be467c0bd81031ce5027e0c680411eca00ec06f8eeb021a1984333862d00323dac06c80c105c235ec0318d4b20561bc470080f10482027c7ac930926823d5c7b484092d3d0b860c680411eca18b400c8f6b022703d40778f591c0243b438187b123223dcc4c88f6280833db40898d7b01de380401d8eeb017e01040c681ef832248f47554041822635ec01d80df1dd6043400c8f6b1e221d0c3d881ef00820dc48218f6683df00647b58eeb0076037c0868561022635ec0778e0101ea3d640f7911c821b06e47b1919f1ce501060778e010076198433380bb008200fc7988e45021a5352089c073022605ba12bc1990c05091ea868eaa822700ec06f80bf02260b6c0ae41ef80760304129825b04ae3cc47ab81ef04a108ce26f824681bf00647b5849905c23d9406f8d7b29ae1bb43cb871b2b9e3d9c2598f6d1ce608cc7b142479b6e3da206fc2e11eca126401d80191ed6036405f80ef048e38047758f670966)) (q (ReplayFast.packedGroup 6 0x3dac07592011c02010c0c891f080a700dc029407b80f605240208f67000200642bc816f009a20e203dc091029201940208f6700763d9401b80190856071c811961d01ae3da426f8281011a3bac0b781b9009a020c1f28f6b081203ac3f54049807a574a020cf6d00763d941e5803700324804700807b1ed20124739815f1af618fcaaa80410dda12743c88f6f1a923bac0e58548809301ec7b48411006e00ec7b28f6d0796128c8fb918d0f3a137c855901f009101ee00c8037240238041d58f6d0002154c04d8e73094601ec4c78eeb013e55d4755409faac2408204dcf6d00763d941e5803702be35ecaaa86ed0f2e54247b794fd016d01ee01b8f6d00763d941e580010aa6128c8fb879d21561f4c80f8eab0216408c7b781c10a6e137c0c4403b800200ec28a809b1ece027c03d8f6920fa557c2bc409f81363d9c7b683cf07a6044c7b5409b807612341b88843299501ee01b80190076493c70080010a2a3db42a9841100f635ec0af8e731dd60374120819100930124755407b882200dc00c803b249e38047b680012aaa010437b849d0f623dbc04f856d1ed500ee7b680370002154c01d8f6700f63dacab18e0101363da407880fd1af6555402086f3093a128c3a08f6f1ce6072c77590210c4103f6078803b1ece026c7b48411006e01ec7b595631c023db4000855307d6057c7398eeb094603741208c5f032248e42608541087503c601d8f6700f63dac7b683d30225026e03d8f6b00763d9c7b690671af60f4c03d8f6b20ce35ec1b98095006e558c700803b1ece016c7b695550dda1bcc38d87410f8a026c23c94cb074e0fa47a88f1f0212042c7398eab0946407a04dcf6d006e00042a9955709b239cc24e810901363dba03dc03b1ece3db401b801908160f3c03d87ad0f521bc49008e012aaa35ec0af8e731dd6128c0dc801280f700ec7b38f6d079e102c03d809f1af501ee01d8f671eda0f3c20584310002154c0af8e731da63bac2bd84a32bc606e407595ad0d920a04009873b1b260aa403d409f8002154c073843880a75554182403b8076027c6bd403b80763dac1ee841f00b6000400c872110ea114a01dc03b1c02014c7b683db2aaa1bdc3d886f30e82036c01b80010aa610e420684091ede3da404dd02301363aaa04fc05b00320f840414053806e006408b837110860424739810b1d5606f407e8f6d0002154c07c814d0e3e1cfc04d4049860e587201dc019240200de7b68001006e380401d8f6500923dac77581a51d5606dc2a9818d01d6077439f86f129ae35ec3a187b107aa15e421c840f1ee6373c7b1404980763d9401b8e011dd6069475581b7000214740c68553003201246bd803d01c6077439f86f100ee3dc41e3889d239e4bc2024c0371c02014c00080190092107c1f280a71b2e114a024cf6700763d941b58f6d00d200dc7008eeb034a3aac0db808900a606340008019014e365c04f827504e24be48408f311eae3dbc02481e72a121e6435786d4813f154c00c8f5901d2077439f879b2a123dbc21080f108a500ee01b8e011dd6069475581b700a60634000801900760b8404f8113a0ce35ea04fcf670aa6038c0ee873f0e821bc404f8f312aca0f4c7b6409fa91656d413782771eb23d5c4c7956e807700dc7008eeb034a3aac0db8089031a00042a98f6b01d6077439f87430de21ec401d8f6700d2102c8de809f1af61a7c6d29565087e0a9c798921d1eb1027e7b5803b1ece102c77580010aa606340758f6d079e095a01dc019007656e46bd403b806e380477581a51d5606dc0008553031a3dac07581dd0e7e1bc428e801900e600ec6d295651e62415c8b692a5243a500c1ef8e9c8077044c7b54037831a027c6bd8eeb00763dac08980368077080c7558eeb013e35ec01d8f6500b600047b68091031a00641708f6707a6555437786f30df61d04a7f8f6f1ec610846da8f231eae36f47ac42e187ba372420f8fab0e4200942294203812e000428e938a82270f6c7b6409f9dd6080c7b5800100763d9404f80191eda06342a9857902263d9c1e7840b04af173c120c1b92c6a128c009873a82270f848ee8112840700ec7b2801907d6057c08940ef9ee60a1c7ac403b8076027e06e8eea80773db404f8e73007603bc05bceab0002154c1ec95550de61d0404dd0211dd500ee04f8e73031a026c7b383cb008600ec077409b9dd6010c0c680010aa6026c37c86ff0f221d040ee80b703763dbc9a083ff1ed1027e021818d2372063400085530e8258d4775403baaaa036c8ed4001826e00649008001013e00ec6bd80f187de3dc206fc73b054a078201dce01010e000401d841d01be3d9404f83c70032018caaa80db0dda1bc43cb8f7107c63db47b395091ede1154319863d0c7218a47ac8f73050e1064384934f036a126447e403b9eda3dc4078815f1af6037c7b28f6906da000404f83c707c63d9c20882031c02555401d86ed093212743c88f6f080210840e58d5684073da404f800107c63d9c20880df1eca0064078815f1af600f4031808d078e023c170818d034a3bac75580e32ba6588c0db86ed1ede1f7c21081cb03df0a0406b40f19ed2000404f83c7003239cc7b883e307de3db47b38d7b094603c401d811681e3037c7b2803d013e0f1c0c6863f1c0206947758eab10b6574a06fc09f000201e61f48f708003) (ReplayFast.packedGroup 6 0x373c7958e0101220ecc0808eaa8097000472280111eca011c7b781cd003201ec2108bf71eae0a2c0258f230122023c75581ab1baa380441f856880973d5c0008e4500323d647b883ef22363cc40f387011c0211440258452802301ec0898f6f039a006403d842117ee3d5c7b680371ed202340008e4501c600441e982b51ece3dcc6e4950305161264a4a8e728023038c0008e4500723dbc0e6801900f610845fb8f572ba61bbc37d80111c02066404c8dbd04a63d6414990991ee1004637791030dda1d540008e450072073400c842117ee3d5c047948b2ac63cac129818d1ee65744008812280f73db47b780371ed2000472280191ed601a42b08e01011e3cac7b9807b1af600e447d83db2ba652047b286ed0c2e015c3aa8f59014e4be490e82531eae3cc40f395d080f701a47008f6d1ed603ac7b780011c8a02a40598f6700f63d9404b94fa80f73dc41f6806900f502ce00c808f1e563dcc0e680371ed210ac06b82931eb2185c500880d1ec902a67b68001078e0f541e78f651ece47740b5407b9f0a380203ad2f91ead01a60008e45033206f2025ce5d1b2e52ba01fc95b094e1c943d091f6806f000401f8e0100ea012c03d80371eca0f8410140378152063403d8379084a00dc75580691ede06fc0008e4502023db460287110e4e28ba054c03f1c0201d40258019014901ee01f8e0100ea012c00c80a500d23dbc7b68f670002391401b8eab020200fc700818d00a606447b2407580d23dbc1fe80a880d3000472280751eca109c01b8eab007e38047b680690042012c2038d7b09be0f64a868eea80d301d47b2803f1c020064052818d1dd600047228f6d006e3aac0808c050e2a06dc8828f6b00d2072c04f4075807e06447004037806e3dbc27c81c700ea06340c3407580f63dac7b680371ede109c27c93491eca000472280751ce603fc60287110f2e541c08b40978f2a1eb48214075806e0fdc7b7403780f63dac01f8e011eda0ff40008e450ab200dc04b8eeb037602cc07581dd0e7e1cec3a1871f0f62542c73981c3022205ec3a78075012a006405b80d6812f00fc70083fd00f63dac9c280379af6039c01b407b807e38041fe807b1ede025c0c68e5d015335ec01b80e31dd5025e04b84fb007e380403d8f6f1eda02a4a448e5d2ac63bac6bd96231ec902a604b84f300024a8400c803f1c0201ec7b7841d1eda0ff47229035019639740549563276235ec01b8f6500d6039423f8a391eb217cc95295892605032e04b803f1c0201ec7b78f6d012a0ff49918eeb016602dc6bd80e3006d02de02594af006603f475f40b38ab60004722836906e60de47b28f6708fe0f2c24e80b2812f01ec7b7841d1eda000472293492106101c7b28f6706d23bac23f83cb2afd01ee27c81c72bba00bc3ba403f9eda00047228097007e3bac06e819900f606f47b780b71d5613e483e8f6508fe032c73981250aa624e2065d4fd248e24e205bceeb00f63dbc0008e45033206f47b68101036e027c0e580690e2a301405b8f650e7a41f439480ca80f70ff406d80011c8a3db400c80dd037606642ad81bd03ba03c439f8f650f3654247b383e500f5036e6bd80db006d01ee212908300f6114a04dc3e31ee101ee43f8450806f00dc7b440758f2e3da421284291ece3dcc24e85fd076900de7b680751ed615646bd83db081a00047228039006d01e60008e450386091c7754075800239146bd80390032107403a8451078e01dc376879700f200647b68f652a123d9cb138f7080eb154c7b680011c8a35ec01c807b00ea1bb437987970f8a026c7b283d908fe095a04dc00120fa4a8404d8447046617bcad08581073d026e00c91931ee101ee6bd8001003209bc83e92a1048a464cabd940310ee0f7490e8f671c02026c03d8eaa84df154c7b680011c8a00e47b283d908fe01dc37686f30f2e1f1412bd50909b23d9c24c83792bae3dc2122c447046617bcad0839f0b3621da120c0011c8a00e420e841f1ed23d9c1e9849d232a01da119cd7b04663cc400c86110c7a18a47ac89131ee6039414395590dea1db43a482b71c02094c98542338b42017400083e9073e563c8e18c72837b000472281bd01fe39cc0808eab012e47ec91f420386e6251c841417b879e05ec7b341bd9ed6000472280e1007e4d420c8c019249e02541b98273261505ee1e3882882f312cc84f414d8002391407f8199007e46fca6c40b7800239140c781011eda02dc6028d7b01e23d92034c019206a01a47ac82931ec501a60008e45020206dc395817b09be006481a80fd1ee601a408bd0831ecd01a60db808900d210643d340fd85423d8a078c37300a20fac4a940b7800239140db8f111ed6027c07194ff27123dbc7b2950320fa3d9c26f83d32a19027e000816a8137154c7758087082e01a40008e45003206ec06e8199237a0774140873f206a1c7c0e18e73094e0d9203dc0011c8a00fc043841700d2154c08081bf032a3bac06e9021223a46f439e825305021ca40bd817909be0914b148b6d1ead014ea84941d1809010624e8f6c80770ea4847964c806f478403b400180020104739803b1eca3db40af8d7b07b2014a000c019006e00049008e010de61d040208e730aa63bac810923f1d550106095814900f63aac0de82331af6013477580411ece00ec7b280370002154c00c808307ca))) (q (q (ReplayFast.packedGroup 6 0x57aa078c0ef0c5653d42dd85f501d6160497785ab06e60e8428d837481df03ac2c085f50b4a03bc47481511abd03be07585f50b02169436492cf2b4103ae2c085f50bc23eb431592ef1ea1035e98093a8806f16042fa80d7041e2cdc01b85bb11d24a5c2b88d5e806f035c1078b370bea1b242c08e2f1f3645b410980171ebe0d1c12785a1006e446c6bf80832376300c0c38017068e083c9df8f3b141e218c175886a806f17d406b820f0b0238bc7cd80171ebe2cdc1a3824f0b4200dc4478a8e806f17d48b680d7041e4efc2c08e2f1f361b240f58b37002e3d7c1a3824f0b42082c27a93a9006e0bac43f8407005e06244478863141d00de1a3803701cb482c6ca40d7ac1e1604ac885f50b56169c8b680d70c5211f428a846f1cd5035e2c085f50b565644801801701ca060c66485a722da21fcacb80d7139e42f42ea8f43176203aa06bc6c90d761604ac8801701ca060c1a394bb0bea16ac8018cc922da38bc43f959705da0bcc4e790bd04a205940b091bb0af25884796852301ae2654075cc8b183e2f6450e8b771b722a4a072c5b92355038e2f7838729e9036e6648ab7075a2a4a06bcd751b3a392454940279ea2082c01388e50a7e3c7a00cc67d0a560062065c66d214e209485f81fd0f76232a05cc1df028e368c0188207248502de0ec94a901da0d6205ac45f03ed02ce10f8000816329041d68a1c81532a34a288a80813f451c40e878f0d5a59748c7409b93e21a2467b85c50d4502662f394cf012f1e1c89f40919a02000203dcd251b0501e62bf832a80eb0cec155935e80d3102c6b640638a3a01aa029cf511c5e2b2a013c0271ea1012e160853b2099009e717920707263c7c903859b0b46012c1f0802f004e00b40a984c12a4a178caee8661084e4d2496b9054807f0c8c01f404ba40e0f840178027005a054c04084c12a4a0c0c020c1c72bba40ec7d6403f805e009c0168fb8803319bc89540118202065446140019dd600fc0348e0100020044031929e8023004401f8f6b0aba03ac01b8f69082606ec0468041237a063401f80691c02012c7b28019249d01060258f650002014c02091b31ee60a1c03a8f58808300fc7b58f6700820f3c7b64041806e3da41b7879b007e3dac020825480a700fc0348e0100963d940088f6b0aba03ac0dd801900a501d601f80691c02012c7b28057051601d2025c001007e01a470080111ed6157401b8f6911f64a7a000c011007e3dac2ae80eb006e3da420980011c8a0f1c0258f65008e0db421c87ad0f2a53e47b6404b80f23d9c1e3803f00d238040088f6b0aba06ec0008e4500320f846bd804b012d01e61e380371ed20dbc008803f1ed61574075841308721eb4020879b04a9014e39f804b03b900fe01b8f6900f63d9400880011c8a3db40298eab007e137c0c5809e807f00dc7b4808d00f63d940088413037600fc7b680491af60004722847f0ab602443e08099078e01e426c40999eda00dc7b4801100f63d94209836d013244643e887a50801026624c849d1c663d9a048c0371ed201ec7b2801108260db43c8840080a704040c784e3180a2104a80403f8022006401f849900a635ec03c80411c723d9a020c041002101e61f2807880a700fc0088053013601e60208f6680a701cc03d801900a622747b8841f01324502029c07b00e600fc24c828100023d94008801900f23d9c20f91d70056035c029816680f300047228047016201dc3768281006e3da420989651a9e39cc0548f5900f218c44cd40799ee617fc7b8809918d1014e01b8f690386545c03c403f807e00040b8403f806e3da403d8f6506da00440008e45007e0f1c1f28f672b263db201fc03f1ce602a47ac828100f63d940088523006e0004722805302023aac04881c3102e062c91f8f671b12317c1e58f6c80a700fc73980a91eb2423c79880b5016201ec7b28011037600dc7b480011c8a00640298f570516079c7b18f731f8244d4ae587410122023c2a98de503b9014e01f8e7301523d64140807b1eca00440008e4501263d8c0e488171ece02cc0298f6c81670004722818d033209b470040a980320a0c1438f631eae3dcc0499134807f01ec7b280011c8a0044a6c80a91af605347008f850002391407f80371ed2104c1e383e5007e3d9a054d0ab0de61c7c39f80b105020004722807b1eca011c00881bb003201cc03b96a3113a0f1c7b8841f0132115c2a981e106a20a948b78f58813318f431480ee80f7000403d906702cd01ee03d90671af60264755809103863db40718063006e3da400884130376023400c855b048207bc64040999af6038c0008e450072018c03d80371ed2004420981bb011a138c87d950122221c9c37f80b90e760a040ed8351054a3d648b793bb03f2094c04c8e00812f00e4ae991331cbd01ee0008e45031a0664ab18e00802300dc7b480011c8a3dbc7b680110822102420a8f671ed63dcc03d80971af600e4ae986ed0e3602a47b283dd23ba0dc473980f929b102a67b780371ed200442088f67082a3dcc03d8f6d0002391404b8d7b0072574c377879308fe0db41c640979ede00dc7b4801108223d9c2048f6b082a3dcc1f2809f09664bca03dc001078e4bcc259816a802300447b1404b831a493a024c06307b2038c87c8048802300040b880011c8a3db40088f6508fe3dbc00c804b1ee6) (ReplayFast.packedGroup 6 0x406a1bcd28b25424d24040806100a20ddc008c0812516553c86992a1030a466c24c83791d863f2c77f8fcd1f8e392c705855b082600421bbc0d302ae023e8d884c080a34a849459313010242bc02881cb1421014695093130a9a10ac8cd8f1b221a42bc040928b290e1194248955f0d6e023c1d180511646065a047c3770bb5018609f90d31cba023c040919b2516553c8e1956300ae00cc1b881970b8e01821c3cfc31b2a0f5c7e486391f9d067e0409377232d046e232802113fe124c35b91e4810311940409536818b00c41c3408188ca59948cd83910be659bc28b848d070e020408d80c52a6205a41f088e30bc5046e0a9819f00650316040966f0a2e17cc1c8909709820dcc84183bb0496183c2ed4081acde145c28d919b01020314064894d0a9a19740cf8df881030e44b378517070e123435a85f308ca5994019815302d239c41f583ed07c2020408d86410982071c81d43878be61624126837286f343d4897834713b2493c5fb8bc286eb1b2cb3643738bba4e8c2f0436f951a26cc0eb8ac686db2a344d992e7158d0d9e02e804f07e50d6682d8f5504f102ce19280b281fb11c477440b38d8e1a9405985bf002d02ce1ac836f2c8a07f407e86c706ce449435280170b7a438c68091af06da02cc55a436d86de59140fe80fd0d8e0d9c89286a5002e16f48718d0106da37041b987b701662aaa1b9c0b315850dbeb2281fd01fa1b1c1b391250d4a005c2de90e317010d9e6e0836706da0dbc1ac8cbc86df1edc650436781fa1b1c8d790e3173634040598aa081fb0d6436386a10cc20bbc1b380fd027e326a07ec36f0d8e1a9400b85bf06ce1a84330837319da4b5451a80fd17e10dce36386a10cc2432a1b7c3670d8e46bc6e08cd286cf1b1c8d78ca906da1edc65d8359a1c6231444f8f130d8e1a8432e86a5235e438c9e585750af23aa43df863d07de0d9c88d835886db1b1c350866122790d9e8468366859b18a44cd42938d9a227c462829305990d963068c8a86bb1f1c38c4299853229b21acc5ab0b890d5e5478c69055a509a1a7c20f05d90cae15982ab16790c2619a90a0860f087c66043058ea241420b0d40f14bd052e74a8ff702c2399a07ec307060a0ce4288852b01fa052c184832b21ba20d41608cc08657438c5c143098a5619f435f83390a2220d441e82c10f1e5a0461440fd831a03f2183c18d01fa0c140a5869d193e50849248c2a860b0ce4183830502963322182c339060e1444308855318d6252418243078a2214ac22c414b867214441e385fd282e1a0441a883710761de43da87cb102a1f748ae857302960c1c65b8cc529ba328a183c3c70bfa144419c8681282e20d43bc87b510761f740a587cb22ba20f43c7852b060e0c246108c9d03ae16f4637856706ae0d1c30c8d3d0fe10c1e18383098d3a3b5c658414b8672144429584c508ba052c24286950ac90c1ea108c9c81fb19f407e830718ce17f4b3e801718210c1e07e8511086a0c16265834e81fb28a450784cb01f90c0e993849485c31714858419b867617ac3b0819b299d038e36185b901c50b063369172856f146c1cc8496856b038c7d686cb068e001a153c0eb180d0a86018947281fb10d433e852b01f90a6e33b869110361f74408906324964fcca0b852b2cae181c30287050ac50a6653381d7133d0a2e54581d713610a0e56582ec85030cf418a40758cfe01d213dc5f31a7d09deb278926848f0cec123427588e63982139c50b276909c62178bd684df1b344fd426d87da3d0a12bc6b524b9095633f8722849f3e542ce42478bd24982122c21315e509062f78f5e84671b147d58203a162338c6a185751fc20fbc8498b4d003a072c0ae41f9a64220d42c694e483ef0c9cb2141ef9d3e1af412185fb04f5079e18d89f081c7038c7a841e1a8d22eb20eec17717c1076e0bb8e97257507360748cee8387566464d41bf8d26204c40c87610dca06f63fd89152825066662a8cb8832b035420341918bde00942c0805526ae32420c7d44d06763df43c341899a0202ca0bdc66f20ed05961938cd882a30c9c317414d873e40220a3c6870d864a8a096c5fd27e9049601b8452821b0384086411793a6064a089c58129d5044614d847681fb305435587fe81f70accab840f98b7a5652078d1c7219903ae2dc921081b719bc42c40b19d9620cc7834045808a03242a84045a68a45fc7904041864e42c201bc0eb042600dc02290390d9216049d483c301d63ebc0c1801f0bea304c66485ab00a2169c07892110162015c02d8021003a38bc07d80db008215dc28a818881e316042fa85ab0b4e21fc23e40db9582036c21b40eb81d6011481c80f10106424c01b887f2b7d03ae022903901e216e407580f9151e31ac8a3881d0f1e2c2400b944d182103e607580f1041e011481c85b9030631aa058c9b30162211a075c6c92572011481c86c9006e16049d483c30bea145407594f51f5a525c44782990b0217d46cd85aa81d7146c28a851d008a40e436480370b024ea41e1856f1abe2a7c07540f1808a17d4364864b089a16042d290391dc6147428a851b249e525c075c0eb074103be6d683d3202103ae6188ed4808b03ac01b8e2f0bea1b248b680ef0b7216ec3158d81213e03c400f801d004201149878cc91fe6016c27a93771b2204b494c955f26920b6c897901d10c6)) (q (ReplayFast.packedGroup 6 0x3cc87e86c311ba462a0cdc3cb0ba20e8c0cd8381051e4eea1c0c3e107ca0e0495a43e58112021c6f943e18112021c0798de11a6237bc2ad80e281e7107495a80f30b7e11420cdc089033634cc0718ea50112156c76d43dd8d86191ca5d916281c70e8c1ef86c301c60f720cdc3cb0bb217441d183e503360f7c071897b0cda0f720cdc089010e15740cd83e10c8e52ec8b18de087c30e44295851907c10f9635a86c307be066c1c8852b07c34b1c4b3419b8aba22c447f80870116066a1efc089010e022c1f243cb87460224043808b1bce3adc1e583e11d660f7c75a855907cb24245f088b913024aec92f824687bf0e8c36183de87c34ad420e85ef1d62177428c876a87bf17bca9993b71d610f7604480870116242450a8be1117225ec95d85eb0efa1e043b186b1048e141c95c8980879702240458eb70bf602240458e9b077a156c75a43bd8112022c4848be118920ed633d8934875b021c04583211c0d0eae2f9817f0b5200c460643a3874617dca9986c32cda0e9c49186c30112023481e85290f9a20ec1d590dd19aa23021d5c089011a40f43e787810753022c13d43a781120234045890912da2f8464d937525750e8e49d88ff0112022c47592bb0f0220f4111893487230224046808b121623cc4ba90c525750e36044808b22620e3448392bb11dd0e363e48089011a40f2144c78104f74aec4754141a3aa0502110ce051c4e16cc70f4141826e14740d9851d1a86021487e956d00420c9c0a041e9914e19fc9cb41d991ce22fc88988848337091ca21891e828702cc49f40b7a292023a006c16303260414006818d016e2c245698b170cf21a4c40988110ef21dbc26b8679115e2bec57390c329ce2084487896f03d2445414481b703b2040c3ad8757222214942198ae90fb502de006858b0d1e065c08280b702860414347800d016e064c2c58011264e08846ac819b09ae470caa785f31f62245c2ed85e10bf6090c9f98c2317ba430c5bd422188d6119c23480c5028600ca0cdc193016e162c347801127f21a4c40c87ed194a2dfc65d966b153502de104838d033600342c5810707460e241f8865509a61a5c40987e30b260e3440e878f10361f741048e3b0d5a02dc408876f08be196455481050326058c1c8827b044204148c796331c9214bc1a990b70bf6148c1518d691d7e09fc491427b84f62df2110c3f109a61a5c409881d0f1e206c3ee88110ede19643288221074d0e461c88b12874f51bc53b43a396f2327c5ed8d7715290e861cc8bda871b0824006819302c61a3c5d283a7184204140c98afb12022d6460885f30cf20fc443c8aa90d22195422f8e3b1846204c61286ad0bce1f8c3bc851916de111461685931e5a2eec0fe924504f100360c9800d071a0e845e983a316b620448319139071a0e9e0c98c2687430e8408243a383260034611838d820a0e341d0c3a106f204121d0d3271ba50e6619a905f29ce44fc403438d801a19cc3498813041220448318163073204141c6892f103a1e3c40d87dd0ede49bc8ac918f0a460a8c2fd8ebf04fe33340cd8a59227208845bd438d871a2f821ccd283162d0e3689c8bdc801b064c0068b59177630ac6bb8a82801b0414869838d078e058c104800c84431de419a94e728e2417c16080b704420d4a006c193020a0e440068c9f16f24f044098e490ef2148c2948c990a324b1c4328bda801b041426986971022418c0068b8304f65a4c5be427b8d2e20743c78b4f231e49bc8ac85fb0a460a8c75f827e801b134c34b881120c60414339849920ca4374a6385fb0a463afc006833517be14645b784450cb62f940509365041a09ec8fc8be6801b134c83285fb1d7e1a5c408906321ba14bc291881b0fba5514a63881d0f1e1dbc40c87ed1026041416080b706a60a8c143827f1966248c4908769043e56cc00682f884ff146413f8c610cb50e465698b11228e134c409926f0ef2148c2948b150a324b1c75d933315cd0e360b18b17010208240cdc105124a24a40c68cbb278239248c7881d0836181c3c7819b0d5a0d4c4c180e9037646f20cdd1b5066a2f820b1c1631b82066a0b1c1630336094c1bcc1451a55058e2f5867304a627948a6816313fa451c408906302c617ac1bc89ad13422d0c2aa90ea86f3451c40e878f11ee5a1a0cdc19b0326546ca9181fd023a0de410481630bd619cc8a391b520da204c19b86550f6a2f542428f9513d50de6129858b06f2066c16d951b062e5524877419b83360cec8f7437983360cec19b819317750dde2f591b4833719cc10485eb2299058e0c681050bd6058c19f81fd033646d20b1c33f0bd6193c1048dc102c5066e4af820882c70cfc2f5864f278e451c2888813103a1e3c5628c4d0237066c86740efa7c6228c8da409586821c4a047c093012a031c064923280c338bc2fc844b205a00ca008c13f002101465168c2f03ae32fa008d31300c2434c040919b25164a84aa7805106ee061400884c10236023a008c0812516553c86992a108ca466c030931300a20ddc0c28491238603bc08d936702c6004481b817082c7065c06186b702c62cd45b884230bb5046e78d8371083e0e8c02e806b10c6292c52740ef81024a2c8cd90d300c24c4c02883772386563c1bc816301de0dc41d1805d023601ac79693b91f0e25242e5901681df0d1c0cb85c701de) (q (ReplayFast.packedGroup 6 0x22c929404b800612ec45888130ec217a406b81fd0096222a06bc1a90005025e47f88130fc6025c2f3951b03fa200449a40ad8b160224043808b2a8e0c5ca8d95231c9e381c756933f034a43da04bc8130ec2000c04b84bb2a3607f44588087011617a40258267066e221204bc761010e022ca8d889703fa4934a91811d2a360b6c18b9547010a22ec7bf8207012e548477e810f0b0e056a04bc7cb0f6a0224046905312e212944bd8a3d1b82253a025c0870116098a001c0ad01ae025c02580890116000c07188a719c622e492b873122624aec45440e3812e000c025832701ae022407181d711723eac11988b50a0e1454a1a88b681c7000c04b80890eee22a2001c0d7067a025c02580870116038c079811903ae225400187350ec6091c5508037169205d413340038096035c19e80970006050c0448087028e223428981a3023a0c9c0b8816b068e1b8491f8dea828f012c28d83270465046607980d7067a02240438119034206742868513023a2244950888c82331cdc3c6952f01ad03ce06b833d0112021c04582ab01e6046413286ab03421cdc3c690ce81e703cc0fe82ab01c6035c025808b03ae051c0c786eb17c1063e02580f302eb07f40a0414791a6050636281f682331d8c3c590ce81e7035c155833d010e022c971825e81c7035c19e8087011603cc15780e3048d03ce07981fd2c8e012a079c0d7067a012c0018087011603cc55082ab04be1d9439b8ce3247503ce02580d7067a021c04592c9126a03cc2f5857f0ece1642079c0870116225c155825f01c71d8c3c5835281af012c00180d710f61b0c0a188571096025c42682ab0676335449a885121b6215206bc0030286215c4258097109a0aac043808b0bd2063a04bc0e301e6025c06b8119193625b428681431212012c044808d01162f8495d81db286a1dec22d86510cb225743b993970d0e466c29184bd1c7a234a08cc14308f20e9a079c0f3015a0224045811905121f3a08cc089011a494402586c50046146c48e40f3812e248a06bc00301c621b406b804b0d8a025c001886901120234928905310c2219c28d819e81c7025c0018089011a038c434903d01af1f3c3c080d681c7050c0718339067a239a071c511012e012c0a18089011a021c0718907207a1f3c39c81a3023a506c460824911cd038e0a1809724ae0e343984097828623fc04b80890116038c92b8731226209ea071c0970096000c42a80d7066a1e043bc883d0f0e44e4433884b227e051c43d40978be6012c0a1809701e6242204bc5f30096025c0798be0812f022404592bb012e022404592bb0ef21e1c19a85f30096038c079c6c525c9038e89f8894812f1dfc39b83350be6012c0018089010e025c0718d9110da36fc44a850703460474a0d88d310de24d2071d2e51301035e00181430112022c42a92bb10ad02b60a188fe812f1b0c3628980809702b44cc8143121a000c440833d11ea012c3bc8097114102b6001888102862434056898524ae1cc489880d6815b050c48680ad12ee00dc4c6808b1b22228445e82010bd60982056c6c9015a1f3c3c080d7809623d2056c00311021434044808d24a213a40ba89548097050c486808901164aea001c93f02860504001831b0006012c044808d010e383406b8ec6800723ac1d1804b01c60d1c044808d010e022c95d87811d9a3e3c7098d3b107a069c0d28e551e1e000c1da86be8007022404592bb0f0220f43bf87cd011a148c00188d3207a44e44688d89119d000e291808901164aec3c0883d0efe1f343be87630ef61dcc0c6808d0cfe4e1c2fd8003117240f489c88b71b1222d2001c2d7066a02b400180870116091c07982090aae11e453440f38d6217942f592b303f60fd44c540e38112023445588e71212230419b91370efe1e043e6883d207a437489c89070a463624482404b87460224025852301e6038c45588e711820cdc89b915721b9038e07980e30096148c1d18089011a021c045811903b24aec9cb877d0efe194433f87630f9a13b42e8824711a254cc46f41198112022c0f488a881e7038c02589390d1202140448087283604bc18d82db2c8e37a49a18f1f21bd038e02589390112022c07183471d5d038e044808b06423ab206bc1a52835012e07180d7034a012ca0d8327068e022c7c440d78096021c0458e09075a0d1a025c0e3272a0e8c2eb85d10bb2012c06b80f314960f7a079cf81010e1b0ca5d864107ba24d412885bf044200c45b540d7809617441d185d71f02021c07981190d8624d406b82212bce190a08cc08707463e04712844f010e0f8c110893480970e8c071828f00960a8408c83a307be05f41c885fd1269046649a811907be307498486870bfa066a150c5d10746175c36180d70c8616fc1508d032a664e32150c5bf2855035e20e82a10d81012e2ec83a300961b0ca5d82510062035ca39404b8096038c1d183df272a021c16785591c2d0b3e0438e14809717642e883a30bae038c0d380f307ba1ae41ef82cf0d36012a167d4af20290a3e1d185d7077a0e0407982cf051d0e0604383bd0bae37fc2eb80870ab6388a167c55d0ab64122147cf250ab23ca20cdc52b12cd038e1e585d707960e8c0448087011617442ec819b1be234d477080e301e63b741ee82cf1d82185c1c8890b11e6146496393970cfa259a079c5d9256a) (ReplayFast.packedGroup 6 0x2b744da804b010a0874054414b843e282459d831513910016002918f0bf60ad2054c4d70a22075c992856b219e45942f680ed114a017204bc0970b720ca204bc1e7012e47cc2dc86db1f0e0c9c7e740a3868e001c59b4097a3e616e436185f50c86192c0578327279a2ed2007c20f001d015e0e0814a801f16ec00585bb01464a3400786270c7630c402b92af2ab9003e01b85b90b7616b4012928d014602a41628dbf0a4218f4a3182a30bf209b42cb8183068e3eb48018097296213c4179866109722c8c00740a98bf2028c2d685b904da060c664867b0b76009401b81591862493cab1921f0c8e17ec0548d5d02b63ccc0a78f5a82b733240f0821f16ce075c4f140a986de02a20acc1f32a7e08c47aa95432941028e0518583199e214c96b8cd082ab1d2c3244151a336003209ac5ef001645b4082403b8bea169c01b908f0f4600ea031c4d71935017e031807f00d604d402f414f847635f2001c0030535052e00191d28093000c0244147800646f2092c0030f4d038e0018d4c8137000c386408780062d2a02ec0030e1d016e0018706801f2f6400b8c1f18be0fec9ae8d9106c9002e18c82db05da002c002829f001e171c0f9859f0b321772005d60d000a003c0a5800b21cd011658689bb2d022b92005c0030016317c0008067001e04fc63d820918d6319c14d8c62801f026c00783f90009003e005801725920b2c1ab800f24ee3e62007c15b002e4b24165800b06ae0b6c17680050d12002c16d8213041616648208ce30a8e053c7cf400585b60c64176800f2c323e5418c800b151e0b6c00b94bd000a0114106820f05de466c2e0812b2636245c2f986d903d6500c13a81f4808b0b2c1ab8fa0801f002ca5e8c5f2c320c6400b919b000a3fdc63d86c902aa038c2f7887f1fca011424e8ffa80170c6402d814706b6486c02d8147002e021c0ba800b024a0174007814b8b8e00dc2e4412585b64734108405d810e486c005960d15de0b6c0ba805b028e0bbc0af813f1cb20e9202dd60f024a0c6402d8149028e0b6c02e95152342047409f91ed0d12171c0a5412580b60c6416d91a500b60c640a4814705b60494843868905de583c08e82e902973f946d083d30295049600b83192c1e2f342d092771f9d016e0a382db002e0c6402d868902a24734374808705da466c1749361073e049422841518632016c34482db05da0ba418c8fce80b7442418c82db002e47340438167027e016c9124147828e05440ac945882a30dc41df83711bfa005c3749108828f05441be802105b600ac01881791dfa0f0c06180871c66489c344801706324dc40a385c7069e17d41c3882e82f305441be8021005600c416d80171dfa1ba41e14151863248840a8417581ee021a0a8c151053a021a0a8d37102a2079c16d85c707820efc064828282a34dc40a885c507820efc064815b9596591a0a8c5c926e1051e34485c882873d4c1ac41198526005a087c0bf22760afca30410b8216490c1038fb88217083497d41019e3648c207accad19461edc65f40f385ae19b433f845d0a5644e426281f90d09038e1e18e3325e6400406a80c327b5037eb35932b2419035e858814122363eac36296430e164f0c11940af82a204fc96040ad8a5214c45ca401d803a00fa041c245042600fa032d42514ba2bfa026cce51df5010e10f8035864e0242009c323012100261928090800b3e147088035017602fc06180d901ee03d47f88fa1002601f4026815f000a094c12d88ed1e8e07b472788cd25ad00160018f071cfe06e40328ff70ac23844002818d0162587441484df1fd61024004873d0f561c1c6c982a9087900263d286fb08020024b42400583724474b1a800500861cfc7ee871f2b6e57a2026c03500263c1c07a80f701823e14728804d14f605ac7088e5120de1bfc3a08ff11fee158478881bb1ff647740bc8fdd07aa294a009cfe5006a03dc7f8840b1e0e03d47d080d901823e147fb8561079e2a3c041815f1cfe128caf181b90026037a041cf070ac23e847088e51009a29ec83786ff0e061d043d880af056656b2026cfa11c22094c12d88ed25da3d1a01ac0351ff6020c0268f851ca23fdc7088f070376156c4154035810601343858f85015a336401a40ad94f6394201ac083004200d48038fe4806b020cad18fdd006a00747c28e1106d63c1c06e80ad1d96071c0c2902309be3fac2088a13080102b67c28e110106568c7ee804d1ca23c1c0808ff708fe0eca04bc5f11279023668d8ac3043e2e9a045c67f22e102264a0813f072e0a4405e40878e160bc2042c52d0c0a4da2025c51103a214bc2b240038096204c001404b81121de41d4804b0007451c001404b91fe000c409804b010a24ec045808703260c5c7e980ac810f1de439988f101ae2364a91811d0d96022404385ef2c6e21fc6a093570a0e25ecb1e894f10e2068c96e89608117204c3e587790fc6000c0d4800301120234b1b808b11e223bc0c9903d2a8e0c5ca91809717c1022eb1b850703fa0224046808b065e0ccc35686570cb216442758970812f0224045851d13ce3f4c7278eac810b000c4098097002e551c25d951b2a46082c49d80850d9627d42dd810b12623ae204bc00309761de4475809701ae229a04bc08901160cdc19882d71191012e47f80971026000c0c987790096236447880d78112))))) (q (q (q (ReplayFast.packedGroup 6 0x32dc3398693103a1e3c8ac8bde813f0084612406f821a09a2010c021196e015c0c94021996e32c404c802100de29e457694e10bfa2ff2037c00919620264018802117fd00c636581908043005c6588cb70306002404c91471026325c717809f006200bc01089f517da08240378337162901be335806f0fe1027e2c085f106e601549768195071d026625d8cb680cb16040a5802480af3e5400440438bfa3322020c66b1026204440e87f120c61e3cb2e94aa807f09740e88e02801305ec059803f00ca0024021804115762ccc621875f19b60aac337819f20ed01060208043815e05ea01fc065196205ec004803f008624b402b90e32c8e07f465a866d153202643de8c4480af010c496803f0cda002465a85e71532533401f8043196a24b4004823d0f0605ec0598b5d0b6a3112021c17b0d8a010c28d8022808705ec0598041807e19b400481db196a01042f394cd184901063368aa11b8e2af201fc17b007e16fc020817b0d864ae40578520807f00fc65b804500ca0024057832700ae010c26384d10196027c6788fab1a0d032e5588fab1571027e193800b013e592c6548035043e2e4a04fc04507120c9c17082091a16179c0654043815e002c0214057815e002c02b8043954e2e240218cdc80af2a645118045013e0c9c00b80090a26035c0d7805703d246bc61d80df1889015e33f851307124f94a9787870f121f8c3da8773241a1224241811f0242195432c84610b260bf417f81ff00ad06be0058b7c81af144c022809f07120c9c00b8009035e07a48d780d683d31b0c2c78c46835f144c022832703ae163c0d791af1f561b0c68541af808a0e2406bc327002e002c7e58fd9243e568c778409f864e005c00580651486310c04f81d71a0e035c7d58ef11f95027e00b8c4300162e8455d952f0f121dcc5fd94711a1d019603288530bf200fc0d7809f02f2346204fc09f001606bc04b8aa11a2a010c5d141af813e002c00b800915322df461282b317be436c659417b807e32da04fc03f00ca083c6d38cb680cb00fc65b809f016632d40d7869d03b600240328aff150a30843378c191889019603281af0d3a076c0048b150bd21a740bd8aa7069233720edce93193106be04f81af196907661a38d36835f005c6128a99069232ca04fc03f012e32da03dcabb17f62ccc47b8c42807f01ec339803f25be3a6474992d90d2620743c788f719323704519403f807e00248da403f80f600fc037ccb50bd22c5201fc07b033e1844037807b033e01ac10988b3041627d401f807b035e067a03dc07b03b2451c005881120c6027c0ed85e7196a23e487541db801246d4283807b1dc600248da8c8929be305c522409f897600240ed84bb03b2451c4089063001601ec0588c4321d6027c29193cf1a21076625d81d883b7320c8da407b897601ec0ecc10517422fec0c0cabb1aee343a03dc07b001232bc18a8a2280f700248cd8209236a02c4612406f802e002c0228009097601bc01b807b150a26ac55c8c7f14d501ee25d9147103a1e3c03d89db16ba2b5c66f8b9e80f7060c0fe84bb0012060403d82ab138631fc598407ba28e20743c784bb00f6280a0e8d14710221dbc40c87ed0ce60f34b1f85b68303451c40e878f22b60d4c34c406f988e06040378ba2835f12ec01b8a99228e20743c78a2300f701ec57f9683166101eea268c24801334240d7833914f22f0403d8c0121c6002482c8b5080f706bc19c807b17f634245e086ad020a546c0fe93c717f90706a4c85da835f342403d86ad1406290c0d78a47020a546c0fe93c7148906be4d590e30012276c10f8a4480f734240d784bb041e070419c8a0300f6291a0e0cbc100f630020d7c1af13860ce457641af866e0cfc4f740b1862e548caa385e5016e02c448b81090a7902c62f280b124ce0b0c12b40b18bca069ca8d8207016e551c16d8efd062e3a8c1a0820f21c630cc2e190df25de02c48cd8893052e3fda0d3c0b72a36081c18b95232a8e58140d3822906160d7c08482bb1005069e6368916834b0c5c0059605057a0d0c8c78aa52a4d06865818a26833f32c42f58b14824b0bdc082809b1851017602e86088137049417b81050cf21a4c8c78e49102220743b7878f033e2944143841b067a54bc0dd80e900ba182489f8a9c80bb1fe43ea805d0136019c17c412585ee1a3c09281a1054606942f786c9231e17ec32192ff0c8d069617b810529be2a846bb8c0a83430bdc08286790d2620743c7819f9e5e0d4a092c1050cf21a4c408881d0ede1e3c0929683135e51c44f941258cf21a4c40e878f10221dbc40c87ed231e1814724897914920cf4a978353039e049438f8ac3043e51bc17c865705b2256c2db419d8112002a0cdca1919d5065e06980c30885063e0c18c590d1e002c1078213068e01140c782410b91063e44790931e75041e07d8be0808b319c0058045151e010c0058b68808b011400b894b001631ac25d8196808b0114635800b020d000e2668002830b187448a9404808b005c6088c6b151e12ec0c28c69006e00948a3881d0f1e51340224185951e451c113881c82f3003c054406389aa018a0bac51d0045059e4978bc682b714343f84159835e4ce40d9414fad16302a0a5c055192102a6686820f1ba2169c2c192d6810b0aac182944c80971a4440e878f10361f740a589d115b2) (ReplayFast.packedGroup 6 0xb1c1c48c2d15f6463c1569147040219cc8da860125c2204c289810d190900d62c582f70cf200d40c9800d020a017c1e385530a3a06347718693102620743f187610f1e049c1bc82c70b2a04d475d914d08f604e46168afb231e3cfc156860100dd04e603a8352826b2ef457e83531841049e17b8105026e162c33c82f7006a064c00681050a3a3b8c34988130fc620443b7805f0be64c6c0938207041a418c40c8753206206cc86f8135031605a4039823f043e04e42ee85fb295504e62be86df0b2104d60bf83ab0065049e0c682f7068e50b416a8f451e9e0bf417381491c8205a47a68ee701fe0fbc1f681b91e9644147a4405f8cf20bdc0c98105001a1474771869310221dbc093851d1dc64c6c2f982f703fa50b433282d50cf21a4c408876f068e0bec17e8217046a052402f8f991af2348c61b91c72b79017e28e8ee3263650b416f82dd068e0b9c818816900be00cc1d58b552c1630dc2bc83ef1f4d049e17b81fd285a0b541a382cb05f6085c11b82350736362c17394af248d04962f3867905664b8498c881120c60bdc00684310243515487541118726160471785f104163c7c920811106e5047e0518f5081bf12ec53140d78a72491c87e857881975834b078805250102865558091043e339a04fcc27153644fc65e409985ee06246644095aa86092c8fc4085828a4fdc03694471a5631e47388ace800724dc0018cbc80f73f6c7ea84e31d89019668f89b480c72fb4002c00b0009016ea06906880970c7404a835e807f198c4274005806a060c717803f000a16841484005806a12ec00b80050ce61a4c4098811103a1de4831878f0096016c616944d15be4e1c2fd94f50486417c57a405b808a00d400b803f000a481c7178183009612ec109820b0ce61a4c165839503fa016c0df82b318e6113c5a08fba80b7206437288130ec2016c57d404b8976060c33981fd1542012c5418aa10ce61a4c40e878f10221dbc83188130ef207f40df82230732295a025ca67037e295201fc035030607f425d8017228e204c40c87610dca012c01f8a8315f630b402dcebb030900fe0228017006a12ec025914710321d4c0c181fd0d1e009400280ab1b861aec1748b5915062bec4f28c2b236a087c8ad803f047d012e01a804b000a005c0c7405795a6275466f8b7e8097015c0258009228e20743c7881120c6206437288130ec200d425d81830426082c33981fd00ea0214180825900b62b4c0de8b8480b74374a2685230cb626f202bd147103a1e3c01a84bb030619cc0fe8057154206fc52d4057806a1a3c0128037134a5a0c54d404ba28e00d425d81830ce617c42c0868f008a019402580571542009401b806300b62a6a025c065006a12ec0c1867303fa01ec0258085994206fc588404b80ca451c40e878f006a12ec0c186730d1e005c0fe85f10b02162c0228611004a00dca26804a80f701948a388130f6a00d425d81830ce61a3c00b81fd0be216042c5804509aa35ac05a83850b4a17243088025006e32ec5bf8085009501d615582b3163901968a388130f6a00d42f88581002e011461084d51ad602d41c28c27006e00d42f885810b4a1a3c2e4405b90361f7405a85292992269a02bd1471022418c0fe81bf0446298a025c063228e20443b790630096456c15882a500822b5405a8ad8808343749c390b7083614c429a82f905b2021a01ac035001a04143a28045006a451c40e878f10221dbc40c87ed10261de4339868f001a04d42e58041002e015c1c483470299015e54a8b79194251342da83a0808300d408280410272011401a801718420e2426a839f068e4012020c045006a005c00480411842135493a8126808300d40828145006a0034082851d21c100d6020801700b600d402b851f264e051418185f30366553c0508dbb122e070202bc12513be015c46d81d7231e2e9c2fd813f1d223afc333804c806b016c00b8045228e204c408881d0ef2418c3b7878f15c60d4c1aa8065024a063401a40658c6e29ba02dc01700822d8409291471022418c3a290d3189644e461f4041802e30a400b804500b64a7403a86790d2620743c788110ede418c409877900820634abc8353006b00d426b80e900c901d694e8017008a010402d86790d2620743c788110ede418c409877904a655e41a980e900ea2fbc555938721ba417ca73913f28e2498a03ac18d008a1354032c67917c62a749c390dd12de20840f186d680b701045c68a6f228e135440e878f16a6235c0c6926f20ca0d541a9944d0a4606ec2fd841b054603a41438adb028e3afc294827f0011010609289df11ae2d845c68a6f0a260cf48a384d505c620743c7805703aa073c937906506a65134020841b050e1b7402d4057824a19cc4ef8b61067a454201aca610bde45b459c8ac2804301d49568260801300247ca8b7d15320bdc659821f006a32dc03d805704a6002404f80650042451a02bc057019601ec65b84bb17f5015e65b8057019601ec04c81811741032e03d809f00120194599407b813e32dc02b85ef001245b40064021903a1e3c010807a813f015c0108cb7013e311c5508ba30cf21a4c4098811103a1de4831876f0f1e4e1c86e944d08362ffc6bb905f2b56539a04fc0210196509465b80570ce61a4c4098811103a1de4831876f0f1e027c1598a6b04460e6453c40cb813e)) (q (ReplayFast.packedGroup 6 0x22082c4bb00da154c10486832369037e006818d01be2bc419c84bb14f9037e53b818d00da154c104800d01be2a8454a84d3020a19cc34b82e31026204440e877920c61e3cb408a89169202c40f78a6e820b037c5508a9500da134c34b881120c619cc0028183097603c62dd820b000f2cdc00390bb2bf61af206fc06d001a184406f8aab097619cc34191ca81bf01b426986110aa60824171800d153a12ec341409b81d6047a036c00d000a01b407880df15122b0c537809b2b362a84a6f8ac881bf03c408280371542045ca6f80de822f19cc01b8aa1030607f42f49147037e206454586e526da31f430d4105830601b4078820b042612ec0068899000a19ac5438a5f006a38ac55085bb023d03c60368005003a01bc0c184bb0426082c71789f51542024c52f85e91b820824afa91b4812700744fa8323277901b60068f9500da3704a91811d012626bc555963d0a2650ec55a409380da548c08e951b1b82451c40987b50976082c5c58093156608240e14093806e0462036c06d00df003454e406d9f2a001425d899d1536258c01b868319c246d2026c213030500d62838cf90411007e2f9827901e209f2006c01f1b82003200fc0350bce01b403581fd228e204c3f185910afa003400f85f300de199c234846706e60314049804c80df00d42f3806d00d607f48a388130fc616541c290f10c9e141c247800c80db162c037800c806b01b4006801f006a434c08285f706ea308cacb9293184d0416006803500da045c6164035806a0412036c00d003e451c40e878f00da463c2fd8ebf02a24564151800522aa0ada036c00d003e2f9c868800d0b161a3c00f835100222f748a3881b0fba204c3f18be10a561334a6489e917ca15fc18181e500d900d68cd800d8236041400f800d1b2e064c12980350ce62e1449b8c2d0d26204c408881d231e39243bc876f0f1e106c5f3882129ce3b4482f9159036e073201ac11b032604845ac8035150504868a3881d0f1e20443b7906310261de42f3811b020a007c33594ab1c9217ec2918ebf02422d3c19a91590fe20a8c13f91ea8243537c3c78673003e094c1cc812514ed046e090811b17ce537c5f24121803e17cc09381350242451c40987b5003e19aca918f952c7a047405895990da104d628392550411049e08d8121026a1aac2858009024e007c2f99147103a1e3c408906310261de43f190eb22b2463c1d78523054617ec2c88ebf03fa09fc0354135a28e20743c7881120c6204c3f1801f04a6162c3478127066a43ac7689159231e0b04291841b01d206ec1438937000a170c7ca806b145607f41068ef70fd232f41c583192c561e7c0528e10824f30b4a6f8c2a8243046c65094df193d046e08d81211842007c00285f7024e326c3648447021a2f6a093c11b024230847ca8a1f228e20743c7968117b504867ca960f003e081c8a3881120c604840938281171644e451041278242143c00f811b2c1e081c8a388130f6a049a090c01f0236583c8a388131f2a081c3da81211b86049e8d08b8b023a49ea090c01f000a17dc0938a251dc61b2422385070241049e00f8207024e144c8a388130f6a46845c5811d2b323292093c513003e00142fb86c9088e0486086914710261ed48d094bd023a56645ee411b83521b2c00f82c32ace548a086d147103a1e3c8ac93d9231d017e6978578803f007c02f81930b16546caa3961b1c9e17bca4c8f4081af17bc43f837280bf035c02f801f0326451c40987e305ee162c347951b2a8e0c5c0fe95491c9e4ba400081550b863e3206bc05f003e064ca91811d1f2a272c6e08b270a2658f4a1d8b2c80eb13f4004405f82c6007c0c991471022418c2c580052a36551c462821506860d0401484410241007e02f807502c6154c00f407580be3aec8a3881d0f1e01d4086855301ad043602f810d003e2c02086c05f1d76451c40e878f06a6007c59e832b02c1017e086805f0aa6058c573810d00be154c0b189bd021a017c2a99147103a1e3cb4080d6821b3e54164800c81af058c57d401f80be007c7ca805e80eb04e452d406fa64e021200fc58b0d1e147475d8137049e0b2c0d981ad295e05cc0b4818b01ae007c63091470b8608bc1798813044a0b543bc832d14ed017e03a8ebb0b160434037801f00d6393c0fe81f100be046c8a388130fc619ac2ca8385257a056c004411b8bca52642ee405f8b1606848a388130fc601ac0fe859500be2692086c11b024e26e46e1810c824f046c4de9147103a1e3ca2691471026268467082e48237451c40e878f1026049c09a811b19c257ca09acc39024e00148a388131d76162c33587f115ce17948a3881d0f1e463c8ac85fb05463bd416341279842144c57d810d9d760dda03ac163162d01be00282b700364c9c10a806a80bf0e1401a858b1d76017c03782c700ea04344bf8138821b308448092cb236a02142338a3280df3aec037892b00eb3aec0b18b1715f62b9c4b48b4280df017c75d858b06fe17ac4598e631106260c0059307168e075c04289bc80bf3aec1c4804500be01bc03a85e506fe17ac8a3918f130620742fd878f06a60a8c77a8b4703ae4a4c4de8b13297a0c6466c407588f246d41048447236a3924283944a80df220c57d892b02c5017e2c582c700de2bec02f855302c501be03a81391ace11ec245405f8b16) (q (ReplayFast.packedGroup 6 0x19cc0258d77066a204c5d387f11c920b6c08689b70a462dccb0883e3007e4a4201ac0350097000c00d81750be648a4006868f2782553434b40358006006c2f99357001214a441840338036000c01985f326ae4bf40044033805e000c00d81750be648a4104806d001a19ac68e8be11896066407d402fa3fe000a015c5f326ae14642228b6f00533cb404a4021856604b200dc01b002600345c0801b001a3304015801b000601b400693c11aee20743c7944d00de2f1200dc00300c6008401580030052325c19b8be10d1e00c40c1838f1c5e4bf400d800880572c6c573801319e601b2010c0030052325c104868f0062004c036802b0cea008462e402b8d1e000c0148031002601b46638021236900a600180290a3a004c04d81830b0217c47178005009a082c08887e10182034405394b5019e00bc1db815880531a3c00980030136451c40e878f0d9e17c49ab800925fa285404f401b880a490478f40139f2a000e00983190052004c00d85f10b0212ec035820b0452000c01587e1006627940559147103a1e3c036830b006a48fc02580291c5e0134035820b000a000c6d484bb003601b408291b48097281403888f722b23b4498a8d28806b004c00d80290be2160411484bb00d6082c001802b0fc200cc1858001059601b40af80e4806703449348cfe80570c5c36687e106820d8a001c013003600a42f885811c5e01ac10584bb00061f8406080d5238e012a001c00300d600a4105804d1c5e451c40980050cd600ac01a87f0805700a425d89e48007006c0148e2f002601ac2c08f9b097607f48a3881120c6206437288130ec200141e386ab005632ac0018cc680571ab40368c5d030a1324a0b8b128053006c015806d0026451c40e878f0052003403985f30d1e1b3c35c806b0b8600cc28b8319297a066c7fb4033a3361482015c02b0052006c34785c3001a004c8a3881d0f1e204c3358f2f0fe21794163814f011e02e406583191fee33a461a91590c2a463a015c02900361a3c2e1806b001a2e644398c29024a02e453082eb165500a6006806b0026451c40a80050cd6551c01585e50d6e17cc4e382150fe600a49f188c506860d04137402b801a004caa3801b00d6451c40a866b011e00ac163961b16ea271c72789170fe60dcc25293e28057006c0478013000a02c40d38343068200ac220805e805700348a388130cd64f8c3f88be30672037ca6f8a508037004c2f7801b005602dc0d2402b80260c6400d802b000a111c03585ef0d922384103801305b6045c02b932f0c6a439c6c884470bde04ac0198ef504d63d02019c2710af100ae035801b00260b6c08b84bb0bde451c40987cb001a1a3c9f1802b00120c648cd94bd234204ac2908b730a8e04742728ffb12a20ff431184aa8057004c18c801b00260b6c0158945068a182a015c01b0026439c035820705b6045c25d85ef00da00343478033005600bc2c3941f08e610145c78c130336092c1358093061643949c985048127057c7ce40338026439c08e806b040e0b6c08b84bb001a1a3c049853d021200cca5e89508127004c99786d880e70034051401b8036451c40e878f00da00340398093014703bc6b88b19144e337c614409380d6004c049800480e7006c2f7806b00260014aa392670a0e01cc049ce2f0107082c032907480e701ac00991471026003433589c712b21fc42fd94bd1ae24fcc08f4065805e09145ba401b8bde01ac0098005006e2dd443f844906e6198c32e85892382006c83a4057abca14f40e4834a8043133c6bb807080270084191806d000a19cc00981830976008402b93c11022418c078804d00ca082c2c08e2f006623942f883b71b82041400486bb0002087c26780930cea01cc19f8ad280e701b49e08073016a2934a0389c480e728dca0389be80cb007401040578042004c0c18e2f000a020c02b8013030607f4339806d198e28a4349833f102620643b086e50309015e00984bb1635008600984bb0ce6015c504806500424f74582402180e6004c02b818303fa19cc0518c2b0b0217c403680210bd2331a051cb63037e2eca039c0130976060c00285bb0145019602b8013097600140368065006e044c090807315b904861558c2a80e728244e48b0516764814592406580ca2d141598b0480cb0aac1568c5680af004c0c186bb00da015c10f8001278207f440c8753047e01cc17588110ede577c17c405780ca01b49e0881d0f1e004c25d80570242501c1558b6482432b7c1598ad080cb01b49e088190dca004c0c181fd0976456c8c4812100ca04d456f85fd26da31f430f41358026060c0fe806d23120484a038b8480cb274403693c1103a1e3c032940713c22d949e28baa80cb274456f806515a23be456c4121802612ec036818303fa46249e0881d0f1e015e01b805716b1004e09a800d00da0c1c0098120826b00345c041278d9a0c8c462889f09024c5a092cb992542320a090c00d0dcd047e0068ca6823700344fb40ef801a03ba08bd611041a01aa082cc391a5a538463b40b9800a077c05c82eb00d5037e0068cc280df47fca1194650d6a199c3308c61238101b603780df0976018c578800500da154c0318d99097646d44598bcb0d05037e0378a7701be269425d8105066e296a082c183097600140368553041204148da88b3152a09142699241027a) (ReplayFast.packedGroup 6 0x35ac3d9906302c5010e0a585e70312160492d814b0bce0624107804302aa02c409685e703123d440ab80630332179c0c486ad1f5a01d40dd9027033e05cc91f808b251e02da0abcf51005e06640dc81752426361494880b682ab02e40a186ab08ba14ac0aa8385090606543da861324f105560a581538bce06242c0925a825b052c0a185530bce062409686110bca054c0d781b70d721b3c107822a82a7179c0c485810c2217942f141438296050c30881550145052e3088148828702ac017834902e904ce05c820902ce4dcc05840cd8a6232a2064c64d193502f6107960e810316047178c0e80c30c8c001403b8272050c3fa87e70afe16440c980b4802302bc01d81890102005c33690d3191e063c01d80af028e004409a403b827e04cc09f8061015e0204989803b0296113c00b813d05963eea030c13f00c100ee09f803b00c331d42d08e2f017900ee09f928b027e4a1435a8081262617d4a53839d033a055c2cd803b02d2020409f93130bea529c1ce92850d6a06740578157004a054c06480cd00c22cda064c0c90985055e2fa964d190e16146498bb926ce42a40ab81c28103022405790d30102062c6e0814c831702bc8698139031205d42bf8081026a42fc23283852a6d05462848529066a0544b4886510315065e055812503ee07d40f9802f032e051c0a480a7041e2c3cb00946d297e093405b88e50015065e0cf86b5032e07ac0c44197854e00942dd962d240e065c4c48b3683ef07cc28e819f0a3e141c03181ff03ee02e401780b50cde4f7a0ffcc21018a19bc44481fb9f2a02520fbc51f0a0e07dc0fcc0b9014e00bc33780fa83ef067c28e851f03e6028c153900f111207920fac51d033e14a405141f380c607be19a80aa83d705d40f581ef00c605d401780ab014205dc413886f0162032c05b41ef80c6053c0f6c0ab033605d4283802f0146028402880790cf6174ca289681016a02c42fd87891d7e1dcca388b8b016d07ae2bf866d033e147428f80b90146018c22f85290cf64c8416b81e483d304f483b41bd9f2a01320d2c1a5036e06f20f2cf95016d078e05380ab056600ba0aac1550646231a0aac1470312055405394e302e9055625b8aa1027219b40ba8155224d00469c0801083c300140ce849080ef0f1c03b4113878e044a088c3c70221077e1e383b0808b0f4402241db87a601120eac3d7008907461ec8044839f0f6c02241cd89be14820e1c4df0a99061e26f81868383137c3ba400989fe00220dfc501001106f628180088377141400441b9880600220bec17d001106de2028008836713e400441af89de00220d4c5430011069e2a28008834b11cc00441a188ea00220cfc5190011067628b800883371454004419988da0022042c8870109065e064819680d30f240344195898a0652044c69d0111038628792a6812f246c64640198a1e006202ac09700a901a60708068832b143c4d441518ca6139a078c0b5005e1e1c41a80f10156014486740f1802e03c4b164139827205420c9c201005d04e676b81388323005c028418f8156028c97380a0801b326c61092e7001905fe0bf8008831720d435f409985ae19fc19a87f1101244acab883090ee244c429a853301d20bec677905e8007000c04c418980063312021c00300850616001819c8307000c85240898006022207ac00301e90606001836c80a3000c028417b800607820bac0031991058e001868c82c3000c55f415b800625ca0acc00314e505560018bbe82a3000c85c414f80063cda0a6c0030fc9052e00189488293000c6e54147800617320a2c0031cf9050e001831e827b000c62d413980061c5a09ac0032d2d04b60018e36824b000c4a04121800621f208fc003130d046e001896a822f000c4ab41138006136a088c00309b904360018cd68213000c682410580062e72077c00317f1037e0018cfc819f000c5e440c58006313a05cc003194502de0018b86816b000c58f40b1800632b2055c003185d029e0018cca8147000c65f40a1800628b204fc003149d026e00189cc812b000c5b3409380062e42039c003158d01c60018b2880db000c59f406b80062c1a031c00317d1017e0018af680b7000c5ab405780062fca026c00315c1012e0018bb6807f000c5064035800627e2019c003150100be0018aa28057000c597402180062ada00dc00314c9004e0018aae801b000c51c400588ce0022001c01b0976000c00d85f300da00343478005005e1ad400985531f2a04dc0a1922b00661b3c1a39293006a134c010926f20ca002429185fb1d7e196c106807f005624cc6118bf50a4e046a01ac0050006006c01786b5026e48ac6e98f9500da00348e48bee80670014001801b005e1ad409b922b1ba63e540068323006602845c64033805e006c2f980130d6a000c2698021001206a410682070cb6148c9b485fb245e0b4a010c69710261f2c3da8013005e1ad400193d30a52117c08e805a8027451c001806d001a004c019801b0006003425b8d9718a2537c6294013903a1e3c00d8003006a365c009806d001a349ca6d8c088027006c0018d971022418c036800d0042088c6bb8013175d0086036800d18165a2c0104035800601b400680339a362f846bb8f95174d00be002800d0006006c2f9806d0cd648a40ba9357041203140178033006a346c4be8be11896)))) (q (q (ReplayFast.packedGroup 6 0x4e40c4866d00060044035802b013619f4973912b0eba01b2006c135000e053409c81890cda00340f4806a801b029c09c866d000e38ac05540079b82000e006800f000e58f400195230c22046408e80f4800f05d400185fd00c6000c00a800f0cf6001c6c2804d01260cdc3378c40800f018c00a800f000e006c009833701b5007606890d8802b04e400684b70411003e017800f001a546c107818903fa000c8928174801f003403080b68007029c003800f003e007400a82f5023a000c0098073142e03840104003801a005c9c0951b10be0bb4503818905aa0074a29800702ea000c0498105009a05642544015814e003c00f800d002e4e0400a885f00ca008c10582131f71008e053800f003e0074104800d2702001c8078023003601cc01089ed066e00ca011c0a7001e007c00680152702008c001804c80470034365801506c200040c4801d02ea05ec0018f7b13ae041200ac01d0412003400b93812a4604740118065004a060c50b8f95179e0a5c0c4833f0029009600e800d2a4604741049381004e326c036807301be009422e818900521212013c01d041200349c08007004e01c40868025201e27b419b805680531ee43f38f7b02e9009e0069523023a007400380e101610096006801727020074a91811d0106008e0038117023e226c070811a803b003400b801d004616ec01380532b01008e006938100de05d48078189001a4e04003803a803f029c00680172702049c00680a7270200dca8d8b752a8e393ca9190c703e2035a007c323001b02ac031800d0272003a006cf9500c602ac05b800f04120cd40068137206205cc41087790f0e078c1a9400f801a001c0fc400d80c6007c7ca801f001600340078023201e06240038139029e1fc441a80250052027cb498174805307ac9434025801e008c807800d003e053c00381391e060094065810c804b3c0c0bb88250f761cdc40487c90016008c0c4825308be265c15c884504e6068c93880dd0716027437e87c30221007e0078023001a007c807800704a602dc09c855f007e048404c401f801e0034011900f000e365c00f80c5012a07bc444401f800e07dc0518137035a05cc0a8400d801e008c80780070032082400f8c21066a003440481f722623e5409b92ab0125008e2fb808a803f19bc007801904121844003801f03de1fc43b887d9106a02ac83b90a101d2028c01780b703a6025c86e938728e20a94aa2805c803f07bc337800f0032082400387f1015620d43c3801901460494b409139014202c40fb92b90082008a00cc6c9033636fa00ac07902e9003e0558007001e053409c8015201e00bc05a87f10f0e23dc03140158172003c0178007003e00dc09c814d0cde1fc43b88015012a002c2dd8095018a006418c80531845007e01b8139029a19bc3f88787003e017c03696810135007e09c87f10f0e23dc867803503ae2f82007c00703ee051400780290bea00dc717802501d608245038fb3048a500400f8173019219bc8a18e3517c100a68078007001e051401780290fe21dc43c38015289a02d200ac0cf28e205d2007c0150cde403c08b800e802b051400a8029800e07dc7718208802b00547ca805a802b001c3f88787037a00bc47b81fa801f1604012803104ee00a41228197003d001e0078149026a00dc05180b50b0222cc2f2802f000e14a401481cd002a499c94b83930156444c60d80b680531604012805504ee2cdc94b94f508522622003c00f026a16044598149000e067c0128277048a007e0bf9400800f00bc00781350b02052401b88b30bca0054b1685bb140e4a5c122820b070a0684334867101e21ed4099808100c6001c0ba80b7290651c200ac00b002e02dc055805104aa018a007c0630052063400f800f0bca1ab402180a9017204b40c49381005e012c02880a306aa00543c4878501621dcc831819902ea07b4a38867b25ea02dc35f85fb0d160b6c2918ebf05e608b400440a9808600a400f800f00961ab40c6801f270201441aa87890ee602e40518015016200bc0ba9471297a02da025c19b1dc5010e00f9381015500a600f9381015600a40f280a080831a2c0cc82db041a2464097817f2d1900a600f800f0d561794356802f024a02e40508179033e45b495c8189014603cc058802302ea000c43782eb2819008e0cc80230352069c0144023833e01d400481b902fa00a200fc0430bca1ab40ad8147004602ac0318041068e012c33f85811542083c054801f297e09b41218e9f0dd61dec3b9814329cd010605e8146801f003c9c080239346051a007c0630086179435680b908be008c17b8347001e056c0a380ab0b020954550820f015252fc00f826d04863a7c375877b0f0203a41528773107a01040a1c235047235ba007c2f7068e003a045ce2f02f1003e33f82d70d4e1794356800f0d7a022c1218e9f0ef61dcc3fb82fb0b5e05d2045c67f0d7a17ec86e85310a460b5c3a385df265a198c32e95db09c21dc417e96670161003e33f82d7106a20dc3bc880b0ee63a7c2be82fb0486478c0ba95db0afe16c40c4800f2021008e021808b0046051c05e804a8047028c01b86c9031207ac011412d801e3d42045c0ab016e2e5c7ca80a08087010c0a185530bce06242c086110bca059c0ba802f1b0a02dc114960c8087052c0a186110172010c2948153070a) (ReplayFast.packedGroup 6 0xf8c043840f1f91002e001800921920d1c0018009001654ec0028231000200347e88fcb29e23f341dd83e724260f8c20d8d951f863f2401e85591a8a087c5bf400b80064304864868709320014118800100ce0a54307899b01a63c6c1dd84291f923f2c7e38fcd1f324d9c25c855901da0a1407e819917d6070476140098006001400b80b3279a00243078f1b085e10b46324009800602cc00b80050462000400680092a96002c080842b0a9e3f447e58fc7236e06d477f828d082a3f0c0248fcf07ce3652005c003002e0024aa580b3000a002c53a8d8f1d863f1c7e684e3037606fc32f8dcc8017005c004801b00163f2c73c849f1f99002e001800504620004146954b0166003478d834d078a46dc0da81c506f606ec03d800b1fea3fec7f48f0507ce105402489028017002c056401b9d023ff424f8ff88013000c05980050462000400694f11b1e04040044017802e000c002800d01664f34307801f13363c6c217801c802f000c002800d003602cc9e680211b1e007c00b8fcd1f9615647e783e31f91006e00d8021800600141188001001a02cc9e68101003e53c47e783e319e9006e001800d002e552c9e6801f003600847fa8ffb0ac20f8c7f740218ab615747fb83e31fd9006e7848003279a001411880011e0e0f9c1f1830f003600767e6944f1f95006e00180b3000a487c1a682d1036a3bcc73680e31ac5005e001800504620004006882d1fc616fc00f8001115a156c78085b31e110016001800501660d1a004c001115a3f8c24f8e7a800b00147e58003000e034400b816f2c961b4a002c003001a002477f800501a203049e68fcb003a1a1c0cc801b2a1e05c40008e890276008460e8cf4804300344ee80a510d5007600280d1001a00747e6855b003e127c24e8e791f8a29d408a954b0375007e6548b9519f63614559401b800601fc7e580af001a1a1ca9d819907ce424c1f684bf19ea3f0c0af8c9b08fe392a004c003000a0304063800d026e336496a819f0cce198433282df00123f3400e953b235e1b0c7e5801700360c4c1f694d5070624e40d6401b8006003400e91af0d863f2c00b8499026e392c66c80c71b2a05b401c84b31f8a006c60e8fc88037000c218840b01ce0d9c03b8fbd0dda0da43cb81de802f0354060800d000e115c6ca81cf1f91002600192d50cca19843338005033e33642918075001204c400b8fc2803307547e44017826e392c0238523031a005c53a954b1cf203fc09191031f8a1c744ad401780064b543308667026e392c0c684991f9612e423f812910520d7408940058006035406880c1018e00340e1801700263f34048800b0d0e54ec8d786b51f96001409b8cd925aa081433282df097207046ec801a800b0244068801301aa00340e18fcd030e3bfc761800d1f96156c002400b8016087c06640178006005c86486870022034406a800d03860304063953b235e1ad41a38fcd1f96006409b8cd925aa081433282df09720704890801b862606c47e18d951ac20ee40e8401980063f2c8d786c3001a432477f855b05322eac5af83491751005e06880d5001a070c0568fcd002700541a3400fa1c6000a006c003002a003c7d5800d000e0d1c009400d80063eac362802100060054858801907de0fb41f385bd279a189433092d50cba197c0578fab001a345c00f967f002e5a6c2bc8ecf0a461aa40858a970706118c50d4017acfe007c68b899d0035003600190b100320fbc1f683e7002e16f49e6800f001a18947a9866125aa154c0008fcb1f8a3f0c7e481611cba382c034821f170a1fbc5c040218336080a00cc0031f561b1400c8202803f142c28689a68033000c00c93cd216216f43128fab2cfe000c0cd8507015e345c354801ba73a2a5a00cc003002e00549e6800f001a3d4c7d5800101ca30dc93e4017802a003c1a340158166000a009cd951f96076c0e88fc528b23f0a007cce3000500360a08002801714c42948ab2800f001c00580f70019002e0018f850016059409b870b021e06aa005c00b001b1c2c879400b80063e1405d80c1017e01f400686871f5646bc35986b51d120054009800b02be54b46ad84bd244e0bb478c934b02162562005c0031f561a1c0058205268e003a00ac003017e3a247d58687018602ec8d481c31052356c0af82ef034a3d72007c00b002e0d1c43189dd0001003600180c3017e0034577922d033608ca006c0bf1f0a002c00b83470af200340af92c50026003c84f872e8027002c00b83471495003e0058017068e1b8c4358a3a801b01f405f80bb001605ac0ae802d1929001e1938002800b07744ee4003800600149468005001e00dc05180030022001c29580b0800f00140078037001a000c008818528a6022435f883d10761e3c3ee8191000a003c01b800d000e053409c8003011200441aa80c5103e1592007c0130292001c09e800e802700140018007059604f40c281d8801f0034003814d027241dc0554005800a0036001932701090016031800d000a001c0018011015602c405088270032028c02885d2801b0034003814f028e04e400781890cda000c008939d021203bc07d8020801f000c09f81e0801b001c0554005801a003c00380ab027204d40c4866d27be001c0a680030022008409c81890cda4f7c0038003273a001409f8e910301003e09a8007029a)) (q (ReplayFast.packedGroup 4 0x2a2c5e88ac9051645ea005c003279a001a000c003000e4f340018009002232a40058005000200540578fcb002e13147cc8c21056633b2000c00300120044005800504620004033800d1752086410d80b3001a348462682b31f324cf414a8c371a460b44165826b1f923f442a780d91dfe094c7c4840f2cbe3f32008c0030016001411880011a72001c004800d0022432407c90c1041200640468c4d1a42179c083401980064304a9d90c9002e0394027909319e9005e99e8cf48017000c69c8007001200345388ac50016432407c90c115162b247e58aa10bce025c19a8a7e8017000c0068009158a32a405789c11559001e32280071b2a002c7e181d11f95002e32280071b2a002c7e2854b1f92073c7e5400b8c8a001c6ca81db1f95002600282310002002400386451b2a005c00c800b29e10066a2c8e3300323f0a00bc0090c8a00141188001002e53c44148fcf00363eb42e2401bac96000a00bc003001610b4b25860e8017001c6ca8fc51f9e01141668fc88013000c0028231000200340048499219246bca9d90c10d6a002c86b8017256e3f44a78828d07760f9c90983e30966070c51f8d951f863f2473c80d929ae103c6a386ed1d861e440d98db71f8d005e06981b5038e072c61b860f1d8639e477f8f991fa253c408180e9050a) (q (ReplayFast.packedGroup 1 0x8a4188830d0392459c000800f24d23d02000c0130006001c0048005001a34e41188001001602bc00a8cd904125854008839b0ffa35e2008cac51542) (ReplayFast.packedGroup 0 0xc19380030002003c0f382db0d123354b2386b32836023c02c812b122e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32913 : (runProg 6 (evenMask 217) (s32913,get4 s32913 0) p32913).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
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
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h31 h38 h52 h63 h64 h76 h80 h84 h90 h93 h94 h102 h108 h115 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32913 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3827,(R Z7769 u31 31),(R u1 Z3 1)⟩,⟨Z877,Z4982,Z877,Z877⟩,⟨(R Z1897 u53 53),(R Z5564 u93 93),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u63 Z2833 63),(R Z6961 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u76 Z185 76),Z4115,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1129,(R (R Z5113 u84 84) u93 93),Z1129,Z1129⟩,⟨Z2154,Z5678,Z2154,Z2154⟩,⟨(R u57 Z3032 57),(R Z7256 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4428 u38 38) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5240,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R Z2345 u125 125),Z5805,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3378,(R (R Z7446 u28 28) u80 80),Z3378,Z3378⟩⟩,⟨⟨Z638,Z4663,Z638,Z638⟩,⟨(R u65 Z1704 65),(R (R Z5458 u38 38) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6813,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3596,Z7615,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3868,(R Z7799 u108 108),(R u65 Z23 65)⟩,⟨Z932,(R (R Z5003 u38 38) u102 102),Z932,Z932⟩,⟨(R u71 Z2012 71),(R (R Z5598 u38 38) u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2904 u52 52) u64 64),(R (R Z7032 u52 52) u108 108),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨Z290,(R Z4183 u84 84),Z290,Z290⟩,⟨(R u71 Z1175 71),(R (R (R Z5145 u38 38) u84 84) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2197,(R (R Z5714 u38 38) u102 102),Z2197,Z2197⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R Z7298 u31 31) u80 80),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z458,(R (R Z4521 u38 38) u102 102),Z458,Z458⟩,⟨(R u76 Z1430 76),Z5268,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2396 u102 102),(R Z5844 u115 115),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3427,(R Z7480 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z676,(R (R Z4907 u84 84) u93 93),Z676,Z676⟩,⟨(R Z1760 u102 102),Z5482,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2602,(R (R Z6846 u28 28) u52 52),Z2602,Z2602⟩,⟨Z3651,(R (R Z7695 u28 28) u52 52),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3939,(R Z7832 u52 52),(R u1 Z41 1)⟩,⟨(R (R Z996 u28 28) u52 52),Z5027,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2061,Z5623,Z2061,Z2061⟩,⟨Z2925,(R Z7086 u31 31),Z2925,Z2925⟩⟩,⟨⟨(R u71 Z321 71),Z4319,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1222,(R Z5170 u84 84),Z1222,Z1222⟩,⟨(R Z2240 u108 108),(R (R (R Z5738 u38 38) u102 102) u115 115),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z7350,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4548 u38 38) u102 102),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1584,Z5300,Z1584,Z1584⟩,⟨Z2434,Z6715,Z2434,Z2434⟩,⟨Z3472,(R Z7518 u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z723 7),Z4928,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1815 u115 115),(R Z5513 u93 93),(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R Z2713 u115 115),(R Z6867 u52 52),(R Z2713 u115 115),(R Z2713 u115 115)⟩,⟨Z3725,(R Z7729 u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z88,Z4083,Z88,Z88⟩,⟨Z1098,(R Z5067 u84 84),Z1098,Z1098⟩,⟨(R u57 Z2091 57),(R (R Z5655 u38 38) u102 102),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2957 121),(R Z7154 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4360,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),Z5220,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2308,Z5768,Z2308,Z2308⟩,⟨Z3326,Z7396,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z575 76),Z4599,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1654 u94 94),Z5437,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2472,(R Z6782 u80 80),Z2472,Z2472⟩,⟨Z3528,(R Z7586 u52 52),Z3528,Z3528⟩⟩,⟨⟨(R Z783 u12 12),Z4963,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1848,(R (R (R Z5535 u38 38) u93 93) u102 102),Z1848,Z1848⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6917 u80 80),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,⟨Z3775,(R (R Z7750 u28 28) u108 108),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3833,(R (R Z7774 u31 31) u52 52),(R u1 Z7 1)⟩,⟨Z897,(R Z4986 u115 115),Z897,Z897⟩,⟨(R u7 Z1981 7),(R (R Z5572 u93 93) u115 115),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2848 u53 53),(R Z6973 u31 31),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4146 u38 38) u84 84) u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5121 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2162,Z5684,Z2162,Z2162⟩,⟨(R u121 Z3048 121),(R Z7262 u31 31),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4443,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1386,(R (R Z5247 u38 38) u102 102),Z1386,Z1386⟩,⟨(R u62 Z2351 62),(R Z5818 u115 115),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3385,(R (R Z7452 u28 28) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R Z650 u93 93),(R Z4676 u115 115),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1726,Z5465,Z1726,Z1726⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6829 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3616,(R (R Z7643 u28 28) u31 31),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3876,(R Z7810 u52 52),(R u65 Z29 65)⟩,⟨Z954,(R (R (R Z5007 u38 38) u102 102) u115 115),Z954,Z954⟩,⟨(R u71 Z2019 71),(R (R Z5602 u38 38) u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2910,(R Z7044 u31 31),Z2910,Z2910⟩⟩,⟨⟨(R Z297 u102 102),(R Z4199 u93 93),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1191,(R Z5150 u84 84),Z1191,Z1191⟩,⟨Z2210,(R (R (R Z5720 u38 38) u102 102) u115 115),Z2210,Z2210⟩,⟨(R u62 Z3190 62),(R Z7306 u80 80),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R (R Z4527 u38 38) u102 102),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R u76 Z1439 76),Z5275,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u63 Z2404 63),(R Z5855 u115 115),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3443,(R (R Z7485 u80 80) u108 108),Z3443,Z3443⟩⟩,⟨⟨Z696,(R Z4912 u84 84),Z696,Z696⟩,⟨(R Z1764 u102 102),(R Z5489 u115 115),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2610 u122 122),(R (R Z6852 u31 31) u108 108),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3689,(R Z7704 u31 31),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4050 u84 84),(R Z7845 u108 108),(R u1 Z45 1)⟩,⟨(R Z1046 u53 53),Z5036,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2074,Z5630,Z2074,Z2074⟩,⟨Z2929,Z7102,Z2929,Z2929⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4327 u38 38) u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1229 u84 84),(R (R Z5178 u84 84) u115 115),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2245,(R (R (R Z5745 u38 38) u102 102) u115 115),Z2245,Z2245⟩,⟨(R u126 Z3304 126),(R Z7357 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z493,Z4560,Z493,Z493⟩,⟨(R (R Z1602 u93 93) u127 127),Z5310,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2449,(R Z6733 u80 80),Z2449,Z2449⟩,⟨Z3498,(R Z7531 u31 31),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z748 71),(R Z4932 u115 115),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1819,(R Z5519 u93 93),Z1819,Z1819⟩,⟨(R (R Z2717 u84 84) u115 115),(R Z6878 u108 108),(R (R Z2717 u84 84) u115 115),(R (R Z2717 u84 84) u115 115)⟩,⟨Z3733,(R (R Z7736 u28 28) u31 31),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4091,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1102,(R (R (R Z5091 u38 38) u84 84) u102 102),Z1102,Z1102⟩,⟨(R u121 Z2117 121),(R (R Z5660 u38 38) u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7179 u31 31),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4374 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u90 Z1322 90),(R Z5225 u93 93),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2319 u61 61),Z5776,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3339,(R Z7412 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R (R (R u76 Z594 76) u80 80) u108 108),Z4614,(R (R (R u76 Z594 76) u80 80) u108 108),(R (R (R u76 Z594 76) u80 80) u108 108)⟩,⟨Z1659,(R (R Z5443 u38 38) u102 102),Z1659,Z1659⟩,⟨(R Z2479 u64 64),(R Z6788 u80 80),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3545,(R Z7591 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4968 u38 38) u93 93) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1856,(R (R (R Z5540 u38 38) u93 93) u102 102),Z1856,Z1856⟩,⟨(R u62 Z2787 62),(R Z6922 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3782,(R Z7756 u28 28),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,(R (R Z7780 u31 31) u52 52),(R u1 Z15 1)⟩,⟨Z909,Z4992,Z909,Z909⟩,⟨(R u7 Z1990 7),(R (R Z5587 u38 38) u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2878,(R (R Z6999 u28 28) u52 52),Z2878,Z2878⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4159 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5131 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2185 u108 108) u122 122),Z5691,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7274 u108 108),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4485,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1391,(R (R Z5258 u38 38) u102 102),Z1391,Z1391⟩,⟨(R u62 Z2364 62),Z5825,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3412,(R (R Z7456 u31 31) u80 80),Z3412,Z3412⟩⟩,⟨⟨Z654,(R Z4700 u115 115),Z654,Z654⟩,⟨Z1740,Z5471,Z1740,Z1740⟩,⟨(R Z2582 u52 52),(R Z6835 u108 108),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3620,(R (R Z7656 u31 31) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3880,Z7822,(R u65 Z33 65)⟩,⟨(R (R Z968 u84 84) u115 115),Z5014,(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨Z2030,Z5608,Z2030,Z2030⟩,⟨Z2914,(R Z7059 u31 31),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4211 u38 38) u102 102),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1199,(R Z5157 u84 84),Z1199,Z1199⟩,⟨Z2232,(R (R Z5726 u38 38) u102 102),Z2232,Z2232⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7336,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z473,(R (R Z4532 u38 38) u102 102),Z473,Z473⟩,⟨(R Z1472 u61 61),Z5285,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u63 Z2413 63),Z6037,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3451,(R Z7491 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4916 u84 84) u115 115),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1787,Z5497,Z1787,Z1787⟩,⟨Z2629,Z6856,Z2629,Z2629⟩,⟨Z3696,Z7715,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4063,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1070 u93 93),(R Z5042 u115 115),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z2078 u102 102),(R Z5638 u115 115),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z2940 57),(R (R Z7135 u28 28) u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4339,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1233 u84 84),Z5209,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2253,Z5755,Z2253,Z2253⟩,⟨Z3317,(R Z7367 u31 31),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z520 76),Z4568,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1606,(R Z5423 u93 93),Z1606,Z1606⟩,⟨(R Z2453 u127 127),(R Z6744 u108 108),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3510,Z7547,Z3510,Z3510⟩⟩,⟨⟨Z762,Z4953,Z762,Z762⟩,⟨Z1825,(R Z5524 u93 93),Z1825,Z1825⟩,⟨(R u117 Z2755 117),Z6887,(R u117 Z2755 117),(R u117 Z2755 117)⟩,⟨Z3752,(R (R Z7740 u28 28) u31 31),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4099,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,(R (R Z5097 u84 84) u115 115),Z1114,Z1114⟩,⟨(R u121 Z2125 121),Z5665,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3018,Z7216,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z363 71),(R Z4399 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5229 u93 93),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2326,Z5790,Z2326,Z2326⟩,⟨Z3353,(R (R Z7419 u80 80) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u108 108),Z4627,(R (R (R u76 Z598 76) u80 80) u108 108),(R (R (R u76 Z598 76) u80 80) u108 108)⟩,⟨(R u65 Z1689 65),Z5447,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2501 u108 108),Z6799,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3574,(R (R Z7595 u28 28) u52 52),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z847 65),(R Z4972 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1865 u108 108),(R (R Z5546 u93 93) u115 115),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6929,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,⟨Z3789,(R (R Z7761 u28 28) u52 52),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3862,(R (R Z7791 u31 31) u108 108),(R u65 Z19 65)⟩,⟨Z919,Z4996,Z919,Z919⟩,⟨(R u7 Z1996 7),Z5591,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2894,(R Z7006 u31 31),Z2894,Z2894⟩⟩,⟨⟨Z268,(R Z4168 u84 84),Z268,Z268⟩,⟨(R u71 Z1169 71),(R (R (R Z5140 u38 38) u84 84) u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2189,(R (R Z5709 u38 38) u102 102),Z2189,Z2189⟩,⟨Z3102,(R Z7294 u80 80),Z3102,Z3102⟩⟩,⟨⟨(R u65 Z431 65),Z4506,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R Z5262 u38 38) u102 102),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u126 Z2384 126),Z5835,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3420,(R Z7463 u80 80),Z3420,Z3420⟩⟩,⟨⟨Z663,Z4723,Z663,Z663⟩,⟨Z1753,(R Z5476 u115 115),Z1753,Z1753⟩,⟨Z2590,(R Z6841 u28 28),Z2590,Z2590⟩,⟨Z3644,(R (R Z7688 u28 28) u31 31),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3884,(R Z7827 u108 108),(R u1 Z37 1)⟩,⟨Z976,Z5019,Z976,Z976⟩,⟨(R Z2052 u38 38),Z5615,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2921,(R Z7069 u80 80),Z2921,Z2921⟩⟩,⟨⟨(R u7 Z317 7),Z4227,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1206,(R Z5165 u84 84),Z1206,Z1206⟩,⟨(R Z2236 u108 108),(R (R Z5732 u38 38) u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7341 u52 52),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4542 u38 38) u102 102),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u62 Z1510 62),Z5292,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2428,(R (R Z6533 u28 28) u31 31),Z2428,Z2428⟩,⟨Z3458,(R Z7499 u52 52),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z710 7),Z4924,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1793,(R Z5509 u93 93),Z1793,Z1793⟩,⟨Z2703,(R Z6861 u52 52),Z2703,Z2703⟩,⟨Z3712,Z7724,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4072,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1080,(R Z5060 u84 84),Z1080,Z1080⟩,⟨(R Z2082 u102 102),(R Z5645 u115 115),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u57 Z2947 57),(R Z7142 u31 31),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z334,Z4347,Z334,Z334⟩,⟨(R u57 Z1251 57),Z5215,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2264 u12 12),Z5761,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3321,Z7382,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z529 76),Z4592,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5432 u38 38) u102 102),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2459,(R Z6764 u80 80),Z2459,Z2459⟩,⟨Z3521,(R Z7578 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z778,Z4957,Z778,Z778⟩,⟨Z1833,(R Z5530 u93 93),Z1833,Z1833⟩,⟨(R u117 Z2764 117),Z6894,(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3759,(R (R Z7744 u28 28) u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z164,Z4110,Z164,Z164⟩,⟨(R Z1124 u94 94),(R (R Z5107 u84 84) u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2136,Z5672,Z2136,Z2136⟩,⟨(R u57 Z3022 57),(R (R Z7248 u28 28) u31 31),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4423,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5235,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2336,(R Z5797 u115 115),Z2336,Z2336⟩,⟨Z3372,(R (R Z7440 u80 80) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z620,Z4649,Z620,Z620⟩,⟨(R u65 Z1698 65),(R (R Z5454 u38 38) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2505 u80 80) u108 108),Z6807,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3591,(R (R Z7603 u31 31) u52 52),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z854 65),(R Z4977 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1869 u108 108),(R Z5557 u93 93),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u126 Z2816 126),(R (R Z6936 u28 28) u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3823,(R (R Z7765 u28 28) u108 108),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3828,(R Z7771 u31 31),(R u1 Z4 1)⟩,⟨Z887,Z4983,Z887,Z887⟩,⟨(R u117 Z1911 117),(R Z5566 u93 93),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u63 Z2834 63),Z6963,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R Z190 u84 84),Z4116,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1132 7),(R (R (R Z5116 u38 38) u84 84) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2157,Z5680,Z2157,Z2157⟩,⟨(R u57 Z3033 57),(R Z7258 u31 31),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4434,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1377,Z5241,Z1377,Z1377⟩,⟨(R Z2346 u125 125),(R Z5809 u115 115),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3380,(R (R Z7448 u28 28) u80 80),Z3380,Z3380⟩⟩,⟨⟨(R Z646 u93 93),Z4666,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1706,(R (R (R Z5459 u38 38) u102 102) u115 115),Z1706,Z1706⟩,⟨(R u121 Z2541 121),(R Z6814 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3613,(R Z7623 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3873,Z7800,(R u65 Z26 65)⟩,⟨Z938,(R (R Z5004 u38 38) u102 102),Z938,Z938⟩,⟨(R u71 Z2013 71),(R (R Z5599 u38 38) u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2905,(R Z7033 u108 108),Z2905,Z2905⟩⟩,⟨⟨Z294,(R Z4184 u84 84),Z294,Z294⟩,⟨Z1182,(R (R (R Z5146 u38 38) u84 84) u102 102),Z1182,Z1182⟩,⟨Z2198,(R (R Z5715 u38 38) u102 102),Z2198,Z2198⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7300 u80 80),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4523 u38 38) u102 102),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5270,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2401,(R Z5845 u115 115),Z2401,Z2401⟩,⟨Z3428,(R (R Z7481 u52 52) u80 80),Z3428,Z3428⟩⟩,⟨⟨Z677,(R Z4908 u84 84),Z677,Z677⟩,⟨(R Z1761 u102 102),Z5485,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2605,(R Z6848 u31 31),Z2605,Z2605⟩,⟨Z3661,(R (R Z7701 u31 31) u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3947,Z7834,(R u1 Z42 1)⟩,⟨Z1023,Z5030,Z1023,Z1023⟩,⟨Z2062,Z5626,Z2062,Z2062⟩,⟨Z2926,Z7090,Z2926,Z2926⟩⟩,⟨⟨(R u71 Z322 71),Z4320,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1223,(R Z5172 u84 84),Z1223,Z1223⟩,⟨Z2241,(R (R Z5740 u38 38) u102 102),Z2241,Z2241⟩,⟨(R u126 Z3301 126),(R (R Z7353 u28 28) u31 31),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z484,Z4554,Z484,Z484⟩,⟨Z1585,Z5301,Z1585,Z1585⟩,⟨Z2438,(R Z6716 u80 80),Z2438,Z2438⟩,⟨Z3475,(R Z7520 u52 52),Z3475,Z3475⟩⟩,⟨⟨(R u71 Z742 71),Z4929,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1816 u115 115),(R Z5514 u93 93),(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨(R (R Z2714 u84 84) u115 115),(R Z6874 u108 108),(R (R Z2714 u84 84) u115 115),(R (R Z2714 u84 84) u115 115)⟩,⟨Z3727,(R (R Z7733 u28 28) u31 31),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4084,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1099,(R (R Z5068 u84 84) u115 115),Z1099,Z1099⟩,⟨(R u57 Z2095 57),(R (R Z5656 u38 38) u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2961 121),(R Z7163 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4362,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1277 121),(R Z5222 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2310,Z5771,Z2310,Z2310⟩,⟨Z3333,(R Z7398 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z580 76),Z4600,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5438 u115 115),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R Z2475 u64 64),(R (R Z6783 u28 28) u80 80),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3531,(R (R Z7588 u28 28) u31 31),Z3531,Z3531⟩⟩,⟨⟨(R Z784 u12 12),Z4964,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1850,(R (R (R Z5536 u38 38) u93 93) u102 102),Z1850,Z1850⟩,⟨(R (R u117 Z2771 117) u125 125),Z6918,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3776,(R Z7751 u28 28),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3835,(R Z7777 u31 31),(R u1 Z10 1)⟩,⟨(R u90 Z899 90),Z4988,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u7 Z1984 7),(R Z5574 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2854 117),(R (R Z6992 u28 28) u31 31),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4147 u38 38) u84 84) u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5122 u84 84) u115 115),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2171,Z5685,Z2171,Z2171⟩,⟨(R u121 Z3060 121),(R (R Z7263 u31 31) u52 52),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4459,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1388,Z5248,Z1388,Z1388⟩,⟨(R u62 Z2354 62),Z5820,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3386,(R (R Z7453 u31 31) u80 80),Z3386,Z3386⟩⟩,⟨⟨(R Z651 u93 93),Z4683,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1732,Z5466,Z1732,Z1732⟩,⟨Z2560,(R Z6830 u31 31),Z2560,Z2560⟩,⟨Z3617,(R Z7647 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3877,(R Z7812 u108 108),(R u65 Z30 65)⟩,⟨(R Z964 u84 84),(R (R Z5009 u38 38) u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2021 71),(R (R (R Z5603 u38 38) u102 102) u115 115),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2911,Z7054,Z2911,Z2911⟩⟩,⟨⟨(R Z298 u102 102),Z4203,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1193,(R Z5151 u84 84),Z1193,Z1193⟩,⟨Z2212,(R (R Z5722 u38 38) u102 102),Z2212,Z2212⟩,⟨(R u62 Z3191 62),(R Z7322 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R (R Z4528 u38 38) u102 102),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R (R Z1469 u31 31) u61 61),Z5278,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u63 Z2407 63),Z5860,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3445,(R (R Z7486 u52 52) u80 80),Z3445,Z3445⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4913 u84 84),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1765,Z5491,Z1765,Z1765⟩,⟨(R Z2611 u122 122),(R Z6853 u31 31),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3690,(R Z7708 u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4051 u84 84),(R Z7846 u52 52),(R u65 Z62 65)⟩,⟨(R u117 Z1053 117),(R Z5037 u115 115),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2075,Z5632,Z2075,Z2075⟩,⟨Z2930,(R (R Z7128 u28 28) u31 31),Z2930,Z2930⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4328 u38 38) u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1230 u84 84),(R Z5180 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2247,(R (R Z5750 u38 38) u102 102),Z2247,Z2247⟩,⟨(R u126 Z3305 126),(R (R Z7360 u28 28) u52 52),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z514 u12 12),Z4562,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5418 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2450 u127 127),(R Z6739 u31 31),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3500,(R Z7534 u31 31),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z749 71),Z4934,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1820,(R (R (R Z5521 u38 38) u93 93) u102 102),Z1820,Z1820⟩,⟨(R Z2718 u84 84),(R (R Z6879 u52 52) u108 108),(R Z2718 u84 84),(R Z2718 u84 84)⟩,⟨Z3735,(R (R (R Z7737 u28 28) u31 31) u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4092,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,(R Z5094 u84 84),Z1103,Z1103⟩,⟨(R u121 Z2119 121),(R (R Z5661 u38 38) u102 102),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7191 u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4379 u38 38) u93 93) u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u90 Z1328 90),(R Z5226 u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2320 u61 61),Z5777,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3341,(R (R Z7413 u28 28) u80 80),Z3341,Z3341⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u108 108),Z4616,(R (R (R u76 Z595 76) u80 80) u108 108),(R (R (R u76 Z595 76) u80 80) u108 108)⟩,⟨(R u1 Z1663 1),Z5444,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2480 u64 64),(R (R Z6789 u80 80) u108 108),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3546,(R Z7592 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z840 65),(R Z4969 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1857,(R Z5542 u93 93),Z1857,Z1857⟩,⟨(R u62 Z2790 62),(R Z6923 u31 31),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3783,(R (R Z7757 u28 28) u52 52),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3859,(R (R Z7787 u31 31) u108 108),(R u1 Z16 1)⟩,⟨(R u90 Z910 90),Z4993,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1992 7),Z5588,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2881,(R Z7003 u31 31),Z2881,Z2881⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4162 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5136 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2186 u108 108) u122 122),Z5696,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7283 u108 108),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4486,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1392,(R (R Z5259 u38 38) u102 102),Z1392,Z1392⟩,⟨(R u62 Z2367 62),Z5826,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3413,(R (R (R Z7457 u31 31) u80 80) u108 108),Z3413,Z3413⟩⟩,⟨⟨Z656,(R Z4702 u115 115),Z656,Z656⟩,⟨Z1741,Z5473,Z1741,Z1741⟩,⟨(R Z2584 u52 52),(R Z6837 u52 52),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3633,(R Z7657 u31 31),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R Z7823 u108 108),(R u65 Z34 65)⟩,⟨(R Z969 u115 115),Z5015,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z2035,Z5610,Z2035,Z2035⟩,⟨Z2916,Z7061,Z2916,Z2916⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4212 u38 38) u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1200,(R Z5158 u84 84),Z1200,Z1200⟩,⟨Z2233,(R (R (R Z5727 u38 38) u102 102) u115 115),Z2233,Z2233⟩,⟨(R u126 Z3201 126),Z7338,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u90 Z476 90),(R (R (R Z4534 u38 38) u102 102) u115 115),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R Z1473 u31 31) u61 61),Z5286,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u63 Z2415 63),Z6273,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3452,(R Z7492 u31 31),Z3452,Z3452⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4919 u84 84),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1788,(R Z5500 u115 115),Z1788,Z1788⟩,⟨Z2632,Z6858,Z2632,Z2632⟩,⟨Z3707,(R Z7716 u52 52),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4064,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,Z5045,Z1076,Z1076⟩,⟨(R Z2079 u102 102),Z5640,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u57 Z2941 57),(R Z7137 u31 31),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4343,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1234 u84 84),(R (R Z5211 u38 38) u102 102),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2254,(R Z5756 u115 115),Z2254,Z2254⟩,⟨Z3318,(R (R Z7368 u31 31) u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z523 76),Z4582,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z5425 u93 93),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2454,(R Z6755 u31 31),Z2454,Z2454⟩,⟨Z3512,(R Z7548 u108 108),Z3512,Z3512⟩⟩,⟨⟨Z768,Z4954,Z768,Z768⟩,⟨Z1827,(R Z5525 u93 93),Z1827,Z1827⟩,⟨(R u117 Z2757 117),Z6888,(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3754,(R Z7741 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z141,Z4100,Z141,Z141⟩,⟨Z1115,(R Z5100 u84 84),Z1115,Z1115⟩,⟨(R u121 Z2126 121),Z5666,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7217 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4411 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5230 u93 93) u115 115),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2330,(R Z5791 u115 115),Z2330,Z2330⟩,⟨Z3355,(R (R Z7434 u28 28) u80 80),Z3355,Z3355⟩⟩,⟨⟨Z599,Z4628,Z599,Z599⟩,⟨(R u65 Z1692 65),Z5448,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2502 u80 80) u108 108),Z6801,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3575,(R Z7596 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z849 65),(R Z4973 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1866 u108 108),(R Z5549 u93 93),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6930 u52 52),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,⟨Z3811,(R Z7762 u28 28),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,(R (R (R Z7792 u31 31) u52 52) u108 108),(R u65 Z20 65)⟩,⟨Z922,Z4999,Z922,Z922⟩,⟨(R u7 Z1997 7),Z5592,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2899 u52 52) u64 64),(R (R Z7007 u31 31) u52 52),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4178 u84 84),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u71 Z1171 71),(R (R (R Z5141 u38 38) u84 84) u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2191,(R (R Z5710 u38 38) u102 102),Z2191,Z2191⟩,⟨Z3115,(R Z7295 u80 80),Z3115,Z3115⟩⟩,⟨⟨Z436,(R (R Z4514 u38 38) u102 102),Z436,Z436⟩,⟨(R u90 Z1424 90),(R (R (R Z5263 u38 38) u102 102) u115 115),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u126 Z2386 126),(R Z5838 u115 115),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3422,(R (R Z7466 u52 52) u80 80),Z3422,Z3422⟩⟩,⟨⟨Z667,Z4724,Z667,Z667⟩,⟨Z1754,Z5478,Z1754,Z1754⟩,⟨Z2596,(R Z6843 u28 28),Z2596,Z2596⟩,⟨Z3645,(R Z7692 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3885,(R (R Z7828 u52 52) u108 108),(R u1 Z38 1)⟩,⟨Z982,Z5022,Z982,Z982⟩,⟨(R Z2053 u38 38),Z5617,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2922,(R (R Z7072 u28 28) u80 80),Z2922,Z2922⟩⟩,⟨⟨(R u71 Z318 71),Z4231,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1210,(R Z5166 u84 84),Z1210,Z1210⟩,⟨(R Z2237 u108 108),(R (R (R Z5733 u38 38) u102 102) u115 115),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7342,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R (R Z4543 u38 38) u102 102),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u62 Z1515 62),(R Z5293 u115 115),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2429,(R Z6577 u31 31),Z2429,Z2429⟩,⟨Z3469,(R Z7512 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z714 7),Z4925,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1796,(R (R (R Z5510 u38 38) u93 93) u102 102),Z1796,Z1796⟩,⟨Z2704,Z6864,Z2704,Z2704⟩,⟨Z3713,(R Z7725 u52 52),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4078 u38 38) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,(R (R (R Z5062 u38 38) u84 84) u102 102),Z1088,Z1088⟩,⟨Z2083,Z5650,Z2083,Z2083⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7143 u31 31) u52 52),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z4348,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5216,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2266 u12 12),Z5762,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3322,(R Z7388 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z535,Z4594,Z535,Z535⟩,⟨Z1637,Z5434,Z1637,Z1637⟩,⟨Z2461,(R Z6769 u28 28),Z2461,Z2461⟩,⟨Z3522,(R Z7579 u31 31),Z3522,Z3522⟩⟩,⟨⟨(R Z779 u12 12),Z4958,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1836,(R (R (R Z5532 u38 38) u93 93) u102 102),Z1836,Z1836⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6902 u80 80),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,⟨Z3760,(R Z7745 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4111,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1126 u94 94),(R (R Z5108 u84 84) u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2147,Z5673,Z2147,Z2147⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7250 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4425 u38 38) u102 102),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5236 u38 38) u102 102),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2339,Z5799,Z2339,Z2339⟩,⟨Z3373,(R Z7441 u80 80),Z3373,Z3373⟩⟩,⟨⟨Z621,Z4651,Z621,Z621⟩,⟨(R u65 Z1700 65),(R (R Z5455 u38 38) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2506 u80 80) u108 108),(R Z6808 u28 28),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3593,(R Z7608 u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z856 65),Z4979,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1870 u108 108),(R Z5560 u93 93),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2825,(R (R Z6937 u31 31) u80 80),Z2825,Z2825⟩,⟨Z3824,(R (R Z7766 u28 28) u52 52),Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,(R (R Z7772 u31 31) u108 108),(R u1 Z5 1)⟩,⟨(R Z889 u26 26),Z4984,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u117 Z1914 117),(R Z5569 u93 93),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u63 Z2842 63),Z6968,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z194,(R (R Z4135 u84 84) u93 93),Z194,Z194⟩,⟨(R u7 Z1135 7),(R Z5119 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2159,Z5681,Z2159,Z2159⟩,⟨(R u57 Z3034 57),(R Z7260 u31 31),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4435,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1379,(R Z5242 u115 115),Z1379,Z1379⟩,⟨(R Z2347 u125 125),Z5814,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3382,(R (R Z7450 u28 28) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z647,Z4667,Z647,Z647⟩,⟨Z1712,(R (R Z5461 u38 38) u102 102),Z1712,Z1712⟩,⟨(R u121 Z2542 121),(R Z6816 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3614,(R Z7627 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3874,(R Z7801 u52 52),(R u65 Z27 65)⟩,⟨Z940,(R (R Z5005 u38 38) u102 102),Z940,Z940⟩,⟨(R u71 Z2016 71),(R (R Z5600 u38 38) u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2908,(R Z7034 u52 52),Z2908,Z2908⟩⟩,⟨⟨(R Z295 u102 102),Z4193,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1187,(R Z5148 u84 84),Z1187,Z1187⟩,⟨Z2202,(R (R Z5718 u38 38) u102 102),Z2202,Z2202⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7302 u80 80),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4525 u38 38) u102 102),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u90 Z1433 90),(R Z5272 u115 115),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2402,Z5850,Z2402,Z2402⟩,⟨Z3430,(R Z7482 u80 80),Z3430,Z3430⟩⟩,⟨⟨Z683,(R (R (R Z4910 u38 38) u84 84) u102 102),Z683,Z683⟩,⟨Z1762,Z5486,Z1762,Z1762⟩,⟨(R Z2607 u122 122),(R Z6849 u31 31),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3663,(R Z7702 u31 31),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3963,(R Z7843 u108 108),(R u1 Z43 1)⟩,⟨Z1025,(R Z5031 u115 115),Z1025,Z1025⟩,⟨Z2064,(R Z5627 u115 115),Z2064,Z2064⟩,⟨Z2927,(R Z7097 u28 28),Z2927,Z2927⟩⟩,⟨⟨(R u71 Z324 71),Z4322,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1224,(R (R Z5173 u84 84) u115 115),Z1224,Z1224⟩,⟨Z2243,(R (R Z5741 u38 38) u102 102),Z2243,Z2243⟩,⟨(R u126 Z3302 126),(R Z7354 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u90 Z485 90),Z4556,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1600 u93 93),(R Z5304 u115 115),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2440,(R Z6722 u31 31),Z2440,Z2440⟩,⟨Z3488,(R (R Z7522 u28 28) u31 31),Z3488,Z3488⟩⟩,⟨⟨(R u71 Z745 71),Z4930,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1817 u115 115),(R Z5515 u93 93),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R (R Z2715 u84 84) u115 115),Z6875,(R (R Z2715 u84 84) u115 115),(R (R Z2715 u84 84) u115 115)⟩,⟨Z3729,(R (R Z7734 u28 28) u31 31),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4086,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1100,(R Z5071 u84 84),Z1100,Z1100⟩,⟨(R u121 Z2112 121),(R (R Z5657 u38 38) u102 102),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2962 121),(R Z7165 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4364,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 Z1316 90),(R Z5223 u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2316 u61 61),Z5772,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3335,(R Z7400 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z586 76),Z4610,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5440,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R Z2477 u64 64),(R (R Z6784 u31 31) u80 80),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3533,(R Z7589 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R u1 Z814 1),(R Z4966 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1851,(R (R (R (R Z5537 u38 38) u93 93) u102 102) u115 115),Z1851,Z1851⟩,⟨Z2772,Z6919,Z2772,Z2772⟩,⟨Z3778,(R (R Z7752 u28 28) u52 52),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3837,(R (R Z7778 u31 31) u108 108),(R u1 Z12 1)⟩,⟨(R u90 Z907 90),Z4989,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u7 Z1986 7),(R Z5575 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2855 117),(R Z6995 u28 28),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4151 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5125 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2180,Z5687,Z2180,Z2180⟩,⟨(R (R Z3069 u115 115) u127 127),(R Z7264 u31 31),(R (R Z3069 u115 115) u127 127),(R (R Z3069 u115 115) u127 127)⟩⟩,⟨⟨(R u65 Z421 65),Z4463,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1389,Z5251,Z1389,Z1389⟩,⟨(R u62 Z2358 62),Z5821,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3388,(R (R Z7454 u31 31) u80 80),Z3388,Z3388⟩⟩,⟨⟨Z652,Z4687,Z652,Z652⟩,⟨(R Z1734 u38 38),Z5467,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2566,Z6832,Z2566,Z2566⟩,⟨Z3618,(R (R Z7650 u28 28) u52 52),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,(R (R Z7813 u52 52) u108 108),(R u65 Z31 65)⟩,⟨(R (R Z966 u84 84) u115 115),(R (R Z5010 u38 38) u102 102),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R u71 Z2022 71),(R (R Z5605 u38 38) u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2912,Z7055,Z2912,Z2912⟩⟩,⟨⟨(R u7 Z302 7),Z4206,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1195,(R (R Z5152 u84 84) u115 115),Z1195,Z1195⟩,⟨Z2226,(R (R Z5723 u38 38) u102 102),Z2226,Z2226⟩,⟨(R u62 Z3192 62),(R Z7333 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4529 u38 38) u102 102),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1470 u31 31) u61 61),Z5282,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u63 Z2409 63),(R Z5866 u115 115),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3446,(R Z7487 u80 80),Z3446,Z3446⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4914 u84 84),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1773,Z5492,Z1773,Z1773⟩,⟨(R Z2612 u122 122),(R (R Z6854 u31 31) u52 52),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3691,Z7713,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4055,(R (R Z7849 u52 52) u108 108),(R u65 Z63 65)⟩,⟨(R u117 Z1056 117),Z5039,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2076,(R Z5633 u115 115),Z2076,Z2076⟩,⟨(R u57 Z2936 57),(R Z7132 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4332,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1231 u84 84),(R Z5190 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2248,Z5753,Z2248,Z2248⟩,⟨(R u126 Z3306 126),(R Z7364 u31 31),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z515 u12 12),Z4564,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1604 u127 127),(R Z5419 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2451 u127 127),Z6741,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3501,(R (R Z7535 u31 31) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z751 71),Z4935,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1822,(R Z5522 u93 93),Z1822,Z1822⟩,⟨(R u117 Z2746 117),(R Z6880 u108 108),(R u117 Z2746 117),(R u117 Z2746 117)⟩,⟨Z3739,(R (R Z7738 u28 28) u31 31),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4095,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,(R Z5095 u84 84),Z1105,Z1105⟩,⟨(R u121 Z2121 121),Z5663,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7192 u28 28) u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4380 u38 38) u93 93) u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5227 u93 93),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2321 u61 61),(R Z5780 u115 115),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3351,(R (R Z7414 u31 31) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4623,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u1 Z1666 1),Z5445,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2482,(R Z6796 u28 28),Z2482,Z2482⟩,⟨Z3550,(R (R Z7593 u28 28) u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z843 65),(R Z4970 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1860,(R Z5544 u93 93),Z1860,Z1860⟩,⟨(R (R Z2795 u38 38) u53 53),Z6925,(R (R Z2795 u38 38) u53 53),(R (R Z2795 u38 38) u53 53)⟩,⟨Z3784,(R (R Z7759 u28 28) u108 108),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3860,(R Z7788 u31 31),(R u1 Z17 1)⟩,⟨(R Z913 u84 84),Z4994,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1993 7),Z5589,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2882,(R Z7004 u31 31),Z2882,Z2882⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4163 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5138 u38 38) u84 84) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2187 u122 122),Z5705,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7288 u52 52) u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4494 u115 115),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1393,(R (R Z5260 u38 38) u102 102),Z1393,Z1393⟩,⟨(R u126 Z2377 126),(R Z5829 u115 115),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3415,(R (R Z7458 u31 31) u80 80),Z3415,Z3415⟩⟩,⟨⟨Z657,(R Z4704 u115 115),Z657,Z657⟩,⟨Z1746,Z5474,Z1746,Z1746⟩,⟨(R Z2586 u52 52),(R (R Z6839 u28 28) u31 31),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3635,(R Z7669 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z35,Z3882,Z7824,Z35⟩,⟨Z971,(R Z5016 u115 115),Z971,Z971⟩,⟨Z2047,Z5611,Z2047,Z2047⟩,⟨Z2917,(R Z7064 u108 108),Z2917,Z2917⟩⟩,⟨⟨(R u7 Z312 7),Z4219,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1203,(R Z5159 u84 84),Z1203,Z1203⟩,⟨Z2234,(R (R Z5729 u38 38) u102 102),Z2234,Z2234⟩,⟨(R u126 Z3202 126),(R Z7339 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z4535 u38 38) u102 102) u115 115),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u62 Z1504 62),Z5289,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u63 Z2417 63),Z6281,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3455,Z7494,Z3455,Z3455⟩⟩,⟨⟨Z705,Z4922,Z705,Z705⟩,⟨Z1790,(R Z5501 u115 115),Z1790,Z1790⟩,⟨(R Z2635 u52 52),(R Z6859 u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3708,Z7717,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4067 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,(R Z5058 u84 84),Z1077,Z1077⟩,⟨(R Z2080 u102 102),Z5641,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u57 Z2945 57),(R Z7139 u31 31),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4344,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,Z5212,Z1235,Z1235⟩,⟨Z2256,Z5758,Z2256,Z2256⟩,⟨Z3319,(R Z7375 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z525 76),Z4583,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z5428 u93 93),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨Z2455,Z6757,Z2455,Z2455⟩,⟨Z3517,(R Z7557 u108 108),Z3517,Z3517⟩⟩,⟨⟨Z772,(R (R Z4955 u38 38) u102 102),Z772,Z772⟩,⟨Z1829,(R Z5526 u93 93),Z1829,Z1829⟩,⟨(R u117 Z2758 117),(R Z6891 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3756,(R Z7742 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4102 u115 115),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1118,(R (R Z5102 u84 84) u93 93),Z1118,Z1118⟩,⟨(R u121 Z2128 121),Z5669,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3020 57),(R Z7218 u31 31),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4415 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5232 u93 93),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2332,Z5794,Z2332,Z2332⟩,⟨Z3357,(R Z7436 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z605,Z4639,Z605,Z605⟩,⟨(R u65 Z1694 65),Z5451,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z6802 u108 108),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3579,(R (R Z7601 u31 31) u108 108),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4974 u93 93) u115 115),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1867,(R Z5553 u93 93),Z1867,Z1867⟩,⟨(R u126 Z2809 126),(R Z6932 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3817,(R (R Z7763 u28 28) u108 108),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R Z7795 u31 31),(R u65 Z21 65)⟩,⟨Z924,Z5000,Z924,Z924⟩,⟨(R u71 Z2007 71),Z5595,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7014 u52 52),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4180 u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1172 71),(R (R (R Z5142 u38 38) u84 84) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2194,(R (R Z5711 u38 38) u102 102),Z2194,Z2194⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7296 u80 80),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z440,(R (R Z4515 u38 38) u102 102),Z440,Z440⟩,⟨(R u76 Z1426 76),(R (R Z5265 u38 38) u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2390 126),Z5840,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3424,(R (R Z7470 u80 80) u108 108),Z3424,Z3424⟩⟩,⟨⟨Z673,(R Z4904 u84 84),Z673,Z673⟩,⟨Z1758,Z5479,Z1758,Z1758⟩,⟨Z2598,(R (R Z6844 u28 28) u108 108),Z2598,Z2598⟩,⟨Z3647,(R (R Z7693 u28 28) u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,(R Z7830 u52 52),(R u1 Z39 1)⟩,⟨(R (R Z992 u28 28) u52 52),Z5023,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z2054 u38 38),Z5618,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2923,(R (R Z7073 u31 31) u80 80),Z2923,Z2923⟩⟩,⟨⟨(R u71 Z319 71),Z4247,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1212,(R (R Z5167 u84 84) u115 115),Z1212,Z1212⟩,⟨(R Z2238 u108 108),(R (R Z5735 u38 38) u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z7346,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4546 u38 38) u102 102),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u62 Z1516 62),Z5295,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2431,(R (R Z6593 u31 31) u52 52),Z2431,Z2431⟩,⟨Z3470,(R Z7513 u31 31),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4926 u38 38) u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1813,(R Z5511 u93 93),Z1813,Z1813⟩,⟨Z2706,(R Z6865 u108 108),Z2706,Z2706⟩,⟨Z3719,(R Z7727 u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4079 u38 38) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1092,(R Z5065 u84 84),Z1092,Z1092⟩,⟨(R u57 Z2086 57),(R (R Z5653 u38 38) u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2955 121),Z7147,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4352 u115 115),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5217 u115 115),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2267 u12 12),(R Z5763 u115 115),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3323,Z7389,Z3323,Z3323⟩⟩,⟨⟨Z545,Z4595,Z545,Z545⟩,⟨Z1650,Z5435,Z1650,Z1650⟩,⟨Z2463,(R Z6779 u80 80),Z2463,Z2463⟩,⟨Z3524,Z7581,Z3524,Z3524⟩⟩,⟨⟨(R Z780 u12 12),Z4959,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1845,(R (R (R Z5533 u38 38) u93 93) u102 102),Z1845,Z1845⟩,⟨(R (R u117 Z2767 117) u125 125),Z6906,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,⟨Z3762,(R (R Z7746 u28 28) u52 52),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4113,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1127 u94 94),(R (R Z5109 u84 84) u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2149,Z5674,Z2149,Z2149⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7252 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z387,(R (R Z4426 u38 38) u102 102),Z387,Z387⟩,⟨(R (R Z1364 u28 28) u31 31),Z5237,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R Z2342 u125 125),Z5800,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3375,(R Z7443 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z629,Z4652,Z629,Z629⟩,⟨(R u65 Z1701 65),(R (R Z5456 u38 38) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2507,(R Z6809 u31 31),Z2507,Z2507⟩,⟨Z3594,Z7613,Z3594,Z3594⟩⟩,⟨⟨Z864,(R (R Z4980 u38 38) u102 102),Z864,Z864⟩,⟨Z1871,(R (R Z5561 u93 93) u115 115),Z1871,Z1871⟩,⟨(R u63 Z2830 63),(R Z6939 u80 80),(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3825,(R Z7767 u28 28),Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,(R Z7773 u31 31),(R u1 Z6 1)⟩,⟨(R u90 Z895 90),Z4985,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1919 u102 102),(R Z5570 u93 93),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2843 63),(R Z6972 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4142 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5120 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2161,(R Z5682 u115 115),Z2161,Z2161⟩,⟨(R u121 Z3047 121),(R (R Z7261 u31 31) u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4439,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1385,Z5245,Z1385,Z1385⟩,⟨Z2348,Z5817,Z2348,Z2348⟩,⟨Z3384,(R (R (R Z7451 u28 28) u52 52) u80 80),Z3384,Z3384⟩⟩,⟨⟨(R Z649 u93 93),Z4668,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1720,(R (R Z5462 u38 38) u102 102),Z1720,Z1720⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6820 u31 31),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3615,Z7631,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,(R Z7808 u108 108),(R u65 Z28 65)⟩,⟨Z943,(R (R Z5006 u38 38) u102 102),Z943,Z943⟩,⟨(R u71 Z2018 71),(R (R Z5601 u38 38) u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2909,Z7035,Z2909,Z2909⟩⟩,⟨⟨(R Z296 u102 102),Z4195,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1189,(R Z5149 u84 84),Z1189,Z1189⟩,⟨Z2207,(R (R Z5719 u38 38) u102 102),Z2207,Z2207⟩,⟨(R u62 Z3188 62),(R (R Z7303 u80 80) u108 108),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z4526 u38 38) u102 102),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5274,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2403,(R Z5854 u115 115),Z2403,Z2403⟩,⟨Z3441,(R (R (R Z7484 u52 52) u80 80) u108 108),Z3441,Z3441⟩⟩,⟨⟨Z687,(R Z4911 u84 84),Z687,Z687⟩,⟨(R Z1763 u102 102),Z5488,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2608 u122 122),(R Z6851 u31 31),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3670,(R (R Z7703 u31 31) u52 52),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3967,(R (R Z7844 u52 52) u108 108),(R u1 Z44 1)⟩,⟨Z1028,Z5034,Z1028,Z1028⟩,⟨Z2073,Z5629,Z2073,Z2073⟩,⟨Z2928,(R Z7098 u31 31),Z2928,Z2928⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4326 u38 38) u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1228,(R Z5176 u84 84),Z1228,Z1228⟩,⟨Z2244,(R (R (R Z5744 u38 38) u102 102) u115 115),Z2244,Z2244⟩,⟨(R u126 Z3303 126),(R Z7356 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u90 Z486 90),Z4558,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5305 u115 115),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2448 u127 127),Z6732,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3489,(R (R Z7529 u28 28) u52 52),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z746 71),Z4931,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1818,(R Z5518 u93 93),Z1818,Z1818⟩,⟨(R (R Z2716 u84 84) u115 115),(R Z6876 u52 52),(R (R Z2716 u84 84) u115 115),(R (R Z2716 u84 84) u115 115)⟩,⟨Z3732,(R (R Z7735 u28 28) u31 31),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4087,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1101,(R Z5089 u84 84),Z1101,Z1101⟩,⟨(R u121 Z2115 121),(R (R (R Z5658 u38 38) u102 102) u115 115),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2963 121),(R (R Z7168 u52 52) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4371 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u90 Z1317 90),(R (R (R Z5224 u38 38) u93 93) u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2318 u61 61),(R Z5774 u115 115),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3337,(R (R Z7402 u31 31) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4611,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5441,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R Z2478 u64 64),(R Z6786 u80 80),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3534,(R Z7590 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z817 1),(R Z4967 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1854,(R (R (R Z5539 u38 38) u93 93) u102 102),Z1854,Z1854⟩,⟨(R u62 Z2783 62),Z6920,(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3780,(R Z7753 u28 28),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3854,(R Z7779 u31 31),(R u1 Z14 1)⟩,⟨(R u90 Z908 90),(R (R Z4991 u38 38) u102 102),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u7 Z1987 7),(R Z5584 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2876 u115 115) u127 127),(R Z6996 u28 28),(R (R Z2876 u115 115) u127 127),(R (R Z2876 u115 115) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4154 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5127 u38 38) u84 84) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2183 u108 108) u122 122),Z5690,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3071,Z7273,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z422 65),Z4478,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1390,Z5256,Z1390,Z1390⟩,⟨(R u62 Z2360 62),(R Z5823 u115 115),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3390,(R (R Z7455 u31 31) u80 80),Z3390,Z3390⟩⟩,⟨⟨Z653,Z4688,Z653,Z653⟩,⟨(R Z1735 u38 38),(R Z5468 u115 115),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2581 u52 52),Z6834,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3619,(R Z7654 u31 31),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,(R Z7821 u52 52),(R u65 Z32 65)⟩,⟨(R (R Z967 u84 84) u115 115),Z5012,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R u71 Z2023 71),(R (R Z5606 u38 38) u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2913,(R Z7058 u28 28),Z2913,Z2913⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4209 u38 38) u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1197,(R Z5155 u84 84),Z1197,Z1197⟩,⟨Z2228,(R (R Z5725 u38 38) u102 102),Z2228,Z2228⟩,⟨(R u62 Z3193 62),(R Z7334 u31 31),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4531 u38 38) u102 102),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R Z1471 u31 31) u61 61),Z5283,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u63 Z2411 63),Z6001,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3449,Z7490,Z3449,Z3449⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4915 u84 84),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1779,Z5496,Z1779,Z1779⟩,⟨Z2626,(R Z6855 u31 31),Z2626,Z2626⟩,⟨Z3692,(R Z7714 u108 108),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4056,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u117 Z1062 117),Z5040,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2077 u102 102),Z5636,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u57 Z2939 57),(R (R Z7133 u28 28) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4335,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1232,(R Z5208 u93 93),Z1232,Z1232⟩,⟨Z2250,Z5754,Z2250,Z2250⟩,⟨(R Z3315 u127 127),(R (R Z7366 u31 31) u108 108),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z518 u12 12),Z4567,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R (R Z5420 u38 38) u93 93) u102 102),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2452 u127 127),Z6743,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3505,(R (R Z7537 u31 31) u52 52),Z3505,Z3505⟩⟩,⟨⟨Z761,(R Z4952 u93 93),Z761,Z761⟩,⟨Z1823,(R Z5523 u93 93),Z1823,Z1823⟩,⟨(R u117 Z2749 117),(R Z6881 u52 52),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3741,(R (R (R Z7739 u28 28) u31 31) u52 52),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4096,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,(R Z5096 u84 84),Z1108,Z1108⟩,⟨(R u121 Z2123 121),Z5664,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7193 u31 31) u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4391 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5228 u93 93),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2323,Z5786,Z2323,Z2323⟩,⟨Z3352,(R Z7418 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u108 108),Z4624,(R (R (R u76 Z597 76) u80 80) u108 108),(R (R (R u76 Z597 76) u80 80) u108 108)⟩,⟨(R u1 Z1672 1),Z5446,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2488,(R Z6797 u31 31),Z2488,Z2488⟩,⟨Z3572,(R Z7594 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z845 65),(R Z4971 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1863,(R Z5545 u93 93),Z1863,Z1863⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z6928 u108 108),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,⟨Z3787,(R Z7760 u28 28),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R (R Z7789 u31 31) u52 52),(R u1 Z18 1)⟩,⟨Z917,Z4995,Z917,Z917⟩,⟨(R u7 Z1995 7),Z5590,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2888,(R (R Z7005 u31 31) u108 108),Z2888,Z2888⟩⟩,⟨⟨Z247,(R Z4167 u84 84),Z247,Z247⟩,⟨(R u71 Z1167 71),(R (R (R Z5139 u38 38) u84 84) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2188 u108 108) u122 122),(R (R Z5708 u38 38) u102 102),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7293 u80 80),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4502,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 Z1421 90),(R (R Z5261 u38 38) u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u126 Z2380 126),(R Z5830 u115 115),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3417,(R (R Z7460 u31 31) u80 80),Z3417,Z3417⟩⟩,⟨⟨Z658,Z4722,Z658,Z658⟩,⟨Z1752,Z5475,Z1752,Z1752⟩,⟨Z2589,(R Z6840 u28 28),Z2589,Z2589⟩,⟨Z3642,(R Z7671 u52 52),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3883,(R Z7825 u52 52),(R u1 Z36 1)⟩,⟨Z973,Z5018,Z973,Z973⟩,⟨Z2048,Z5614,Z2048,Z2048⟩,⟨Z2920,(R Z7068 u80 80),Z2920,Z2920⟩⟩,⟨⟨(R u7 Z315 7),Z4223,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1205,(R Z5163 u84 84),Z1205,Z1205⟩,⟨Z2235,(R (R Z5730 u38 38) u102 102),Z2235,Z2235⟩,⟨(R u126 Z3207 126),Z7340,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R (R Z4541 u38 38) u102 102),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u62 Z1509 62),Z5290,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2423,(R Z6497 u31 31),Z2423,Z2423⟩,⟨Z3456,(R Z7497 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z707 7),(R Z4923 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1792,Z5506,Z1792,Z1792⟩,⟨(R Z2637 u52 52),Z6860,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3710,(R Z7723 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4071,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,(R (R Z5059 u84 84) u93 93),Z1079,Z1079⟩,⟨Z2081,(R Z5644 u115 115),Z2081,Z2081⟩,⟨(R u57 Z2946 57),(R (R Z7141 u31 31) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4345,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1248 57),Z5214,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2259,Z5759,Z2259,Z2259⟩,⟨Z3320,(R Z7381 u52 52),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z526 76),Z4584,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R Z1630 u31 31) u64 64),(R Z5429 u93 93),(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨Z2458,(R Z6760 u108 108),Z2458,Z2458⟩,⟨Z3519,(R Z7568 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z774,Z4956,Z774,Z774⟩,⟨Z1831,(R Z5529 u93 93),Z1831,Z1831⟩,⟨(R u117 Z2761 117),(R Z6892 u31 31),(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3757,(R Z7743 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4104 u115 115),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1121,(R (R (R (R Z5104 u38 38) u84 84) u93 93) u102 102),Z1121,Z1121⟩,⟨Z2131,Z5670,Z2131,Z2131⟩,⟨(R u57 Z3021 57),(R Z7239 u31 31),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4421,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1341,(R Z5233 u93 93),Z1341,Z1341⟩,⟨Z2334,Z5796,Z2334,Z2334⟩,⟨Z3359,(R Z7437 u80 80),Z3359,Z3359⟩⟩,⟨⟨Z609,Z4643,Z609,Z609⟩,⟨(R u65 Z1695 65),Z5452,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2504 u80 80),(R Z6804 u52 52),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3589,(R Z7602 u31 31),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z853 65),(R Z4976 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1868 u108 108),(R Z5556 u93 93),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u126 Z2813 126),(R Z6933 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3818,(R (R (R Z7764 u28 28) u52 52) u108 108),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,Z7798,(R u65 Z22 65)⟩,⟨Z926,(R (R Z5002 u38 38) u102 102),Z926,Z926⟩,⟨(R u71 Z2010 71),Z5596,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2903 u52 52) u64 64),Z7019,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z287,(R Z4182 u84 84),Z287,Z287⟩,⟨(R u71 Z1174 71),(R (R (R (R Z5143 u38 38) u84 84) u102 102) u115 115),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2196,(R (R (R Z5712 u38 38) u102 102) u115 115),Z2196,Z2196⟩,⟨(R Z3119 u122 122),(R (R Z7297 u28 28) u80 80),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z447,(R (R Z4518 u38 38) u102 102),Z447,Z447⟩,⟨Z1427,(R (R Z5266 u38 38) u102 102),Z1427,Z1427⟩,⟨(R u126 Z2393 126),Z5841,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3425,(R (R Z7479 u80 80) u108 108),Z3425,Z3425⟩⟩,⟨⟨Z675,(R Z4906 u84 84),Z675,Z675⟩,⟨(R Z1759 u102 102),Z5481,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2599,(R Z6845 u28 28),Z2599,Z2599⟩,⟨Z3649,(R Z7694 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3898,Z7831,(R u1 Z40 1)⟩,⟨(R (R Z994 u28 28) u52 52),Z5026,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2055,Z5619,Z2055,Z2055⟩,⟨Z2924,(R Z7075 u80 80),Z2924,Z2924⟩⟩,⟨⟨(R u71 Z320 71),(R Z4315 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1217,(R Z5169 u84 84),Z1217,Z1217⟩,⟨(R Z2239 u108 108),(R (R Z5736 u38 38) u102 102),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z7349 u108 108),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z4547 u38 38) u102 102),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u62 Z1520 62),Z5296,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2432,Z6713,Z2432,Z2432⟩,⟨Z3471,Z7515,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z720 7),Z4927,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1814 u115 115),(R Z5512 u93 93),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨Z2709,Z6866,Z2709,Z2709⟩,⟨Z3722,(R (R Z7728 u52 52) u108 108),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4080 u38 38) u102 102),Z87,Z87⟩,⟨Z1097,(R Z5066 u84 84),Z1097,Z1097⟩,⟨(R u57 Z2089 57),(R (R Z5654 u38 38) u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2956 121),Z7153,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4359,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5219,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2295,Z5766,Z2295,Z2295⟩,⟨Z3324,(R (R Z7393 u52 52) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z574 76),Z4596,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5436,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2467,(R Z6780 u80 80),Z2467,Z2467⟩,⟨Z3525,(R Z7584 u108 108),Z3525,Z3525⟩⟩,⟨⟨(R Z781 u12 12),Z4960,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1847,(R (R (R Z5534 u38 38) u93 93) u102 102),Z1847,Z1847⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6908 u31 31),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,⟨Z3763,(R Z7749 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4114,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1128 u94 94),(R (R (R Z5110 u84 84) u93 93) u115 115),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2151,Z5677,Z2151,Z2151⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7255 u28 28) u52 52),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4427 u38 38) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1365 u28 28),Z5239,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2344 u125 125),Z5804,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3376,(R (R (R Z7444 u28 28) u31 31) u80 80),Z3376,Z3376⟩⟩,⟨⟨Z632,(R Z4654 u115 115),Z632,Z632⟩,⟨(R u65 Z1703 65),(R (R Z5457 u38 38) u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),Z6811,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3595,(R Z7614 u108 108),Z3595,Z3595⟩⟩,⟨⟨Z868,Z4981,Z868,Z868⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z5563 u93 93),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨Z2832,(R Z6945 u80 80),Z2832,Z2832⟩,⟨Z3826,(R (R Z7768 u28 28) u52 52),Z3826,Z3826⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32913 ok32913)
