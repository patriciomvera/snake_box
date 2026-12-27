import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s12029 : Store4 := (node (node (node (node (node (lf 548869) (lf 102816351084699) (lf 2023607) (lf 1103469879702585366)) (node (lf 7748434236364146507923) (lf 58829979623499) (lf 3391829) (lf 118755511091288)) (node (lf 1302679) (lf 12618104419557713788950) (lf 123156577386536) (lf 1302679)) (node (lf 11068316686594672508940) (lf 1108013067185963206) (lf 131953878499386) (lf 11068316686594672508940))) (node (node (lf 4630618117) (lf 12819325103) (lf 3416479) (lf 1103489671583268896)) (node (lf 963870386419851410) (lf 112713566560397) (lf 3424613) (lf 963870386419851410)) (node (lf 2886000675) (lf 14832853195) (lf 1490998) (lf 2886000675)) (node (lf 12819243183) (lf 1062978719843958954) (lf 126458065109076) (lf 12819243183))) (node (node (lf 11275411588) (lf 5033730115) (lf 3162391) (lf 134705745018918)) (node (lf 10404368998033204142098) (lf 1712335) (lf 3252619) (lf 10404368998033204142098)) (node (lf 10847144907794660253730) (lf 1843415) (lf 128655746220096) (lf 10847144907794660253730)) (node (lf 3959873587) (lf 202317723467824) (lf 131957099724906) (lf 3959873587))) (node (node (lf 2214731789) (lf 116561924366530) (lf 3522875) (lf 972885279906660420)) (node (lf 990878240020267148) (lf 5839167571) (lf 3383707) (lf 990878240020267148)) (node (lf 128104984289447) (lf 1859683) (lf 105565330604086) (lf 128104984289447)) (node (lf 105015642742935) (lf 2007267) (lf 1103463281961631756) (lf 105015642742935)))) (node (node (node (lf 1597573) (lf 4362575931) (lf 1007723) (lf 1103486372377247766)) (node (lf 14295474325) (lf 12175328519692063694914) (lf 3424599) (lf 1044942876830105638)) (node (lf 10625612834976808796176) (lf 1777753) (lf 128654135607336) (lf 10625612834976808796176)) (node (lf 130304007577741) (lf 16108036326) (lf 123158187999296) (lf 130304007577741))) (node (node (lf 11074084997) (lf 7084410014100092207262) (lf 3211529) (lf 1103475378200330276)) (node (lf 14563860617) (lf 8707854109071898132620) (lf 3391851) (lf 14563860617)) (node (lf 15235080355) (lf 14698504347) (lf 123157516910646) (lf 15235080355)) (node (lf 1450033) (lf 15906726061) (lf 126458199326806) (lf 1450033))) (node (node (lf 95118293049477) (lf 14161584323) (lf 3326231) (lf 134705745051690)) (node (lf 981871590655615122) (lf 1712209) (lf 3449251) (lf 981871590655615122)) (node (lf 127005875314855) (lf 1794255) (lf 1753174) (lf 127005875314855)) (node (lf 12282388643) (lf 132506990543024) (lf 1103464381204840456) (lf 12282388643))) (node (node (lf 5436088337) (lf 954875284410613892) (lf 3162439) (lf 972886379418288198)) (node (lf 2214846487) (lf 14698586323) (lf 1277980) (lf 2214846487)) (node (lf 1400875) (lf 15772475619) (lf 123157516910646) (lf 1400875)) (node (lf 1107986125593821334) (lf 2023635) (lf 1103473177566429196) (lf 1107986125593821334)))) (node (node (node (lf 106663500726404) (lf 4362575901) (lf 2007277) (lf 134705744887830)) (node (lf 1252047977422446610) (lf 1053955576194228418) (lf 3490139) (lf 1044943978355015748)) (node (lf 12953329821) (lf 14564384981) (lf 102266124582956) (lf 12953329821)) (node (lf 3288719399) (lf 61030076604459) (lf 116561923440716) (lf 3288719399))) (node (node (lf 11074183301) (lf 4362477601) (lf 3178765) (lf 1103492970386636836)) (node (lf 87970997764232) (lf 5436465227) (lf 3285391) (lf 87970997764232)) (node (lf 3020202019) (lf 14832853149) (lf 1523770) (lf 3020202019)) (node (lf 106114751766697) (lf 1080994218401956012) (lf 126458467762266) (lf 106114751766697))) (node (node (lf 112161729912964) (lf 15235342531) (lf 3277089) (lf 134705745100848)) (node (lf 18143888236565) (lf 123709085573325) (lf 3219847) (lf 18143888236565)) (node (lf 1035927981531652258) (lf 193520556769360) (lf 1917034) (lf 1035927981531652258)) (node (lf 837769598262853778) (lf 974947) (lf 1103475376321282056) (lf 837769598262853778))) (node (node (lf 1812111379) (lf 1468229559387799623) (lf 3293511) (lf 1103500669518282826)) (node (lf 10805829787) (lf 1531272257522515988) (lf 123155772080156) (lf 10805829787)) (node (lf 129205167055019) (lf 23891558468) (lf 105565599039546) (lf 129205167055019)) (node (lf 532521) (lf 1108019663920054450) (lf 1103492968776024076) (lf 532521)))) (node (node (node (lf 2483101701) (lf 12953575607) (lf 2023615) (lf 1103489671180615706)) (node (lf 12282159251) (lf 44535388921925) (lf 3490145) (lf 12282159251)) (node (lf 1008911880453079196) (lf 1794139) (lf 119858310889516) (lf 1008911880453079196)) (node (lf 7449468967) (lf 130307900137643) (lf 126457528238156) (lf 7449468967))) (node (node (lf 1188972292932182020) (lf 12953567392) (lf 3326221) (lf 134701181157412)) (node (lf 118757994430600) (lf 7449731147) (lf 3359091) (lf 118757994430600)) (node (lf 95119098552483) (lf 14832804045) (lf 116561118134336) (lf 95119098552483)) (node (lf 864788446912544936) (lf 13503521126143398363182) (lf 128657893703776) (lf 864788446912544936))) (node (node (lf 647199) (lf 5704884293) (lf 3162411) (lf 1103490773510832196)) (node (lf 88521223397517) (lf 123159329751244) (lf 3441021) (lf 88521223397517)) (node (lf 2751766537) (lf 15101272225) (lf 128657222615126) (lf 2751766537)) (node (lf 4228309015) (lf 811091) (lf 1103496267042521096) (lf 4228309015))) (node (node (lf 14161191059) (lf 126458200178887) (lf 3211601) (lf 134705745363024)) (node (lf 10671579287) (lf 9003002017000365523092) (lf 105564391079976) (lf 10671579287)) (node (lf 1053944579064422562) (lf 65428391780423) (lf 119859250413626) (lf 1053944579064422562)) (node (lf 32439015923739) (lf 974903) (lf 1103472078591655956) (lf 32439015923739))))) (node (node (node (node (lf 1161964990027153412) (lf 104466155454634) (lf 16577781943) (lf 1103472078725873686)) (node (lf 1220629) (lf 58829979639883) (lf 3424597) (lf 16443572334)) (node (lf 1564831) (lf 14564384919) (lf 131952670539816) (lf 1564831)) (node (lf 97318390292645) (lf 1108013067185963174) (lf 116561118134336) (lf 97318390292645))) (node (node (lf 2483200005) (lf 12819325087) (lf 3482023) (lf 1103496268653133856)) (node (lf 14563860629) (lf 114912724033677) (lf 3457381) (lf 14563860629)) (node (lf 11208532131) (lf 14832853147) (lf 116560447045686) (lf 11208532131)) (node (lf 11745452199) (lf 129207784521898) (lf 128657088397396) (lf 11745452199))) (node (node (lf 9887652997286160605188) (lf 5033746499) (lf 3211543) (lf 134701315375142)) (node (lf 102814874558611) (lf 13893198023) (lf 3375481) (lf 102814874558611)) (node (lf 10847144912192706764834) (lf 1843407) (lf 131954281152576) (lf 10847144912192706764834)) (node (lf 3959840803) (lf 132506789224625) (lf 134704670924888) (lf 3959840803))) (node (node (lf 5435957261) (lf 954875284410613892) (lf 3350935) (lf 134705745264708)) (node (lf 990879889489035404) (lf 6107603027) (lf 94568469331996) (lf 990879889489035404)) (node (lf 128104984289445) (lf 843875) (lf 116560447045686) (lf 128104984289445)) (node (lf 855784546461073558) (lf 2007251) (lf 1103466580496564236) (lf 855784546461073558)))) (node (node (node (lf 1335443) (lf 4094124077) (lf 1007707) (lf 1103489670912180246)) (node (lf 14295408773) (lf 129206375243971) (lf 3359067) (lf 1044942877098541098)) (node (lf 10625756950164884652048) (lf 5973401685) (lf 100067101294636) (lf 10625756950164884652048)) (node (lf 1062946280693907620) (lf 15638249640) (lf 126456722931776) (lf 1062946280693907620))) (node (node (lf 13221568645) (lf 1581121) (lf 3227913) (lf 1103478676735262756)) (node (lf 14563942549) (lf 8707854107422429315212) (lf 3441003) (lf 14563942549)) (node (lf 12013887651) (lf 990912328639266970) (lf 128655075131446) (lf 12013887651)) (node (lf 62126769446957) (lf 16175177933) (lf 128657222615126) (lf 62126769446957))) (node (node (lf 112711552835717) (lf 15235326147) (lf 3162395) (lf 134701583810602)) (node (lf 981886983818403986) (lf 62128917192781) (lf 3473785) (lf 981886983818403986)) (node (lf 127005875298467) (lf 1761487) (lf 1785946) (lf 127005875298467)) (node (lf 12282388627) (lf 132506722107568) (lf 1103466580228128776) (lf 12282388627))) (node (node (lf 5436219409) (lf 116561924366468) (lf 3211591) (lf 134705745281094)) (node (lf 4228128799) (lf 14295916739) (lf 117658213859356) (lf 4228128799)) (node (lf 58827831877675) (lf 15504007331) (lf 126456051843126) (lf 58827831877675)) (node (lf 1107989974220062870) (lf 2023603) (lf 1103475376589717516) (lf 1107989974220062870)))) (node (node (node (lf 1089541) (lf 4094009373) (lf 2007261) (lf 134700241633302)) (node (lf 1252047979033059346) (lf 1053962173398221003) (lf 3318163) (lf 1044946177378304068)) (node (lf 15100813469) (lf 15101272279) (lf 105564659515436) (lf 15100813469)) (node (lf 3154468903) (lf 13355992209000575549514) (lf 117661435084876) (lf 3154468903))) (node (node (lf 13221666949) (lf 11806208975238779502624) (lf 3195149) (lf 1103496268921569316)) (node (lf 118757994446996) (lf 5436465223) (lf 3309935) (lf 118757994446996)) (node (lf 3020234789) (lf 15101305045) (lf 117660227125306) (lf 3020234789)) (node (lf 132503030833321) (lf 62129856929895) (lf 128657491050586) (lf 132503030833321))) (node (node (lf 253969) (lf 14161633475) (lf 3178789) (lf 1103500668712976446)) (node (lf 18143888236557) (lf 132505178595533) (lf 3375485) (lf 18143888236557)) (node (lf 1384489) (lf 193520556769312) (lf 1966192) (lf 1384489)) (node (lf 1499191) (lf 974931) (lf 1103489669972656136) (lf 1499191))) (node (node (lf 1812127763) (lf 127008023044291) (lf 3342663) (lf 972888578441543754)) (node (lf 10805829783) (lf 9003002018649834406084) (lf 126454307012636) (lf 10805829783)) (node (lf 129205167022243) (lf 23891558436) (lf 112162668904506) (lf 129205167022243)) (node (lf 1531963) (lf 2007253) (lf 1103496267310956556) (lf 1531963)))) (node (node (node (lf 4630585349) (lf 12953575599) (lf 2015422) (lf 1103472079396962336)) (node (lf 12282224791) (lf 44535388921869) (lf 3514795) (lf 12282224791)) (node (lf 1335331) (lf 1558312547387064394) (lf 126455380754476) (lf 1335331)) (node (lf 7449600047) (lf 129758144512202) (lf 117661971955796) (lf 7449600047))) (node (node (lf 145136608681988) (lf 106115624206496) (lf 3162383) (lf 1103486373450989606)) (node (lf 1269787) (lf 7449731143) (lf 3391859) (lf 1269787)) (node (lf 95119098552453) (lf 14832803997) (lf 117660629778496) (lf 95119098552453)) (node (lf 1080961229026328744) (lf 13503516619794991923246) (lf 131956428636256) (lf 1080961229026328744))) (node (node (lf 1216014783430770704) (lf 5704818693) (lf 3195179) (lf 1103492972534120516)) (node (lf 86322065875085) (lf 131955422773452) (lf 3473789) (lf 86322065875085)) (node (lf 97318121824421) (lf 15101206689) (lf 131955757547606) (lf 97318121824421)) (node (lf 3691307031) (lf 679987) (lf 1103500665089097736) (lf 3691307031))) (node (node (lf 10403111059) (lf 1663051) (lf 3244369) (lf 134705745428568)) (node (lf 12819095707) (lf 9003002018649834291348) (lf 1376296) (lf 12819095707)) (node (lf 1417261) (lf 61029808136231) (lf 123157785346106) (lf 1417261)) (node (lf 94905178124558541550665770) (lf 7986798647) (lf 1103489670777962516) (lf 94905178124558541550665770))))) (node (node (node (node (lf 1204357) (lf 104466155454618) (lf 16577650871) (lf 1103473178237517846)) (node (lf 10537312403) (lf 58829979607107) (lf 3490133) (lf 1044953870872805398)) (node (lf 1318945) (lf 14430134471) (lf 116559507521576) (lf 1318945)) (node (lf 97318390292621) (lf 1108012517094375590) (lf 117660629778496) (lf 97318390292621))) (node (node (lf 9463472261) (lf 12819292335) (lf 3383707) (lf 1103500666699710496)) (node (lf 10805764233) (lf 130305886822541) (lf 3506533) (lf 10805764233)) (node (lf 11476983971) (lf 14698569931) (lf 117659958689846) (lf 11476983971)) (node (lf 12819226795) (lf 16175177963) (lf 119861129461846) (lf 12819226795))) (node (node (lf 9887797112474236461060) (lf 13356277955) (lf 3227927) (lf 1103489672254357546)) (node (lf 120409073885339) (lf 1695947) (lf 3408249) (lf 120409073885339)) (node (lf 10847144912193109426215) (lf 1843359) (lf 1671244) (lf 10847144912193109426215)) (node (lf 3959840787) (lf 132506990739664) (lf 1103458883646619656) (lf 3959840787))) (node (node (lf 2214731785) (lf 112163408068740) (lf 3408193) (lf 134703328641092)) (node (lf 1302559) (lf 6107619411) (lf 102265050841116) (lf 1302559)) (node (lf 128104984289417) (lf 876643) (lf 117659958689846) (lf 128104984289417)) (node (lf 1107989974220161190) (lf 2007219) (lf 1103469879031496716) (lf 1107989974220161190)))) (node (node (node (lf 1597587) (lf 4094124061) (lf 1007675) (lf 1103490770423824406)) (node (lf 954848892909928580) (lf 129207314768067) (lf 3391835) (lf 1044942878440718398)) (node (lf 10805829789) (lf 6510288983) (lf 105564659515436) (lf 10805829789)) (node (lf 1062946280693907596) (lf 16108036264) (lf 128655746220096) (lf 1062946280693907596))) (node (node (lf 10000375941) (lf 4362592305) (lf 3260681) (lf 1103489671851704356)) (node (lf 14563844233) (lf 8707854109071898083468) (lf 3457387) (lf 14563844233)) (node (lf 15235113123) (lf 14832853205) (lf 131953610063926) (lf 15235113123)) (node (lf 132503030849709) (lf 16175177901) (lf 131955757547606) (lf 132503030849709))) (node (node (lf 112711552966797) (lf 13624729795) (lf 3195163) (lf 1103486374122078256)) (node (lf 981886983952621714) (lf 62128917192721) (lf 3506553) (lf 981886983952621714)) (node (lf 819750800968704162) (lf 1008926177661403294) (lf 1835104) (lf 819750800968704162)) (node (lf 12550824099) (lf 1085497268139327664) (lf 1103469878763061256) (lf 12550824099))) (node (node (lf 1204243) (lf 1468220762757849154) (lf 3227975) (lf 134703462858822)) (node (lf 2080595991) (lf 14295916691) (lf 105563585773596) (lf 2080595991)) (node (lf 10994736874783114616866) (lf 15772442819) (lf 128655075131446) (lf 10994736874783114616866)) (node (lf 532535) (lf 1859795) (lf 1103489670241091596) (lf 532535)))) (node (node (node (lf 872488965) (lf 1564735) (lf 1941725) (lf 1103469879971020826)) (node (lf 1252047979033116695) (lf 1053962173398212802) (lf 3408225) (lf 1044949475913236548)) (node (lf 123708011454621) (lf 15101272277) (lf 112161729380396) (lf 123708011454621)) (node (lf 7449468971) (lf 13355992209000575549482) (lf 119860458373196) (lf 7449468971))) (node (node (lf 13221798021) (lf 106115691323553) (lf 3244301) (lf 1103500666968145956)) (node (lf 118757323341960) (lf 7449747535) (lf 3457393) (lf 118757323341960)) (node (lf 3020201989) (lf 15101305037) (lf 1572928) (lf 3020201989)) (node (lf 132504104607917) (lf 62129856929839) (lf 131956025983066) (lf 132504104607917))) (node (node (lf 647185) (lf 1613893) (lf 3162407) (lf 134705745215550)) (node (lf 18143888187405) (lf 132506252353743) (lf 3391869) (lf 18143888187405)) (node (lf 22542605918217) (lf 193520556703776) (lf 117661971955796) (lf 22542605918217)) (node (lf 3691405335) (lf 974899) (lf 1103490769484300296) (lf 3691405335))) (node (node (lf 10134659219) (lf 117661570228418) (lf 3195211) (lf 134705745313866)) (node (lf 12819112095) (lf 9003002018649834406036) (lf 131951865233436) (lf 12819112095)) (node (lf 837765199746654370) (lf 23891312676) (lf 116560715481146) (lf 837765199746654370)) (node (lf 33539064487963) (lf 974951) (lf 134705744805900) (lf 33539064487963)))) (node (node (node (lf 1409392645) (lf 12953575583) (lf 3195139) (lf 1103478676466827296)) (node (lf 14429708439) (lf 42336231399437) (lf 3375461) (lf 14429708439)) (node (lf 2617548835) (lf 1558312547387064346) (lf 128654404042796) (lf 2617548835)) (node (lf 11879702699) (lf 129758144512170) (lf 119860995244116) (lf 11879702699))) (node (node (lf 145138219294724) (lf 12953452704) (lf 3211535) (lf 1103500667102363686)) (node (lf 50031738724379) (lf 14027448523) (lf 3424627) (lf 50031738724379)) (node (lf 92370051022980) (lf 14832738461) (lf 119859653066816) (lf 92370051022980)) (node (lf 1080969475564880040) (lf 1974385) (lf 128658296356966) (lf 1080969475564880040))) (node (node (lf 13825851550) (lf 117111747289283) (lf 3457325) (lf 1103496271069052996)) (node (lf 990879889489084564) (lf 131956429430988) (lf 3506557) (lf 990879889489084564)) (node (lf 128104447402149) (lf 123709622460577) (lf 128657491050586) (lf 128104447402149)) (node (lf 34638307581975) (lf 13651140118577370775602) (lf 134705744773128) (lf 34638307581975))) (node (node (lf 12013756563) (lf 50033081294923) (lf 3342673) (lf 127557845344344)) (node (lf 1302683) (lf 1761367) (lf 116559507521576) (lf 1302683)) (node (lf 33538124898341) (lf 13208400242012121219110) (lf 126456320278586) (lf 33538124898341)) (node (lf 94905178124558541550665754) (lf 2023655) (lf 1103496267847827476) (lf 94905178124558541550665754))))) (node (node (node (node (lf 1335429) (lf 102816283967642) (lf 25233899608) (lf 1103478675795738646)) (node (lf 14295408787) (lf 12175328513094859710530) (lf 3359063) (lf 1044942876024799258)) (node (lf 53330676293661) (lf 9076770979996205891734) (lf 119858042454056) (lf 53330676293661)) (node (lf 97318390243469) (lf 132506789404841) (lf 119859653066816) (lf 97318390243469))) (node (node (lf 10000343173) (lf 12819292319) (lf 3178761) (lf 134705744969760)) (node (lf 14563942551) (lf 8707854109071898132676) (lf 3457383) (lf 14563942551)) (node (lf 12013854883) (lf 14698569883) (lf 119858981978166) (lf 12013854883)) (node (lf 12819226791) (lf 15906726093) (lf 123159664394326) (lf 12819226791))) (node (node (lf 9887797121270329483268) (lf 13624713411) (lf 3277079) (lf 1103496269324222506)) (node (lf 120409073901723) (lf 1695943) (lf 3424633) (lf 120409073901723)) (node (lf 10847144912193109418018) (lf 1794263) (lf 1736788) (lf 10847144912193109418018)) (node (lf 12550856883) (lf 132506990739632) (lf 1103463281693196296) (lf 12550856883))) (node (node (lf 5435957257) (lf 116561454579844) (lf 3547567) (lf 1103500669249847366)) (node (lf 2214846491) (lf 14430150867) (lf 105563585773596) (lf 2214846491)) (node (lf 1044931881915941000) (lf 7181492323) (lf 119858981978166) (lf 1044931881915941000)) (node (lf 1107989974220161174) (lf 2023651) (lf 1103472078054785036) (lf 1107989974220161174)))) (node (node (node (lf 1597603) (lf 4362575917) (lf 25502367804) (lf 1103496267982045206)) (node (lf 1252030385236402194) (lf 981897982156300482) (lf 3440987) (lf 1044953873557159998)) (node (lf 106113677910173) (lf 6510288981) (lf 1409068) (lf 106113677910173)) (node (lf 1062944631225090188) (lf 1925227) (lf 8634058116775067467840) (lf 1062944631225090188))) (node (node (lf 13221601413) (lf 4362592289) (lf 3326217) (lf 1103490771363348516)) (node (lf 14563942537) (lf 1695823) (lf 3162479) (lf 14563942537)) (node (lf 1351717) (lf 14832853197) (lf 105565599039546) (lf 1351717)) (node (lf 132504104607919) (lf 15906480301) (lf 123159932829786) (lf 132504104607919))) (node (node (lf 112160656171140) (lf 14161600707) (lf 3522845) (lf 1103500667773452336)) (node (lf 1286173) (lf 12396716465226540220432) (lf 3187075) (lf 1286173)) (node (lf 1035923583082487970) (lf 53332287299617) (lf 1884262) (lf 1035923583082487970)) (node (lf 12550824083) (lf 1007735) (lf 1103472077786349576) (lf 12550824083))) (node (node (lf 1543675923) (lf 1468229558850871362) (lf 3260743) (lf 1103496271471706186)) (node (lf 4228112407) (lf 1531272257522516036) (lf 119857237147676) (lf 4228112407)) (node (lf 102815948431523) (lf 15772442787) (lf 8486457137089800208438) (lf 102815948431523)) (node (lf 450601) (lf 1728691) (lf 1103490769752735756) (lf 450601)))) (node (node (node (lf 1409359877) (lf 12953575611) (lf 16376496348) (lf 1103472078994309146)) (node (lf 10671546515) (lf 1679437) (lf 3440993) (lf 127556503060548)) (node (lf 15101075617) (lf 123159866687700) (lf 116559775957036) (lf 15101075617)) (node (lf 4228243495) (lf 13355992207350703931434) (lf 123158993305676) (lf 4228243495))) (node (node (lf 1122313) (lf 12953567408) (lf 3260685) (lf 134705745002532)) (node (lf 118757994446984) (lf 5302214727) (lf 3482023) (lf 118757994446984)) (node (lf 10773096719422698307588) (lf 15101304989) (lf 112163071557696) (lf 10773096719422698307588)) (node (lf 132504104607913) (lf 13503521126143666798638) (lf 126458870415456) (lf 132504104607913))) (node (node (lf 385055) (lf 5704818755) (lf 3309863) (lf 134702925987902)) (node (lf 10478020867438799962132) (lf 132506252353741) (lf 3416479) (lf 10478020867438799962132)) (node (lf 2751782921) (lf 1585320401054597152) (lf 119861129461846) (lf 2751782921)) (node (lf 4228309031) (lf 1007715) (lf 1103492968507588616) (lf 4228309031))) (node (node (lf 10403094675) (lf 126457663250626) (lf 3178833) (lf 1103500669920936016)) (node (lf 1319071) (lf 9002984002601856041108) (lf 100066832859176) (lf 1319071)) (node (lf 1053937981860438178) (lf 1892455) (lf 117660227125306) (lf 1053937981860438178)) (node (lf 33539064422427) (lf 974935) (lf 134699570544652) (lf 33539064422427)))) (node (node (node (lf 2483134469) (lf 12819325111) (lf 3293443) (lf 1103486373048336416)) (node (lf 14429905047) (lf 44535388872717) (lf 3391845) (lf 14429905047)) (node (lf 2885984291) (lf 12765696388194831515674) (lf 105565330604086) (lf 2885984291)) (node (lf 11879702695) (lf 129758144315562) (lf 123159530176596) (lf 11879702695))) (node (node (lf 145138219352073) (lf 4765294659) (lf 3260687) (lf 972868787232243750)) (node (lf 10404224882845128286226) (lf 14027448519) (lf 3473779) (lf 10404224882845128286226)) (node (lf 10846928735012546469922) (lf 1843419) (lf 123158187999296) (lf 10846928735012546469922)) (node (lf 1466419) (lf 202317723713584) (lf 131956831289446) (lf 1466419))) (node (node (lf 1140957193) (lf 117111747289221) (lf 3359035) (lf 1103500669115629636)) (node (lf 990879889489084556) (lf 1728595) (lf 3539325) (lf 990879889489084556)) (node (lf 97318121824393) (lf 1013430876934635680) (lf 102266795671606) (lf 97318121824393)) (node (lf 105015642841255) (lf 2023669) (lf 134699302109192) (lf 105015642841255))) (node (node (lf 14161240211) (lf 50032947060803) (lf 3375445) (lf 134704670818392)) (node (lf 12819095703) (lf 48934106488855) (lf 117659019165736) (lf 12819095703)) (node (lf 33538393350181) (lf 128108608413863) (lf 128655343566906) (lf 33538393350181)) (node (lf 105015911211163) (lf 2023639) (lf 134705744871444) (lf 105015911211163))))))
set_option maxRecDepth 524288 in
private def p12029 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1b6e00a86da8e530cf4394435b81ee0d6a26bc05f09ad0c9e07e83268d3f068c34f424785260a44174824705f11cc60e381e48e5f085c20d472d84321c72395c00b000a04f21b5c03101190c9e03f832684970fc4125836b00211aee09286ba85170e9c1b6828b0735107603980ed08390bbe17182ee88ab064c22a413f82aa04fa212c40508491ca61d7804d05591c9e14b82688e4b0d8c1b8472385c20bba234c23f08d11c8609e818e800310b42378000828304740cc814082bb0dfc0ae471f86d20e0238ec40108350c9e19380cc824f049c0a646d181be1b4403b80cc893f131424f83708d7b102c0e080bd0d790e4e1b2837084d70d9413583928e370ff420d471986c61a8238bc11704711c5612c83708e271214177471186d20e8a0b5c36502d60a041cb43a187520e841f084168e1f12fc2518370877f0efc25f437386ca0dca096c40d041604b2386c4c5080d1b5e00a803b0dae135a385c11104710bc617884d88de71bcc1774709834604940a7415b833e048c0ad814e8d5700bc0284425813e0b9c1798307058e1aaa096c16b084904ae095812d07e11c1e1f8812d040d0576091815d029d1c1607a805c837703dc02e419d833a05dc0dd83a507351c0e1fc8406876f0e441db4701834a0172050c07d019901ee07c807b014109e616382788dff03ec0ff81a504511bf60c480508df70cf402680e28deb045c19986f4804f009c02046f986c60dca373c33b0dcd1bde1d284168deb0d7c11e84bd047109ae1b8849b09550986130800904d5098e150824704c51bce24284da85eb0cb417482f487b3120424f837107b20bba17bc2e705ed1bc617382f48ddf101404f81e68ddb12541a842f189060bc2375c1b704790d5e18782f105de020c12a80e3055a041416483568dd306b402e46e781120bd2372c1b5079106c60d882368dc7106410244b181ee1b7a218c01d00c2010c25884410861010e06a80428dab0da41cd46d1866e038a234c01b04de11a401d42ab875e0aaa365c34d03bb0ffc20d402b80561b2a031c0ef03ba023a010c06300420a7c023445786de115a128c33b082d093e128824f07e112de01784b689c30afc13b44538942123c18d443d878a06f209fc11d087a114c09f44df81fe01721cfc3a5073d0d6e1ad811889bb040c11444cf8672105a264c025008112f60d081030dbd11de1d586a6888b00d41314437802e00e2212c42503f509d6163827482170d3c0854435857e0b62115c00f04c9016e02d847683e70a5c16741098052010205fc07301ce10d42188437088a107c228808f017e04240e981f3045608a225cc48b063512de1518050848b0914133424b849609241f841eb844a01720f1c1e307d607aa259c6d104dd01160308044896303a437144af856609ba1cbc409072d0e562048394872710241c9431b88160c6a0fdc40d03f50c7e205831e863b102c18e41fd881a07f2250c4c909791226264848889371324250405b899e016a233c4cf095d11862338460889f119c227449989361262248c49b0921121624d8484895b12dc25644a7896e129a251c4b7094511f627084b888c7118c23e4493892612ca228c4b108a1103e26f840e89b7137420744bf89b6103a1eec4bf07b912e625c83dc8d9f01cc367445d88161b5217ac3f305e90bee1f982fa85ef0fcc17b42f387e60bca17cc3f305f1115e1b68010889712dc22e441f899e112a001c003083e115a371c06f011d1b8615f805c8dbf0b0402e46cb82ca0102234c469084d13460c986ca88eb11ac136c4d108e9000601d800104d91b760cf805c89af0054023447788ee0b3a21dc0010075016e21d805a8977135c25d83dc887b055400c8038883b000c02d843d083911ce23184728db7017c02186d980761b5e21584348dab0b9418e443988fa118c21c41b9830e06e2263c11706bd107e249841e891b135c24644c18992131a240c4d70901117e08a823a88b304440714425884a117a0a3c4cf08b10486090837b028d10ae260842a8da7138422f443389a210ca350c3dd081e1a8425c413787ba04dc24e46b38d660dca26cc4d9081d116e268845a808b039c069805b008a10ec267843088db130423646d188ae124c23844558242050221fc43f00b511162608444887f10fc223808e8883133c220445388a61152367c0ed011d1b362678454889b13442264469899e11a221ec4d10879114e2678426826f138425c402388a6047c01181368953135c25446cb824204fa25ac07b01990efe1df8423884612d2094c2c9054d049e093812907e11b261f984168d8f027c0f446c387ea101a06bc0bd01ad1b0620384210989109621284d389a6103a26ac6c306a10d5620783550d821352362c3530d871254210c42109aa103a360c4d709291afe1f982e706220cec04482f4897b12f41ee44838992120a245c4e109151af618e83dd091e132425e448789c2121a0d7c1af00b91aee0d181768d73101c1a88497898e132424b46b7800a003413146b5842e0812356c24d0d59111e25884468d67103c25084c909b10a5616282948d630cd415446af87fa0e22356c2c3051d1aae12282768d530afc13a46a7867a105a352c31b0d47103c24586a189c2134a34fc12502e91a76262849f89ae127a34dc07f01910bb617582ed0021054609281a302a11a6620582e50635) (ReplayFast.packedGroup 6 0x14ec33d8525046a029c0f3403982a603cc09f80a7015e19e430885dd00de005c0338039084e1104049809103da195411a853a827f130c33d40f38a4603cc11a813f07be0f9429d875703da05840f48524827f03cc11a85230986029c05286770bb6019c29d875703da058c0b086350c7a04fc0cc867e81e7148c2618537014e029407986770bb6019c32983df07ca075c29281e502c2067c36e84ff055e056431a815b02ba048c09e83770cce00d4234865e83af07bc0eb84ff02c218f229bc3df07ca079c29281ef03b6058427f45238a5614020edc5230c76076c304452b81ea0684293c34b00b9142e285860d0c16019c234452383b2075c302450d870a0e2a285c60f0786181a0a1c633078618aa08ec11d02aa050a243c6e5025104de09b837081df198c01a8486812303bc04844c389fa130a280c3df083513f61a0854889870fcc2d3448787e609120efc41105820f12086c10d00ba03f42434127870a049c0ef83f0824f069c09344b987b21c32115c0070455101616286d484970ff41c141c98392092a183c2e7080a027c18344a987ee1ae2028c02500a11236171836504b20dc414084b888470da4211448986760be2243c41301b9120600c803a82eb04ac0ba42b784860adc137414d800a0532132c00d000a0e9c13241a3838207f20a6c00d04c9042e034810a824b04940d1814c88ef057c020418b875a062a1cac2b1059d0af6162828e81a30af41cd4071802e01c4068806501820e5401d40c587d60314371445d820a1d6a226c3ad036a0f1a000c2b30001108e1d2839c85070134141401d80c2007220ec01b007510061e0823a826304c438d4233841e06ac11943c1843a086c02e4353820e0d4a1cac44d085101e603c80e086e70044061875e866314d40f884fa863b160c185858481f703ec06643018af60c3c2ba409180de024216cc253051d0b4e163827685a3158c1878568839713f429c41c98392072c00842cd85820b62150c09f03c50a162c1830f0b110a0e19e82aa848f14040f8853e84471d242d1420782260d7a102c3f70d8107563b384d2837f09642ca417f822a1d6a0bec2d100b904a60be8129038e0fac3978526825306fc0be83eb0e5e05f40e3850b025205f40e38481061a05fa094c17d07de0314198812906560d24044833b05f20384150824682fb1c2c0be84010a4d05f6385817d03aa1afc18641d58b4e05f60be81bf8d7e04a20bec40102fa142c0bfc761081605fc3b4851e82ff07b429a417d8e1610040948481018a08141f982e908321c1a0bbc4050d8d04d610b81dc825304d40ee8128826b087c39082170a6904c61e384bd078904a638584010a4e148c09484010e961d84098855d061e1da2098c0c50ea60c3c29580c50ea610243a580c50ea61d843b44129837e148c098869d0b1e0c3c2a0851f0ec214ec29e836505c2075413d82810a6e0cf41d58129017604d2094c45d02521d9209ac47707ca0eac19e8207040a05dc1118007001e1c041698267054d04c6200858f061e14342a085430a3e1d8429d853d06ca0b840ea8373080e1b04141828502fa04d4098817f098a132c261848d0952108c243831d072a0f0418083b5059a10720dfc523061e03143a985410ec214ec204836505c2101c26284bb037e122234ec21f0e39148e2008522891303142444373880e1a741b944b9897212721cac36507291c1e383817689130d241038205034a12221a6c2c506991d963b287628ed7083c287437584b20bbc3a083748e270964389412984aa04a23b4c20f0d810efe0d583be8d471a8c3b1476789160c723b2c48f09060bba3aec2170eb90a4616282908dd70444375470b842e1c2a3b1c2e306391ce61e986f289ef13dc27cc1ed09f113de27b81f10a3d15be1fc83f50add07360e682028b4f153418785468b3f167c18787388b3f167c18585a68a530b2c2a2430d861a152222ec52908b90d9e1b383b30729157620584090ab91d861fc83f70a491d7e10281cf839a073c008475d840a0fac397475b842e08e22c7c40b0812163a18fc0bb063d1d4e0e3821f04091aee20587528803071c10f84010d751d6618685aa84a30fcc12846bb8d76080a3abc1f109fd05de1038205034a05da37ac69d080d133e1f983ab099d1b2618a86f488070cb4364424b8806092a372c3ad0dc9075618681d48e270e4c249c71309491226111805c83ab1a642478489094207541804471892611c23aac381070a0e1c0a6475385c61bca3a8c25907b11d3e18785ae8e9b06dc11b4731836e0f2235dc6bb0e61142e28581ed0a191d2e0f6850a8e1f0d94204870e89f307bc27c42bd857a0f223a4c30b0b551d1e12c8722849b093416182908d6710241b286b28e8b0ffc1f84743841a13a224bc353092e101a376c531041214d2294c48d0dd913f60f884fc8a4714e40f685228a4f14a429f44818a7a07b4293410d821a01721abc33d098a1334240849906ad1d0624284a48e7f0ff41c2473d861e16ea294c1ed0a511cee1b1870e8e730c342cd46c5806a099a297c1070d89139e16983c889cb1394297820d09cd1cde0da82368e6b04940d181788a5707b4295473381e20462272c21104121392390c1ed0a411b4619b86d08e0b1044390400180ce0002212c3110849035e10680d680870684382401d803a010a090c1950241)) (q (ReplayFast.packedGroup 6 0x1642f18295063201c201fc3f3036603bc1348297082605ec06780df0db617a4021847b0856055c01f4043877a0b3c15780fd0dd100de1f9861b0c5a179c36d80cf01aa17e4019808c8043006c1f981870c5a00bc131801b030e18b4017800507e60ef431880210076005c2fc808d009a0982010c2b107e610bc23182cf052e098200dc01d036606b40da817b077a006c01b8021030e18cc01d842b085e11ec021803d0c61010e0c38633030a00141d683bd08c60b140218057052e0b3c15a863880af0f841ce829280870c64194861701ce0fcc01d8071084e10b42fc841f08a200b404680cf0216030431a80730146180a010c17b036a06b40d9801d006e006c12a8413075a0ef415680210be6179c0c180ef0076008e2178463004500f614c839480470f842fb839d056a0a4416782990be10086002817b0036008401186328043006c1f9803b0db610a406780d508660dac01085fc806f006c30d862303721794011c6d9004100761e183ad02620f0c00e815b0c6d007600e83c3036606b40da86370372060c07784e10cc613dc34186410c9219ac0e9823f057604841bd84b2803b0fcc13081b3075a05ec14b82a302a6060c36b85e6800b00140d6800b03660f7c1f2802300ea06d427b81e9029e0ddc0e98077003a1cac1d683bd006e014c00c83f30c06185c319862f0d9e0acc23484490c5a118c0f986b6806f06cc00e872b078618dc00cc15909f500160d983df07ca008c03a81b509ee079c0e9808500ee0074395800d000a0eb4033806500be00dc30086150c361b3c00c8159088e10b401e403788260fcc02180f502320b542f98267058a0a9c0274023803a00dc1f283e30046025c04080f10161014e1bf83c4804706cc0da8099036a06cc036872b003a02d40d686e90dbe008c0068005077a014c31982af07e6099c316841d085e118c1678299058a18c2029c3e507c602040da81b300da1cac00e80b5035a1ba436f8023001a001400583f3075a099c1e282af03520e2c0298057084e120202bc38b06ee0abc220846700c6029c163837707c20f7c1de875503a6023c02b83b8814f0ddc332864308d20dfc33640638d9a11040aa8063023a050422a81d30cae1bfc325405386ee184c305850b083a0dfc21386050d9a05540a0402382f6014c033806500be17f431185f3014e0614307864709ee074c04784410c66056401140b5803a00dc0d981b5016904361f982d50b3d02d604c80b481b30d3c123401d83660014020801c815f0f7c1f280ae8133026427b401d803a024c2ec406180c21712049c3c30bb90076002800d07e6099c00e81b5036605ec2ee85d30bbe0ad427b80990b92074c036838b06ee04342ea823f04de11ac2378433088e008436780930b8a172c17f80d90e660d642ed410d81320f7c1f2837f03d100762e681b5036613dc0e9806d035a0ef400e807500ee17242e580ed011e11242318085021a01d403483df07ca0b3c157805d0206079c27b410d801a00141f9829704d2013c2e9829f0b8900762e6806903661cac2e78005001a0fcc0d683ad077a177c15a801d08f20b3c14b82690ba60a6414f85d70b8a0b14086804e803b177c2e3800d07c20f941f1817b08b610cc00e85c5030a0e742e88195023e05b41c885d7058a0a5402e8329012e02020afc439059d054e1f9818f01de1b120a2c70902b6063a092c3e507e60c5c25e86ee81df003c004870480c3110c2198413035a0eb40bd8297055a011c26b806109621732057c1e909ed027626483e107be19e42fa85ff0dc21384354809d07060bf430881250986074c33d8431015e189a06bc195076d02e608380d6814b0ff438f40918dea0e4a035c3af0d4d00e6109842080030004261806b012208f429d81ed0a4a00e41f980b904621894052861e81730fcc11e853b03da149401c864f0c9a029618b8103068607aa048c00100d608f404886510c4e08c429a4091847a051429a81ed0a420f7c1f280a480d70004041806b012202e405883030a9102460f884fb09860f7c1f2815f02ca1c8407781e880d70004261808300d6024405c8303016102461f2809104721bbc27b851f02be05940ed80ef815219ea048c1a10206149a037c34b078101ae00080830a7608e4037806b016501be0d083f30aaa020c20983e108220f8c03780dd09d6137c162839b065615642ab821704320d9417185330a4a1d8435e406f843201ea035c10303420fcc02e8343062d00e6117822d0c39000604885350072130c0f68153077a0004290838d071203bc05386770c9e01ac037400183da07c401c84c302c21d5c33d80a70001058627d8521013e0006261800082a707b40f88039098610440a983cd0ab6140c296809f000319ec0578001025e059a0a9c0390822054c1e4855a82a707b41ef83e502a614b4052c0a50d8d054e01c814588220f22077c3df07ca07a4052c38d02920e22048c549007208dc07a821b0a4d01be1bb815307be0f940e981490c7a07a40c88145014a1b342ed8427086d000633c86370c221774037809300ce111c2168001083a03bc335403981e6130c33d80f30cf200e40b08153014e02bc30885dd00ce10dc2138441012214ac32a416187ca10440b084f70dde068421e416187ca08d4377815d8a4204fe0f784fa807303cc26183df07ca00e427f875703de) (q (ReplayFast.packedGroup 6 0x102c049833f068601bc2d940938816152c03c8349012601be397875b07d606ec0b8806e81270d1c03c8409079e16e43ac845d092d02461d283c680f31034298401182de0cf402680110492094c155401186e600440ff8078811f08440ea408d88161a92043c20d0085021637b8128803f0ff400f827507090206105820d09c5004e0d2801280fb0cec17d4007800e0b3203bc325058a0b62004c08f05fe002203ac36d06de0192038c3f5012101be10b820280db04e409d801080d3053417c401387d60f941f7801280cf01f40654065810e022c008403d86d200f2031c3a501a100c60f0803080c30da4125405f836a062a02dc3a50da9016607c84b480430ca4010404186c60c2c020405784b20c3c25c402d861e0b8c26d86bb092200b418d405587b607f2029c739004d013e1a8831b059209ec002404b875a0942024c3ff00de106a020c0410e45011e18a86e6808702f40ea40418e820dc201fc26104ce00bc358403d8daa0e8c1d4869e8077086420d4023873a08540114037881a070425d4035834e1372019c54504b2151a018c0ff034e08a2016c29909a900ae1d68402805301dc0644027861e1b02012c2e70de20c1c179808b010e09cc0e4402382d207ea010c0fd0699007e1b48388803b0eb41d782da80370c2c3a3401980220bb412e8488802f0e9c1d78128802b0dec1374013825605e2004c44908e609c2003c3ab078d001619e82a68003001c00a8093000e005400080050b9a06cc0da85dd0bb603cc1f9830b039500060038015036a06cc00285cd09ee02ac2e3801300020bf41f9800880270d74092400986b20c5a002c1b3036a13e40828013000e02c40d98015000e004c2e480090bb2005c00281ad075a006c0298145029e006400782af04ed006e1ef83e5002606d40d98015000e13dc0f385c90012176400b8005075a17541598019028a052c00d80310279006e00b81b3002a001c1d681450b8a00242ec8069002617240d6817b0b9e063c00f81030dd20b1420285d70e6a0a6c0ff80470b96034c05f401981d201a41f98185007e036c2e885cb00e610fc0ca85de800f06cc0da84f70366005c00c801307be0f940d683ad03ce01040038025029e063c08186e9080a087c39a401980520072009c017036606d427b81e10a01002600c80150786002405485dc8013006400b810500360afc37481b300120424009801c80130afc37483c3059200540d981ad075a05ec010800900260094056809d031d004e00486a905fa004c07280150b9202c41898095005a00cc0308434804311dc2ee401b8786005c00a83e107be06cc0d68381029e001c02085dc803304140d9801b0046008400c802b078619ea011c10508260d7c00b81b3036a008c01584f703c2009a015c3f305a2027c2cf4027803606cc0da83bd09ee194c33b809b01d601a437482af03be0b14015867f0ce2197c0cd829900b5008e00d81b3020a008601380b28037041400d80b6803b048c09e401787c20f7c0d981b5002e13dc04d86e903be0b1c286401b836a06cc00a84f701361ba404f81050bb6006408680d90bb10066209835f05aa04043744017836606d40574015802a06cc00c4015802a019c0d9801b003a060c0778017035a0eb41de8021004600d42f6841d085e118c16782af037500d61d6801b003a060c0d980ef002a0084011806707e60ef401a813d024617a42fb82b5048a0b3c2f7847b06f611b4215843b095d008e1f98297088a0a5c03383bd0bda008c20e4021802a0b240d9801b003a060c077841307c20eb40bd8021055a00dc14d829f0cb60e74148403780ce1b5a010c06707e600d401040158366006c00e8183075a054c00d8017035a005425885f2802b005402a81b50366005c00e801b030603bc0bd80370dae1b6c14b80cf05220d6c32e829d0cdd005600d803b02f6017c36b801b002a00ee2f983c30be9005614b81b3003600740c180ef077a00dc148803d053a191433280150076109c23380d6807b19bc1e18674806f060c1f083ad0739007600d8017036a05ec2f386db019e00741ad8632803b006c2f3805f02f61b5c14f862d0036179c02f83f302f60ef413082970c72135c15a815e803700dc00d801d030e06141f983ad077a010c024804d048a00f2021c037003600740c38185075a0ef4021804b005e00f6316862907c20e7431c824d056a18c4120803c808700dc00d82c9003a061c0c2862908260fcc0d683ad077a013c14b82450c720a9c15a81950586016c072805c807f00b404640378036061c31782b3003a061431483bd0c7200fc02186310722090c02b8297006e0b3a02bc3f304c1010e01783f304c500fe0c381850c5218e400d862f0566007400b81ad077a18b411f803d0c620b140dd403d853200f41c8803788f209b4143401b830e06a400d401d830e06a4033801b828618da00bc1b3035a06d400b806500be186c0dc85e4802f006c00e83f3036606b40da817b002e18cc32e81b9030600d42f980ef00431c9c36b40178036007400283f302f6008401b80170c4217b436d80cf01aa0dac2fd40178366060c077841307e60eb40bd803504d20a5c15480170dae179200bc1b3006a04f4091811b07e6060c0778269052e00140bd83bd007e0dac36b85eb0bd217840c980170076109c217814708c605b41678043071e) (ReplayFast.packedGroup 6 0x152c0048531001a1bb400d82e3074e007c2d3805d081e118436083d507ee0cc42a4854f0292027c1b4802303c5007e14583a7066a1c74112822702fa023413d803f054d006e376805d08421314361800f861613f42d3400d85c60e9c02e800f0dda1084262801b03da0fe40068406803715ac36a801584f60232007c2e300ba0d8c00781c107f61bb4350400f80ba158410483f5004e1b042b4830b005900262a28015003e002400d83fd0e361cb410d800f006216cc2ce81bf0ace0d940e083f900ba015c09b85af05c20d042d240318e5a017401885a30ac60a041b281c107f200cc22940318e36086c10e872d091a15b41fc80570b720d041a186df044606bc37283cb06ea14741c381330a11003e1d2836900b61014356800f051d006e00d859d037e16c402080490b49006e00d80310b4616841fa872d0ac6070401983650502017425083dd0956128c1cb816b0df205a428b812f00bd00c624682590b7a0fd402080570b560d042dc401b803600c4019c2e50092166a018c72d0ac607042d083630ade017401b83dd098a128c37c86c3006600c401dc0490b3d00ce1c58505089a04cc28b4031822e0e940db873105aa100200dc72d074a0b8c12c805d006215ac0e083f9026e015c1b085b707360d0413d85a9003611fc24586988063096402e836307ea010409b8057038215a4016c3410ac9003e00787548013007c02e80090b3a161c10484d90906006c2d281bf00ba0d042d7830f00a5002600f80090a8e00b4246858c805b0964104848d00ba00b435d85b90682088a006c28506820c72004c547002a098412c82e300660ddc1fe836900b61c6c2118061057a09ec3568077020606941c3831b001a1cfc09380cd0452123c01886650c16196430c81d309060aec03980ed00120bba019c2590066162c1fa80410b0a015c1a08588806700cc00f4035874a0f14048839b097a0f9c20d40338412096402e84d90d76126c38a872507a2015c1858098803f15d42bc8259003e15d439680650abe0bbc24284cd0e05007e2bc857504b2019437686ba802b00542a2400386ca0ecc1fa871906fa0d9c0f681f1038a070c00184d0802b151c00a8261003e00cc12c83fd006a16cc3878393041212942c384850076006c2b385a507f2025201ac015091a1542019c57f0af20b8c0328712803f0e240198259003e17042df804100e216b41a0873c803f096400f85b10b660ecc34b401f803e12342de401f85c609643928035003d00ce2bf85790b0215f41408259076609aa00ac01500660da41fe841b02060c9c07d80a1001a0fc415e8411073500ce2a28547002a14c41c480bb04c20964331806f007a16c400f871506c20f4402b85b7066e032c033807f0e8a00ca037c2590cc602ec02e803d0b620b8c00f871507a2015c2db806f0de60c2c1a085a880df082c20b83a90a3500f612c80bb0e4a128c265801f00821b0c18780930b49007e24e848b0ec5005600a83ef07da0fa41f1806f00c201dc01e8385049e0c1400f40658aea0c04185806480c3029403086ad007901be2a28547002a0fb4037841500ee0e6a037c015071201bc1f182df04c2096404b805d00ea1bcc185830f013316a41a085b6812f0e2410584170752146c12c8075806a1a1a037c06f0ae9005600a841500ea0ff41b486d508360e7416281030e0101d62a280150a8e0e2413082590d0e01d42da85810b7e02f41fa84f500ae0cdc2dd407584b2017403a85790b620fd439d8057041a16bc19b84ee80eb096434382e300de02f401a84f3066e0b742db82cb0d2900d602e83630e4a1cec24e805d03ea0fd423e40158a8a00543568075014a0e341b486ad0e7e05241fe82c508360f0401a4075802a01d42ce85b1037e01041fa85a5012b015c049c3410b5d01d62a382e300ea0e2413d826104b21a1c345806f03ee023203ac3990a8e0e24130807480f3082c1048512802b0054388805d074202541d0871104c2017404983890a8e0e3c02e82e304b21a2c343869304fa01bc0fc83a30d2e0d841b68195026e0b4c348837900f20ada037c2590afa0fd402b80410af601961a08576802b019438d805d00de005404ac5730b2214542cc83f504161b04013830b0b2e0d042c9401580ca01bc38d805d002a024e2bc859d0b6214640df820b0e75005638d82610712151c34f838f04b21a34349868904fa09fc0cb841b0d2e0ffc13c869106f6005403cc471077501be1d4806e80eb0964331841680df140420b4065834a019420883a902ea0ffc1fe80338a8e153c01980410a91019620b83e10735017604b806500ba024c03c8409081601d41978261068e0c8c19083170b3e1d4c3398661048201bc02d839f0d0209e40a882b90cd218fc1448475002901d6032805d012601d4045c3470b3d01d6032805d01260d1c18b85c30dee01be02e8065062e01bc1fe8095083501be1c4867c80cb0cfc049405d80de14d4049809705d20cb402e82f904aa0bd418480750a9e0da4032407587ae127c361406580f2024c17483f307fa0fc40e3872080bb024c19682e9012e01941958093012e01d403c82e907e6019402e83f104020e8a02ec093069201e406383eb0832080c0b8805c80cb024c0458079051a01940e78173012a080a04bc4090aa10256037853500f2087c39040938816152a037c0790812)))) (q (q (ReplayFast.packedGroup 5 0x1e3a6838b004e085c3a68007036a06bc20d83eb07ce0d2416282030d6a0324005819c800f001c1e5402781ee1d6a010c2170e3605fc01381b5036e0124094838b083600d41f580210d69009e10b8027018a106a013c2170476043c39786cb07ce0b04031848680470d0c0d7401f80020024009801f026a167a00fc001001204d400983170002002410b841b0e5a0fac35786b50d1e01ec34281d90a41006e109850e8027000400482170e2d002629a80010d3a1c82001c2110029000600185310002004c00483470b3e00542a3854d0e5a1d8420384c5099a0f6424c825506a20b243a18729001d00260098001000614c4045834700120d1c00ac05d0d820fdc2a44009841201e410685830b1216141d784ed05c20fdc0268357080d000e2a380130002022c2a282590012000a009c33f000100261e883d309260dc2001c7510e1900062a380010012000c009803b06120b5c19a84c680270054000800900060eac02e85310026020400d84d909821b0c2d88131070e1cb428381ef0acd006e00a853100260b8c04084e900ba010a009c54b0012000c00080150a62003c171801307560b5c1a18345035e0f2200ac009000600040da83ab0e6e139c1e040018002151a002c4d30da602f438d821500aa023a000c5310002001403c8015003e1d3c171805d061e006a00fc07900ba007c2c385af0a5e13ba00fc07900ba0b8c00f804309d9007e171807900ba136c24c801f06a613a200fc05d0037010c27840158a9600240018531000a00042d3807905c6004e02e86bb09a6136c12a848b09320eac027854c800b000429880090dda152c2d38005067a004a002c2e300ba1aec26982f104aa122c0418013009a0a0c070827b063d000629880030012000400d854b066a0b5c0028309040d001603c805d05c60b5c1d586f304aa005400240018012000c29880010037152c009c2e300ba021c274400185ae0eac03580010791003e105850e8007151c001800f0e5a017429083f9004e1b042a6830b09f9003e00185310a960834105800905c6143c27483af009a01ac1ef800f0a9a169c1ab840707f2106c10c8520801f04541a286d08007151c001854a801b0ebc026818e800714d42a985310412002400682e3052e017425f8421089611943908003075e003c38e82150d46023415c85510a1e1c3c1da8391035608cc0c0825b0089003e02e83bf0a1d000e02e8209097e12b425382e30aa21c3c12b825b0006153c00786c100260f541fb83310a1e15240a4812d042a0a82009c5510d6604bc02e840f08c21b041ea83f7066215240a482a102ee085400981fd031e02f402684e8801b) (ReplayFast.packedGroup 4 0x46001872d0a41002600180090e8613a400d8531042e1c740d8815c8007000c006c69d0061000e29a85530002002400184e9002e139402e80310a9a041c0068011067214a41aa400d8012005c010800c802f0cfc29884e90682005602e854b0a9202f4172808e80230fcc0128424800714d41848009000213a41888002801b0024272801480130024006875b02220032004c00d00020044044833b07e6105c00b833b0222002200bc33b09120a9422c4011801a000419d83f3082e00441d8808906760444071801707d21aac24440178676044406e83270676044407183f3082e12241158265005e115c37e83f1047608640e8401180020224006800106760fcc20b811101c6062411e400d8a6a003400080110d7e008400680010d7e1dac00a401181120cec089831501c60d7c25b807c801b154c000802d003a0cec04486bf0066005c02680e1018600d418486e700fa0bac12f801900220734006818d044201b40de40358df604142a6854907ee125a019c001003a1afc01080010d7e00742a685490a5212a200ec33b07e6044c20b831506be0d0c00e40318e4214d2016c0010d7e1bb4009802780ba15241028021861a153200fc0790ae2083c28840138002002e19d80470112044c004c32701b900060008009003e008410b871b0026)) (q (ReplayFast.packedGroup 3 0x37402880590161003600180050a62000402e804b0e860064290400b80160cfc2a5400b8a620d0400984e900160b942a4400b80ba021a004c04b00110016006800480130fcc19d8084800b14d400080030012017400a800b0a9a143c298801109d2001401c8495068e00841a940118d7e009a005c0010682002c00840158002000c00483ad0096005427485310806001602e854d0842131425f84a3081e113c002854b0d861c9405c80270612095404182f6800b017400240158002000c025801680230cfc27480150a6100162a580050a9d002600f804b09c9000e000800300ba0024008801987f21b0436480490041) (q (ReplayFast.packedGroup 2 0x1d741a2802308be1a6c064802900d1002e002872d001a002c0078011003614842a5805d07f20d1c01086c08023000c000802b0a95003e00180050a4213a4375813e801b0014396853100160174006800f002202f429084d30da6068c10a81dd004d0046274800100060014267833b001a0c64044811101c6) (ReplayFast.packedGroup 0 0x50016000c00082170e3600340048006801b133c10b8333067e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12029 : (runProg 5 (evenMask 217) (s12029,get4 s12029 0) p12029).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h36 h46 h52 h54 h64 h72 h76 h90 h94 h100 h111 h114 h119 h124 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u3 := (R (R (R (R Z4265 u26 26) u36 36) u90 90) u100 100)
  have u67 := (R (R (R (R Z4266 u26 26) u36 36) u90 90) u100 100)
  have u5 := (R (R (R (R Z4267 u26 26) u36 36) u90 90) u100 100)
  have u69 := (R (R (R (R Z4268 u26 26) u36 36) u90 90) u100 100)
  have u50 := (R (R (R (R (R Z5357 u26 26) u36 36) u90 90) u100 100) u114 114)
  have u60 := (R (R (R (R (R Z5361 u26 26) u36 36) u90 90) u100 100) u124 124)
  have u58 := (R u62 (R u60 (R u57 Z2966 57) 60) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s12029 := ⟨⟨⟨⟨⟨(R u1 Z7 1),Z1490,(R u127 (R u121 Z3057 121) 127),Z6174⟩,⟨Z436,Z1879,Z3708,(R Z6699 u119 119)⟩,⟨(R u111 (R u71 Z749 71) 111),(R Z2212 u47 47),(R (R Z5081 u26 26) u90 90),(R u111 (R u71 Z749 71) 111)⟩,⟨(R Z1100 u54 54),(R Z2660 u119 119),(R (R Z5529 u36 36) u100 100),(R Z1100 u54 54)⟩⟩,⟨⟨(R u1 Z42 1),(R u127 Z1594 127),Z3331,Z6318⟩,⟨(R Z545 u67 67),Z1957,Z3778,(R Z545 u67 67)⟩,⟨(R u1 Z823 1),(R u111 Z2323 111),(R (R (R (R Z5315 u26 26) u36 36) u90 90) u100 100),(R u1 Z823 1)⟩,⟨(R u71 Z1163 71),(R Z2770 u125 125),(R (R Z5667 u36 36) u100 100),(R u71 Z1163 71)⟩⟩,⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R u1 Z1666 1),Z3422,(R Z6442 u52 52)⟩,⟨(R Z621 u5 5),(R u111 (R u71 Z2012 71) 111),Z3854,(R Z621 u5 5)⟩,⟨(R Z940 u3 3),(R u127 (R u111 Z2433 111) 127),(R (R Z5348 u26 26) u90 90),(R Z940 u3 3)⟩,⟨(R u57 Z1248 57),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z5702 u36 36) u100 100),(R u57 Z1248 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z1759 u100 100) u114 114),Z3596,Z6615⟩,⟨(R Z703 u94 94),(R u57 Z2086 57),Z3881,(R Z703 u94 94)⟩,⟨Z1003,Z2507,(R (R Z5431 u36 36) u100 100),Z1003⟩,⟨Z1384,(R u121 Z2951 121),Z6030,Z1384⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u62 Z1504 62),(R u62 (R u57 Z3129 57) 62),Z6198⟩,⟨(R u76 Z479 76),(R Z1897 u5 5),Z3719,(R Z7610 u52 52)⟩,⟨(R Z779 u12 12),Z2242,(R (R Z5134 u36 36) u100 100),(R Z779 u12 12)⟩,⟨Z1118,(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R Z5591 u36 36) u100 100),Z1118⟩⟩,⟨⟨(R u65 Z64 65),Z1600,Z3352,Z6354⟩,⟨(R u76 Z581 76),Z1974,Z3803,(R u76 Z581 76)⟩,⟨(R u65 Z853 65),(R u111 Z2336 111),(R (R Z5320 u26 26) u90 90),(R u65 Z853 65)⟩,⟨Z1182,(R u126 Z2807 126),(R (R Z5675 u36 36) u100 100),Z1182⟩⟩,⟨⟨Z290,(R u65 Z1694 65),Z3430,(R Z6486 u52 52)⟩,⟨(R Z647 u69 69),Z2030,Z3861,(R Z647 u69 69)⟩,⟨Z952,(R u127 (R u111 Z2441 111) 127),(R (R (R (R Z5354 u26 26) u36 36) u90 90) u100 100),Z952⟩,⟨(R u121 Z1276 121),(R (R Z2928 u119 119) u128 128),Z5962,(R u121 Z1276 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z1763 u114 114),Z3642,Z6639⟩,⟨(R u7 Z710 7),(R u121 Z2115 121),(R (R (R (R Z4940 u26 26) u36 36) u90 90) u100 100),(R u7 Z710 7)⟩,⟨Z1023,(R u121 Z2544 121),(R (R Z5447 u36 36) u100 100),Z1023⟩,⟨(R Z1391 u92 92),(R u121 Z2956 121),Z6050,(R Z1391 u92 92)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u62 Z1516 62),(R u126 Z3204 126),(R Z6226 u52 52)⟩,⟨(R (R Z515 u3 3) u12 12),(R Z1920 u69 69),Z3739,(R Z7801 u52 52)⟩,⟨(R u76 Z796 76),(R u76 Z2272 76),(R (R Z5223 u36 36) u100 100),(R u76 Z796 76)⟩,⟨(R u7 Z1135 7),Z2735,(R (R Z5653 u36 36) u100 100),(R u7 Z1135 7)⟩⟩,⟨⟨(R u65 Z69 65),(R u28 Z1623 28),Z3372,Z6378⟩,⟨(R (R u76 Z593 76) u92 92),(R u7 Z1981 7),Z3823,(R (R u76 Z593 76) u92 92)⟩,⟨(R u50 Z871 50),(R u126 Z2384 126),(R (R (R (R Z5328 u26 26) u36 36) u90 90) u100 100),(R u50 Z871 50)⟩,⟨Z1219,(R Z2821 u114 114),(R (R Z5682 u36 36) u100 100),Z1219⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R u65 Z1701 65),Z3472,(R Z6526 u52 52)⟩,⟨Z653,Z2058,Z3868,Z653⟩,⟨(R Z969 u67 67),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R (R Z5359 u26 26) u36 36) u90 90) u100 100),(R Z969 u67 67)⟩,⟨(R Z1282 u90 90),(R u57 Z2939 57),Z5982,(R Z1282 u90 90)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z1790 u3 3) u36 36),Z3649,Z6658⟩,⟨(R u71 Z733 71),(R (R Z2159 u46 46) u58 58),(R (R Z4995 u36 36) u100 100),(R u71 Z733 71)⟩,⟨Z1064,(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),(R (R Z5509 u36 36) u100 100),Z1064⟩,⟨(R u60 (R u28 Z1412 28) 60),(R (R u121 Z2964 121) u125 125),Z6078,(R u60 (R u28 Z1412 28) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z1586 127),(R u127 (R u111 Z3256 111) 127),Z6262⟩,⟨(R u76 Z522 76),Z1925,Z3762,(R u76 Z522 76)⟩,⟨(R Z808 u72 72),Z2295,(R (R Z5250 u36 36) u100 100),(R Z808 u72 72)⟩,⟨(R u7 Z1148 7),Z2755,(R (R Z5658 u36 36) u100 100),(R u7 Z1148 7)⟩⟩,⟨⟨(R (R Z162 u3 3) u12 12),(R (R (R Z1655 u92 92) u94 94) u128 128),Z3380,(R Z6398 u119 119)⟩,⟨(R (R u76 Z598 76) u92 92),(R u7 Z1993 7),Z3833,(R (R u76 Z598 76) u92 92)⟩,⟨Z891,(R u126 Z2391 126),(R (R Z5342 u26 26) u90 90),Z891⟩,⟨(R Z1229 u72 72),(R Z2850 u63 63),(R (R Z5689 u36 36) u100 100),(R Z1229 u72 72)⟩⟩,⟨⟨(R u7 Z315 7),(R u50 Z1729 50),Z3517,Z6602⟩,⟨Z680,(R (R Z2078 u72 72) u100 100),Z3876,Z680⟩,⟨(R u28 Z984 28),(R u111 Z2487 111),(R (R Z5386 u26 26) u90 90),(R u28 Z984 28)⟩,⟨(R u28 Z1347 28),(R u57 Z2945 57),Z6010,(R u28 Z1347 28)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z1816 u67 67) u100 100),Z3690,(R Z6682 u52 52)⟩,⟨(R u71 Z742 71),Z2187,(R (R Z5075 u26 26) u90 90),(R u71 Z742 71)⟩,⟨(R Z1075 u69 69),Z2630,(R (R Z5524 u36 36) u100 100),(R Z1075 u69 69)⟩,⟨Z1464,(R u60 (R u57 Z3022 57) 60),Z6114,Z1464⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z1495 u94 94) u125 125),(R u121 Z3059 121),Z6178⟩,⟨Z440,Z1885,Z3710,(R (R Z6710 u52 52) u119 119)⟩,⟨(R u111 (R u71 Z751 71) 111),(R u111 Z2222 111),(R (R Z5085 u26 26) u90 90),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1103,(R Z2661 u119 119),(R (R Z5588 u36 36) u100 100),Z1103⟩⟩,⟨⟨(R u1 Z43 1),(R u127 Z1595 127),Z3335,Z6330⟩,⟨(R u76 Z576 76),Z1963,Z3780,(R u76 Z576 76)⟩,⟨(R u65 Z840 65),(R u111 Z2325 111),(R (R Z5317 u26 26) u90 90),(R u65 Z840 65)⟩,⟨(R u71 Z1167 71),(R (R Z2771 u119 119) u125 125),(R (R Z5668 u36 36) u100 100),(R u71 Z1167 71)⟩⟩,⟨⟨(R Z268 u5 5),(R u1 Z1672 1),Z3424,(R Z6446 u119 119)⟩,⟨Z631,(R u71 Z2016 71),Z3858,Z631⟩,⟨(R Z941 u3 3),(R u127 (R u111 Z2435 111) 127),(R (R Z5349 u26 26) u90 90),(R Z941 u3 3)⟩,⟨(R u57 Z1253 57),Z2923,Z5939,(R u57 Z1253 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z1760 u100 100),Z3613,(R Z6622 u52 52)⟩,⟨(R Z704 u94 94),(R u57 Z2089 57),(R (R Z4925 u36 36) u100 100),(R Z704 u94 94)⟩,⟨Z1009,(R u57 (R u50 Z2509 50) 57),(R (R Z5444 u36 36) u100 100),Z1009⟩,⟨(R Z1388 u92 92),(R u121 Z2952 121),Z6038,(R Z1388 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u62 Z1509 62),(R u62 (R u57 Z3130 57) 62),Z6202⟩,⟨(R u76 Z481 76),Z1903,Z3733,(R Z7665 u52 52)⟩,⟨(R Z780 u12 12),(R u60 Z2245 60),(R (R Z5193 u26 26) u90 90),(R Z780 u12 12)⟩,⟨(R Z1124 u94 94),(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R Z5593 u36 36) u100 100),(R Z1124 u94 94)⟩⟩,⟨⟨(R u65 Z65 65),Z1606,Z3353,Z6358⟩,⟨(R u76 Z585 76),Z1975,Z3805,(R u76 Z585 76)⟩,⟨(R u65 Z854 65),(R Z2346 u125 125),(R (R Z5323 u26 26) u90 90),(R u65 Z854 65)⟩,⟨Z1197,(R u126 Z2812 126),(R (R Z5676 u36 36) u100 100),Z1197⟩⟩,⟨⟨Z292,(R u65 Z1695 65),Z3441,(R Z6490 u119 119)⟩,⟨(R Z650 u69 69),Z2044,Z3862,(R Z650 u69 69)⟩,⟨Z958,(R u127 (R u111 Z2444 111) 127),(R (R (R (R Z5355 u26 26) u36 36) u90 90) u100 100),Z958⟩,⟨(R u121 Z1277 121),(R (R Z2929 u119 119) u128 128),Z5966,(R u121 Z1277 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z1764 u100 100) u114 114),Z3644,(R Z6646 u52 52)⟩,⟨(R u7 Z713 7),(R u121 Z2117 121),(R (R Z4943 u26 26) u90 90),(R u7 Z713 7)⟩,⟨Z1032,(R u121 Z2548 121),(R (R Z5449 u36 36) u100 100),Z1032⟩,⟨(R Z1392 u92 92),(R u121 Z2957 121),Z6054,(R Z1392 u92 92)⟩⟩⟩,⟨⟨⟨Z35,(R u62 Z1520 62),(R u126 Z3205 126),(R Z6230 u119 119)⟩,⟨(R (R Z517 u3 3) u12 12),(R Z1921 u69 69),Z3756,(R Z7806 u52 52)⟩,⟨(R u76 Z797 76),(R u76 Z2275 76),(R (R Z5235 u36 36) u100 100),(R u76 Z797 76)⟩,⟨(R u7 Z1141 7),(R Z2740 u54 54),(R (R Z5654 u36 36) u100 100),(R u7 Z1141 7)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1630 u64 64),Z3373,Z6382⟩,⟨(R (R u76 Z595 76) u92 92),(R u7 Z1984 7),Z3824,(R (R u76 Z595 76) u92 92)⟩,⟨(R u50 Z877 50),(R u126 Z2386 126),(R (R Z5331 u26 26) u90 90),(R u50 Z877 50)⟩,⟨Z1221,Z2826,(R (R Z5683 u36 36) u100 100),Z1221⟩⟩,⟨⟨(R u7 Z304 7),(R u65 Z1703 65),Z3488,Z6586⟩,⟨Z654,Z2059,Z3873,Z654⟩,⟨Z970,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R (R Z5360 u26 26) u36 36) u90 90) u100 100),Z970⟩,⟨Z1341,(R u57 Z2940 57),Z5998,Z1341⟩⟩,⟨⟨(R u1 Z398 1),Z1805,Z3651,Z6659⟩,⟨(R u71 Z736 71),Z2183,(R (R Z4997 u36 36) u100 100),(R u71 Z736 71)⟩,⟨Z1067,(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58),(R (R Z5521 u36 36) u100 100),Z1067⟩,⟨Z1447,(R u126 (R u121 Z2997 121) 126),Z6082,Z1447⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z1588 127),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),Z6294⟩,⟨(R u76 Z525 76),Z1928,Z3763,(R u76 Z525 76)⟩,⟨Z811,(R (R Z2316 u46 46) u47 47),(R (R Z5253 u36 36) u100 100),Z811⟩,⟨(R u7 Z1149 7),(R (R Z2766 u119 119) u125 125),(R (R Z5663 u36 36) u100 100),(R u7 Z1149 7)⟩⟩,⟨⟨(R (R (R Z163 u3 3) u12 12) u36 36),(R (R Z1656 u94 94) u128 128),Z3382,Z6414⟩,⟨Z599,(R u7 Z1996 7),Z3835,Z599⟩,⟨Z902,(R u126 Z2393 126),(R (R Z5343 u26 26) u90 90),Z902⟩,⟨(R Z1231 u72 72),(R Z2851 u63 63),(R (R Z5690 u36 36) u100 100),(R Z1231 u72 72)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u50 Z1732 50),Z3519,Z6606⟩,⟨Z683,(R (R Z2079 u72 72) u100 100),Z3877,Z683⟩,⟨Z997,(R u111 Z2489 111),(R (R Z5387 u26 26) u90 90),Z997⟩,⟨(R u28 Z1349 28),(R u57 Z2947 57),Z6014,(R u28 Z1349 28)⟩⟩,⟨⟨(R u65 Z424 65),Z1871,Z3691,(R Z6694 u52 52)⟩,⟨(R u71 Z745 71),Z2188,(R (R (R (R Z5076 u26 26) u36 36) u90 90) u100 100),(R u71 Z745 71)⟩,⟨Z1076,Z2632,(R (R Z5525 u36 36) u100 100),Z1076⟩,⟨Z1469,(R u57 Z3033 57),Z6138,Z1469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1496 u94 94) u125 125),(R u121 Z3060 121),Z6182⟩,⟨(R u76 Z467 76),Z1888,Z3713,(R Z7288 u52 52)⟩,⟨Z758,(R u111 Z2226 111),(R (R Z5128 u36 36) u100 100),Z758⟩,⟨Z1105,(R Z2665 u119 119),(R (R Z5589 u36 36) u100 100),Z1105⟩⟩,⟨⟨(R u65 Z62 65),(R u127 Z1597 127),Z3341,Z6334⟩,⟨(R u76 Z577 76),Z1969,Z3782,(R u76 Z577 76)⟩,⟨(R u65 Z849 65),(R u111 Z2332 111),(R (R Z5318 u26 26) u90 90),(R u65 Z849 65)⟩,⟨(R u71 Z1169 71),(R u126 Z2800 126),(R (R Z5672 u36 36) u100 100),(R u71 Z1169 71)⟩⟩,⟨⟨(R Z269 u5 5),(R u65 Z1689 65),Z3425,Z6462⟩,⟨Z635,(R u111 (R u71 Z2018 71) 111),Z3859,Z635⟩,⟨(R Z942 u3 3),(R u127 (R u111 Z2437 111) 127),(R (R (R (R Z5352 u26 26) u36 36) u90 90) u100 100),(R Z942 u3 3)⟩,⟨(R u57 Z1254 57),(R (R Z2925 u119 119) u128 128),Z5954,(R u57 Z1254 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1761 u100 100) u114 114),Z3615,(R Z6626 u119 119)⟩,⟨Z705,(R u57 Z2095 57),(R (R Z4938 u26 26) u90 90),Z705⟩,⟨Z1015,(R u57 (R u50 Z2512 50) 57),(R (R Z5445 u36 36) u100 100),Z1015⟩,⟨(R Z1389 u92 92),(R u121 Z2953 121),Z6042,(R Z1389 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u62 Z1510 62),(R u62 (R u57 Z3131 57) 62),Z6206⟩,⟨(R Z491 u90 90),Z1914,Z3735,(R Z7774 u52 52)⟩,⟨(R u76 Z785 76),(R u60 Z2248 60),(R (R Z5195 u26 26) u90 90),(R u76 Z785 76)⟩,⟨(R Z1126 u94 94),(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R Z5594 u36 36) u100 100),(R Z1126 u94 94)⟩⟩,⟨⟨(R u65 Z66 65),(R u28 Z1611 28),Z3355,Z6370⟩,⟨(R u76 Z587 76),Z1976,Z3806,(R u76 Z587 76)⟩,⟨(R u65 Z856 65),(R u126 Z2380 126),(R (R Z5324 u26 26) u90 90),(R u65 Z856 65)⟩,⟨Z1212,(R u126 Z2813 126),(R (R Z5677 u36 36) u100 100),Z1212⟩⟩,⟨⟨Z293,(R u65 Z1698 65),Z3443,Z6498⟩,⟨(R Z651 u69 69),Z2050,Z3863,(R Z651 u69 69)⟩,⟨(R Z964 u67 67),(R u111 Z2449 111),(R (R (R (R Z5356 u26 26) u36 36) u90 90) u100 100),(R Z964 u67 67)⟩,⟨(R u121 Z1279 121),(R Z2930 u128 128),Z5970,(R u121 Z1279 121)⟩⟩,⟨⟨Z387,(R (R Z1787 u3 3) u36 36),Z3645,(R Z6650 u119 119)⟩,⟨(R u7 Z716 7),(R u121 Z2119 121),(R (R Z4979 u36 36) u100 100),(R u7 Z716 7)⟩,⟨(R Z1046 u5 5),(R u121 Z2550 121),(R (R Z5450 u36 36) u100 100),(R Z1046 u5 5)⟩,⟨(R u60 (R u28 Z1401 28) 60),(R u121 Z2961 121),Z6070,(R u60 (R u28 Z1401 28) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1553,(R u126 Z3207 126),Z6234⟩,⟨(R (R Z518 u3 3) u12 12),(R Z1923 u69 69),Z3759,(R Z7810 u52 52)⟩,⟨Z800,(R u76 Z2281 76),(R (R Z5247 u36 36) u100 100),Z800⟩,⟨(R u7 Z1145 7),(R Z2741 u54 54),(R (R Z5655 u36 36) u100 100),(R u7 Z1145 7)⟩⟩,⟨⟨(R u65 Z71 65),Z1640,Z3375,Z6386⟩,⟨(R (R u76 Z596 76) u92 92),(R u7 Z1987 7),Z3829,(R (R u76 Z596 76) u92 92)⟩,⟨(R u50 Z883 50),(R u126 Z2388 126),(R (R (R (R Z5340 u26 26) u36 36) u90 90) u100 100),(R u50 Z883 50)⟩,⟨Z1223,Z2829,(R (R Z5684 u36 36) u100 100),Z1223⟩⟩,⟨⟨(R u7 Z306 7),Z1712,Z3498,(R Z6594 u52 52)⟩,⟨Z663,Z2064,Z3874,Z663⟩,⟨Z973,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z5373 u26 26) u90 90),Z973⟩,⟨(R u28 Z1344 28),(R u57 Z2941 57),Z6002,(R u28 Z1344 28)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z1813 u67 67) u100 100),Z3663,(R Z6666 u52 52)⟩,⟨(R u71 Z739 71),Z2185,(R (R Z4999 u36 36) u100 100),(R u71 Z739 71)⟩,⟨(R Z1070 u69 69),(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58),(R (R Z5522 u36 36) u100 100),(R Z1070 u69 69)⟩,⟨Z1453,(R u60 (R u57 Z3020 57) 60),(R Z6094 u52 52),Z1453⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z1589 127),Z3319,Z6306⟩,⟨(R u76 Z526 76),Z1931,Z3775,(R u76 Z526 76)⟩,⟨(R u1 Z814 1),(R (R Z2318 u46 46) u47 47),(R (R Z5254 u36 36) u100 100),(R u1 Z814 1)⟩,⟨(R u71 Z1158 71),(R (R Z2767 u119 119) u125 125),(R (R Z5664 u36 36) u100 100),(R u71 Z1158 71)⟩⟩,⟨⟨(R (R (R Z165 u3 3) u12 12) u36 36),(R (R (R Z1658 u92 92) u94 94) u128 128),Z3384,Z6434⟩,⟨Z609,(R u71 Z2007 71),Z3837,Z609⟩,⟨(R (R Z914 u90 90) u114 114),(R u126 Z2394 126),(R (R Z5344 u26 26) u90 90),(R (R Z914 u90 90) u114 114)⟩,⟨(R Z1233 u72 72),Z2878,(R (R Z5698 u36 36) u100 100),(R Z1233 u72 72)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72),Z1743,Z3531,Z6610⟩,⟨(R Z701 u94 94),(R (R Z2082 u72 72) u100 100),Z3878,(R Z701 u94 94)⟩,⟨Z1000,Z2498,(R (R Z5393 u26 26) u90 90),Z1000⟩,⟨Z1358,(R (R u57 Z2948 57) u58 58),(R Z6022 u52 52),Z1358⟩⟩,⟨⟨(R u65 Z430 65),Z1873,Z3696,(R Z6695 u52 52)⟩,⟨(R u111 (R u71 Z746 71) 111),Z2189,(R (R Z5078 u26 26) u90 90),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1081,(R Z2635 u52 52),(R (R Z5527 u36 36) u100 100),Z1081⟩,⟨Z1470,(R u127 (R u121 Z3055 121) 127),Z6150,Z1470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1498 u94 94) u125 125),(R (R u60 (R (R Z3092 u52 52) u58 58) 60) u64 64),Z6190⟩,⟨(R u76 Z470 76),(R Z1894 u5 5),Z3716,(R Z7375 u52 52)⟩,⟨Z774,Z2239,(R (R Z5130 u36 36) u100 100),Z774⟩,⟨Z1114,Z2699,(R (R Z5590 u36 36) u100 100),Z1114⟩⟩,⟨⟨(R u65 Z63 65),(R u127 Z1598 127),Z3351,(R Z6342 u52 52)⟩,⟨(R u76 Z579 76),Z1971,Z3789,(R u76 Z579 76)⟩,⟨(R u65 Z851 65),(R u111 Z2334 111),(R (R Z5319 u26 26) u90 90),(R u65 Z851 65)⟩,⟨(R u71 Z1172 71),(R u126 Z2806 126),(R (R Z5673 u36 36) u100 100),(R u71 Z1172 71)⟩⟩,⟨⟨(R Z270 u5 5),(R u65 Z1692 65),Z3427,Z6474⟩,⟨Z641,(R u111 (R u71 Z2021 71) 111),Z3860,Z641⟩,⟨(R Z943 u3 3),(R u127 (R u111 Z2439 111) 127),(R (R (R (R Z5353 u26 26) u36 36) u90 90) u100 100),(R Z943 u3 3)⟩,⟨(R u121 Z1274 121),(R (R Z2926 u119 119) u128 128),Z5958,(R u121 Z1274 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1762 u100 100) u114 114),Z3620,Z6638⟩,⟨(R u7 Z707 7),(R u121 Z2112 121),(R (R Z4939 u26 26) u90 90),(R u7 Z707 7)⟩,⟨(R Z1022 u92 92),(R u57 Z2518 57),(R (R Z5446 u36 36) u100 100),(R Z1022 u92 92)⟩,⟨(R Z1390 u92 92),(R u121 Z2955 121),Z6046,(R Z1390 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u62 Z1515 62),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u58 58) 62) u64 64),Z6214⟩,⟨(R (R Z514 u3 3) u12 12),(R Z1919 u69 69),Z3737,(R Z7792 u52 52)⟩,⟨Z787,(R u60 Z2254 60),(R (R (R (R Z5196 u26 26) u36 36) u90 90) u100 100),Z787⟩,⟨(R Z1127 u94 94),Z2719,Z5628,(R Z1127 u94 94)⟩⟩,⟨⟨(R u65 Z68 65),(R u28 Z1612 28),Z3359,Z6374⟩,⟨(R u76 Z590 76),Z1977,Z3818,(R u76 Z590 76)⟩,⟨Z864,(R u126 Z2382 126),(R (R Z5327 u26 26) u90 90),Z864⟩,⟨Z1217,(R u126 Z2818 126),(R (R Z5680 u36 36) u100 100),Z1217⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R u65 Z1700 65),Z3458,Z6518⟩,⟨Z652,(R Z2053 u36 36),Z3866,Z652⟩,⟨(R Z966 u67 67),Z2472,(R (R (R (R Z5358 u26 26) u36 36) u90 90) u100 100),(R Z966 u67 67)⟩,⟨(R u121 Z1280 121),(R u57 Z2938 57),Z5974,(R u121 Z1280 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z1788 u3 3) u36 36),Z3647,Z6654⟩,⟨(R u7 Z722 7),(R (R Z2157 u46 46) u58 58),(R (R Z4994 u36 36) u100 100),(R u7 Z722 7)⟩,⟨Z1054,(R u121 Z2551 121),Z5468,Z1054⟩,⟨(R u60 (R u28 Z1403 28) 60),(R u121 Z2963 121),Z6074,(R u60 (R u28 Z1403 28) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z1583 127),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6238⟩,⟨(R u76 Z520 76),Z1924,Z3760,(R (R Z7817 u52 52) u119 119)⟩,⟨(R u76 Z803 76),(R (R Z2289 u100 100) u124 124),(R (R Z5248 u36 36) u100 100),(R u76 Z803 76)⟩,⟨(R u7 Z1146 7),(R Z2744 u54 54),(R (R Z5656 u36 36) u100 100),(R u7 Z1146 7)⟩⟩,⟨⟨Z141,(R (R (R Z1654 u92 92) u94 94) u128 128),Z3376,(R Z6394 u52 52)⟩,⟨(R (R u76 Z597 76) u92 92),(R u7 Z1990 7),Z3830,(R (R u76 Z597 76) u92 92)⟩,⟨(R Z885 u26 26),(R u126 Z2390 126),(R (R Z5341 u26 26) u90 90),(R Z885 u26 26)⟩,⟨Z1226,(R Z2849 u63 63),(R (R Z5688 u36 36) u100 100),Z1226⟩⟩,⟨⟨(R u7 Z314 7),(R u50 Z1720 50),Z3505,(R Z6598 u119 119)⟩,⟨(R Z675 u46 46),Z2070,Z3875,(R Z675 u46 46)⟩,⟨(R u28 Z978 28),(R (R Z2480 u46 46) u64 64),(R (R Z5382 u26 26) u90 90),(R u28 Z978 28)⟩,⟨(R u28 Z1346 28),(R u57 Z2942 57),Z6006,(R u28 Z1346 28)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z1814 u67 67) u100 100),Z3689,Z6674⟩,⟨(R u111 (R u71 Z740 71) 111),Z2186,(R (R Z5073 u26 26) u90 90),(R u111 (R u71 Z740 71) 111)⟩,⟨(R Z1072 u69 69),Z2613,(R (R Z5523 u36 36) u100 100),(R Z1072 u69 69)⟩,⟨Z1455,(R u60 (R u57 Z3021 57) 60),(R Z6098 u119 119),Z1455⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z1592 127),Z3325,Z6314⟩,⟨(R u76 Z529 76),Z1937,Z3776,(R u76 Z529 76)⟩,⟨(R u1 Z817 1),(R Z2320 u46 46),(R (R Z5314 u26 26) u90 90),(R u1 Z817 1)⟩,⟨(R u71 Z1161 71),(R (R Z2769 u119 119) u125 125),(R (R Z5665 u36 36) u100 100),(R u71 Z1161 71)⟩⟩,⟨⟨(R (R (R Z166 u3 3) u12 12) u36 36),(R u1 Z1663 1),Z3386,Z6435⟩,⟨(R Z620 u5 5),(R u71 Z2010 71),Z3839,(R Z620 u5 5)⟩,⟨(R Z938 u3 3),(R u127 (R u111 Z2430 111) 127),(R (R Z5345 u26 26) u90 90),(R Z938 u3 3)⟩,⟨Z1235,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z5699 u36 36) u100 100),Z1235⟩⟩,⟨⟨(R u7 Z335 7),Z1756,Z3589,Z6614⟩,⟨(R Z702 u94 94),Z2083,Z3879,(R Z702 u94 94)⟩,⟨Z1002,(R Z2506 u128 128),(R (R Z5419 u36 36) u100 100),Z1002⟩,⟨Z1378,(R u121 Z2949 121),(R Z6026 u119 119),Z1378⟩⟩,⟨⟨(R u65 Z431 65),Z1876,Z3707,(R Z6698 u119 119)⟩,⟨(R u71 Z748 71),Z2198,(R (R Z5079 u26 26) u90 90),(R u71 Z748 71)⟩,⟨Z1087,Z2649,(R (R Z5528 u36 36) u100 100),Z1087⟩,⟨Z1487,(R u127 (R u121 Z3056 121) 127),(R Z6162 u52 52),Z1487⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12029 ok12029)
