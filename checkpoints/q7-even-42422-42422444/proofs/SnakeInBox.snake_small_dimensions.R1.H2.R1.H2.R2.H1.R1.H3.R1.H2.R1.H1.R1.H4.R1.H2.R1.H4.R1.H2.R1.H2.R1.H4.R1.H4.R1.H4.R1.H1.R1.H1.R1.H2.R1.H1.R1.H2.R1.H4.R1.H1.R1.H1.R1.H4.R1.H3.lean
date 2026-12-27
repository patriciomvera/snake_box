import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s23814 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125355869110316) (lf 57349) (lf 57349)) (node (lf 11611234467) (lf 954868679756480570) (lf 11611234467) (lf 11611234467)) (node (lf 117112149942421) (lf 972881979022901310) (lf 117112149942421) (lf 117112149942421)) (lf 3227913)) (node (node (lf 80999653353768227677749252) (lf 126459138850916) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11437512784544503480342) (lf 9150539933640156676168) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 6241869853) (lf 3375425)) (node (node (lf 1243039678521843716) (lf 8486466129995403804700) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 1597507) (lf 747672310303211528) (lf 1597507) (lf 1597507)) (lf 1876069) (lf 3424633)) (node (node (lf 10805829783) (lf 8486367059599694495788) (lf 10805829783) (lf 10805829783)) (node (lf 13490495625) (lf 765696604417376282) (lf 13490495625) (lf 13490495625)) (lf 2023651) (lf 1008906378532012043))) (node (node (node (lf 1204363) (lf 14362001466) (lf 1204363) (lf 1204363)) (node (lf 4228259887) (lf 1035940071326974010) (lf 4228259887) (lf 4228259887)) (lf 14967054551) (lf 3178773)) (node (node (lf 1187979) (lf 7895981168451274506268) (lf 1187979) (lf 1187979)) (node (lf 136352328261814) (lf 1008918473160212556) (lf 136352328261814) (lf 136352328261814)) (lf 6510338139) (lf 3457357)) (node (node (lf 100066162565266) (lf 954863182198259752) (lf 100066162565266) (lf 100066162565266)) (node (lf 55531042086981) (lf 6124985642184786214924) (lf 55531042086981) (lf 55531042086981)) (lf 1958119) (lf 3408255)) (node (node (lf 10625756950164884652048) (lf 1035922479141044268) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 59928551661581) (lf 909828290536620064) (lf 59928551661581) (lf 59928551661581)) (lf 974903) (lf 1008911876090232843))) (node (node (node (lf 13221568645) (lf 116561655005256) (lf 13221568645) (lf 13221568645)) (node (lf 16040452263) (lf 8265042170506912530496) (lf 16040452263) (lf 16040452263)) (lf 53332287332425) (lf 3391773)) (node (node (lf 2214731785) (lf 864776894657544220) (lf 2214731785) (lf 2214731785)) (node (lf 35738356211759) (lf 8486511196778003169364) (lf 35738356211759) (lf 35738356211759)) (lf 53332690051161) (lf 3359067)) (node (node (lf 18143888236557) (lf 112156226453544) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840311429) (lf 7010528436916257636364) (lf 125907840311429) (lf 125907840311429)) (lf 2040009) (lf 1138778)) (node (node (lf 1368227) (lf 7822284278442500816950) (lf 1368227) (lf 1368227)) (node (lf 7449731147) (lf 7231979452087373643814) (lf 7449731147) (lf 7449731147)) (lf 17249018103) (lf 94568469331996))) (node (node (node (lf 109960827576452) (lf 123159530176596) (lf 109960827576452) (lf 109960827576452)) (node (lf 3959840787) (lf 1008911876090445888) (lf 3959840787) (lf 3959840787)) (lf 9150593986187843240136) (lf 3457325)) (node (node (lf 1812127763) (lf 7527172387765978988572) (lf 1812127763) (lf 1812127763)) (node (lf 35738356162593) (lf 9150621013826612281444) (lf 35738356162593) (lf 35738356162593)) (lf 1153045214564942040) (lf 3424613)) (node (node (lf 990879889489084564) (lf 819749696221659180) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 126458200178888) (lf 972858889278717972) (lf 126458200178888) (lf 126458200178888)) (lf 1958119) (lf 819749693805658123)) (node (node (lf 56628540137507) (lf 8265060179407863906358) (lf 56628540137507) (lf 56628540137507)) (node (lf 5839167571) (lf 882809992917844030) (lf 5839167571) (lf 5839167571)) (lf 17249018081) (lf 13422362664)))) (node (node (node (node (lf 548869) (lf 109963377180726) (lf 548869) (lf 548869)) (node (lf 11068532865974057410602) (lf 1035933474257109050) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 121510330671253) (lf 3178765)) (node (node (lf 95118293049477) (lf 85765799608348) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015642742935) (lf 1026930672914874440) (lf 105015642742935) (lf 105015642742935)) (lf 6241820749) (lf 3547567)) (node (node (lf 10537312389) (lf 1116978477548650524) (lf 10537312389) (lf 10537312389)) (node (lf 14161584323) (lf 7969786148149640167432) (lf 14161584323) (lf 14161584323)) (lf 1603345245797105732) (lf 3539321)) (node (node (lf 12819095707) (lf 7822338316140471222316) (lf 12819095707) (lf 12819095707)) (node (lf 12175202411205714526218) (lf 999900282681540634) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1859763) (lf 116557561364538))) (node (node (node (lf 1597587) (lf 15435874362) (lf 1597587) (lf 1597587)) (node (lf 7449468971) (lf 1026937269984591930) (lf 7449468971) (lf 7449468971)) (lf 14967038163) (lf 3326229)) (node (node (lf 1302667) (lf 8486276978811053899804) (lf 1302667) (lf 1302667)) (node (lf 11584834534455804051482) (lf 8486511192379956658252) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 6376087639) (lf 3260753)) (node (node (lf 963870386419851410) (lf 123151745237032) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 112713432342723) (lf 6272586616372495335436) (lf 112713432342723) (lf 112713432342723)) (lf 131407143526567) (lf 327687)) (node (node (lf 123708011454623) (lf 9150611975841031946284) (lf 123708011454623) (lf 123708011454623)) (node (lf 112713566560397) (lf 882793493264105504) (lf 112713566560397) (lf 112713566560397)) (lf 16712130791) (lf 112156226453511))) (node (node (node (lf 1220741) (lf 125357748158536) (lf 1220741) (lf 1220741)) (node (lf 35737416622121) (lf 7896125303430559924288) (lf 35737416622121) (lf 35737416622121)) (lf 12691792317210438565960) (lf 3277089)) (node (node (lf 5436088337) (lf 85767947239452) (lf 5436088337) (lf 5436088337)) (node (lf 34638576148527) (lf 9150621005030519259220) (lf 34638576148527) (lf 34638576148527)) (lf 53332689952801) (lf 3490139)) (node (node (lf 51129505521677) (lf 1008922871206674472) (lf 51129505521677) (lf 51129505521677)) (node (lf 8412670170696942895236) (lf 101164465651724) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15235375275) (lf 15436177510)) (node (node (lf 11476983971) (lf 8412580088802280210486) (lf 11476983971) (lf 11476983971)) (node (lf 16040714443) (lf 7969903258232626429990) (lf 16040714443) (lf 16040714443)) (lf 16711884985) (lf 112160655638556))) (node (node (node (lf 109960827576452) (lf 14362034262) (lf 109960827576452) (lf 109960827576452)) (node (lf 12282388643) (lf 8486511185782886891584) (lf 12282388643) (lf 12282388643)) (lf 1117015867454570696) (lf 3309873)) (node (node (lf 12013707411) (lf 8412616103305648078876) (lf 12013707411) (lf 12013707411)) (node (lf 106115691389105) (lf 7969660047360073564168) (lf 106115691389105) (lf 106115691389105)) (lf 1153045214564909216) (lf 3359079)) (node (node (lf 1302559) (lf 918828887084318764) (lf 1302559) (lf 1302559)) (node (lf 44535120437257) (lf 101165136740374) (lf 44535120437257) (lf 44535120437257)) (lf 2105583) (lf 918828891312324652)) (node (node (lf 126455515504802) (lf 8265096208204882935862) (lf 126455515504802) (lf 126455515504802)) (node (lf 14430150867) (lf 909834889216999492) (lf 14430150867) (lf 14430150867)) (lf 17248821441) (lf 737320)))) (node (node (node (node (lf 286731) (lf 123157516910646) (lf 286731) (lf 286731)) (node (lf 11879686315) (lf 109957203165242) (lf 11879686315) (lf 11879686315)) (lf 990909030104334484) (lf 3293453)) (node (node (lf 6346382602072256233604) (lf 1008892084880736284) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9076653869361651925142) (lf 7896161338824648720460) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15101305037) (lf 3342661)) (node (node (lf 954848892909928580) (lf 8486529180390187106332) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1859779) (lf 7231979435594699227144) (lf 1859779) (lf 1859779)) (lf 15369789637) (lf 3391869)) (node (node (lf 14966841503) (lf 9150503889449974857772) (lf 14966841503) (lf 14966841503)) (node (lf 1679437) (lf 972862187813601306) (lf 1679437) (lf 1679437)) (lf 958565) (lf 123151745237003))) (node (node (node (lf 1409359877) (lf 116561118134336) (lf 1409359877) (lf 1409359877)) (node (lf 11879702699) (lf 125351037190202) (lf 11879702699) (lf 11879702699)) (lf 9076798002144061571222) (lf 3277079)) (node (node (lf 1695903) (lf 7379517370382741323804) (lf 1695903) (lf 1695903)) (node (lf 4094124077) (lf 963886874530332756) (lf 4094124077) (lf 4094124077)) (lf 123710025162959) (lf 3391829)) (node (node (lf 85232590831888008332066826) (lf 1026926274868150312) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125908377182403) (lf 693631313797922828) (lf 125908377182403) (lf 125908377182403)) (lf 16577781927) (lf 475147)) (node (node (lf 864779649745649808) (lf 954863182198292534) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 120960038027404) (lf 828759099599880230) (lf 120960038027404) (lf 120960038027404)) (lf 16577781943) (lf 1026932874555457612))) (node (node (node (lf 188423) (lf 117661435084876) (lf 188423) (lf 188423)) (node (lf 11215908654132681342992) (lf 8486421113790339317824) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 136903762043093) (lf 3309863)) (node (node (lf 11879456909) (lf 7379562406379015110684) (lf 11879456909) (lf 11879456909)) (node (lf 864796144030826654) (lf 8412724221582542372950) (lf 864796144030826654) (lf 864796144030826654)) (lf 12986944728738600517664) (lf 3342687)) (node (node (lf 121506840682651) (lf 125351037190184) (lf 121506840682651) (lf 121506840682651)) (node (lf 14430101705) (lf 6125012668180596998164) (lf 14430101705) (lf 14430101705)) (lf 15168258218) (lf 85765799510027)) (node (node (lf 15235113123) (lf 7822320307239519846454) (lf 15235113123) (lf 15235113123)) (node (lf 53331750412361) (lf 8191210146121038413866) (lf 53331750412361) (lf 53331750412361)) (lf 1711431637323710524) (lf 123155772080156))) (node (node (node (lf 352267) (lf 136353804124246) (lf 352267) (lf 352267)) (node (lf 1466517) (lf 918844281186779208) (lf 1466517) (lf 1466517)) (lf 12765570287955625000986) (lf 3424567)) (node (node (lf 14161207443) (lf 8486421093999130017820) (lf 14161207443) (lf 14161207443)) (node (lf 106115288670369) (lf 5903651732698609958920) (lf 106115288670369) (lf 106115288670369)) (lf 15504023779) (lf 3285391)) (node (node (lf 6375612447) (lf 1026915279751823404) (lf 6375612447) (lf 6375612447)) (node (lf 14564270277) (lf 972859988790345750) (lf 14564270277) (lf 14564270277)) (lf 974965) (lf 1026915282369413164)) (node (node (lf 162730942472230) (lf 8412679167994082541622) (lf 162730942472230) (lf 162730942472230)) (node (lf 14430134419) (lf 1071967774337515594) (lf 14430134419) (lf 14430134419)) (lf 3227907) (lf 16643981352)))) (node (node (node (node (lf 1138821) (lf 12885426234) (lf 1138821) (lf 1138821)) (node (lf 96768634470540) (lf 954875276826345530) (lf 96768634470540) (lf 96768634470540)) (lf 12618104422856315822162) (lf 3244303)) (node (node (lf 253963) (lf 7084324429206577840156) (lf 253963) (lf 253963)) (node (lf 12953526455) (lf 8486457149184428113996) (lf 12953526455) (lf 12953526455)) (lf 14832738461) (lf 3195211)) (node (node (lf 10256777044239291965446) (lf 954857684640038952) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 42336097181763) (lf 7969903241739952013320) (lf 42336097181763) (lf 42336097181763)) (lf 1612353544697692198) (lf 3506557)) (node (node (lf 35736342732817) (lf 963864884297777196) (lf 35736342732817) (lf 35736342732817)) (node (lf 42336231399437) (lf 7010528447911373914144) (lf 42336231399437) (lf 42336231399437)) (lf 8121147479) (lf 918839886428602432))) (node (node (node (lf 4630683653) (lf 125357211287616) (lf 4630683653) (lf 4630683653)) (node (lf 11745452199) (lf 1035953265466703930) (lf 11745452199) (lf 11745452199)) (lf 66526426882133) (lf 3195163)) (node (node (lf 1140957193) (lf 8264961085922410414108) (lf 1140957193) (lf 1140957193)) (node (lf 4094009373) (lf 1026937269984641108) (lf 4094009373) (lf 4094009373)) (lf 123160269340830) (lf 3359063)) (node (node (lf 85772310036618) (lf 1008916274136809512) (lf 85772310036618) (lf 85772310036618)) (node (lf 125908377215173) (lf 7010483400919983849484) (lf 125908377215173) (lf 125908377215173)) (lf 16711999689) (lf 13422362631)) (node (node (lf 1008911880453079184) (lf 1035927976698921014) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5436465227) (lf 101166210482214) (lf 5436465227) (lf 5436465227)) (lf 1693419988264583256) (lf 1026943867054456839))) (node (node (node (lf 9740205138888510980100) (lf 126457528238156) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12953460881) (lf 8412670166292385923136) (lf 12953460881) (lf 12953460881)) (lf 123709622493385) (lf 3244331)) (node (node (lf 792721505079361672) (lf 8265006121918684200988) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 864796144030826654) (lf 1035951066443415642) (lf 864796144030826654) (lf 864796144030826654)) (lf 123710025179297) (lf 3490145)) (node (node (lf 121506840682645) (lf 7379517379178834346028) (lf 121506840682645) (lf 121506840682645)) (node (lf 15503909071) (lf 7010483405318030360596) (lf 15503909071) (lf 15503909071)) (lf 1957999) (lf 85767946993675)) (node (node (lf 1876141) (lf 9150485880549023481910) (lf 1876141) (lf 1876141)) (node (lf 12396644407632502292496) (lf 882802289357127728) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 210014640652382) (lf 11543085096))) (node (node (node (lf 1400971) (lf 16643981402) (lf 1400971) (lf 1400971)) (node (lf 34638307581975) (lf 7896161336625625464904) (lf 34638307581975) (lf 34638307581975)) (lf 1810525) (lf 3440955)) (node (node (lf 1220629) (lf 8412670146501176623132) (lf 1220629) (lf 1220629)) (node (lf 1153027620231119024) (lf 720650712538939400) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 15504007363) (lf 3391859)) (node (node (lf 4228112407) (lf 7896071249239915102252) (lf 4228112407) (lf 4228112407)) (node (lf 14564270217) (lf 6272640667264605274138) (lf 14564270217) (lf 14564270217)) (lf 811091) (lf 918834384642424839)) (node (node (lf 90067113590792198824411146) (lf 8486511180285328752694) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 102762974726248130400632900) (lf 1071975470918910040) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3547567) (lf 116559775957036))))) (node (node (node (node (node (lf 90117) (lf 136350985551916) (lf 90117) (lf 90117)) (node (lf 783720904639398026) (lf 105559156588602) (lf 783720904639398026) (lf 783720904639398026)) (lf 121510599237829) (lf 3260681)) (node (node (lf 81000833945388945089052676) (lf 136354743648356) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015777091751) (lf 8265105225299742343240) (lf 105015777091751) (lf 105015777091751)) (lf 6510321749) (lf 3408193)) (node (node (lf 10537312403) (lf 1008892084881145884) (lf 10537312403) (lf 10537312403)) (node (lf 5033730115) (lf 7969741112153366380552) (lf 5033730115) (lf 5033730115)) (lf 59930162520133) (lf 3449251)) (node (node (lf 12819112095) (lf 9150449846254446313516) (lf 12819112095) (lf 12819112095)) (node (lf 14564270217) (lf 8191120065332397817882) (lf 14564270217) (lf 14564270217)) (lf 2023635) (lf 1026920777309929483))) (node (node (node (lf 1335435) (lf 737338) (lf 1335435) (lf 1335435)) (node (lf 7449485359) (lf 963886874261880890) (lf 7449485359) (lf 7449485359)) (lf 16577667287) (lf 3195157)) (node (node (lf 1302673) (lf 774704903854850076) (lf 1302673) (lf 1302673)) (node (lf 34638710399003) (lf 1026932871938129996) (lf 34638710399003) (lf 34638710399003)) (lf 6510338135) (lf 3178833)) (node (node (lf 117658348609682) (lf 1008906378532012072) (lf 117658348609682) (lf 117658348609682)) (node (lf 97926090784102505085681668) (lf 7010429357724455305228) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 2023655) (lf 3441023)) (node (node (lf 87046201075363972919820304) (lf 8412724198492798189612) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 100344827939109294114947140) (lf 101165807829024) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7986798679) (lf 1026926274868150283))) (node (node (node (lf 10000375941) (lf 117661166649416) (lf 10000375941) (lf 10000375941)) (node (lf 16040583343) (lf 8412616123096857378880) (lf 16040583343) (lf 16040583343)) (lf 66526963769429) (lf 3178785)) (node (node (lf 3288473609) (lf 900805692213379100) (lf 3288473609) (lf 3288473609)) (node (lf 4362592311) (lf 9150593983432754987092) (lf 4362592311) (lf 4362592311)) (lf 53332690051105) (lf 3391835)) (node (node (lf 51129505521691) (lf 1008918473160097832) (lf 51129505521691) (lf 51129505521691)) (node (lf 8412670172896167502018) (lf 8191120057635816423436) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 136354878750920) (lf 15033171979)) (node (node (lf 1400995) (lf 7896071254737473241142) (lf 1400995) (lf 1400995)) (node (lf 7449862223) (lf 855775194034716710) (lf 7449862223) (lf 7449862223)) (lf 16712130777) (lf 10469457948))) (node (node (node (lf 109960827576452) (lf 125358553464916) (lf 109960827576452) (lf 109960827576452)) (node (lf 1499315) (lf 1026926274868363328) (lf 1499315) (lf 1499315)) (lf 1008925627905638600) (lf 3178801)) (node (node (lf 3422740499) (lf 7822320292945868685340) (lf 3422740499) (lf 3422740499)) (node (lf 1441187619047702576) (lf 101165808132128) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1013431976714764448) (lf 3457381)) (node (node (lf 990879889489084556) (lf 8264961094718503436332) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 126458200178882) (lf 6272586621870053474326) (lf 126458200178882) (lf 126458200178882)) (lf 1958095) (lf 94561892663303)) (node (node (lf 88858040197222780681601030) (lf 8412634131997808754742) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107603027) (lf 104465953325118) (lf 6107603027) (lf 6107603027)) (lf 17249018049) (lf 13690830888)))) (node (node (node (node (lf 155655) (lf 112162400469046) (lf 155655) (lf 155655)) (node (lf 90673421238059478307651596) (lf 1116998268757737530) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 990910679573217476) (lf 3195149)) (node (node (lf 112710479093893) (lf 918820090991149084) (lf 112710479093893) (lf 112710479093893)) (node (lf 135802505322647) (lf 8412724213885960978504) (lf 135802505322647) (lf 135802505322647)) (lf 6241820701) (lf 3195205)) (node (node (lf 117108525670533) (lf 8412724189696705167388) (lf 117108525670533) (lf 117108525670533)) (node (lf 15235326147) (lf 855785093397463048) (lf 15235326147) (lf 15235326147)) (lf 1603345246266892356) (lf 3187075)) (node (node (lf 14966579355) (lf 918828888023990316) (lf 14966579355) (lf 14966579355)) (node (lf 13893214411) (lf 7453340374375221149722) (lf 13893214411) (lf 13893214411)) (lf 1728691) (lf 6040272907))) (node (node (node (lf 1597603) (lf 16643981370) (lf 1597603) (lf 1597603)) (node (lf 4228243495) (lf 1035944469373550650) (lf 4228243495) (lf 4228243495)) (lf 14430134423) (lf 3162391)) (node (node (lf 1433739) (lf 9150359765465805717532) (lf 1433739) (lf 1433739)) (node (lf 11584834534455803985946) (lf 8486529206778466173004) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 6376087631) (lf 3293521)) (node (node (lf 1269787) (lf 918839882200645672) (lf 1269787) (lf 1269787)) (node (lf 117111478853827) (lf 828747003226963980) (lf 117111478853827) (lf 117111478853827)) (lf 15504007335) (lf 327691)) (node (node (lf 106113677893777) (lf 864791188308705334) (lf 106113677893777) (lf 106113677893777)) (node (lf 121509793849485) (lf 7969876233336327274528) (lf 121509793849485) (lf 121509793849485)) (lf 16712130775) (lf 112156226453515))) (node (node (node (lf 13221666949) (lf 126457259802696) (lf 13221666949) (lf 13221666949)) (node (lf 35737416605737) (lf 918839883140268096) (lf 35737416605737) (lf 35737416605737)) (lf 12691900407449987481672) (lf 3326241)) (node (node (lf 5436219409) (lf 1008892084880883740) (lf 5436219409) (lf 5436219409)) (node (lf 4228341815) (lf 1026938369496268886) (lf 4228341815) (lf 4228341815)) (lf 53332555800609) (lf 3539291)) (node (node (lf 85837127663781805736280076) (lf 1026937269984591912) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8412670172895966150788) (lf 7453340366678639755276) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15973761226) (lf 16643981319)) (node (node (lf 12013854883) (lf 8486367065097252634678) (lf 12013854883) (lf 12013854883)) (node (lf 1827023) (lf 972868784883367974) (lf 1827023) (lf 1827023)) (lf 1153058410315055288) (lf 116558702215196))) (node (node (node (lf 1138699) (lf 123159664394326) (lf 1138699) (lf 1138699)) (node (lf 12282388627) (lf 9150593972437638709312) (lf 12282388627) (lf 12282388627)) (lf 1117015867454554312) (lf 3326257)) (node (node (lf 14161191059) (lf 9150485866255372320796) (lf 14161191059) (lf 14161191059)) (node (lf 106115691323553) (lf 5682272789415183171592) (lf 106115691323553) (lf 106115691323553)) (lf 1153045214430691488) (lf 3424615)) (node (node (lf 2214846491) (lf 954857684640153644) (lf 2214846491) (lf 2214846491)) (node (lf 48933166948361) (lf 972878684648833046) (lf 48933166948361) (lf 48933166948361)) (lf 1958065) (lf 94564040146951)) (node (node (lf 126456052375714) (lf 8412670160794827784246) (lf 126456052375714) (lf 126456052375714)) (node (lf 14295916739) (lf 107764488208452) (lf 14295916739) (lf 14295916739)) (lf 3162371) (lf 15033172008)))) (node (node (node (node (lf 286739) (lf 125356540198966) (lf 286739) (lf 286739)) (node (lf 97318390292621) (lf 1008916274136809530) (lf 97318390292621) (lf 97318390292621)) (lf 990910679573102740) (lf 3326221)) (node (node (lf 7526974222789667537028) (lf 1116978477548240924) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9076626847213796245654) (lf 954875277229064268) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15101304989) (lf 3457353)) (node (node (lf 1237015) (lf 9150620974244193681436) (lf 1237015) (lf 1237015)) (node (lf 14161633475) (lf 855758701360300040) (lf 14161633475) (lf 14161633475)) (lf 1876165) (lf 3416479)) (node (node (lf 1318945) (lf 954857685043019820) (lf 1318945) (lf 1318945)) (node (lf 44535388921925) (lf 828753601639006240) (lf 44535388921925) (lf 44535388921925)) (lf 958549) (lf 125351036928011))) (node (node (node (lf 4630585349) (lf 117660629778496) (lf 4630585349) (lf 4630585349)) (node (lf 11879702695) (lf 126450683035706) (lf 11879702695) (lf 11879702695)) (lf 1777753) (lf 3293463)) (node (node (lf 1695919) (lf 7527091322972686172188) (lf 1695919) (lf 1695919)) (node (lf 4094124061) (lf 8265105231896812109908) (lf 4094124061) (lf 4094124061)) (lf 123710025162911) (lf 3424597)) (node (node (lf 85232590957989897410068490) (lf 918844280247222312) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111747322053) (lf 8191048000041778364428) (lf 117111747322053) (lf 117111747322053)) (lf 1892581) (lf 1138746)) (node (node (lf 1008894837821505680) (lf 100061598400566) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 990904631520952460) (lf 855785095410728998) (lf 990904631520952460) (lf 990904631520952460)) (lf 16577650871) (lf 116554273030155))) (node (node (node (lf 319495) (lf 13690945612) (lf 319495) (lf 319495)) (node (lf 11215908654132681310224) (lf 7896161332227578953792) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 123709622509769) (lf 3457321)) (node (node (lf 10805715081) (lf 7527136358968959959068) (lf 10805715081) (lf 10805715081)) (node (lf 105565935550638) (lf 8486511197877514797142) (lf 105565935550638) (lf 105565935550638)) (lf 12986944728738600452128) (lf 3375457)) (node (node (lf 86322065875085) (lf 1026943867054456872) (lf 86322065875085) (lf 86322065875085)) (node (lf 15503909065) (lf 7010456383720266088468) (lf 15503909065) (lf 15503909065)) (lf 7315693645) (lf 864776894657298443)) (node (node (lf 1417379) (lf 900819987072614454) (lf 1417379) (lf 1417379)) (node (lf 53331750395977) (lf 855785096081817648) (lf 53331750395977) (lf 53331750395977)) (lf 2105565) (lf 125354795368476))) (node (node (node (lf 614411) (lf 15033172058) (lf 614411) (lf 614411)) (node (lf 1515669) (lf 8265060189303468556360) (lf 1515669) (lf 1515669)) (lf 12765570287955624935450) (lf 3522871)) (node (node (lf 12013756563) (lf 9150503880653881835548) (lf 12013756563) (lf 12013756563)) (node (lf 141300197695665) (lf 7969687068957837836296) (lf 141300197695665) (lf 141300197695665)) (lf 1876195) (lf 3309935)) (node (node (lf 2080595991) (lf 1035922479140782124) (lf 2080595991) (lf 2080595991)) (node (lf 1646789) (lf 6125039693076896153626) (lf 1646789) (lf 1646789)) (lf 974947) (lf 100059450884103)) (node (node (lf 162730472685576) (lf 1008906378532306998) (lf 162730472685576) (lf 162730472685576)) (node (lf 963886882651390098) (lf 118759604551760) (lf 963886882651390098) (lf 963886882651390098)) (lf 3252619) (lf 11543199788)))) (node (node (node (node (lf 1204357) (lf 13422362682) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 963882476215304250) (lf 1433647) (lf 1433647)) (lf 103367511432038939215151126) (lf 3260687)) (node (node (lf 385035) (lf 7379472334386467536924) (lf 385035) (lf 385035)) (node (lf 16711622839) (lf 9150539935839179931724) (lf 16711622839) (lf 16711622839)) (lf 1008927826794610844) (lf 3244363)) (node (node (lf 84023517546408279781031942) (lf 1116987273641295912) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 46734412161093) (lf 972852292208951304) (lf 46734412161093) (lf 46734412161093)) (lf 16040911075) (lf 3539325)) (node (node (lf 53330676293661) (lf 8265105209906579554348) (lf 53330676293661) (lf 53330676293661)) (node (lf 59928820162629) (lf 828759099197227040) (lf 59928820162629) (lf 59928820162629)) (lf 8121147447) (lf 954868679756480519))) (node (node (node (lf 9463472261) (lf 126456722931776) (lf 9463472261) (lf 9463472261)) (node (lf 12819226795) (lf 7527172407557188288576) (lf 12819226795) (lf 12819226795)) (lf 53332287348809) (lf 3277083)) (node (node (lf 2214731789) (lf 8412535038512355262492) (lf 2214731789) (lf 2214731789)) (node (lf 1564735) (lf 1035944469373599828) (lf 1564735) (lf 1564735)) (lf 123160269275294) (lf 3490135)) (node (node (lf 86871821664394) (lf 1026930672914726952) (lf 86871821664394) (lf 86871821664394)) (node (lf 117111478853765) (lf 7453205258689818394636) (lf 117111478853765) (lf 117111478853765)) (lf 2040037) (lf 13422362635)) (node (node (lf 1008911880453062800) (lf 1116992771199549494) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 6376005711) (lf 972878685722574886) (lf 6376005711) (lf 6376005711)) (lf 206716307161204) (lf 1026943867054456843))) (node (node (node (lf 79791760605864921497911300) (lf 136353133035596) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 864788446912544912) (lf 8486457142587358347328) (lf 864788446912544912) (lf 864788446912544912)) (lf 136904298930389) (lf 3309867)) (node (node (lf 1204243) (lf 8412580074508629049372) (lf 1204243) (lf 1204243)) (node (lf 105015575691422) (lf 1117015860944044122) (lf 105015575691422) (lf 105015575691422)) (lf 141302345490593) (lf 3514795)) (node (node (lf 121506840682637) (lf 7527091331768779194412) (lf 121506840682637) (lf 121506840682637)) (node (lf 117661570236610) (lf 828753600833699860) (lf 117661570236610) (lf 117661570236610)) (lf 7449927759) (lf 85771235835932)) (node (node (lf 1876101) (lf 7822338321638029361206) (lf 1876101) (lf 1876101)) (node (lf 12396644407632502259728) (lf 7969876242132420296752) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 210014640652350) (lf 12214255656))) (node (node (node (lf 1663115) (lf 125359358771296) (lf 1663115) (lf 1663115)) (node (lf 11437260579116744491030) (lf 954873078205808712) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6510321755) (lf 3506491)) (node (node (lf 1243008891726479364) (lf 8486457122796149047324) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1153027620231119008) (lf 7969714090555602108424) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 15504007331) (lf 3252619)) (node (node (lf 6375596055) (lf 864785692495446060) (lf 6375596055) (lf 6375596055)) (node (lf 1646729) (lf 828753601236353050) (lf 1646729) (lf 1646729)) (lf 811059) (lf 918834384642424843)) (node (node (lf 10994466657705893576714) (lf 8486529194683838267446) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 102762974726248130400632852) (lf 882809985938522174) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3383707) (lf 117659287601196))))) (node (node (node (node (node (lf 155653) (lf 12214288438) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 1008911876090232890) (lf 1417261) (lf 1417261)) (lf 121510599237781) (lf 3293449)) (node (node (lf 81000834017446539126980612) (lf 136354877866086) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015777091735) (lf 9150548940839411433544) (lf 105015777091735) (lf 105015777091735)) (lf 6510321741) (lf 3440961)) (node (node (lf 117108525670547) (lf 1026906483659063324) (lf 117108525670547) (lf 117108525670547)) (node (lf 1614019) (lf 7231916385199915925512) (lf 1614019) (lf 1614019)) (lf 13134604257418382426180) (lf 3473785)) (node (node (lf 14966595743) (lf 900814489514475564) (lf 14966595743) (lf 14966595743)) (node (lf 1663051) (lf 909828290133966874) (lf 1663051) (lf 1663051)) (lf 2023603) (lf 105557411708939))) (node (node (node (lf 1597579) (lf 15033172026) (lf 1597579) (lf 1597579)) (node (lf 3154468903) (lf 116554273030202) (lf 3154468903) (lf 3154468903)) (lf 14564384919) (lf 3227925)) (node (node (lf 1433745) (lf 8264916049926136627228) (lf 1433745) (lf 1433745)) (node (lf 34638576050203) (lf 1035940071327088716) (lf 34638576050203) (lf 34638576050203)) (lf 6510338127) (lf 3211601)) (node (node (lf 117659959222418) (lf 105557411708968) (lf 117659959222418) (lf 117659959222418)) (node (lf 97926681079912863791333380) (lf 5903651734897633214476) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1892519) (lf 3506559)) (node (node (lf 10625756967207516225552) (lf 8486511174787770613804) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 100344827939107644646129676) (lf 972878685319921696) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7986798647) (lf 963880277192015879))) (node (node (node (lf 1155205) (lf 13422510152) (lf 1155205) (lf 1155205)) (node (lf 1450033) (lf 9150485886046581620800) (lf 1450033) (lf 1450033)) (lf 66526426865737) (lf 3211553)) (node (node (lf 5435957257) (lf 918820090991296540) (lf 5435957257) (lf 5435957257)) (node (lf 4362592303) (lf 8486529211176512684116) (lf 4362592303) (lf 4362592303)) (lf 53332690018385) (lf 3440987)) (node (node (lf 15944730714125) (lf 1026932871938015272) (lf 15944730714125) (lf 15944730714125)) (node (lf 7822338331541218279556) (lf 882806691430170636) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040878283) (lf 15301640203)) (node (node (lf 1466531) (lf 864791190053584950) (lf 1466531) (lf 1466531)) (node (lf 1695947) (lf 882796791798988838) (lf 1695947) (lf 1695947)) (lf 16712130745) (lf 105563585773596))) (node (node (node (lf 13422895236) (lf 126458065109076) (lf 13422895236) (lf 13422895236)) (node (lf 1466531) (lf 1035933474257322048) (lf 1466531) (lf 1466531)) (lf 1117015867454570708) (lf 3211569)) (node (node (lf 10134659219) (lf 900805693421453340) (lf 10134659219) (lf 10134659219)) (node (lf 1441187619047702560) (lf 855777395541000234) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 9445746397716005191840) (lf 3506533)) (node (node (lf 990878240020267148) (lf 8412535047308448284716) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1646665) (lf 828750302432985110) (lf 1646665) (lf 1646665)) (lf 1958063) (lf 94561892663307)) (node (node (lf 88859811120685952352403462) (lf 8486421108292781178934) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6107619411) (lf 972881985465417790) (lf 6107619411) (lf 6107619411)) (lf 2105569) (lf 14227767336)))) (node (node (node (node (lf 548871) (lf 116560447045686) (lf 548871) (lf 548871)) (node (lf 11068532865973856059404) (lf 918844280247222330) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 990910679573217428) (lf 3244301)) (node (node (lf 112711552835717) (lf 954848888546983964) (lf 112711552835717) (lf 112711552835717)) (node (lf 7010591510958326464662) (lf 9150593976835685220424) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6241755165) (lf 3227973)) (node (node (lf 14295474325) (lf 8486511165991677591580) (lf 14295474325) (lf 14295474325)) (node (lf 1663171) (lf 101164197216264) (lf 1663171) (lf 1663171)) (lf 15369789637) (lf 3219847)) (node (node (lf 12819095703) (lf 8265060173910305767468) (lf 12819095703) (lf 12819095703)) (node (lf 13758980291) (lf 855768596964950042) (lf 13758980291) (lf 13758980291)) (lf 135255098540210) (lf 9328869434))) (node (node (node (lf 873787397950750852) (lf 109964048269376) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 7449468967) (lf 1008923970718318650) (lf 7449468967) (lf 7449468967)) (lf 16577716439) (lf 3211543)) (node (node (lf 1695883) (lf 819740897981153308) (lf 1695883) (lf 1695883)) (node (lf 11584834533905444192282) (lf 9150611993433217990732) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 6376087583) (lf 3342673)) (node (node (lf 50031738724379) (lf 105559156588584) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111747289283) (lf 7010456379322219577356) (lf 117111747289283) (lf 117111747289283)) (lf 16577847527) (lf 1138728)) (node (node (lf 123708011454621) (lf 900819985864540214) (lf 123708011454621) (lf 123708011454621)) (node (lf 120960038027460) (lf 972865486348484640) (lf 120960038027460) (lf 120960038027460)) (lf 16712130743) (lf 1008918473160097799))) (node (node (node (lf 1613957) (lf 136352864600136) (lf 1613957) (lf 1613957)) (node (lf 35737416572945) (lf 8265060184905422045248) (lf 35737416572945) (lf 35737416572945)) (lf 123709622509781) (lf 3227943)) (node (node (lf 9731940489) (lf 1026906483658801180) (lf 9731940489) (lf 9731940489)) (node (lf 106115691372719) (lf 1035945568885227606) (lf 106115691372719) (lf 106115691372719)) (lf 53332287299617) (lf 3211615)) (node (node (lf 88521223397525) (lf 1117010363385823272) (lf 88521223397525) (lf 88521223397525)) (node (lf 8412670172896167501956) (lf 909804095912099852) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 15973761194) (lf 16643981323)) (node (node (lf 15235080355) (lf 9150449851752004452406) (lf 15235080355) (lf 15235080355)) (node (lf 1958095) (lf 101166478917674) (lf 1958095) (lf 1958095)) (lf 892989) (lf 117658213859356))) (node (node (node (lf 106507) (lf 125358687682646) (lf 106507) (lf 106507)) (node (lf 1515699) (lf 8486529200181396406336) (lf 1515699) (lf 1515699)) (lf 52232909840411) (lf 3359031)) (node (node (lf 10403111059) (lf 7822338307344378200092) (lf 10403111059) (lf 10403111059)) (node (lf 141300197744817) (lf 5903633718300100444168) (lf 141300197744817) (lf 141300197744817)) (lf 1859683) (lf 3457383)) (node (node (lf 2214846487) (lf 94564040261676) (lf 2214846487) (lf 2214846487)) (node (lf 48933703852041) (lf 855766397941694486) (lf 48933703852041) (lf 48933703852041)) (lf 2105521) (lf 1008900880973791239)) (node (node (lf 126456052433063) (lf 8486457137089800208438) (lf 126456052433063) (lf 126456052433063)) (node (lf 14295916691) (lf 972885284000301124) (lf 14295916691) (lf 14295916691)) (lf 3187075) (lf 15301640232)))) (node (node (node (node (lf 548883) (lf 126456051843126) (lf 548883) (lf 548883)) (node (lf 11611234445) (lf 1026930672914726970) (lf 11611234445) (lf 11611234445)) (lf 1761367) (lf 3162383)) (node (node (lf 7527046280383705464964) (lf 6715389547731715719196) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9076653869361651826838) (lf 8265096220299510841420) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14832804045) (lf 3490121)) (node (node (lf 10256632915856606773254) (lf 94561892663336) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 15235375299) (lf 7969849198544423469064) (lf 15235375299) (lf 15235375299)) (lf 1892455) (lf 3441021)) (node (node (lf 35736342749213) (lf 8265096202707324796972) (lf 35736342749213) (lf 35736342749213)) (node (lf 44535388921869) (lf 7010510433512864399392) (lf 44535388921869) (lf 44535388921869)) (lf 991351) (lf 918839882200645639))) (node (node (node (lf 1409392645) (lf 12885639232) (lf 1409392645) (lf 1409392645)) (node (lf 12819243183) (lf 136347495645242) (lf 12819243183) (lf 12819243183)) (lf 53332287348821) (lf 3326231)) (node (node (lf 927837191354318986) (lf 7822239228152575868956) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 4362575917) (lf 9150548947436481200212) (lf 4362575917) (lf 4362575917)) (lf 123160269340878) (lf 3473749)) (node (node (lf 711654513434574986) (lf 954873077803057192) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125907840344261) (lf 6125039685380314759180) (lf 125907840344261) (lf 125907840344261)) (lf 2040039) (lf 12885426183)) (node (node (lf 1008911880453079196) (lf 1008906378532044854) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 120960037978252) (lf 882806693175001126) (lf 120960037978252) (lf 120960037978252)) (lf 1117028512710705334) (lf 123151745499147))) (node (node (node (lf 40134926016521) (lf 123158993305676) (lf 40134926016521) (lf 40134926016521)) (node (lf 12953460911) (lf 954868680159297600) (lf 12953460911) (lf 12953460911)) (lf 136904298930391) (lf 3162411)) (node (node (lf 11879456905) (lf 7822284264148849655836) (lf 11879456905) (lf 11879456905)) (node (lf 105565935550622) (lf 9150593984532266614870) (lf 105565935550622) (lf 105565935550622)) (lf 12986944727638820388896) (lf 3408225)) (node (node (lf 121506572230797) (lf 1117015860944044072) (lf 121506572230797) (lf 121506572230797)) (node (lf 14430101699) (lf 6125039689778361270292) (lf 14430101699) (lf 14430101699)) (lf 7315693613) (lf 918820090991050763)) (node (node (lf 1876131) (lf 8265042165009354391606) (lf 1876131) (lf 1876131)) (node (lf 101553310987325458780586000) (lf 101166881570864) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2097372) (lf 126454307012636))) (node (node (node (lf 1155211) (lf 15301640282) (lf 1155211) (lf 1155211)) (node (lf 12349489300) (lf 8486421118188385828936) (lf 12349489300) (lf 12349489300)) (lf 12765561280206010400794) (lf 3359035)) (node (node (lf 14161240211) (lf 954848888949997596) (lf 14161240211) (lf 14161240211)) (node (lf 141300197630113) (lf 828750301493461000) (lf 141300197630113) (lf 141300197630113)) (lf 15369789635) (lf 3342703)) (node (node (lf 4228112411) (lf 7379562415175108132908) (lf 4228112411) (lf 4228112411)) (node (lf 13490495625) (lf 6272613645666841002010) (lf 13490495625) (lf 13490495625)) (lf 974931) (lf 100059450884107)) (node (node (lf 162730942472200) (lf 1026920777310224438) (lf 162730942472200) (lf 162730942472200)) (node (lf 1744981) (lf 122058139484240) (lf 1744981) (lf 1744981)) (lf 3318163) (lf 105564659515436)))) (node (node (node (node (lf 1335429) (lf 13690830906) (lf 1335429) (lf 1335429)) (node (lf 3288719403) (lf 112156226453562) (lf 3288719403) (lf 3288719403)) (lf 14564384979) (lf 3293455)) (node (node (lf 647199) (lf 7527046286976412385308) (lf 647199) (lf 647199)) (node (lf 136902151184567) (lf 963882476483821644) (lf 136902151184567) (lf 136902151184567)) (lf 1826911) (lf 3260747)) (node (node (lf 118209782145171) (lf 100059450884136) (lf 118209782145171) (lf 118209782145171)) (node (lf 55530505183301) (lf 8191327221019652587528) (lf 55530505183301) (lf 55530505183301)) (lf 1892579) (lf 3359103)) (node (node (lf 53330676293649) (lf 1008900880974168108) (lf 53330676293649) (lf 53330676293649)) (node (lf 44535388872717) (lf 855785095008075808) (lf 44535388872717) (lf 44535388872717)) (lf 974951) (lf 954868679756480523))) (node (node (node (lf 10000343173) (lf 136352327729216) (lf 10000343173) (lf 10000343173)) (node (lf 16040452267) (lf 7822320312737077985344) (lf 16040452267) (lf 16040452267)) (lf 66526963769431) (lf 3293467)) (node (node (lf 3288473613) (lf 8486322014807327686684) (lf 3288473613) (lf 3288473613)) (node (lf 35738356244535) (lf 1117009263874228308) (lf 35738356244535) (lf 35738356244535)) (lf 122609909481630) (lf 3211609)) (node (node (lf 1286173) (lf 1117002666804314152) (lf 1286173) (lf 1286173)) (node (lf 125908377247941) (lf 828753600296828940) (lf 125908377247941) (lf 125908377247941)) (lf 1876169) (lf 13690830859)) (node (node (lf 2886000675) (lf 7379562420672666271798) (lf 2886000675) (lf 2886000675)) (node (lf 7449747535) (lf 999900283486847014) (lf 7449747535) (lf 7449747535)) (lf 1693419988264583256) (lf 1035951066443415559))) (node (node (node (lf 9740205152083120300038) (lf 117661971955796) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3959873587) (lf 9150539929242110165056) (lf 3959873587) (lf 3959873587)) (lf 136903762026697) (lf 3326251)) (node (node (lf 1543675923) (lf 8486367050803601473564) (lf 1543675923) (lf 1543675923)) (node (lf 1581121) (lf 1035953265466703962) (lf 1581121) (lf 1581121)) (lf 123709890961569) (lf 3375461)) (node (node (lf 121506572181645) (lf 7822239236948668891180) (lf 121506572181645) (lf 121506572181645)) (node (lf 126457663258818) (lf 101165002522644) (lf 126457663258818) (lf 126457663258818)) (lf 7449927727) (lf 1008892084880637963)) (node (node (lf 125355869618308) (lf 7896125297933001785398) (lf 125355869618308) (lf 125355869618308)) (node (lf 12396644407632368042000) (lf 7969903263730184568880) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 210014640521278) (lf 475176))) (node (node (node (lf 1155085) (lf 126458870415456) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503578662) (lf 8265096218100487585864) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 6241869909) (lf 3522875)) (node (node (lf 10182981046450943836164) (lf 9150539909450900865052) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1153027620231053472) (lf 828753600028393480) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 1859779) (lf 3375481)) (node (node (lf 6375858207) (lf 8265006130714777223212) (lf 6375858207) (lf 6375858207)) (node (lf 14564270277) (lf 828755800259641370) (lf 14564270277) (lf 14564270277)) (lf 679987) (lf 100061598367755)) (node (node (lf 10994520702000933650442) (lf 900825483422728250) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 119311307530389) (lf 7969876249829001691198) (lf 119311307530389) (lf 119311307530389)) (lf 3178761) (lf 11543461932))))) (node (node (node (node (node (lf 286725) (lf 105565330604086) (lf 286725) (lf 286725)) (node (lf 26941055131661) (lf 1026926274868150330) (lf 26941055131661) (lf 26941055131661)) (lf 119311307415701) (lf 3326217)) (node (node (lf 81000834017453136398098442) (lf 819740897712603164) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 105015642841239) (lf 1008916274136957000) (lf 105015642841239) (lf 105015642841239)) (lf 6510321693) (lf 3522881)) (node (node (lf 14295408787) (lf 1035913683048022044) (lf 14295408787) (lf 14295408787)) (node (lf 13624713411) (lf 792708306576998408) (lf 13624713411) (lf 13624713411)) (lf 1603345246266892386) (lf 3506553)) (node (node (lf 10671579287) (lf 8265042159511796252716) (lf 10671579287) (lf 10671579287)) (node (lf 99739700883462732043010058) (lf 101165405175834) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1859795) (lf 112155286781959))) (node (node (node (lf 1335443) (lf 15301640250) (lf 1335443) (lf 1335443)) (node (lf 4228243499) (lf 1008922871206674490) (lf 4228243499) (lf 4228243499)) (lf 135804250415255) (lf 3277077)) (node (node (lf 1695889) (lf 8412490002516081475612) (lf 1695889) (lf 1695889)) (node (lf 11584834534455804051498) (lf 8412724216084984234060) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 6510338079) (lf 3244369)) (node (node (lf 117659959279767) (lf 6040272936) (lf 117659959279767) (lf 117659959279767)) (node (lf 97926681115943860034904068) (lf 6125012663782550487052) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 16040911075) (lf 3539327)) (node (node (lf 106113677910173) (lf 8486529189186280128556) (lf 106113677910173) (lf 106113677910173)) (node (lf 100344827939109294114897932) (lf 999900283084193824) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7986667575) (lf 1008916274136809479))) (node (node (node (lf 13221601413) (lf 123158724870216) (lf 13221601413) (lf 13221601413)) (node (lf 35737416622125) (lf 7822338327135587500096) (lf 35737416622125) (lf 35737416622125)) (lf 66526963769417) (lf 3244321)) (node (node (lf 3288604689) (lf 954848888547131420) (lf 3288604689) (lf 3288604689)) (node (lf 4362592287) (lf 9150611997831264501844) (lf 4362592287) (lf 4362592287)) (lf 53332690018337) (lf 3473755)) (node (node (lf 18143888187405) (lf 116554273030184) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412634141899923931268) (lf 909828289194442764) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040681643) (lf 15435874315)) (node (node (lf 1859747) (lf 8265006136212335362102) (lf 1859747) (lf 1859747)) (node (lf 14966972619) (lf 7969876236634862157862) (lf 14966972619) (lf 14966972619)) (lf 17249018073) (lf 109961632350236))) (node (node (node (lf 13422952585) (lf 136353669906516) (lf 13422952585) (lf 13422952585)) (node (lf 1466515) (lf 8412724209487914467392) (lf 1466515) (lf 1466515)) (lf 1117012018962530504) (lf 3244337)) (node (node (lf 10403094675) (lf 8265042150715703230492) (lf 10403094675) (lf 10403094675)) (node (lf 1441187618913386528) (lf 12348989520) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 1153045214564941984) (lf 3539301)) (node (node (lf 990879889489035404) (lf 864785690750566444) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 48933703852101) (lf 828753600967917590) (lf 48933703852101) (lf 48933703852101)) (lf 16040911023) (lf 864785690750451723)) (node (node (lf 100067236438178) (lf 954863182601158710) (lf 100067236438178) (lf 100067236438178)) (node (lf 5839151123) (lf 999903583229689918) (lf 5839151123) (lf 5839151123)) (lf 2105537) (lf 14362001448)))) (node (node (node (node (lf 155659) (lf 12214550582) (lf 155659) (lf 155659)) (node (lf 11068532865974057410572) (lf 954873077803057210) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 972894631594852500) (lf 3260685)) (node (node (lf 112711552966797) (lf 85767947091996) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076653869361651925158) (lf 9150611991234194735176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101305045) (lf 3260741)) (node (node (lf 14295408773) (lf 9150593952646429409308) (lf 14295408773) (lf 14295408773)) (node (lf 1728707) (lf 972878683709308936) (lf 1728707) (lf 1728707)) (lf 1876195) (lf 3375485)) (node (node (lf 14966579351) (lf 8486421102795223040044) (lf 14966579351) (lf 14966579351)) (node (lf 927853687049044106) (lf 7969876230037792391194) (lf 927853687049044106) (lf 927853687049044106)) (lf 991349) (lf 123151745236999))) (node (node (node (lf 872488965) (lf 112163071557696) (lf 872488965) (lf 872488965)) (node (lf 7449600047) (lf 123151745499194) (lf 7449600047) (lf 7449600047)) (lf 14967038103) (lf 3227927)) (node (node (lf 1433759) (lf 7084369465202851627036) (lf 1433759) (lf 1433759)) (node (lf 4362575931) (lf 9150621000632472748108) (lf 4362575931) (lf 4362575931)) (lf 105784551419033653416149022) (lf 3375445)) (node (node (lf 85231410240267290920763402) (lf 1008911876090232872) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125907840311491) (lf 7453178237092054122508) (lf 125907840311491) (lf 125907840311491)) (lf 135805726941351) (lf 11543863340)) (node (node (lf 123708011454609) (lf 918834384642457654) (lf 123708011454609) (lf 123708011454609)) (node (lf 112713499443340) (lf 828755801064947750) (lf 112713499443340) (lf 112713499443340)) (lf 16577781975) (lf 1008918473160097803))) (node (node (node (lf 73735) (lf 116561923440716) (lf 73735) (lf 73735)) (node (lf 11215841098488869093392) (lf 8412634137495366893632) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 119311441764553) (lf 3260711)) (node (node (lf 10805715085) (lf 1035913683047759900) (lf 10805715085) (lf 10805715085)) (node (lf 106115691372703) (lf 1117010363385856086) (lf 106115691372703) (lf 106115691372703)) (lf 12986944728738600517712) (lf 3318163)) (node (node (lf 88521223397517) (lf 123151745499176) (lf 88521223397517) (lf 88521223397517)) (node (lf 14430052547) (lf 8191264172823892541452) (lf 14430052547) (lf 14430052547)) (lf 15973564586) (lf 16644137080)) (node (node (lf 12013887651) (lf 7527172402059630149686) (lf 12013887651) (lf 12013887651)) (node (lf 16040845519) (lf 855777393057972266) (lf 16040845519) (lf 16040845519)) (lf 761917) (lf 10469720092))) (node (node (node (lf 221195) (lf 126458199326806) (lf 221195) (lf 221195)) (node (lf 12416606357) (lf 7822338331533634011208) (lf 12416606357) (lf 12416606357)) (lf 12765570287955625001034) (lf 3408183)) (node (node (lf 12013723795) (lf 8412634117704157593628) (lf 12013723795) (lf 12013723795)) (node (lf 141300197744801) (lf 7969669054559328321544) (lf 141300197744801) (lf 141300197744801)) (lf 6913040483) (lf 3539303)) (node (node (lf 4228128799) (lf 1008900880973905964) (lf 4228128799) (lf 4228128799)) (node (lf 1477229061658452036) (lf 7969876227838769135638) (lf 1477229061658452036) (lf 1477229061658452036)) (lf 17181819056) (lf 1008900880973791243)) (node (node (lf 26940786663433) (lf 8265105215404137693238) (lf 26940786663433) (lf 26940786663433)) (node (lf 14430134467) (lf 111063023091786) (lf 14430134467) (lf 14430134467)) (lf 3219847) (lf 15435874344)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136351656640566) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879686285) (lf 1117002666804314170) (lf 11879686285) (lf 11879686285)) (lf 52232775720983) (lf 3211535)) (node (node (lf 7527046286980775231620) (lf 774704901707366428) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9076653868811560468630) (lf 8412670172889455689804) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14832803997) (lf 3162443)) (node (node (lf 10256777031044682629126) (lf 918828887084204072) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1613893) (lf 7969876220142187741192) (lf 1613893) (lf 1613893)) (lf 13208400242012121219110) (lf 3473789)) (node (node (lf 53328528793629) (lf 8412670155297269645356) (lf 53328528793629) (lf 53328528793629)) (node (lf 59928551710789) (lf 747685504442744864) (lf 59928551710789) (lf 59928551710789)) (lf 8121147495) (lf 918839882200645643))) (node (node (node (lf 4630618117) (lf 123158187999296) (lf 4630618117) (lf 4630618117)) (node (lf 16040468655) (lf 1035951066443415610) (lf 16040468655) (lf 16040468655)) (lf 48934106603593) (lf 3162395)) (node (node (lf 1187857) (lf 819740900128636956) (lf 1187857) (lf 1187857)) (node (lf 4362575901) (lf 1008922871206723668) (lf 4362575901) (lf 4362575901)) (lf 1008928926440472734) (lf 3490133)) (node (node (lf 86871888846986) (lf 109957203165224) (lf 86871888846986) (lf 86871888846986)) (node (lf 112713432342661) (lf 828750301761896460) (lf 112713432342661) (lf 112713432342661)) (lf 1892553) (lf 12885426187)) (node (node (lf 8265006124671624773776) (lf 1026920777309962294) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1695823) (lf 909828290939273254) (lf 1695823) (lf 1695823)) (lf 2039929) (lf 125351037190155))) (node (node (node (lf 9740061023700435124228) (lf 125358016593996) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12953460909) (lf 8265096213702441074752) (lf 12953460909) (lf 12953460909)) (lf 136903762043081) (lf 3195179)) (node (node (lf 11879587985) (lf 864776896402423836) (lf 11879587985) (lf 11879587985)) (node (lf 105565935485086) (lf 1026943867054456922) (lf 105565935485086) (lf 105565935485086)) (lf 141302345490649) (lf 3440993)) (node (node (lf 88521223348365) (lf 7084369473998944649260) (lf 88521223348365) (lf 88521223348365)) (node (lf 15503909059) (lf 828750302298767380) (lf 15503909059) (lf 15503909059)) (lf 7315497005) (lf 954848888546885643)) (node (node (lf 1417349) (lf 8412616117599299239990) (lf 1417349) (lf 1417349)) (node (lf 12396576851988690042896) (lf 972878686393663536) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 7449862207) (lf 136349911810076))) (node (node (node (lf 1269899) (lf 15435874394) (lf 1269899) (lf 1269899)) (node (lf 1499191) (lf 9150503904843137646664) (lf 1499191) (lf 1499191)) (lf 12765570287405265141786) (lf 3391803)) (node (node (lf 7748434236364146507923) (lf 8265096193911231774748) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 869299194036617376) (lf 7231844327605877866504) (lf 869299194036617376) (lf 869299194036617376)) (lf 1892579) (lf 3482023)) (node (node (lf 6375596059) (lf 7527136367765052981292) (lf 6375596059) (lf 6375596059)) (node (lf 1777865) (lf 7010483408616565243930) (lf 1777865) (lf 1777865)) (lf 974899) (lf 864791188308672523)) (node (node (lf 1400875) (lf 8412724203990356328502) (lf 1400875) (lf 1400875)) (node (lf 48933972254741) (lf 999917876880851032) (lf 48933972254741) (lf 48933972254741)) (lf 3514795) (lf 112161729380396)))) (node (node (node (node (lf 1597573) (lf 14227767354) (lf 1597573) (lf 1597573)) (node (lf 3288719399) (lf 1008918473160097850) (lf 3288719399) (lf 3288719399)) (lf 119311441748119) (lf 3326223)) (node (node (lf 81605370723245044590002182) (lf 7822194192156302082076) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16711688377) (lf 8265105227498765598796) (lf 16711688377) (lf 16711688377)) (lf 53332690034775) (lf 3391821)) (node (node (lf 118209782210711) (lf 864791188308672552) (lf 118209782210711) (lf 118209782210711)) (node (lf 55531042054213) (lf 8781623031379431981064) (lf 55531042054213) (lf 55531042054213)) (lf 15504007335) (lf 3383707)) (node (node (lf 10625612834976808796176) (lf 1026915279752085548) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 51132458639373) (lf 882806692772347936) (lf 51132458639373) (lf 51132458639373)) (lf 974935) (lf 105559156588555))) (node (node (node (lf 1122437) (lf 112163608428616) (lf 1122437) (lf 1122437)) (node (lf 12819226791) (lf 900825484630753344) (lf 12819226791) (lf 12819226791)) (lf 66526426882121) (lf 3375389)) (node (node (lf 5435957261) (lf 9150404801462079504412) (lf 5435957261) (lf 5435957261)) (node (lf 4362592315) (lf 8412724220483030745172) (lf 4362592315) (lf 4362592315)) (lf 1843297) (lf 3277145)) (node (node (lf 18143888236565) (lf 954875276826345512) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747289221) (lf 828755799320117260) (lf 117111747289221) (lf 117111747289221)) (lf 16711983305) (lf 14227767307)) (node (node (lf 3422904355) (lf 7527136373262611120182) (lf 3422904355) (lf 3422904355)) (node (lf 6375989323) (lf 1071957877524906022) (lf 6375989323) (lf 6375989323)) (lf 206716307144792) (lf 10469310492))) (node (node (node (lf 9664798852) (lf 14227816532) (lf 9664798852) (lf 9664798852)) (node (lf 3959840803) (lf 8265105220901695832128) (lf 3959840803) (lf 3959840803)) (lf 136904298930377) (lf 3391789)) (node (node (lf 1812111379) (lf 9150449837458353291292) (lf 1812111379) (lf 1812111379)) (node (lf 35738356260897) (lf 8486529217773582450784) (lf 35738356260897) (lf 35738356260897)) (lf 141302345441441) (lf 3391845)) (node (node (lf 720662262378037388) (lf 7896026213243641315372) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 126458200129730) (lf 7969876226739257507860) (lf 126458200129730) (lf 126458200129730)) (lf 1648378493358686254) (lf 3892641803)) (node (node (lf 56628540153895) (lf 918834385582129206) (lf 56628540153895) (lf 56628540153895)) (node (lf 1728595) (lf 972874282441506864) (lf 1728595) (lf 1728595)) (lf 2105593) (lf 12885426216))) (node (node (node (lf 42334217805837) (lf 136354475212896) (lf 42334217805837) (lf 42334217805837)) (node (lf 11437512784544503578646) (lf 8486457146985404858440) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 6241869901) (lf 3350935)) (node (node (lf 1243039678052057092) (lf 963856088204754972) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1153027619828400288) (lf 7231871349203642138632) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 1859747) (lf 3408249)) (node (node (lf 10805829787) (lf 8412580083304722071596) (lf 10805829787) (lf 10805829787)) (node (lf 119310502109321) (lf 7010528444612839030810) (lf 119310502109321) (lf 119310502109321)) (lf 13651122103079349665842) (lf 1008906378532012039)) (node (node (lf 11745468587) (lf 918839882200645690) (lf 11745468587) (lf 11745468587)) (node (lf 121510330785941) (lf 8191237178713918963774) (lf 121510330785941) (lf 121510330785941)) (lf 3211529) (lf 123156845821996))))))
set_option maxRecDepth 524288 in
private def p23814 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c5c2e845f18e2a174200bc5f1002d17ae2f580169a0f03040278d069a93013c0b580c303de00c409f8d06997703840288cba991b16ac6464c6980f231a21c7c07b071d025e03a8096812b01d404a420380f2080a610c0791841024e03a8092812301d4048413580ee04d209cc0770271310e1868c4298630104618419f8c8e067a683cd0700ad351e0c08cb09a8b13f40164cd38186334a6a1c1dd1a83143c2a84d3f8ad2175269ec181024134ee2f48c1a8cb30dd4032462f8cb21bec3178d0382ea014c13c8d029a731a8c1ec44d9830a13640d94d37830a12f24ccc4a3133118de38586369a6b060405a4d3383820772698c53700c530ce01d8c329a5f00fc6194c5d807e3172696c8ad05862302695c123003630ca034c04100d1336601d8cd88c4f1bc43134d2985c2067a68dc37306b9185629281e8813f027c68d86149a4f163c16a46998e1a1a62692c0d7036532fe04f8cbf022d348e1b483d49a43336c0d24d1f8e42176268ec02f0109346e38586a307ad187e30f809e9a33013c08b4d178c021a9a68ac615013d344e1bb84308df30434208457f8e261be42bf491d857e2472688c2bf1009199e3008666998f0dc41ad4caf860a0d6a328c4bf0969078e06081ef043e078a319c4c907b5078e02786330d9e19440f18013000e32ba319c04f0c0a18cc66345f3813e17cc0d24d0f85961e12686c0e504e9196e367865a985b1324616468d8df61a3230bc617013d30b61dd809f07b630b430a4d0b8062013c060813f00b2188c07d4d0981a2096a683ccdb033d3416300860c9a07038408a41f9854a07e2680c47b07ca127c2384cff846a0b5a67ec07103f133ee67181f10ca61c12671c58f19c533e615a824b05cd33de15782bf05c533d639086778e2619da679c03d186533c6356867f0c25184632d86cf0c2133be068821704b5333e03a80d1042e333a676c7010d0933ae2dd8ce98ba21bfc38987108ca71bdc32945f78bee1ada673c2331935339663184d099c716542dd46c38e261b0a380c7030e01187630e809e8b7b163c2ca85bd07c611f437f83fb0d631c4c3584ce18b3e128c2ee4cdf99460bfa09dc1870275337612e82cb0551328e0678ca28c47188c38685fe99730f3c25d4ca981ce32ca327c18d1951186e029861b0c9e027c2ad81e48caf07ec04f8cb90cad1956385865498b700fc62d464d8df6193266dc6470c031bec3004cd380a607bc6694cd9819a017a66bc051013e32fc08d46758e3e19d266ac0b105b5199632b8665049d018601e806099a700c402b460b8e1a182a331c663049d308e2ee871d8ba2308c38e4cd198261b72667c045012133363868656999706b417f46198c32027a664c0e11979331e02b8005022919963868664998b00f402f4cc3997e027a65eccbd013d330637d862e997f18bc37d8618997b186c62981148cd3030c04f861d04a217d62fa8668994701d40ab8ca28c571c2c31545ed80a217b2652c09f194a17f231dc6f10c7532ee0b981148c731c3431c4cb98e1a185a65bc183046a0bac16b4cb58c8606822f9cca50c8504de03b81368bdf028c12d45ed81c2027c30a86170c3217b42f785f30c8618e431781a10262127c08b4cb38312324a658c0e5024118c631886f10c9d32be08a80570c561c2c2fe4cad833e03ec322c64519571c343114ca9850a0482653c60d0be6189407d437f86fe019209dc07701da04ea331c09f0cc6329638586149947010c0484ca18146327e05282da993b08fc64dc1c103cd326611f8c97838207a264ac5950bb630542dc4c9380ee04ea60bc3cb09790b562ca8c1685a70b5405782d2992302c416b4c8f866619ce24a840a8bf317e43394c8d88a2172a0e5c1cb039a16322fbc5f70e0d17ee37e85fb0e3a322e2ca85dc98e731cc33a4c898ade09141714c8784c609d2642c5ad0536172a14ec5ad0bc60a742e54c83988a00b2340c681190317ec38e8c7c98ff070c02281dc98fb16842ee4c7b821a1032336c71f0cd931e626786b10e261b52359c7030d6531de36486db0cf51b0638f86c098eb1b04639c71f0df931c606b825a98df06b42754c6d88321abc35cc71f0d7131ae12c8255016931a611d820298cf16e4632c4cf18c71c0438186d698c31684161827c98bf006c014834498bb035402f4c5b8706019225cc30d0971316628e858c896f0f2c0c7842f096d315e05380b1036531561ae85af06b50186069806098a71bc43184c51878a313e1ae8c4d8a3a148c2c64c4b815a00b2624c5910a16311e2e886e10e061c52622c1c5038e1632621c3c506b531060698181036130fe1e780b4987b12441d84c3b8b02161c2184c39830a12da61bc3b907b1134e25084d2986b034c0c081b29867034c02f4c3181a60dfc0304c2f81ca04420ddc491076906d60dd80a303690e061c08062985b1c2c35144b980f60f141c744b5897202c425a4c2b87de0fc46134c298ba20b8c38887130d05309e0ed81d50059309624c85d498471c7c3874c218392080a60fc58f0b76141c60ec6ff0dbf1c4c36f4209841219862e886610dee1c5a60dc4910ba9306623d8470982f16ec2ed8c158dfa304e38f871c9823163c22385be981f163c2cd85bc981b0fac1f6802c9817097415e8c09855e0a9a603c47b093e0f942374c0588760f4c1b74c0383be07c22dcc58f0b71) (q (ReplayFast.packedGroup 6 0x1cbe6a1872e9ca3174433e8cdc8ee301ec03c85531a821dc2397c72f1c9f01d403c82570431393603a8077092e04340b24e4580ea01dc7224e4b891e11346e64e4980320772723c2450add0b562c782cb05a9391624981ad02c5350e1028d429c8717c4720c7010b7d350e03d801900f2008c6a147b180f601e42aa87b096ef0f8c1fd4b59804200640884b2d84e6059238ec71d0bb51ec66a087b0964701d403b8b2316592ce62cd8e4096472c8c5ac8145167119be33b866e965b2cb45bb4e4184fe16e471fc5f90e1117ae0de85ea9c7b12842384d05805e016468286f09c7717dc1fd4e398b56172a6f1c02101520482674cde307f12d4e2c78ce8965b2d4c0a38b2c964704fc0a08b229c6f08e40e481e89c6b38cc0e0853303b938ce1198c969c63011c04a4e2f929624fc18e89349c5b073c0e8858c9c57301c21e849f0d861b542684d1b860a346a714c073077e1a5a713c0d104260252712c1890269388e0c180b49c43035c70fc18501692fb65f6836917e538761e683609c3708c41088e198386080a63dc3e918f5188e0268d628503037407d862300b109ee13d85770501385e0178395010533f623683868c23081c3084b6f86da0da45b746118102184467e4e15846a096a709c6d90e2d384606283b9197d348e01c8d229c1f01e411d80b49c1b0dac1fb80590c4603f2705c0f3192532fe0288cbe9c1301340164e0789f238162d8858c9c0710940c380ed025138062108dff87960d821a6c3c50699330e0b68cc3023130561658c0f182a17726fec499011e059a6fdc23505b537e660985d89bef231c15b8a009beb13bc28346e98dd21b726f9c4d10db21c926f8c6b30e4537be2f185d49bdb123c2ea4deb891e102a6f4c25705fd379e07381349bb30abc6ec434d861a0d721a1c343003e0d326f2c5df0ba9378e35b87169bc317842ea4ddf894211ec2684ddd8dfe338a6edc6b10dbe14142bc83f89bb30afc1554dd7867a10426eac5b30521374e1f4840e9ba317a42704dcf8bca13aa6e6c3e90819372e37f85be9b9317942ea4dc789e6152a6e2c5e9035a0bea239c4a108e536d66da86d69b871c1c2dc4dc184760b5a6dfc6ff0b7136f62f385d48297121c0a54dbb88860fe418b83b49b5f11f46d74db999da0b92674cce90b71052e037806d056e066c0a54db79a021b146dac7010b7136ce2f485d49b63097416582ac9b5f0f8c23a4dad80e60f0434b4dab80ea033c05a4cc7860a331a6d4c0470125369e31586089b4b051c0404da389ee152a6d0c49302cd367e01d809289d3061c076813489c713a42e984e29b3b03cc09a4d9b80820e026ccc1870241341e170816f1a0d365e0bc827902293656073817f029a04d26c9c1dd04ca09d26aec305085e35726c8c0bf006e0e740424d4589fe35126c7c02901d203ac1b1852d8a4e14b42c64d8d892e17526c5c311061e163217ac2f50ba936261f4840a9b0f0bcc2ea4d85846a035c175825a9b07028c1684d1d846a34726c0c37900c535fe2f382fa9afb0f2c1b14bf1877a2fc42908d1a9af70eec34b42ed81a20bb26bcc02f06d20e7402c8d779a0a020a6bac36d00b235ce30386ad07b535c60c78120996b18ac65a4d6f877a027a6b6c2290c310bb611a8ccf008a0bb232ac4950ba907f615282270c6e19546b5801303f935ae1528175025d0bb610b8cef012a0bb46124c3f832230fa6b4c4f70aa1323e22783e9191d359e2b180b49acb14541ae4d6386120d226b0c4890ba10a2e14582870b1930fe1218c3e9abf18943064d5d87960d6a6a5cd4b01f5356e1ce80829ab312542064d57899a06826aac0a501460b5a6a9c3050689354601583469a9f143c0ee4d4d988a07726a5c62b0c4134e634b8cb49a470fdc07e4d1d83060b4202dc60100b534661e68d15860a0d72381c0c306da1c0a38cc7190241342e34b8d38994f0c141b9834898a31a8c1ea471f837a199610e866503f51c6e62385048e3303bc13a4713994e0202388c30506911c362e8868705c90c2618583090b191c2e0bb86968e070ef41eb46058e2e1b642674295852a048a129c0570c0a17d412942958b660a3a146c28d0b0a0a522f6c1770bd9186e116861a8df70c3462841f980e207e237bc0c51a4518ce1dd86328deb037c68546f382da34620f1c16d03c51bc60368d1c80b7013c02d4057809e015a02cc04f00b10176027805c8a131644284412f80de04ba042c06d010907ee03881fa826301bc098413380de04ca040c06d01010e26039838883cb014c0f2411b80a2046a08bc051022d04660288118822b014408a438780e60e1a041c06d0105021e036808687f7164c1fd41fd80e207f22ddc58f0b7516fe2c785be87f3164c1fc450b8b22142a282c5910a09141e2c885068dd71c0c37546718e0619c2370c7030dc11b6e38987108d3f1c4c34f465f8e26197a320c7130c81005e37d80168c4b1bec31246978e1634522f5c70b0bd51a2638586968d0f1a24343467d8d1219f236cc6db0db11b2636d86c88d771b6c35d46b78db61ada34ac6db0d291bb637b86ec8d431bdc35046938dee1a4a371c6f70dc51ba638f86e88cff19fc37a46d18cfe1b42356c67f0d591a4633f86908d9f1b3c37946bf8de21afa324c6f10c911a2e386868a8ba31c6c2e847178e321742388c7110ba11c3e38785d08e2b) (ReplayFast.packedGroup 6 0x347a71ec12b1efd2dae7ab8b6a97af05840b280cf01292dae5b5848508f62a4a5b5ca9508fe2ada587c3e31c792b562218445108d2a36241847d15b52a0e5418a56950b092c1714a83888e28f2540c48308fa298253cc87f109a1104433443f887e2a1453c8a80887f10fc5418a8c94fb11ec55e443f95662b0c21f8a7c950710e42228a82951b2a3421b8ad4956b2dac5dd8b0f17ae2e947508be495032ad421d8a809f2b11a42054f9383060582421c43d088e210a7c8c847087e21aa708c0731c21270e2dc859b0b32270a7c7c48508f6214a7c6c16102ca033c0dc49ef8b32166c4f74f8b81fa19140d04f89989602a425d4cc980a23322742ce850bb53e1e2548e929f0b0fa4228840a9f070f341ad4df9894610f46fc4f81825611d27bfc19302c13df602180909e6312847984f7b8586338227dc5b109f616327bcc04301a202427bbc4a909422b52487cf7715b612044874f7788f6121c4844f7587a6133a7b9c47b111d3dc646b847b11b12b462548ad09edf0c1c7b6c04b068d3dae2c78e42990316bc2c644cb8586320426584c10d031a041724c818586303c79686fd09863202553caa7090a121c4774f699ed2293424688d89ed3121424388d29ecf12344484aa7954e12344854995932611ec4ca4f659eca11ec24088f69ecb2adc24388f49c8f15647234c6598ca16fa7b1c5550db51ade35b86e49ebb122c7ae4f618aa60c846744f5f88820c7c1fc4f5d88fa120c4814f5b8dc21a127acc3211bb53d5e23e848909062a827aac49109c13d4e24487149ea313bc2cb8c1e9e9f16c41494ce98b2633a27a6c445181d3d2e2cb85ba9e9315642b74097808a025a18ac31306293d1e05980a704b63d02106c66104192a6e47e848d15353d1616182e49e8730742df4dcb9bb6372a7a0c3c90add3cfe2a98e709e7b128c7094f3b988e141a79cc2430add3cde0cd887a9e6b04b44744f33888e212216cc0b105b136d66da84d09e63128c5654f2f83363cb61618f109e57062416b4dbb888636ec2df4335866a3a42794c5a10586176a793c5730b7136ee24c86ff0d6236ea792cc771b5d3c8e7878722956312842518ab094f310f42238a789e430f8c7314c7587c6398c2ca8c749e3f0fc42c64ad389522b4a78ec4a11d313c6e065809e97db2fb458746d38d821b4a63acc750b7517ee2fd85b89e33128c2684f1788be138278ac04d07693c4e19b83b49e2336e46074f0f8e02338a786c17f01693c2e12b8ecc9e131b6c6ee4cc380a2330a783c595183d33ee0ef8cfa950b1104221843515093c16220843510853c0e21e885c9e030b2c66e8eff99ea176a003c221000d30562d08c149dd300e47744ed9818a3b6277ec0c10341363e1e68d8e9ab702fc6ad4da5806a3692239c47b08e535e605f8d7883f3089c0fc4633819218ca269c47b09a50e1e1dc83869d93062c7644efb831604d275ec0d11d793aa601a8ea89d2312647484de98bce37a277cc18102453bde1618c7c9b3303b46cc46f181721bc275fc51f1d7d11562f084548ee3155c3b84c218472308277ac3cf1de708f405a4ef1879610846634eef88b21382734c1ad1cd13bb6227840a8417197c1054eeb8aaa37d2774c3f701fd3b9e0e081ea9dcb0f3c0c884ba9bef37dc15782b311a93b8e3e587c7088a1f5a770c48f08193b7e42f84810f953b762d985b106bd3b6e2d9842f052524ce190831f12652b265648321155d305e2148c169db30db426683da9b3f03346cf4ed7807a30ba76ac5131da7070c0ee4ed18316379a767c4fb005937e62ca8df89d9b179c2b7438786060e4c1c34ecb8a4239f207ac0f519253b261e384ba9d8f03b43274ec589fa0e342a54ec389263722760c0310186015a75fc5810b0e072c11981e89d7b084c75dc04701213ae60d98db303613ade06a83829d6b154c2824e718b2e13bc73885ba9d6712542084eb18a660d22757c47d07c60fe2756c16d018e32fa755c5830b160a5a6e1c5990d77106435d8dc29d53051c05d80829d4f16cc14b4d5f806a02ec6af4ea588d611a424a83e908213a8e24e8e9e9d4309e40f14e9f8bca139a74ec51303b917de2fb85be9d3716642dc4e998bf6338a5bbc47d16ed37e62dc8df90df93a5e27785049d2b12546e64d5f828e357a6ebc3e9092a375a749c5950bb13a4604783b49d1f0afc64546f9892e1be26afc0831abe03f2746c5550a153a2e1f083f88ccf199c12746318d160c8a08dc1e50c62046a744cdf90da53a1e1618c7d1d0b0b8c741c6870e4d3a06108825a87070e0c033405b80b61a9a73bc03b1ced0dfe020837e8d371a3434d4e7f98960d7273ec3cd06b939ee2928c968cb702c405381b88c230ea4152c307071d04be0e581e6800f0a941038007025e00140098610800f18f431d865b0c1e07e400380808c2308743084e7980a205ec30e4315862a163273bc0cd00c539d60fd865d0cfe157a2a2c5450b1939ce0f48023016939c637f86df0a0939be1f48e6d8b661632733c5531ccd39ae01e80649cd3124c2734e67863a1412707c1831c1d399618f8dda9cc711ec250846e9cc3023c10c4e5f8aaa0ad4125820e9ad301ec03c8d689cbb1ae420d4e5b892a36f272cc02303b9395e22b8e389cab162c13a4e139c26134222ac4551c711ade35b83f89ca712641d847b18aae1ec26a1c5590bb5))) (q (ReplayFast.packedGroup 6 0x1b3625781310c721b32842c4950769420e606840aa1033d042b1854aa0ff1564785507d8532321a83dc2b30db541e62c782b3091a3c2283bc25720eb179c17e4e438b1e123415b8e42a0e701345964c7798ee11c2335c17f0269093e065824f07ae1ab4335507182f6105c5c741d1840607442a5506f898e05c477e506d81da3bea706c0311c190bbe17785d4a0d70fdc1915069803e0e3a833c4f30a993a0e7419014a0cb0ef40ce809ea0c7121436d43e781ba0f9c20d5061870a152a680c12d1a01417e12e827ca0bb19dc153505b988e3ad282cc483088636d2374c6e90a313fce12e82bd04f93c5e2488f169c5711ec7154fd5811e3fca7b2c4951fa939a62f48e689ebb3d747b24da58176369282bc0e51df132f60288cbc97e30ee45f845ed80de17b282ac16d171d414e1b4803300b13d8e2c88f62a0a3164436d504f825604340b0504d88fe17c262fc04b18be0442825c03d00c5412636f850aa08f012c1a24db99b7216ea822c2371c4141060cd848709a140e62508c7c876701d403d83b2a05b0474812d0110861403608e8292a00f09a48034f77819a0252003c0bd000d36862c48581052114be297858c95b706b46d04ab583b22ad2559cf7715662b6a7ccc5b31f31381e0ed900c8d671acc7904ab58a662ad26a0c2631c0d2ad655a8ec320812ad655a8ec314f22ad481690251a82297467187090d0e1bfc33b84f320160afc80a8d27032615640b1854d025640e2821c565206215ba55acec3156a14cc820d02d021a41046a08167204a196c1ae5041866240fe1f58410a07715842a650138aee177278fc5af1e3d2ad68168d4109e61754299903b0ada15a40ed81d520260ed42a6820318d2029405780b300c62ad281dd02d1a8240ec81ec34d076140ee0ed8345060e404a0dcc1831aaa06e2810c16517f3059c0bf8c92965b01ec8104ab588d60e3c55a802917f2324c596503983ee376281bc2bf055140d624184d4a067035c0dc50278166409a818c231046e1532817c231040540b624c84b9202540ae80d856ea0530aec6934187830e048a2f7c0af0bdd38566aa8e14a04f029c12d4d5b806e356a812d025034e06ac811872f0bce409c76685650169409e2b18f411b8d40962f38d4120460bfc17e82730532057c0c48f3905b5408e70d84f317bb15ac2a64bc997922c640f78bdca0430c1c016500ba016284c2228a26a017110c8054b8f81ba045a5afc8250886207a58bcbab178e2c5c5ed8b5f1a922e3a80fc313071d4076149828f031a048a7cdce6d200e3e6a80dc5591a4d2a1615a8a849fc3028c7f05019847e07a2808c3cb06b935066a085130a6640426a0c0451a8207642998095014e0d7280bc34d2025405615782bf05c9404e2798dc70aa2070c8024e6d84c639b214ac2950519404624c834d07592ad625d8ec9015e063c0c2816103d209cc2358ab49a83144c6a08499071a0eb26a0c02b03b2007c2998095014a080c1a68d4097f32f945fb85d717f1403e4e889d508862762806cc271ffe40324e6c5b104d216324ddc9bb1399403608182749f230afc4d64925860a39fa48fc3051ffd2476492891d123d210e4218f90a017111c5075009852603c6078858ca00f16cc78f50058aa215941015003820600b27ffc26504ce00b2134c2691ffd4006058835c884f109c20f858c9fff09ac016492585860b2c4924ffd848207a2567c8410886211a505c485159d273650582cb13992b3e1e984d49567128c5674ab195622aca7fdc2bf055e177467a82aa9f5f0af41578f109dff16cc1f8826b0b1917662ed8eff0bb1041624b8c0d005a04142064ea79dca12ec25a818f1d4d3bfe79482bf136a12844d94c09811e394a541c58b051d29ae15f82af1dfe0aaa52eca83148a29742208a6a95072a0c222844314812ade15f8c0895672acc2548ab69e0b3ebc43984a910d531e67828c789ff3056c2ea4ff794020b2c4e049bb85860afc4dd4de1892637827fac0e901d616327f9c49907653fc67da838e9fdf0974630c1df18c13fb615f8d269e473c8c7494feb858632526d9c4931b653fa642f843910d13f9e43c847f10b5360e0528d829fcb0c141af4fe388be373a7bfcf7f0e1d3f8605384bc9fbf0c7c7464fdd863a3a327edc47d15ad3f6624b840c9faf10f44364ecf8886218a27cc5af0b1a13e47674fd586660eb227dc4fb00593f4e19684109fa301341a38fcf805607727e6c57d08e13f2e356864a8dcb1b9468045fb8b2a17ea7a1cf430a0d3f2624189469c83338472087229cbb397437e4fc788223f1618b850a9d0f0ad47434db7887a36da6e6c44f1b993f0e0268d4c9f8333c41ea4e3b9c7616fa683c1ef1a0d3efe21c886a9f7b0a8413a4fbb86420c7c5394fb985860b8a372c12b02c11a5634a86e49f6f11446e64df39be6177216fcce105be13427dac4991bc93ece18b85049d133a242684fb1890626524ccc4a113313ebe25084a310d13eb6241847b15713eae241847b14f53ea60ef85169f4f04340b34fa586120d1a7d1c0f908660fea7d0c4311f3f0f2c25d4c7998f221027cec49d1d3110de21b88469b6f16646db4f9b87de309a7ccc3ef0b193e5e14d8c869eff1b042384437886e21aa63cc43b10b91b1618d83d3088231e475746b38d8a1acc7574f5797ae3a8602381649d0f092c7434d1f8db6) (q (ReplayFast.packedGroup 6 0x3dfa637c49318dd460e62183ac9eb312247ac4f098b1e3c228c0c4ef1f5145fe2e48de8988f16442778553188e399a8becced2029139e2f2849109cd450e2f39142a2f70a5409050b182e242c2330c2b900fe1234330820e98f314f455a443798f210dc430465780e2195a8bcc291052608fc0e551778b0a172a8bac5c70ba945ce277914ea1df012c852c305068d3e6e1318f9a8aff09742bf46eb8dd63ea272bc5e3053e395a01bc037064642940414d4389da15cc6a1854c89870afc7b585bf0bf61c2426190eea2e30afc670507598d641d28b7cd450aa145b6131858c9eeb12147ba4fcd82da06821e8c44707a21294632494599161c8433b86c31f9a0aa249dc8c111320abc44b48c1856a0ac44604933926624ec4a2516b9b160d6a717c01d004e044249dce2f12660c6c49d4d638096358a499c9331c5d41be0c6823f05a1336e1b5906f19b644a2322cd570c8a348a8b4c0df1c1933f61df8cfc8c5f0124022816483f306f431781f8a2cf12c427145f9a0be17e47d4516584c613ee6a084faa2c7177c6465161819e457e0218092824b09d45b48267024945766c5835ea2b73ffc2c64e8989423a228acc5570aa6267a369c4d10da611ba8abc0270036077201fc03f00c945561598b52a2a712546f251518bca306a6b3c5651acd453e1908eb4867f0cfc759514d8ba60ed28a5c2631baa075c08e802c9c6b098c14c907d05f20a3c0248e34a2930adc15788c891cb122c47250d9a1b2219270fc07b078e387a566cacd09462b627dfcf0310fe219c21a88709e073c0c7df88609e07110c7815147909e2154221885aa28b02bc0f4514384ae0be258acb1d163e175c58a514182fe06ca185cdc70616152a89fc2b90aae01fc246820ca27b0ccc5aa513b8ab2419a89cc62501f944de1618a849f2b125c7ca4ac3856a3d8a546c02d181a0cb485f4a7d951a29f456151358b1216041474e23877605f434b42438486388a677c0d1008a025466784991b7a33ba688cd1105860b2c40c4d81807a3602899c5d302cd35ee0648d7a846708cc673907d04b544c62898ca6a25f10f42218a529d030d946214e2984da382202dc03306d2016a118c2311d01072e0e581e88cb3010432c4acf860a2b3a298c1711c5114be29585310b1914a6294852ea25b13141dd8d74985b05c4616512b877a08bc30c512981820162893c22903f544961c884b89a6b123c2084363879a0d8a66bc6ad0c69193606b8d3483cb0ee418183888237090c76583cd004a02d2008c17900a209e4007861919ae193400981e4801f003c008811aa24703bc07849cd89ee2732890c16f04421a5a704c3091c1139d606583da95ab08a473a4acf86e63b2a53cca79159e2b5422388608f971f2c3e884430fad447e643911d8092044288dc8012233155c42b51178aa61fda52cca670886296288aca59057e28a2889d11313920b2c503511385860afc4db49cb93960b0c15f89b8a223108c20e858ca21f271c1658a04a21b13bc28c510b823e44262d98430a20b12641d6405b818a016c8484d05817234121ebd10507ad441e1c99091220b1a9434c8388a1230e4c8484d75818a35d2678ccf107ad440e0c581369a2334444035101857e0b0c4da50ff8fd61f7c0cd87bea1fb07a414b4f9185863e4287dc2b7055e230a72fc1491cbd37c66f88eaea1f3122c2468a9899030fa464050f787c210e41fd4c73981e31cc60550f58bca37b26e7c4591b9d43ce24a833d076543c622c8ee0a1df1a1c80a50ed815602a416b50eb80ea01e410c447187ca11c259ac145166943a603d80790aa1439e0a081a09f670f7c2bc8fb3217d4396872848108fa231a872c8c909162892871d0e3145e121c46450e3890211ec4654f719ee2121c2408a60a1c3121424688ca87930f241c750df8572121c36d4c1d983a1422377c0dd02f6045a2fcc5f90ddd43763058ea8a1b705e45c7471b89de1c6a829c0c520a54366221887ca1af16c414b50d589ee15327d4c5a51f51434e1578c28a1a3108462150cf851e0a4c0c690091cde048a6edcddb1b7d354600e8d5097b70da45ed5007a00e00b2822c3cf20894336165859b1c7f417c71f8ce2a197154c6e5505f83be417a864c0c3018e032c57c4aed82e605ac57641a38992068a863c4a11d2543160a38035017602042ab8ea89f1703740b68f8a826b124c09a469b892e420a192c30307121a6c1924f7780763dda861c04b081531b674583e118d94306165825d054d40ee27b903aa17f125c2084eed87d23bb285ec5611b452c9e0a3813f164d2a0e2c18a829397282416589caa17705bc064861e96ab12542094b51831e12f2590cb2116a205045aa50b9804a0d1a85bc0e1022d38b67168202a16b062409b50b3878e0a92858c16f0bf50c2e1858346a15f38b463450ad805e0162855c07f1005429e00d90a6a15309741544b2980e201bc59450a780520d1a852c6910c25428e47384a111c942862f084ea9aaf03246ab509f917222440ef890c8473072411c81e6a13b02bc090509b9f1a06040b0418781da061a570cadf158a110c5705099878a0c341b150979a6642561318299009209d2849c3c3077a133a848c3b907ad423e2438e129c8310f4720508d891e17947774e3b87c210e471d508b821a321a7a2c2b71e8942262c585850861421e3ff84430ff1) (ReplayFast.packedGroup 6 0x40407d820504ea099c3358b87028a04945ea80bd0e250496040810101f609d4133866b170e321c1028b690422339c5e68bb9196e07e45f140fb96ba2d2401a808116d20374080812517aa035c1198bb9196e2f8c6cb862d195604a407d412596ba2d2401a8b69024a070c6108e1918d22ee40578be304f208e45c3814501ba352c65d4239820204be6ce8274824b2d245ae808102022f340928129828a2e1c33580f304e9049610380bd16ba00d45b480dd0e25044e0808045025e0242040cb5d16d22e8c0808c8704ea162c2c280811692333c5ea918f018e2e1c09f8cd9161a00c43df82ed03de04945f1408182da03745738035028e02ec07d8cad05da189416e860d0c8e020404190c5034208144608485025230a2080cb5d027a321c11c82751746099c0898b6902022d24168803501760bb45f1410199b20402089c1010472336409d815e820308e45d18c87027a2d745868031018204045f182ed02262da2176c16f01ba03ec656862105c218ac5ea8d9719ce2ee2080c23904ea099c168810105010b46659815e8503321c16942399a5e08e2080c2ed0202179c17f412f96ba029405180d1019e03345ea8ba3161a00c4140813d190e09d42c58585025e2ee468382db17c50a060678ba316ba0334586803101a22f5405b828116d213a45c380df027e05ac07d8cad0c4e0b74170860317c6334c8378bb88503033c5d18b5d019a2c3401880d117aa02dc05180a502da2d7406e8c8704ea36745c3813f195a0b7417082d117c508e65868239190e044e6cc811284732d745868031190e04f45b480dd0502040407d8b870c42189c31586370c0608e45dc8d0319a62f8c68e8bd48473327411c8be31ad62f32140cb5d006204f406e80fb0c4e180c312860d0c42013c13a85850b16321c0a78b4900da02e48b0808101060814094831b17aa2fac70d8ce706322f342f58bb8820309d4133858b190e04f45ae81ad034e04845b480dd155a2e1c03b814f169200d407d86210c4a189c315860d0c0634bc586828101721a748b0808117c6040410290db17e60c6c20a90bf08c52ab65568d2f16192ab65ae80dd190e04f401880fb0c42189c31586370c061a745f18d031ad62ee411c8bcc8d3b0bac5ea8cd3024b32745dc4113990e378c5ae8b8701be01bc018804f04ea099c0e2813d01f6188408980b70172030c5a48bd5008a085c1198e1b005a2ee45e683010bd5044e5ae8031027a2e1c06f80fb0c4e180c6438de3022609d402c810117e61094092431b838a013474e410186d604040268bea85032d2458680b916ba00d409e83650502366469e815e85032c345ae828116d104a606e80bd006a03ec31086250c5618340408207179a30848578bb91b2e2f8a02bc36503ae015c0328b0c80af09d40eb8c871bc6099c0e9805716ba04045f980311ffe0c041338425123e380c18681291df22fac5c38bef031e2e8c18d80df17ea04fc67e80fb0c4e1a72080c36b123e2faa02bc05716b903fe09081811745015e1b28065161a00c402b810101fe04f406e80df16d213a45c34057840a0d940328b0d00621894313860d0c06015c5d18aad169202e4040813d028a19ac5c34aad86ca0194586821717aa2ab476040578c4e180c312860d040a0d940328b0d006203046d280571692085c5ea8aad83de2ee429281ea9353210c42643b187623aec1d6499193222ab42ab89a8932315542a989909ccf13bc73346c589421b122eec59d094217728c9c1f7055519be8c9866f1fdd46b609c8137235700a480051a98cee1b0c154857d1831469e4e48553137d46961829010a347110c5bb50b984d200b427f8e6e8033006485c4f5f857e33b2192c3b9064917de2fb8f5ea34312841cd519f89422512809c6cb0d9219f43929012a21712cc8854f3985ae08d479c466783de199a676c2e519da338a8cec11d01ed31de63b90a8928b04b42408944a2630134898468185861a02696cd2d057e0b2c457519b87d237aa8ccc51d1a3515de15f870f184619d42bb9036a027404c81b5197943e121c462519583363d128c9c2bd215146460cd9014a2fb16248bc508f8336423a1d0d17d0b7d089e1158227175d0e6e15f85fa872f0e5c1cd83a11699463e079813888330f942548418a31b0b2c670518b859631f235dc59907ca127c35d4f7582d63dd27acc5531eb1336e0198cdaa31305b408c4f5f89063d7a886c5972219001e0ba800683cb0e4c0f25185891e4612837c28920dd31fe10a8c7e9fa712547e95161817242b278bc5e11e2d44160ab9160965301b4594500984d64022753c3cf1d4d2fc61db8bf08d8b120c3625037855e40da7d8c4bf1f612c3e23e8b0ea07f0c1481f4ef398860ec21e6c54b0aa20f3477950e7819e36a285bc3c5188610746274c838092320a7bac0bb21cd3d560b990b699df085c6774f27808e0c1c1d483469bb7123c22d85e109c130162f28f5483db08fc0f646d7890a0c842218dda8dab111c7ba86d50dae1b7c3808f271ccd11be237838522091a5634a8c048ce319c413e45a78b4e461e27781df0a31417e2d2905e99cb0ddc76544cf863e31b220dcce51d350f9e24b8eec833f0f842cc8443090616e482c86ff0dfa1c1c35886b90db243dc745841b07ce133c01c816d01f60324312819ea30b116c2064e5d9cba16e27bfc481025a)))) (q (q (ReplayFast.packedGroup 6 0x166c165827d182a32541e18b3902f612fc54482b30b1e239453d8da50a0607ec25786d10cb917ee5878ddf027e2dda2f6c2b91ec509fe2df86ff11d2230c1658c950ab23c2c53a889b11ca3d8a0a1c3e3199102f65088e3f16a602f4404814304fe20b42f68c5119d917b647384e599da131c74c427f96a616fc2fd827f0dfe1c2433b86872152428c0968a3f23222a1a0a1c8090b362d4c71f858f0bda10cc0a184e51486234433c8c051476154c5a48a3e89cb123c2f2843319da064c7ce84e48287123c2f28b53142a27f4461870b03261394112849d02862832385ca151b2e1c322f6cb530b7e1bfc33b881b21521c2c2df86ff0cee42a42f688b1825a21122bfc55322a9050e2a9848d184502f65088143116229e42198b531c7e26b42bf88e1017a28f42458f090aa628ec6028679893a251451f40bd886633b40c982250cf229bc2a980bd1e1119e62198ced032608942458f090aa619e40968a7091c32a2433cccdd1e1e19e22bfc43311c623a44688ced03260894470857f137908962f28224935b17945a9858f142a283c4fe88c309161c340c98f090aa60894506470d8d021c3424e8553180a2832458c143086628445a98e3f13ae26b445889d1201e122c4e98945093a30144e789bd8aa63c2213fcb5313fa230c7978a12828728440a189bc844b124427541438b362d4c71f85bf0bf6325437f86fd0e120f0c33b86b10cda1a1c40d825d19ba430413f827d00de0384112870b1e5a33dc3e388411d5a050c09f90f6937b38fc4eb89ad116226f44e885950bf6122c1d0849d22aa064c0cd8553142e2752508ca1118f634be2f38d8c98f73b0c53c8ec318f634bc16585bf0dfa304c423903910893a2e16590391f56369478589849a5f28447618a15141e284c2f386b7184a283263dcec31422275c4d689d1201e27542df84830dfe31ec15d8da512b241dc0c98d2e9b4b0ac47b14d2fa01e16fc38386d913aa377c4e94c7ba01e27542fd84a113a5285e27389ce94232024508881b142e20b46978433092e31ec4d44d2f84ba125c60783a10dfe064c33b904f206d285e404881b1c7e284450b882d027a17b42198a41821a34bc7704a178bca3692508c8091c7e28447618a41142e04f453c85ec94830abc50bca5d148230542508a3e8bdb09746078c151fd60e8459c86ff0e120f0c33b8687218240dc67b821d0bd9284671f8ec3142e284c2fd84a114213946047849902c517b606385ec969304b42408e5095572aac0478b4899d712646754a899e6a2a22472c8e511c6122c2408a7a9c7f3e444de8f91059627f2701cc431b45378e6c58c4e9b9f121c0f34dbf88f2175220dc43d083536966c68b52951f30342064a8b951e3ccc5454d97918612045084d7f9afe12342438a729aff239c24288e09ad710445fcc3ed07d62fbe0eb8beb83a600b25a9d0fb16a627f2093c181024d2fa605380b103612d2624b840d07da40825a2cb4917d20e541c98b4497d32fa41ce8b4696932d245f7839917d52aae24b840d08260fb41f583471556011c5fc4d4b882223041f4846895572aac1a34d3d9a7a3e320c3c187213534be0868d2e9a832fd414b4d3d83123e4a697c58b1f793476190883e8837127c20d4d07a0ba1bfa5a9c2af056623422bfc48b09122382281c59907c22d4c2dc86ff0d6215fc2818e8a8daf0eec1ea46b789120c8436b85730aea1adc75a4d039eb236fa50bd00b142d33f61c290bc99d7023c7ea8165070a3e02669d0bd0a85239623e88e4999732147d18f96999315fc2818eae996f0c1c1a34c9d9a8a1632628c19b108d19ce1908a3c865b0cb43394c3b8212400a614c0e502452fd6891812297e717a46654bd58b2e079a5e6c1591bd12e1e2e9856e96d31a1c5424b5d821a2302597c2af1e112c362bc85088daf154c36b4af18aa613bc82d4aed821a395485f4aeb81f22dda573c48f1ddd138624784e0958f120483d4aad891e373a555c04b1d412a6e0268d9294eb0ac4159889a91e7152c2a8823d1c59090627782409183125c2094713857a38fa378c3950de101de03b8f0c8e1723440968a3e8deb17942b7469d80da01cc597466b80de3322089c4c90225199e7f084e28bdf16442c98ac68bd7123c2094531981a104218dcf99200d0c4e1898d4086330b0c15b870c86030ef41ed42ed89d6061427042418dc6142211cc4851ecd07ee0de822503f508ce5768af102da2baa0fcc4ff040215320f3c58f19d5071603c8ef4825301bc3854125882e3d52089c3b9019214c462841018312367207fca7515320c7c55540fba02230ea05ec48d0912238a040ca9b09161224479405f857225aa00bc3bd1e35001e5ae8101010213a45c380df00de321c13a8de304ce001c5ea8ccf1c36339c5a48bcd177206f402980170242015e0c681811afe17ba00bc03504ce08140eb8fff0602005c3068da501fd001e13a82670102321c0038be3031a0482003c27504ce321c5ae8101010213a45c3805702262d240a28007179a427470c405784ea099c6438101010213a45c38b5d03ae015c09080a30302017c5d186f5161902060808b5d16d2020405e8bd5190e09d40898589038a081410a918f179a2e1c66c8b0d01f607e45dc81e70482153207dc0c3043a2f8c64e8bb90cce334a05ec0810202333a040cb5d169200d40408b6901ba) (q (ReplayFast.packedGroup 6 0x2bec57980dd0072031c09f8caca1ef15342a7807b1a892b4e0ef8ad297db2fb428150f180960d22862c53b0b96161477744dd88ce118c26e8de48187087c0614bdb97b62f7a5e3cbc71605413e0248c450b1a320c27a81dc978f2f1c1b48bca9f9f0da45dc45f3a09e2e8a129c5131f9d07be05d85f28187030c0f782529f9f3f3c1a44b7385662dca861c029003e044285bc52322d542a605280af0365428e15987f2941f098c2d8828f059e098c2d88a0ea13b362c625916aa13703040d2508f83f60be2846c87f087621c2837c8e704e94176245847d1211329e0268ca699ab02cc66a505b80ea01ec1d7504f86d22e7a674c275009230ba481c52b052514162c987150dc60c7c282857919d1147e28f901888ff121423f848d120537ae2478deb0bca42341768c16a05b40b4246847f114540b644e84811315403e447847d1119235646a848114a9402e486848115b1401e4488481129d318e526832114ad30462238a0b18c63042801c31716193f6e84c83ac9f2322e424089f28e271c4c7c8446188c22eea0a1c6b102853f5e7e28d6a9fa710e46814ceb96ee3abc07c8cea9f8f39dc57e4f2d89163f1a339c31d0ce5284e79682af14253eb65238eaf14952afe10a83ae944f2afc7d68fda943f289c6818a1e95232a5421e8a909f8f11f446b4f2d9e5a25f2241c08f09053ef6245847d0f9d3ec64188443106d1f363e8843d0f992bb65768a9a866b0cd455a4aed95da39341988e0697a707bc5e94fab9d222cb46044a9b821a2a6c5764fa5855e0ad44b44fa392ee0ac44ff4f1b81923e2a389c2b7055e22b207dc4f101f502f62db80bc8cdf0abc33746b788861ada180c0cb06011aee2cb87128833167c20c409b887a1aea007c09b001d068e06481a298df39346374dbb9c9a3c6a34ec06f0d3917be2c785ee88df11ec2374483890636ea7cec30d216d3e662c885f08bf316942fc4e898772441a369c47b0da51b3623d8e88802f088c00b409982ee1b32007c099001d35ee0639120845705c46bd4011845600420d1c17103453cde3e98f371071017e7cc82b300bd3e6646382b1113d3e4e15a82af0fe51f163e282b7055e1f0a7c8c9ab056622ba3e2c7c5056620627c6c8d9056628127c0c2b5056e1f027bfcf7f11a60ae44bb4f7f856a0adc44e4f679ece27fc15988d29ecf0adc15788c486af0d5c7ff4f59863e0c744274f3d83ae3e9279acfc515d93cce1398fc6867f162c7e9826511ce0cfc7ff4f31944a11ec5134abf9f5a2afa770c48710a90cee19d832b11ce303487844138816104c1f588e699d70c5c675490b92160ae44d14ecf9d9e233415c89709d9f0ac415988a691b7236c46682b7140d236e15782b311b53b067eb887a9b9b125c6e64ebb90f6121c3e948d191a2218a74ec33918df043485f81db1dc12dce1f284a91efd2cd6767848d1d752b4676090f915a12c9e2278dd2950f0cec024841294873cc45214973950e0ad4157897296430dc42184ad396422c9c59a8b7295173a745454acd959a12845694a418bca11646378a409b9b04346e64ec1a1f223ea59ccb391d82236a454cf3311520acc4b94f3385720ac44674f2f9e5e22a415a88dc9e5f0adc15c89809e5b0ac45024f1b821a2bb413a833b06563ffa787c2b10fe93c3661d8fff04e93bd60d382fc9dc73b8c243848d13c1132e2e784ca847308e44a1848711153bbe13a915722393b8e459848511713b860ea8c0c9d9f241423f88ee9d830ae44bf4ebb89022a8a750c91d0bb53a7615782b512e13a4e22288629d17103c298848f08d126765f484e28227014c08949959f62265423e899c9c7f3fd40884c6787e2319a6cbc481091a2a92686c44308722a7a5a9cb5314d1332687f84d50fd5327e511843d144d31ee8978a5f0872295a633c5b320592d4e3ea819b10f903ee27a80fa96930d341d741b7814e02c40db48e191c221b259cc2b5056e229a568c48911e12a2e4bf82b1140d2a2623d848315752a1e4c082b1141129ee21e886e94eb3b3c43d410586560412506c55320c5093e162824e927724ec50682b30572259a538c02b003e0772521cad115ad28fe0d382fa83a307442a74a2f8532450a507ca0f052500f601e8410942f2ac47494a15a2ae0fca509c2b512dd284613a88b1223d283e13182851a1a048a473c10f11cd283615b893a93af11f42418a2e93ab430c20649d398e213aa4e8c59508f6128463349cf856e423a4d6c0e7027126162548e8e928b155479e48e98532422a0cfc4a3033d19862ab866091cf041c01648e5849633da470c43910c52346245847d1209230e1108e2291630394149489ba012407220dc19b083513e67948e471f710fbe1f784f8901312844c2470d981a0cb2385c089068d19e615a8f088cbb0acc1659039094204b48d487208a0702f442641fb8306327c0d940bd942202f440481fb0cba19e4385881b1516211415982cb0bce163c2818b490aa61954539470ba1ea07ea33cca110f8d19762df86ff0cee1f1c40d82cb056622c4854427f889a466a0fdc809142209fc0fd45038566467a13fcee3103637741598677116233720fdc809017a28442df86ff04fe206c0fd85030b7e1bf416586ff0cee0acc66e812d192a15646098e8b150d140e33b82b3151233720fdc5bf0dfe19dc15990c119ba04b412e86fd0cda) (ReplayFast.packedGroup 6 0x38fc6748da10a3e0a4a07dc057002207ec03285ab0a76178c6468eef0b12162c29a834d11e5015e144801100ca015c83e909501f607642f386550a8616cc17940fb80ca015c84a907d051200442d98263064a094c67480fb1c7d0c961f48107188a413c87981dc84a7098c7774057851200442f3805706620bfc17c818304a60d34192811b823615ba192c0cf075d094e2f3801100ae0be417f818305b6159c2b74057851200443978057069a094c13a8ccf064a0eba129c05704ae0a2424d8f7900920d3412983ae80af095c39782550bce126c00880650b5e0d646358057096209d41e8858b05f611ac71084308963004412b872f00ca16bc24d82711dde09c4615904f0b1a039407dc46b01f5126e72d828885e7098c71f8ce912050a2600880650bce0a242d58c8d0a6a0bcc131911f19d20fc48bc43df94e20d72144c01100ca0a2412b82f320fa425413185b307be11ac6748eef01f638fa1efc5b304c60fa47378c451a9d0f460c8846b21110bce1798aee8623407c186831118aa42ba179c2890bce004417980b118ae37ec17d42f38512004417982751c3616241888550864b013448f4311a0760d32179c28904ae1cbc0878107097242f48b7835d005640ba178caff178d0a262f3801105f20bfc0c181b3014242a403282f120fa425413185b305e630bc08e828907d2433c1888c8285e716cc73d829285e3179c0088cac85d3351c38c427984f20ba41b5836d17b10ba65838367160909e65ed8b0882bf089421084e680ab12646de401180aa0a7c55a82f300aa00445808d8680230bcc02a872f00ca004406cc2791cd100461798299053e019402a811308d629e4139826d04aa326c17482f1082a150c2b5851501b2361c67783df08f2057c6cc84290a06004458a42f380aa285414f8ab482270fa437c405b880e317a02ac05b0e5e01941368ccf00aa076c0ea851315aa2d24032826d00aa143c888805b00ca1cbc178811309c609e625984b118d5044e139806500aa144c6e9805b0936361a02ac05b0532339c667827304da0ba4179829f00ca10542a185150ad636f423c81130caa45442358a7901b20f7c653842908560ebc1c28b150022211c422884d18ea2102008cbc708ce146c02a832504f2004440883d1102d146e3f687eb0fca17dc3f8411384ae150c1788fd10466374c089432598020da45fe42338a3a4442089c0d9093610a427140d98b5e3162061c3a90a92086202dc0650e5e09b450a851b0a2607640ea81db15aa016c06c80cf1691016e50a851b053e0194397826d03b6075456a85e70baa0a6477382731bae34ec53c85131d4a076428082dd05fa3b34061805b01b302445a4405b9dca0e4406c83ab216a2c5c08980330466016c1928bc880b724d449e89371272016c63a423396c22eb45e58bdf1a922e42089cb0916062c6458e8afb1636087c08940c3978e3b2c014864f216a2c5c1198bdb0066030a50ac29f15e6150a28dca150a3606bc0d4872f1ace3b3228dc0650e5e09b428d81db03aa076456a90168a5b13dc1f7451b8a360a7c2a1806504da1074296451b853e150c032826d0e5e2dc40e981d70a352dc650a85e905fa1cbc04b84e301b230fc7664b6f83aa2b5627883ee837b06f456a451b9e16146c1f7452d8a5a3b3250aca1515df126c6de43ef9e3e0fbc0164adb869a39f46e34a1580ca09b450a84f304e6144c8888dd2942b019413684dd053e150a26ec4f719010cc6567856e85a300a41a442678fe2111c3f540658662099c735806500ce39dc00d81ab01aa44cc16882fc88cf2dc45b78aee86630cc426e84670a760cc413384dd08ce2c046f2446784ce119c234810d15b62ad40238e5b214913761988267142a1372580c49709320d0a50ac5e7053e172c29d85851f6a09d4086834289bb36f41988267092e126455a83428663179c2ea8267092e124c231833104ce0fce29d8ab486630cc41338497092610dc2f383f3190e09d42c285cb17d90fce1988267092e040c08481591bd229c40ee83f3188a148c1af433184ce125c14f826d0a86147429185210b1a362c7858a1484cf099c397829f09ba09cc58081d50a26076c1984b0184ce0a7c14e8542941f3b3c78449a9860a00b22f6c2b91e1116d624685ec86633034745429d8ac2380a133c4dd0bce175414e804d0812100c13a872f0b0a099c1328fff0b9641cc1988cd2853b137487a85e70baa0a742348b01021e041c13883ff1352283c397904f1c3a14cc2da4e1d8a863b4c81d4a0fa1ea11a4580810f141e14cc6218e1d1b8d283e6998a0e935343d40ec8e4f03f645942a1429d89ba43d429a853b053a26a40fdcde903f6450a14ed07d053a10146f74a0f941e150a833cc991c660be2811c871095221e266fcccf19bd39560268346995b423c17f49a994e20d7a421c84313512f167ff906e9087210c8464b019caa103a57fcaff16020dac5e24aff86da0d9c57f44dda046137417890f91d99137681185e7195a41f413a858909ba0be40c1904305b5137681185e704ae15ac70d84dd218a419a656c049022232b46c78ecc995b095c6565023a04643e62b1856106c1408e7669023053e15ac70d9067a076419c2a150238bce37a417f856b195a09d470d85890a9932b6717804920460772579c5611d992ba676990f6846708cc5778ae91612))) (q (q (ReplayFast.packedGroup 6 0x154c23f8912919f090c00885370aa6338c7a886fd182613e483c882889f3243445e890715e2233a121caef048617942ea847909f23d9c78444f98b9a179467186fd0e12304c34385e31a4e15645e38bab0a6e13e42b78a511256091467d4bab8e121a1c37e8c130dfe1ac42e690f50bca13e451d8bab148e0c7c7d64bc78b9a179464489be978b3c2423c8dc8931f263c15c88f095df2bbc1218f51002214dc42c4aef978a393c78585591a4e0aec83b81a983522bba5e2c5550fee090e12185e50baa43d423c8553122616542dd86ff0dbe142c1908df693db11646f548fb848a1982121c9ed0b36154c2dd86ff0dbe142c1908f510022372429b90f508f223ec48982b3145506be7278f0b228637a42b181af048527b600885370b2a43d42a98f510b7627b437f8bad8642412259ccb391e1116662cc8fd29757291c2228a3a97233b843e44b71891a244a332c1f7156d07860f0866496df22e415989b496c32aa424388f094ff0c7453f46f99eb21be2374c4ef0dd12d260148c6681b313f406c432d87d60cb22bbc2af0aed130e15784c2963b03246164b1986063a22335c1730cd517de22185f6962f12844c54b159e92431a584cc7513a20e4c75749139226079a583c44707a60c741b74b058b6e451a581c3210a15246648b8d0312312bfe4b290cd12e10d5688d8355222d266e08e91789333156483049798aae3c22450c9791142266c4cc904095f72fa48b34af581663242579c58722f9042e24b801b02164082578c2cb207113ae2f48ecd09d60bb4577c1af1acd2ba609682aa874b12341d249d38bca40c44e94ad58aa615544ad4ad18aa6155448b4ac18aa615544b4895b218243340fb903b131d2af68709196954714dc00843ff8baa0ffc64e462fa2ae159e3179021008a159a544ca891ed52a6e2cc8e5c95132f5486c47fb8ff6200a294c5291ff929161a68e7d0a9d251e4a387f086c742641b1854e8c5f18bc5eb4a2d9582340c5544a1f8b36287a4f4c9e91a062782374c5a503be1ba47754a1583be28ca4fbc2af056e22224c9c9931049276629e8010936307dc63949af86422bc24cbc1d703a62f124c9c43d1041106e75d89c913ee22ec4fa841b13e11fee3ff843d0ff5251e3f5843d0fcd122e80784810916251a337c12d0cdd26268ab8ae8920740844818f568363123c0d884e09307161c27e8347082124f62a6854f09fa0e3a49cc04302211c36087870d11cd24de6b3854c926b155444e45f3820e043c01683090be5247e7a88ad083633f840d849138ae60ba244fc89f091612044c94439993e10e42218a2c9207011c2b3489f913e11f445148fd95122b6423e8ac091e71ffc24387c091d7154c2e848dfa34e4304503855313fd2356880910e9157154c2aa898c9087154c2aa87f68f63456455144b38aa615544bb4331866212cc4c1471b8b221c6a259c33109650c6652289d9063223aa3b8c33321091da67a88f2e8e3312247b04671880e19c2188c3110fad0c965d58bad06d22bea144c3251ed108ee1a68289005608ea37cc8411a3a2122338d0c321e1193e2198d89108506c617681b109d517ce08790828bc7178c16582c313fd178e4d782bf137d159e2b390208b0b2a947a88aa28acf02540518c928a3f20f4157882a85b302cc16c423b89fa08ea28dcfa51f45143e2d085db0ce21c8a259c2b7115512c625885530aaa2622258c9970aae2a5a24dd05d157a120447e43f39e5a23521efcff7057e0b0c4d843d18f621dc43b443558aaa4462198c2b9056a237a192c2c31dc50c4643f819b10790bce628882c85d3164479d428986ba39f41a680b303a1094e2f98af4847740142a541fb9f7a3b7a0d3d0e9063503661c6855080cb2abc89f891280af0ae415887c2802300fc02b83f30022015c06c907d01f6425472c806481f7179c5e685d480cb019406c85b300ae41f40818263212a0044699904f08560a4a06cc05700ca03ec0088e4501b22fca07dc057002203ec2f385d504ae37a48a1815b0432069c11d82da8237074c0eb8f0c81f7015c1f980fb0022179c17c8cd5023614d41ef411b8022015c07d85e705fe069c1748065023609d42c58585153611ac7d0411b8022015c2f382ff02b236f207dc72f14e2015c00880fb04ea30ec0e381091da62f7207dc58b04aa1614716858917b9015e02b85e90022019408d907d212a03ec2d98263183607640fd911f19d20fc4179917883f73cf413f40fb80ae17a400880fb05f2019408d85b304c6425483e81fb05260704129901909e2320471f4253823601942d9801104c6015c0fd9097052507ee03285b304c6425467483e904fe39bc622851103b903ee032811b0b66098c02b85e9002203ec17581fb1c6a09fc60d81d91e7903ee08d80570bd2004403280fb03f716cc131909520fa38fc6748ebf0525046e02b85e9002207ec17c82ff035e06a408d41fb80ae0044032872f03f606a4635825306b20d5456d425388aa0d642a141fb80ae17a412981db00ca004439782fb22a20a245b78dfb002209d40ed806500ae07ec8d581108513004412b806500ae1cbc61585e905f616142c490af19aa0c442a8425384ae015c5388065002207ec2f482fb1dde162c2c290af19aa40ec1ae41fb8bd203ee226848f09d5015e008806500ae178c2d58c8d01f641f484a82631c5e) (ReplayFast.packedGroup 6 0x7e42a58cb70a6115862c5831a820b041434d4517802e15840a185b718120e3403d85168ac3005c2808c2509f215a44c4455b896a2b345fb45178542046a27cc49901163c52269c49901163c4a153c38d00590a2652a847b14ad07ce24c83b31faa0e3408d4143802e179c0a181eb892617520a1c5e7002e36340a18011002e015458285531ea214dc86c41438bce005c6c685e70022005c02a85370b2a16e437f86fd0dbe19dc3618c1305120a9c12b81f30aa607ac2c884d302862c5450f44d3954a28748668940854f15542e68ac1123107ae0f58a94851314042838df509da15e451687950b0a340c55d41f399c61bf4609859513d2202c58a8d0313cd07ae58a8a9281c71554174405f825a2c3a00bc0e30a0207ac8a880170a2a35a42b084f7217a40ec76281f9070a07dc29b80bd00be038c67186ff0dfa1b7c60981f30b9a173c1538f8d088e39946fb849511ce3f5a0f9cce30e121a1c37e8c130dfe19dc2ca805f03e6176414482c31dee3ee460582e502e20f0c06382230abe19fc26987910f1e187a144c59519c61bf460985d90e0e1b6437f86770512111c33488ad234222da144c8d513e622e457489b483e7338c37e8c130dfe1b0c02f828903e628145018d1120710a264e288af138e26ac0968472802f005c2ca85bb0dfa19b4609805f01c6454414482a78e260adc1579149058640e446541cd8542265a00bc5950b761c2434386fd0cda304c37f867700be038c0f59151040a1e5c1b28289002e0b0c7948fb905ca15640e68ef702e2031c794822307860b0c2ca82d3054e1d1c27c855f0eaa19fc3de861e854f031c79482231dee0b0c38f82a709a71d5481c88c8854f24a43c7879103be2c745e1401786ca16542dd87090d0e1bf460991510722005c27c89f9232226e200bc5bb0e121a1c37e8c1305a617642ad855d002e0b8c74c82e5018e0a9c3aa85dd116d0a9e4f988b90efe1e044da84a9163a04b46618b8d09d22db200bc7090d0e1c1c36c86ff0c8234b416388d5057e052c0cd877313660b9c00b84d28513017c0719151100e0a2450488dd14ca1974534428980be1fe468885dd125a433450141eb83d614dc02f893b054e16542dd87090d0e1bf43368c130dfe19dc408828905863bdc7dc82e50bda031c28b89a10942269228bc2c30a2e1c7e6058ff320be1c7a28bc96f0bba25b2144c1eb054e20442ca85bb0e0e1b6437f86c30d62038c28b828912c622544b08f65191e066c1c28e2b12bd20462ca85bb0dfe017c7b88f630fe90a9e8a880e283d7017c0718797207607dc0f588111f0213dc28a805f19c61bfc37e87070e12304c36c8687054e3ee40f982c31dee3ca411182e5078605c42af80c70cfe17b43b187650c3d17b6561824b05a90a9e1538f630bd9204602f893b00be3dc46718f090dfe1c1c2aa86770db217b4860896683d740ec85e84f70ac212442f290430ade080c4e982651f3907360f58e37039a15323fcca05125e235482f47978a0216dc2a145178b2a16ec38486870dfe1b7c2aa85171dd633e445e819b13f1145e4918517110d19a63aa85d7208117b64b1889512b2255c4b084470942410228bc4871e11095644f8239866627b202fc01101c634ec11c8ce30dfa304c38286ed0a6e017c785855904aa0acc28b90c712522dbc8c08a368a2f19a44d942558b2a13e42778517213e431c2f688b680bf08e407185e70caa004429b8d3b0b9a338c37e8c130dfe1b0c36f825505721e5c3ff805f09da141a02fc79507c6017a3cbcce301c634ec11c85cd002214dc12a82b90ff9095637e8c130dfe1b0c36f87970ff2431c2ac8ecd04aa2044731838503a120462bc85068ff32294775890c8f2f228c77589068f2b431c4cc8e62854f3e4424382a6898f0c5c28442d5a00e121c7b942a788f622da11cc23919c61bf460987050dda1bfc6de801108f23d8c7848537054e3c2c2ac84c705aa19a48638a37230224a2334c927230228ca2f6c9072302223a263cce30dfa304c40790c710210a9e67186ff0d621b0c38386d901c636f424a82890ff2338c38386d90dfe1b0c35885950b221ff43ff844323462c3c6ef8143027e225a144c89512c625744b084430487468c587813f1bbd08e669d80e283e7338c37f867705aa43042ac81f70a99038e1448243119e16542f18ce30dfe1bf433b8c1301c6307c2bd8d4303ee3d9c1538abd1225038e67187090d0e1bfc33b8501119e0a242f18d270ab23a641e182430b9a038c28a90d503ee237c67682e302e2031c111855f0cfe07cc3aa84c7116631cc46241f38f5e1eb430f40e38b9a338c3828653119e0a2411c85e31a4e3a641e182050bda129c071875512561e543cb89bf14a2077c2ae81f10cd207ca3aac19b19d9038e74c84a71c82338c37e866d0e0a194c69383c311661d5444588f111a6300c0ef855d18c2093413d80e3197d17b667187050dda233c121894313c22aa40ef910c899711e46de4289802214dc12188cf0472338c3f187050dda095c2f384cb1016179c12b8ce30dfa304c1448b151549132e4f08aa909de3d247d442898e0a1bb4277907f1f5108e64678243047217b47bf884312263b8c1448f6919c6132c3848b69131917b62808aa3119e090c2f683551e123d445b045ed8b9a3d444c74239911608e448b8ad10bd9233e12188cf0f8a)) (q (ReplayFast.packedGroup 6 0x1e9c5db839507111e9e0278afd06f6310a3d2c233177202dc2fe86a307aa0e741ca8bb5176e310c1ba90ad15f90b6e5de817100da2ee41dd8233016e0b6c1abc6970d460cd41ea42db832608cc0278afd06f61e943d3842509c508ce5dc80a706ca08cc5dd836d06ce2bf45da80d5019a034c1828acf17622cf45c9835b177e13341118893177a0b6c0b88c4f06ae10ac0288b6691272ee41198bbb06da2bf406a8bb106ce2ed45678bbf04460ef41b280a7060a0d6c20a80d3172613340668b3d00da02dc0518d5d16ce01440b688ad1a72222e4088b5a85b72ee41198bbb06ce2ed41b68afd00820c14050826901a62e4c26680d509c60b6c17b88d517650d5e5dc83bb00da02dc685833587220e5425c8bb68467029c119852118b60cd2119cbb9016e029c0508893177a222c5da8d1b060a331c28a8233082a10945b3817b11362ec406880d7167a2e4c26488ad16b6012c1ab48ad828e32d482a42db81460294050826905b5226e5de8bbf01460294050889b167a011c13482db1143175c5d9489b97722efc1118bbd077a02dc03688959cf21b3c2af488b91162ee2449cbb91de22ed4445c36918b62bf2443c36b10872b3c5da4811827a0504405cde716f51da668282070e33151c5d745d9a2c22bf2265c083027a389219acafd17720da468d8bb4859f1a8c76c421789960cd410b85d9059e14d429d876911fa289c4728f5b1dd517661678a7d19c61c2434384cb042e0cd44728768866b3d7438c8b6b132a0cd414c8c87212a074c2ec43358e323d745b58995066a202c53e8143144d202e38c84791bdd1c665b5871914fa26547ae85cf042e1da43fdcce31ebe0afc37f8709032619dc3438e5105c6091409591931cc11da64eb8f308e3311e46f2453f8a8200fa19ac3350a7e004238bc497021a35aa374cdf120711b9624f847b0e2e384c36481930dc9196e118903a8be30fa438c91088bdf0a6c2d680110bde14e414845ef9cae00422c2c9bb0a2e444a2b3c355141d13e6300916081ef161c2c480f689ef01c46b6409981be11b404c4331a0ea06ac05a429d80220b4a147ce8322e108f614d826c841b0b2c415420980220a82040c9a3033625fa03fc4971fb223041f6890280cb30742df4049809214dc03284f70b6245b2032c3e9053901260a185010b6e145c27b853721d20a84086849715da075c2c240458a7a15042f78231009201140fb88570fa644fc4004049846201140fb85011da60134024853700ca27b4593854108fe01fc84a823d01021554489828f0aaa1644104824b1079020623f85910a020d543fd85f10e2e1c0436c88a11d36200a03fc47f0a02005c4c88803002e16443eb82b9041a01fc55784ef05d1019602282310a0214dc2c881f70662150400b89910102200c03282b9117e1ba444943318462011428085370a823b4c84a823d0662210c48f8912866314044c88080808b14f47698337008a0ebc1da85470ba6386c2b7423d8b9a1da41984231846208f427c853d1da508f632d8ed30092006c0e182031c36159c11e8b868cb714f4118c231156a3b4c02282311d86202c55a8ed30092150c53884f7217a00441c790272102196c899480b901613e4769480b84622ad23fcc35d0a46313c214916a846308c40528e18846300442ef81c30462080c2b2856e8ccb15ec3328d428f7b164c7a94339867231ba1cfc5910aae1b7c32f86db1d1a0e7c1074797855e1c523cac45922791e463f284430fd5006600c90a71aa238a23c7c6ff0dfa1b0c60987948f030ee41c986f68cc300cc02c905301822e5a136c011054214d413680110cc20a823b9cdff133a0d821a0c16706820592359c4971ad519a62f08c1a85a3006c16846618b8a45722c0c5830ee500f60318d9b00790ec6643804903aa0ec47cd42199b8233fc10c44f584961982275c19b206911be2d6829087ff160457943b18b0e13d42d98269133600b21c5ce77075d0d060bf9032865f16cc1d842ed8922116457382ed071612f20d6c26b03590be618b846e85df16746f94293865e0d0413440818102312417484ef159107060e08668851f0cc487f859112aa0be448d8947128a2532144c5b1051105662f3853720cd047e2d9907d04c60a3c149811f1bd20564177411f823e42540ee8ed3038e179c0e8825984b224da149c2630b660a4c08e85e720fa42541ff8ce885f70a3482b82fa883f164450642ff857e128402f812d20250be64aa848711250bd62478459155a0bd427542cd9d22302418b83850d650a461318291190e074c16642cf859e252423e894e859f11ec7e4429184c6455c80e8c99192e0a44057c0af024504261318c870212040c699901c859b0b3480c88b120390b36148828f228a30a20e8c77f05fe0be40d582cd03a1047e167811f05190a2e20f828a876309ac80641d1816a359c7a081d08717029c1c583b08eff0b3c51f47738b0e162c44d47558b2212244d74719823a42e234ac31d0d2a399a1f0c3e10e3103fe28080ff064229fa38fc495075911fe23f8b908e271efc24087e880af015c85187c08d37343454842899e9e039480e421795020a220f9c32903e506b61f8919c82170224085416389262fcc6e281ad042e32a40b146699ffa38cc2b746418b66098c0e98c87218633a48a585ed99320a4a2ecc1031f5516164c185d50ad2) (ReplayFast.packedGroup 6 0x2ed482985fd0c560504266816d172610540bc4141a0a6181c35686030d7e11243c084150281079606980012095018e000836706da2ed457e804b00c500f606980f317762ee400081e506ce0db45da8afd0802102401e41e581e62eec5dc80d3096e073e5de81ab898a211a0d1d04b15f905e67aa8d9516f5034e0798bbb1772034c1b98bb506f62bf482986070d5a05b43c08bb7213212e42908391177e0ef437b416d899a13145c98bbd079630e2069cc8f06ca2ee41fa800106f60dcc57e8bb507ce00cc82984b922be17fc5db8b450d16034a079c37701e504666628afc81e72ee408c839101e505066218bb682332ee42038bb502020fd4000884720962bf401990530bfa17fc315868b064600541818bb71886434420a8425177a129c08b8b66820300041b48d8115f903ce2038bb500020e7459e810d22bd03be0008cc481af414c1c983030c6217fa068c4b501a1034e181832281a33c145de40cd8b02313205bc0bf19e2020a052c4e916f5027677c8b66810f0ef41dd8bbf208a2ef201bc39d006d000e1bc8002800b336459e400380ce00060008b3d019a2bf40688bb100062ef40698b93177208cc0438baf042a0012043c04f00e20872002c09d014a03ba000c003177a034c5c98bb909920eec11980b700da035c1ea86a50d461aa43058649000a068c0418001005e08ac57e8c5d1762091c0434005800a2d6c0698b930146204206bcbb9073a035c5da40059772000c5de80d3172613241dd8233016e00d40a38005176a035c7e0808281af2ee40538391072a0a945db40d3813a029c05180a51b56035c59e8bb101a608141038baf01df073c10140d381de183405180a5014e36ac59e80d315fa00bc5dc80b71b221bc40428bb5176e0e4415240ef814602940538dab167a034c2658afc81ab03bc2128ef8800b0e747e08d5a80073f8404e8bb9082a000c5da80d515fa414c2fe86030c561924210842f17762d9c0028f5517662dec86d817901e62d6c0808d95172504062668efd027a3bea06ac003176a105404e8bb9016e028c06680d3167a2e4c210842f17762d9c266816d115a2d6c06a860d0c1e33043248f551f9a2dec09e8d9c81ab2ee46ad813d02823b445bd40039772000c1de8acf177d000e00184211775000e00180d5013a0284020830504d2328206ac003013a2bf406a8b67050e328206acbb901aa2e4c00283570c69001606a8b9302da10541198bb9016e46243798277000a0b4c16e81e481ab105404e8233014e028c0528dab167a45842fe862b01aa2d9c7aa8b7b020206ac79540d5813a0a1c0778d708007029c05280a11766000c59e80d51726034c7108bb1044204640bc864c82332bf4027806d046602dc34b85fd22c103565d9819302322bf406a82f703de0dfc5dd41ef82322bf406a8bb105c208840b78003167a2ee4266806d0e6a07ba08cc16f00062cf4036841504662ee405b804f005e10845dd84cd03ca44a42fe86030c561a5c32482c11eea3bf408c8b7b027a033e2748b66800708cc5dc80b7019a03440678afd17622e4c170816f08422eec0f28003059d07962668d21225102765dc82db09f202741de83b9177e2edc214842d0a8902760f28b3d06c22eec3d38afd019e2e4c5dc84cd1aea19845df809d10851986002800309f210540f28b3d019e2e4c0688bb105b6088c756864d885e2d9a27ccfe105b50b3e0278d7b059d0d5e3568ed8813b0d845dd87a715fa079459e80cf17262ee426680d117620b6c11986610c06181c32486ad06021e045df8bb7061a0d5c04e909b05ba0b845d98d831db614846be41e589f22ed438c80a1014e0b6c052864d172638845d887a715fa0d845dd82331772458468285fd0c0e081c34486ad175e1c0c5df854703ca2eda27cc7190142029c16d80a50c9a2e4c7108bb10f4e2bf411984f91a091e961dc8bb68e330b6c5dc83910f4919363d38afd005e0b6c1198bb9225217fc305880b176a1c64326480b8f4e2bf40178233225217fc3058bb901460e746ad8ea911151e9e05180cd01a62cf45c987a7027a051c0a0880b16b51e9e0668b3d17721e9c5da839d06c22eec0698b93099a08cc05b8d5b0c261fe635683dc8f4f0b6c053830506ea1fe23d2c395176e0e748598bb48e330e441ca90b3176d193605b80a31d52222c041436185b6029c2108377216e37fa16dcbb9014e2ef416d84c517760ddc2ec90b706c117661bb8423083a378a27cc205040e2ebc0268ed4899708cc27c421d843a2c7216dcbbd05b6132c5db85d9167a034432645d9977a0b6c2658bb70bb22bf406a864d9762088c10e8719177d17665dc83bb046602dc6b9823322c1132e5dc83bb0466132c35386a50c021a643268bb101a203542ec8b3c8c9b088c5df8bb9159e07945da44cb84662ee405b83d5072a2cf40688e7517610b6e5dc8bbd07760b6c59e80cd019e0d5c57e8b93177208cc05b83db809e1a9c35186010456000c02c435784662ee405b83da85b72ee45de83bb046602dc03682db16ce01440bd835685b701b45dc8bbd077602dc05380a501420b6c5c980d30c9a2bf45d8804f0f4e04a47118b7b176603b457e802f176208cc5dc80b722c217fc303860b0d5a1e9426547a784662ee405b86a307aa1e96180839d10862efa16dc06d17722ef41dd82db082a1e94344822b001a))))) (q (q (q (ReplayFast.packedGroup 6 0xe1c25a8bbd093e2142094cbb900122d6c01a8afd1af22ed409480d3072a2edc074c0e906e2310a094cbb915fa35e45da80bf06ca01a41828ef1176e2fc45de8e17072a18343098cc10d5a0f6425f81191fca14d4234411980122d6c20a84250dde2d9a088c001075236a403d8307023638c2074c37d082a00245ad806921a210945de8b6702f62e3c629860322c20dfc57e406986ca0004034811101d101a61b28001177a04a40348118825304a425c41338a66392c1a1412986ca310c20a83c500020e441d48bb9167a02fc1dd812516ce01a4099412580da00245ad800101ba05ec65f8b8f043618b403b860b1d522e4a08ccafd06ca310c20a800916b600c45bd84b907220ea45dc8133167a02fc5b3814502ba020a088c36521a2012c5dd40ef818e34a2017d131005d03ae1c88395068a011c59e40e7860a0dcc1ad83b717722bf40048b5b006212fc6ba8bba81cb00245ad818f030a062c5b38b9316f604fc7e6402f805e2ed425f8bb900062bf401e8bb7010f0ddc621403da0a6345c3c0402f80122d6c0178b6701ba2ed45dc8bbb007a018e57e90530bfe32ac774403d976a2ee45dd836700122d6c1fb837b108100be01781811a5606045da8bb9097e2bf482986070d5a1e045db90990a4614745fa402f89c60f2c5a84009807a05a40178009176a021c5b380e51772055c0738ed715fa018c49c8b3c81cf123c13f840b20ae138c0c78c16810f2ee40778afd010e039c5bd8009176a079482983bd0bfa2efc3158d8f082a3d52043c009176a00bc5dd8001010e0d941b581a2810f021c5bd80eb02522e4c0048bb5005e05a401e84bf0002018430186491eea2cf403a80431efa457c0888117865a265a075c009176a05a401e8001022e2ef426d8bb902ae33cc57e806301d62cf208bc08716f600bc5dd8001024a314c301811900122ed4080d053177103ae60d915e810f3654043802f09c600f2043c1691da101860199128801300240808afc80132ee40048b3d00c20cd4031c02f17760db48b086070d5a180c32480b902d200f425f83d507760ef41dc8bbd177e2edc77d807b0ed22dec5d88f75010e2e4a004c02f177605a4000915f07520e445dc8bb70772040457e80c506da018c35386a50c021a6402c800907110186182802f1776000406d80e501ce2d9c5bd817300c22cf41b98141022e18d4356806301d301a457e406382d22ee4000915f005e2eec01e84bf018a0db40a64061860a0dcc0728b6701ce2dec0b980db005e2eec01e84bf0282045c6608c530c8e180c7ba8b9300c22bf48b0804b86da2ee2017c169007a03ac01781ef176a012c203830500c61c4482380e909223bcc81e84f11e3d07be5dc802f0002331457e81e507760ee45de90d1176d00be000803d02d2331457e80eb167a00bc05c84bf06ca0dc402c8bb9176a181c0ab87f881d72ee401e800102d2457c24880eb08b21134203918281d700f4000816922be12446628afd01d62ed40f283bb177a135c2ea40eb82d2010c182837100c60d2407380eb16f507960b4803d097e055c8298d170ded05e66cd8afc82d33b0c01e414d87220ea43d283d482672ee457e836d084a2eea080c00100960e02069d161017235da01ec03d176a0dcc069405d82e2032435386a907b61804324916100ba426c59e824901c3333c5d8403d807a2eec5dc800101c22ef426283bb02022e4c6628afd20a6336c303813d0d5a055c37b4101800205340708bbd007a2eec5dc810116ce034c0928c530c06414c1bd8afc820300040c08cc5020103860708b9319e604ca0aecda71ea904ce00080e1172606145dc810195fa04040d940e181c212dc5b340e181c204a60778afc81c32ee401e8bbb099a0324069836520a6180c30386490d5a3f3409e815707b900f65dc800101c204640948bb517260324069836520a6181c356813302ae00f45de84c90dad055e0008391073a457c59e403d807a430c069842108ca14e46be413382522ed482986030c922e4c064803d027a35e459e815302ba2dec0b581a109922ef42108de508c904a61be80d281c32ee406980e106fa2ed2070c0e119e62bf2070c001009e031482985fd0c5618dc08084d903662ef40b4818102fe060c1dd8b6716f62ecc7aa80e1197604a41648825093e04ca080c13d02ae081a069c03d0002034c5da817920962bf40808b9308c610545dc90530bfa18ac2128b671eaa05365bd814d228104060bc80d3176a07940808bb883cb079400882f30f8d0796000904b15fa07940698bb5027a2ee40f782079af22cf20f7c15d1bc907960bc803d08d505e65dd803d14f205e42ef8e3882f32eec01e843681e7355c5dc40d3809600f438880d300c603a407984f11e3e3fd42d4843f08c103ce1828ada81d703945b3817301d603a4182850d189e313437d8ff5076e0f2c1af8bb717722ef420a842308da3d545dd8635098a1b44257406396b2012c031871081a700f402583050e22034c01180210a6639fa069c03d00961c441828e0680c70c14613403d977203cc5dd80d300c600f44234141882a105c1ad83cb177900f60a083051772079457e80f31776034c01e8b6700c6000426684c517262ef41e5818506b610540bc8b7b1eaa314c3019161167a055c0d94179829a3b420a0c1e515fa2ee40798bbb01a600f45b3806307ea) (q (ReplayFast.packedGroup 6 0x40058afd0062030489480610c06089c32481c501ca13345dc400b80122d6c5de804b177e000402e8bb30106002c01d8227038a062c5bd813f01be05bc00a8bbb1772051c32280871679002e00a8bbb000a2edc0048b5b00a2002c5b38bb9028e2cf40348bb507ee0e4c04a403b977a012c5df83cf00ba2ecc0b78015177600145db807300122d6c000861d0bea051c59e80750076024c09e813f01222dec102818b016a08dc5d882e104a1024e0b78005176e01cc34b864301e5012e025814716790186027809c809700545dd80610096024a030c05d176608bc0b78005176e01cc0048b5b00c22bf4027803101820276652912880c30184043cbb500d30dd473b406180ba2ecc117816f002a2eec0028bb700e600245ad83f700c22bf4034805100162d9c0438b3d00c602541c98bb8812b00145db830300122d6c01c83230d1e189c07e813d027e0292043c3991abd01a60028bb700e600545dd805d176605bc117806115fa00245ad806900c62cf405d839921ba185a034c015177601745d98069010703245dc4069800a2edc039816f045e018457e830300122d6c1fb80390c32185c6d686250d1a3334321832307220e6459e803b1b3e3ddc09e820501de348c5d880131c4e449c5d74061809e0dac0608ca500c1017600a8bbb00122d6c5dc84cd00ba2bf40188d7480bb051c59e801517762ee426680c9177a018c0008075187e2efc0c88005176e0f2c05a821b046a2ec418086ab16321b3c5da855f060a0dd46b24015977a00145db8ef1176a2ee4064801506ca0de457e9053005f181c3569090802b00242108ef107960d6c18780151a6a00ba00ace010a6a1084234400580122d6c0028b93002a04a459e4015800a2e4c0438bbd02e212e45dc80051726021c5de84c9077603241c88069176a020c09e805d002a17f4351905307aa024e57e806386ca39da02ec4b9177200145c98087177a13241dd80c90722018c7408c4307aa0de402e8afc810f00145c98bb90192018c2108651016d020e0028b9301922ef404184c90341020e0348bb500c6191c3218601002a414c57e8379188500160318bb9000a021a03bc00916b6036c06e809c800b01a45da80150bfa414c0028afc802b018c315842102322ef2002c005002a00041c18062802b020c20a806d00c600245ad800115fa02e400a814516f60f141868421084a01dc5de8b67043603740bd8cbf078633945df4083810e018a034c063022203a459e406381da2cf40318bb5075212e2031c093027a020c0348b7b00c62ef40bb800916b6037c0768b3d17762ee43228124812703b459e80830076018c5de806916f62eec0048b5b0002024c1d48b5517722ed41b384c507ee0254224844b082a105c2db802f16ce1f2c61a813f172502560048b5b01be1af46558d23027e0492041c06301062ef2031c00916b601a45bd80df01da2cf45dd8001012a0ea41d58bb9176a018c04780e115fa03140678e0c824b30cc5c940e1812a03b459e8063011e00245ad8bbb07522ed41fb8bb906ce2d541d5806916f603841bd88e281c300245ad8001019f04fc5c981851d71018e0048b5b177603b459e809507522ed41fb803917720d9c1c8806916f6037c0008063012204f469186290d220c9c2808d9280c700245ad8bbb0076018a04ac3c701da2cf400080cf20d20252067c3c720d2033c5da800916b601a45bd80df01da2cf45dd8001012604f46918621024a2e4c0ad80e0824b00245ad8bbb00d22dec06f816b0c8a2ee2070c13d078e2dec03d80090002058470f81ff175e07f45d98c3f1279033e0768111167901a60048069177a062c067813d025d033e5dc8bbb01da2cf40348bbd078e18445da800916b60fdc01c813b16ce440c0a78b93099a3c6a034cbb901da2cf45dd84c5019e03840a78b9302e203240d0864b0d5a04945da80690c65049606484c502e2068432586ad06ce18ca070c0cf01da2cf45dc80831776131424e800916b6367c1d48bb516aa0fdc60288f6819f03b459e8bb901062eec26283bb00122d6c09e8d9f07220ea45da836701c20f543538cc120e2033a070cbb901da2cf409e80cb01c103b60048b5b01da04a45c940ed81da020c5de818515fa2eec0928b7b002a04f409b4125817200245ad814522d205040348bb481db04d45da83c500fa2eec0048b5b177200541ce813d028a2dec0bf80ed16ce04945de84b9037612ea092c0bf0776105c09241358002366a076c17f20da310461a80ed026a37420a3c00916b604a60a38014816f0f2c25c839100122d6c6218365097a03940c581850322190c3258b7b17262ecc356813f03fa2ee45d7854707aa0ef45df4083977600245ad8afd006244b45dc404186d600de1fb8840802b2ee405f800916b600d40948bbb00822ed41b383f71ab600dc3068015227101060948bbb177202fc0048b5b006a0004182814d176e0e541dc8083016e184c1b2836d0d5a2bf41ec80411a6213148088bbc829b01a40008179028300245ad8035224a034a094cbb90252050405f800916b600d41bc8421084a2ef45b3811901ba18b43058cab1ab6020c07e8bb507220fd40208d52828304a45dc80bf00122d6c01a807d06f2310c5db83950772020c30486130d121ab41ec814118623bc45c984c91779050625f837918862edc5dc8bb5075e) (ReplayFast.packedGroup 6 0x2de2c889ae816b13cc4c140a585863a6204ec64f14f102660f68000812b0e8441240938532321c84a82310efe07440818d4504b1021e1998c8f08b20bb48a68f7d1946199a041ca85056a082c34140098dfe092c0048f6280c31174227805d10e2116443f874f08660df403084971d3a043444186b30b2221e440185550dca0ac4415406180ba1174030808710061554041408780c2117402e87d7089e21c422c887f094610cc0ec88830aa6216c24a8f651b7a0e1443c883d07ca066c369406180ba11743eb844f10e2021c0ec88830b22018443c408780ba117422c890f0fae113c438887f0946167c3a6874b08660d9440182b90a7a220c2c889cf0c0a384c6118d1f107a0ef40648193032e0aec11785e705fa23ec04f40838a7a220a030cb731055017629e805d086616fc37f8061089e020c3e9882710da1b0c68088748107021c4748082810f0184227886d00ba10cc2df86fd182620e48b888268107018422780830a7a21b2041c06100ba10cc29e8813094630544134077854236ea031c333092a1164227810d1a66455c75981871d5632cc69e406180c2017421985bf089e018c7b2838500d2208441991a110d101a637e8c130dfe1b0c603882322e220d2031c06100ba10cc2df86fd1826113c034804900c6125c37f86df0aa63cd40868f331f6637d42c3878f10ed01a637e8c130dfe1f1420f806390a220bc8b8881c80c3017421985bf0dfa304c37f85e71b1a165472d806104ae2c547c7882310a615fc3e740618a020d5402b8dcf083e1f2202ec43308b2113c4358e9b00ba12544398dbd106e1bf46098985104901762198459089e21ac74d86ff0dbe14f443d88550aa6017441b8e430fa201246fa887c80bb21542a9814310aa209483c88e90fa1016629d8c78809f004479c404b90b642ac3eb4041a04e420201ec53d00770764299823a80732f4c585403785661c52019c19d206a032c173403187c633aa017cee7000100562a08010801713bc07140098aaa1bfc38287090dbe197c1cf86530d0e3a3410781f519f200cc0a480d2800b355414b40038152062c07b802c8003000400183731769000e0058bbb00020d940048b5b00062bf40188005176e0fdc06b8bb8801700041b2800315fa00145db8371177200545da400180062bf40008bb51f9e00bc5de800b00022ed40018afd006e04646298603020100de0058001176a00245ad8bbb1ba600da017c00b00022ed40018afd00122d6c21084291776103c020400b977200145db8001176a000c57e9053007a17f425f8689096a0e1c2508bbc8003000c57e8305000210541ad8bb907962ef40058bbb01ce0db40d5400b860a000420a835b1f063f940058b9300ee00bc06a80cd024d00be1e58bbd00062bf45dc80c5177e0edc28a8005176e01cc5b3817b007200bc5d882230bae32f45d9827719a900e60018afd018a2efc0028bb700e62ebc1148894805f2efc1e58bbd00162e4c45080b105d636141098218800300245ad800315fa013c0058b93000a2edc0398001159e2efc1e08bb9018a00e40178ef1084a2ef45b3811901ba05ec3168cc11c2244ac27b860b0436088c5d98baf17620bac12d820504261bc459e402f805e2ee40018afd17760db40e78bb900062bf45dd836d007600e4017830500162e4c0028bb7001200040c28429107e06cc7ec80ea807700e4017800315fa2ee40628005176e2b3c5df83c1060a00245ad8031072200ec5dd836d00b2181c35683d5098a2ef46d190108077000c57e8bb9018a00145db83c100122d6c027800b172601cc0008ef1084a2ef45b3811901ba05ec6608e11225613dc10d822317662ebc5d882eb1c1e096c60481b680730344017c039000a30f40048039092212fc5dc8005176e2b3c5df83c100162e4c5ad802f027a3fe40a784db16f602645de402f897e000c57e800b172600bc1b685d509be2eea01cc4bf00062bf45dc80c5000a2edc5678bbf078200245ad803100720f2c5de8d75177600ec4288c3719ae046201dcbb9000a2edc5678395167a011c1854039860a00241ad81331a35000e09a837b00122d6c5da8005176e2ee41c9800317760fdc1b38039071629ba01ccbb5000a2edc5dc800317760d9c00483931ba62d542f5816d14e500be0058b93000a2edc0048b5b0062031401e8059176a181c35683d507220e548738b3c802b414c062802e8017002c5dc84c90192051c59e8039176a000401d83911b5204f400a8193000a2edc0048b5b060a03ac1fa849702c204ec5b38f8b00623f1a01dc147167a005401d804f1f8d00ee0058bb9099203240028bb7077e05c40398d0b028e2cf401c8bb5008e005403a800b177213240648005176e0efc0b8803b16ce012c5df822304522ec45d78ebd027a0f647e581a080970c1468c8f830b5e149c215915a807700245ad80dd00722ed40058bb9099203240028bb7077e05c41ec86a70d5233043249055022a41c40d2841504ee2eec16e82c1198e0b645d94039802a051c59e800b177213240028bb7007a3f1a00ac00b177213240648005176e0efc0048b5b06ca0dcc5da803906060e4c01e83d515fa1a9c1bc868d20d62eea005c005176e002c1dc8bb8801700545dd804b177e002c4438afd028e018c59e400b80962efc02e8bb302de00545dd8bbd000a2edc039800916b6))) (q (ReplayFast.packedGroup 6 0x188a075c01b003e400409040e991021f4c569881281cf0c9457c836b1751039614d854108a209b2070c7c10fea066c3ff40df8cb239ac6e940dd9c9a1c5a06dc5ab04de0c246b191531ed9035e15a85550cbe397c828405780ae14d40044057801220a406f80dd0f86035c02b80e10b3a208c2c880db086601a4412800909421b3468f81930336155440c917f0fe5037606e881d1f6a0022070c069104a11ec41140df81ba20a40048559103a036c2e4853b104e3b142a080cd0866208c06f881f22c60d7a06fc31f1d5e090435a40dd905201a4412800901be033429d88270d2a208406d800908a2207c034882508ae0334362882281b701a4412800901ba1f0c06d88190f8a066c2ef8c85100a038434040e3904a0386250882281bb01a441280dd0932125c40e8823103e1b1406680df8a82002206ecde5001101a600485e100d2036c0f587c481b70054004406980121504066803d104e036c40e80091bc21f0c2468c4700d1036e334800881af00543e240b580c20412034c535105100c6247833b0825002601e80310dfe1b7c0048827016a01a406b87f31dd620a41318299002216c48ab81592039035e03485e7104e035c03482570bce00c437e8c131056209458a882280d3209c05a80091056036c4128993103220ac00488211c820b14251827700621c1c36c882300d20f946ef8db713a20ee454d80c90cd5036e2f2882701af0024410882b0baa306c247881d0b32207a05ac0310dfa304c00488211056201400b814310323dec76188248013002402bc03d104d00c6671882a801320ac67186ff0dbe015c05a85170012044c1f483170a1213b47364009816a015c00487f3103e20ac67186ff0d861ac4411847d00623b0c5af4009903e20ac05a851700ae126405d8ce30dfe1ac436f8fdf0012175440c85e920fa208c5af8aea816b015c4158ce30dfe1b7c40e80b50fe63f7474680cd0642373440f40b5903a154c02b882b19c61bf460986ff0dbe1ccc05a8805028620641508d1105a63ca408d8f350ab213f440f854b06420c1c5f040b5903a098c068881f021a125c0eb8dcd016a39ba068c5531759015e4158ce30dfe1b7c39987c3002e098c02b881d0aa616d43f98df503a6075c296882880af20ac00b82630e66034402b87c500220a6484a8c8f0c82074c29640d18f8620ac67187070db21bfc36186b101a2207c8a8882516be17ec41140d19056005c3e1859501a2079c240882281a3323c1f485b304c61ccc2aa87f309ba075c7378c9d020e04748d680f6819f004441c40cd819a00f442440cd819a034442680cf01ae0abc40d40d789de034442685df0baa11e41748553107e3ed433491530f8e211c420884505fe206a068c50119c61bf43848c130d0e02ec2db873b0e72206c1578f5f19ee3a3c7f68249049a0f0c0b8861f0cfe157c28a854280130ad400440cf8a6a212a066c0111059031606680c51e4503362508a54818b12fc10b8ce30e0e1b6437f841f1f62424c50086c30b2a1e743cd8e9918ca36d411782a3217619fc2af8f3f072611cc52a40c18b060fa411e85ca8177031405d849900aa1f7c0608dc90fd503063f480c10fe2338c37e8c1309423a3c3ee40c581821fc405d80c5007a1fb43f18ec30fd6107c6ee40c1817637843f580cd0fc6121406040cd8bbe309405d40c1818214d43f740c1807a1fb43f180c5019902ee06085350176122c3f287bf018a00f43f687f119c63c2437f85530d861f8c8a887dd0fd6017c3f440c18176122c3f280c5007a1fb43f780cf0fe2165c6718f090dfa1d542aa8c130fc61f648a887eb0f2203042f38257162a1fa2060c7eb007a1fb467187090d0e1c1c36c80c51e1215543df87df018243fc66490411b720b9c252824e819f1fbc2a087e100221f7c01e87ed01761f9424587bf018a311c3f186690fba1fac17f87e8817700f43f680d70fc202ec67187090d0e1bf460986ff00221f7c3df80c50e561ca406087dd1fda3a3c7af8cf7093a0f0c0c981950332088c27386630b6a1f8a060c5b719c61c1c36c87eb04ce034205dc03d0fe2033c0609163017503063f887db019e035c00887df0fc21efc01e87ed22c614d43f387ef058603043f590ff090e128c21d82ee819f035c067823c81af035c2a087f081af035c38980c5007a1fb42db80170532338c78487070aa61b643f18c8f04721f9c4a387eb21fe3c6206bc5410fe21c4c0308ce30dfe1654062803d0fda1cb40f38f630aa61f6408b87e2818b00f43f685cd018a036c3f2806101ae1fc467186ff0dbe03743df82b30fb903767e28b5c81b7031401e87ed01ae1fc406d87e30b321f9c67186ff0dbe45cc1a987ee81b7036c3ec82b10fb9036e06b87f1007a1fb428b80c50e5a1f7415782b30fbe1efc14c81f30235035e2a080c481ab173c251843505bd031600880c481a711146e540d1a1fe377c3f440cf8bbe033c32a87e2819f14ec3f685910a6a1fbc2a087e122c6154c73386e1019e41343f440cf853e03163ef82af0fb903062f087bf082a0b74060848d09161f8c22d84e1018a0892060c7bf056e03043f180cd988e15043f040c185ba168c20a80c1018a3c5c6028ddb0fc210cc3f2831f18da12a43f440c597d234da060c4911fc6428427387e10866116c24e84cf0fc902ee29a829b08dd02e61d884f11f35) (q (ReplayFast.packedGroup 6 0x1a7c67e83a2810b145c0a186b7147617dc1f18a4a80ef00cc0a185b714ba085c28b8a4d18c6432c430403382860214019808b18f601dc4e186fd182602fc28b814301aa26fc8c689fe81ab050c2cc89c1231a280205fc08b00ee00cc28b8143149a16644304077828602140198517002e16dc524807714be1adc529408b8116005a019c0170066022e0a185b700ed00ce04285950b761bfc10b80bf0dfa304c03189bd0a2e035434d87090d0e1c1c36c866d07362ac429b808b159a45c401989dc81ab145c0a185e3104a338450d40bf8a2e050c15785950b761bf43838c130db202fc06b886107be338451140bf855e20941578a1901aa286a042c0bf018a14dc04240d78d6e2092062c5531ea1021606b80c5017e085c2a980850aa61adc5978a2a81af373400b40c5817e154c0a1801700c6031407983e706a60c5c7388980818b050c06b8861018a02fa06bc0bf0aa6050c1908e710d6e14dc53440bf8286145c03180bf149a25dc4df8101148e110c2df86fd1826178c81c8a4a817f005c6e680bf06ca018c10b853701ad00ce33b82af057a3fcc7f78c0b0066078417140d78a2e035c4ed82c31d32128454940d78a2e110c2df86ff0dfa1c1c3618c130db2035c4f287790ef6277c8638b0f13a2377c2ee855d02ea419206bc4430b7e1bf460985950a2e0b0c81c80d7055e287206bc4431fd616fc37e8c131dee129c38386d921260b0c81c87090d0e1c14376851700663ee41118aa50f561ea48c38662817f145c031898d0202085c29b808b8a2e278416180630f5a1ebc0a185b715523d2c74c8d270e120f0c2ae8687010a17341718ced018e05c433181df054200ba042cf09055e2092031c0bf00c6050c474808b00c6050c67186ff017e02142aa82050a02163c7a8907d0532098c84b80d709ba0a2206bc8a911e2418c486408b80c6050c2ca80bf010a155410285010116004483e829904c6425c6478f51183e0a243e68901121a15e42518dc28117018c0a188e9017d018e05f8555040a16dc06b810519c61bfc36f8113092e140408691572042142c045831716ba018c6a54113817e035c24b82050a020446086862e820b035c05f82050b6e039e1508aec81af15542ca82051276079c7b88ce30dfa304c042855501ae224444484c309823a3a06bcce30e121a1c47290e2817f039c0a182050a0241f414c909701f2098c05f82170aaa16546718f09183e3d4437f82b10af21ac421c83fb051228aa05fc2170aaa02fc073801120fa03e406b8f5105622d7c2df8f430dfe15e435883fb06a628aa073c0d7056a3ec407380d70b7e1bfc36f82051dd614dc4b940e7842e15542db80e70cf22972073c2170aaa16fc37f8da501ae0ad47a184ed0af227f437f82170aaa3994430878f14a902fe10280170cb6050c28b80bf01af165410b855503cd02fe2aa82b51ea229a452d86b714a1021609e80170572155410285011226121c1318085002241f414c90971e0e085c23c80171ea215cc2dd86ff0dbe142c18b8eed0512402a042c2b90aaa244c67186ff0e121a1c16a8f7101ae33e2040c0810aa6021405f82b916e102fe0428081017e224446c82b50496338c1cf86fe817f154c242893b122502160408553010a22942ca84851276079a042c553091a244c15b87f48103021445389a312fe02046088849017e46444b840bf8d0a1c047a58537134d02162ab839100a32a9c59c40478bce3bd41984035a1ea00d407981b4806b000c150803521ea03cc00180e6806b00d402380f30202000c57180bf1ede09fc02888491afe021400b8553063101460808b370006081402840bf808e2cdc01a80f30202000c1028ba117460e540428051974602fc03690ef173e094c6c883670c122e94825842508423adc6c18b65174e2e6c5ce805111850216424801714ed00d600180f31c96041415080e7008e03cc72581b5082a0814212842109722e845b28ba702f62d5c59b8035174602fc1ca80850c1a33045c741058202374c03ac3051ca9011e0798d9f0202000c0239105020a43bc13f8074820b000c150404780060a8472580f30202000c6cf81b5008e01d607382530a05011e03a90a71aa2011c4d440f387d20434082849702ca023c0808111207e03ca082c10d0209044624b8fb702022ad2082c4971f6e0fa485f81010baa31e40828111003e0c1c2b4830a82230fa485f810102160d1a082c101011e37f40bf8e0b1ca613741a640e78622005c79b405b80b60c941b380e680b7016c57b410186e604048758b2704e60d3c4cb41018422323c1a880fd8ad624f207bc02b09fe080405040f38e1642fa03dc07b054d02862a683c90aa1016e192836d01cd000e2d983e904c6075c73684dd09fe13f40508e4b20fa03cc02d811d035a000c76480f7052e32e46e0854e81ef38dc294854e81430fa473684fd09fe098c26e81d7020e239c62580a1015202ac72790ed1ce609cc8bd8dd481e70fa473684fd04c613740eb85b320fa03cc010811d0be2113c1ae8a45016238dc6e0829681e70fa413181d70b66327403c90eb0ad643da02dcf891939009e08e83f1004e06b42d991031641009e1b9801b0042009c07b867101e6016a07bcb4904e60fc4135852f065d03ce1498511063503be2138dd481d703bc8538d5101d62492077c3e91ba6469421840ed8a26) (ReplayFast.packedGroup 6 0x2e05d885b0b22123415c84f5107a004429b800b110901b60eb81d3016901ae34388e500ad003e00786ff00d900ae7618064801f003c2db80090cee00ac035406f862e0372035c06b00db338c007406b8e6e276437f86c30cee1b7c007806f00e636f403587930f16050c2399095053241f4052882480d7003c035814300da1e0a035cdbd08f200442f3806b00de01cc038829920fa056408f82fb05760aac15685cd0af615f428384750f6d02960378071092626b40d78ed316f901b603780711b6101062d88ff5062600b2007c0d50e8600f400780410f6e02943cf82b70e9a17842ea8669091e1eac06987b280831d342f0800f01ae01043a282b701a61754247873e80830294037807300da1e8c02085531b5e0c8405f86c681af1d34334873c80831d342f080a51bda1e72007c00f01aa1d74020874d0bc2003c3ac806f00e636bc6f6875681ab003c037807301aa1d6423980418d9619f402040d5814a1cdc052814b01aa18fa069c07300da154c19087bd017f1a841d240bd8b2223aa020c00f014a01bc03887511bb21d4a015c06f00e23762007c74d014a3784015829b0056003c037807300da2d1c07a8b848057003c06b806f00e601b4169802b017a1dd41618040817b035c007802b05a601bc039806d057e01065c580d3169500ae03780730ece1e143d087770562337433d86c908e61e7a007c0d700de00ac24e800f00821d9c3c287770562337467a918a8083003c015849d01ae01bc0398071008202f46ec8ffb0cf615d42d086c908ee1df2020c06f00e202fc3b2400f801e00ac76485ad00d601bc0368f9702060a6c1318b2b062a309c63f400f80563b240378071001e010414d8b7c80831e14037807105a61ddc1658b7e801f00ac7648057093a01bc0388ffb057e16742d0859f16fe0b4c0c882d7047e2df45bc8285001e2d8a015c73100e20104015810500da2d0c0a980ef1f2e0b4c3bb82cb17a103be020807100de03dc7fd4041808203ba07ac1531f2d010608280f502a6010408b8f970229010608280f502a600ac0a78f9705a6010207ac1050056042c2d5851500da01c40898b41031203d459f8ec70862115c1a64113822e044c08a41178586343a08ac777057e1dd2089c06d00e20a6c59f410b8a2a4262020c07117322b945e784c9021500ae2a480d70bbe410c101802b00823fc2082c1050a8e041406b806f00da152408981151665044e082854901ae01bc0368113166204562ef856f20863422085c0d70bbe14ec0854113820a152406b85df022614ec3dd85910215044e037806d099215bc8218d0918e22c92082c10501ae177c7da8f471279042e03780710f42284c412876f0f7637642aa867d1b7e1742082c06f00e22e0c2ef8559165201bc0388ff916ea04142648b80820b01bc03887a1104a29ac07bc59d01df14d43a340d781ae03dc077807300da1a745a78de502a22cec5a684c90e8503de7da84b881df035c7cf818b030a1a7472884b881af177c6c68217011e035c06a86af01de1eac3cf878b0f660abc2c9870f0aa614ec3db40ef8bbe01bc039847309421b2439280ef0f0a1e748c583e319961dda077c06f00e611cc365867d00e2376439840d780de01cc03887a10f6a20944308f251bb1034e2ef80d281ab01bc038867501aa1e7c6ec878a81ab1b04037807308e5034e0aa85d4817f1d842d08ffa817b1e143ba8e870ebd029600a874c80bb02942a18c870522029444280bd017e27b4845858301a6174c02e840a81a706d42ea8405096a2b342ad8ba714f62d4a05fc0bd13da321c05288850bce056417d82bb159a3a6205ecc87211602944428409080e0cac1998dbd017e02f43a48996817f17940d840bd81022162052c46f0b5a177c64280a504c603bc14585ec814b177c642842507fd01f67618ade80ef000c08684691555019628085b70286005c28b803300ca125c03b8553014a00d4726808b1f2a0c5c28180bd090a111c1e985bf0dfe1c1c34f86d9074e01f426a40bd8a0200cc2db8143014a019400b8517006a39340458f9500ee154c18b89ef0b76412437f40a580ee154c031801700ca00cc0528987063a39c402489a4814b01dc0318065006602944ac86d50b2a02f2052c1430b3602f436a80a512e902f600b8809090a154c24b831d088e0f4c2dd86ff0e0e1a7c36c83a7141601f603e81931f4d01de031851700ee263458b80630286145c03b895b0b3616ec37e8c131dee25da03bc0330a0216dc28180170a2e01940a18e4d0116125c28085b7006a00cc03b846913a901de00b85b7006601940a185170a0200d4726808b1f2a01dc2238d51214e2cb46a2854b0aa215640fb8df91492286c63989dc81170fb41f580f7021600b203bc14300ca145c28085b7006a27bc2dd87050dda2a7c4f080770b4e250a03bc01700ca145c0248aa880cb00cc28b821700ca21847dd807713c229cc7a684450dfe1b7c3588b0d07f101de28b806510c200cc7dd82170a02154c06980bc80cb00cc28080bd00ee0c7c2fb857908860192042c6df0a1101de03b80330a2e021453789db0116286435d893e8117111c28b89db153240ec4d88a18810b0214019850101790216223831d07a616fc382869306dd01de10b80330a2e050c2db8a5d00ee021452389c1147a154c339859b07a639c42dc8a5b0dfe)))) (q (q (ReplayFast.packedGroup 6 0x325437f86fd094a19dc33690c1037a09f2070c0e105ba338c38486870b6e1f3c036901500110386069883481b7091437a40d791e609548164087810e1e52020caa315b900be06d914901c20acc4938a03008228d42f7802f0a6a28544d9404181c20acc06d8a312292280c3c680d70b9a165400b907d212a074c60f8f5109da28cc5178041057603be80d854a81c3035c8a480db0b9e17343ad88d7120a03844848595002e098c83e909501f2074c60f8f5109da241c29685b111fe163471d804b11e9038644780db0bde00bc29a88b703be241a06dc1d901af035c45182b312d9035e15882b9119103560ec85ef0016034e14c9143057641fc69340cb926a23ba05fcf051d3101de3d891590aaa262a038c277002e01c446d8a0704ba09dc2cd893122264334536903b03ee341c2dd4071817e0b0c13b80170b3616ec6938e990dfe1bf4384866d0d0e032c33b8071122240ec0fb8c0b119901c611183c305863d140b880c70abe014e33f86cf00e201dc029827a817f0b0c13b80bf01a609142f2902a81a709dc16180170b3616ec38486870197236c17140bf802e0b0c2cd85bb1d321c2434380bf232a128448240bf8b3616ec37e866d0e0a1bb44a981df18c215ec28c40bd9e16156443d8f23094225444fa90cd146102e606d823c816b29d4031908680e7129403940b38442032c03940ad87c6128417c8eae814f31a46108eaa814b120436d406b80d62cd204fc541005102760148ec3002d026629e80288107145416181df01322f92007c00f1add01ee0078d3880ef003c73c4073801e027a038c00f0c3d019e0078616809f003c30d404d8916227c54283f28053006c06640258622007e07080631e6d006e0148025003e0c1476e82630022006c02690ed1c11013600f83050022098c76e8025005201340278076809b006c1828edd04c6013484e401b860a3b741318011003632bc0598af50c2a0a5a00dc3051dba098c008801b009f02cc57a835921f9006e1828eff00360084131835d09e20b4400180728053007c1828edd04c6013c0788029085639b2027c01f009e14747f2404f803e009408e9199060a3b7413180ad1c11009600f81c7004900a665780b10245009600e830504c600941ae835b09ba3ac2012c023014e02c41e283cc803f013c014801f04c6009418784fb1b1616b401e8542809f013c008807b15ea098c2ec835a809f01c4765807b050a0a0c14d8263002209dc02780a30162060c0c8806706b6313c27182f1082a0fa41f88a7921da029413c8bef1c29013e0418071053601ec1418011007e0bc420a8ecb050a09dc02785d30ada179404e827903720296007821f08ce016c86481e319862c6c1de8b1e810701ec008835b01660b5a03dcedd04c601ec1ad835f0162149428e8d4080f73b741318083084a107414b807b06ba02cc0e5408380e20a6c03b80ad06b2150c5a48c2680ef01dc1ae407b84c61094888852b21ad01de1318c4d0856149486b407387de13c40ee40719dba098c03880730a860d7c1ae80ad017101ce76e82630bbe14d4642835f084a10748bc4071989a1474292900915063d3c0c6842b024501b641a819b10e501ae32a88d08097075c606402f853e14d401740378b423c02005c06b10ce164c025800b040a015c01b883d057e147c05d874b1d8600f48a8887909361f5c441885b025a02f42a985770cfa434c25584ad05520aac124824d04be195a035d0f50097002c02b8037107a0afc03b8871009601ac039404b90fe015c01b883d10ce012c2c9807110fe002c02b8037107a0afc28f806d00b2216c44180bd0aa6107c33e87970e421994371914e80ef21fc0058037107a147c02b8415051e0c44035806d00b2219c7df885b07c2220a039c00321ea0b4c15081b506222e72005c00b007a220a025c7d705fe21e2005c00b10ce00dc41e80bb00ae200c4728683158611f443c400b806e20f405d805710062394341806b0fae002c44185910aaa2b1c43c400b801612543a7833d03b60754298871f020e01ea005c037107a02ec02b880311ca1a1c341824b057e147c42d85570016220c039886700d61f5c025848d20f6020c2b881f722763a12039c5931ac1002e42d8037107a02ec02b880311ca1a0c2808ac3001612244334037806e2a8c442403793b2220c039885b0aa637d4371803710ce1b743608c1300ae01dc052887f10f22c3c15185dc814b015c03b82b31b661f5a03bc9d9110601cc42d85531bea1b8c01b886709121b847cc403780e6216c4ec88830aa6164402b806b0fae123401b407380aa004443c87d700e6323c0528077102d0296647886707c6015c09684810566083432e8c7710fe12742298c0480ef004413182990b660564508407390f2015c3eb812d09020acc438902308e21b2c33e8cdd102e0a6483e89ad1712454425a400b910601ac3eb800b100501c6487806b042d01b602a883d22a201ac0368057057e21fc604838510ce21e479086c90a6e1c942ee888480db01ac433915110fe29e4166887880d71d3c0868c7900da0cfc0388275041201ac8a8807680d704340368071002220f463c88830176200c03586e71dd6196c442406d98f2220c42d855300da033418e80731fce3122039c06d0022147a036c74f18f2125c030806d150e08c48ab8a711a8a0282038c0612279) (q (ReplayFast.packedGroup 6 0x18604480910a360c5c030806f012a20c44f6801880df146c031898d12ee25a427284c280c3024428d83170a022b542aa83d1096212cc676802913da22ac0cd806100de2272048c51b0a0202441aa83f51e12085c04acced1e123a640c984791d4502462598977178a018a045c5531605022613b80878056005a03fc01700e2272203bc09514cd01be0868fd917f201fa029cb0f0025010e1c68abf01b100ce111822d03e100660148018800b150429e8c8f00ee0014029803300de12546de804280a701dc0378005092a323c25a8ab31b7a014a03bc49506660ecc22c832d00de001469d81cd010d01be0028a410672001464784b500de015403b408388f6306471e84d080ef0b4c03b406f80de2aca03bc2a10b0a2f9a037c0331485014e1508311036a2e9a021c071083500161998c8f092a3f6c0028771011a125419983b31ad6010c5fc840a8087041c13183fd09f5001600283330ee201bc759804300a6041c87b406f800a161c2a68053892a34fa002c333092a0ecc037841107da41f400284d303862a32002c495066610441f683ad07661dc41c68077191e001410180af014d00162c1801d039202440518053000901be1998495075a0ecc3b8838d0086020c4e6806e81071dc40218333092a0ecc0e18c0c80ef162c13480431d6501be1998495191e3f6a029cc2902460fb4208404f8b0e158201dc5bd0025006601d80118022027403240118032004406780532226019c24b8e4d021a03745558595086616ec37e8c1300de01dc0c98faf009d01de6fe8167214e02247938d4501dd01be008801900a6033c03380f30b2a16ec37e8c13136e27c44c2801280a70044029806780e2204a029c0110b6e039c00c404f9dee3b0c071401b8942004a00cc0190b6e004441c82af0011006600880cd1d2616dc2df87090d0e1bf43368c130542204c889883900e231f464a8f1105c602ec1e182232162031c761805308d6020c2af40138032004c41a401980360042009c0130a76006443a401b8a82004a00cc013009e00641b2801b101d006605d82770032019c28a8ee703be004c16182dd05a6177c6128d8d0baa14042a08b010df22f02033c8770a6a004a027c5410199004e045800b002600ac00c40138016338c38486870dfa304c38286ed0dfe19dc13b859500ee006409e806f016e25ec3b5896d055e3d7c67b8fed1d1e05c411180c70786013c03386570c72004c0df8131206d02de0058ce300de006463c80b71d86018a05bc7090d0e01dc07b408b803231e443a406f8016338c37e8c1300ee00640ec80b7092e03cc0378a631596372456b9171146101be00c80b700de023c3b8802880df02dc00c84971b9201bc00c80b701e6002c72680c1011602e2060c00b0032012455080c515b102e667186fd182602e450e9171153902e600c849719c61c1434986ff0dbe154c58380cd1e6636ea037c0b700160064024807714ca292c0378f3e816f006405c8ec303b2030451880190016338c37f86df104a02dc51240c181720764518800b0172338c37f8a1d01a2289205cc1d90016338c37e8c13003202e41578f5f1d1e1fec0c9849d005214dc06084931d3d0306157800b042e2a24429855310e902e600c800b19c61bfc36f807714c620c47618a610d6e292c05bc499011e120c80183b4809f0afc1578ab7055615ec130825f026218f431d86cf009e14642af4077816e02e400581430a0200647a880c100aa01da060c29920fa03ec00c40b9801602dc0a185010172030406bc2990022095c8758159023d030600c800b016e050c05c907d0532058c47484b508ca3fa45fb8aa3159902e600580b70286140400c801110ee16c414c8353021102de43a8059003101b6014826c80b70c7c066404183a60c6a00cc0410a820062020c041001500660208019001500be2a98c48803300f443a8019019a00bc0fd885f00b61104439866910a602dc29a887680b700bc00c885f017607ec0668011106a00a440782c30f9e14142a988530a6a19a41698ee710ee06d403681df1729006600c80110052033401e85df01ae039413680c101be02e40da87cf00da016c2e28fc2817300a4136827f0172392a06bc5350bbe004464680d708b61dca06bc011036a12d43e7806d1e0a2e9a00cc7410032035c202917481af074c00c827304e2035c07085d30b8217ca070c0cd007a00bc2e585d50b5211e443a8853188e21da00cc03d01ae075c0e98c0d01c2103420785d301e2171400c40f1a2ee09d2070cc0d230a004401480cd01ca11442e38281096a1754201887510a63444782831d17fd035e0eb81d3181a035c19f8d5901ca09d206bc70d0b8e1952020c041005214f40208ce30e121a1c37f802901e2038401780f501ee1ff40318f63010e035c24540f792a228c44cf88e514c503d60208263005203c4070829920fa179c66f87711ddd010600b80f5007a27d45188071219a010207ac017007a254206bc0f101c2005c67180290e12035c3438063010e43944728d3b07e503c607880f708fe00f459a8f51013a14dc07a40f781e200bc78440f181c200f403b40e181e203dc2a9885322a2038207bc02f1e1211e46e480e081eb365c48340f183b221d2070c1d9040a165401780e1002e27d4518895115ae01c412e82cb219a00447208acb02022ae42218c0f182a) (ReplayFast.packedGroup 6 0x33a4470834b01420a345bb821515ea2a5c1c78b44804f0014010800903b2005c553801719c61c1c36c8f37004e000c7608a4309a201da013c0171e6e004c53a80308043001400480190042425429e8a711da6077427f80a08043008400280190a7a0d5401a4021800a005c01e8dc908f2159a00fd13507fe063479c4005a2a20064002800919c61c2434380bb002e008429e8a75003e21844d180271e6e33e4533401f802e0064002853d10c6005c00c80050a7a29d467187070db2009c79b801e8043002400b8019000a076453a80d31e6e21ec67187070db2007e6ef80128013007400b80670012007c01084bf002e02f2010c01710f6007c05d8021219a01a2010c0171025007e00b80951101002600f80190076001404a80170012244456f80211589002600b801f10f6005c00c803b000a002445d802113d5002605d90cd0b6e002201dc355002e007c67186ff154e3c244858801002e163c86f87d2803f005c04a8019017616dc00f82a11a761cbc8ab8ee7012e09cc17a8045027212e42a781a901d1007e8a88019017600ec397801f05ea3bba00fca71017600ec00c858904ca01bc022801e8077005c2c7807100fe25944f184f5117500d600b80508063377c03b402b8902004a013d07d01f200ea010c0210025009672680dd092e04341be8a8e8043110c2df87070db21bfc36186b10485007629e8018802f00740108025002e161c1f581d30056028200bc0250a0216dc013801100ca290400b4027804e154c012801d0a02338c00186ff0dbe098c2838df509da00c4702805c8063007401280270aa6338c37f86df0a160c5c28384ed1bea098c37e86b9000609cc2078013086616342d8841910dd00ae03c804a804f009c0128021003a00ac0798d2f149243d4526809b002500ae00b8021003a009c06a882e804f0b7401080250a0216dc00e803519c61c243438027057e349c2ac81f9017e33dc122801908b243ac0184027804a43d401080250a0216dc00e82dd006a286c67187070db21bfc36f8825094610f482088c50092288427784c701b900960438025004e00ac020855319c61c042c780131bee4132020c025005620c4010804110c217940118a188083009401588310042009c4768ce30e121a1c8c88a188057009c00c836519c61bfc36f80210116010402187c90e121a1c01591910f0d010e010802519c61bfc36f808b105d0106010802519c61bfc36f808b105e338c37f86df01160104010885480831794011805680570adc38486870e0e1b64221819b208213ac17282e7077605f40594027804a00740eb81d3004e338c37f86df011600847618b0500562154009802da342015a015c13d04c6338c37f86c3149a1e640cf88330b66013c64e8103035a04ac0294027804e1734761886119c61bfc36f85070af213b43c78012804f338c0108ec310c21bfc20f884e804b034c00e4021804a008400c801d008614dc0138363042a45341d785470add009e108903b06c5009600c802120b600747488517004a00141a781d30a6e19042d9915103ae09cc027802d023a06b47648d12804b007400c85170042416c7488263075a0ebc0468ccf0ba614dc2d99151008215bc2c384ff1a8a3ff408e8ea71a25008e67187090d0e33dc7238fec8043006400e9151000a145c13185010b6e0c5c19b80250a6e035c00980270046008405480ab21da43ac0f482951f5634940158b5f04e61f2c59182bf1f6100ae67186ff0d623abc430883123421e22013c329066e009c6048499011e45440158beb0682030c77f402b84e6046a013c02717d5009600c9151000a3c0c00c831719c61bfc35880131d5e00941c29151000a1bf4609802b0ab2285a015c31719c61bfc36f854b09da1422012d15100320014430801319c61bfc3618c0710b9007600e85e70286140483e90950532425c8ab81dd1da6008c87b8559023e349c15d82fa803f34ec050401d81221404015801d19c612fc383870900c61b64343801901020d9400f88970ec6259c48a89690336165400282e705ca25ac110824d058e110c275807320b1007e015801d097e140403180910b6e007c44c80251ebd007e015801d097e006467187090d0e1bfc3619191003e0014418805f002500ae761802b0a023774048804d00c6022420f87f6809b125c088402b9d86018c67187090d0e1bf46098ddd0d861ac409e809100560014026809d12fa1db47af8fed19ee3a3c063822302e20f0c03d409d8a02013405a8061802646840568830809b018c412896b088602b4009402b805200aa00fc09100c625f46718977083e1bfa00ec01f0122140400c804d00de001400e8ed3038e018405285530139029667186ff0b1e0294009409d8aaa12cc2a689690ab23fb2030c019009a001428080610aa6032a030c58f0122338c38086ff0dbe013400c8005015e142c04e8061057e2312057c4b3013a234a026c0b719c61c2434386ff012202e40268f63015e225a026d0e5057e013205cc3f31ec6226205bc0130122120405b8f0922a212ca05bc0130902338c37f809115863c242a980b722a225a205bcce30e121a1c057cfed19ee156406d401f81221404031897d104a007c7af40a786aa1b6a051c005003102768268012812b14dc00c40918b6e00247c98f0e81132184068898c80df006422c8e490061))) (q (q (ReplayFast.packedGroup 5 0x2f82016c0050b862c2c076802997c200445f14027800a172c2d48b0b17ca003c7f28be0804b00142f08c8508be00a2000c0bb000a14d477380010a7e00e2011c535000900862a08004803f154c004871a803b1ba40094003800a150429a8451000616ac00f83e900420c1400e8d148043007c7c285d304e6323200fc0210a6a007a010c45106e6374a00fc4511d2a374c29d85ab000603aa00ec0b119624092001c09907d2000c2d9801d021e353200ec5b300060fa40148fc3164d00662ef8004802f0054002401186d20332007c36b019900361b680cc801711040664009863a0332002c00b0012076400784bf002e006453a8011002616fc38386d90dfe1b0c358800f001a174c00291a309420f8c07c808280330064002800903ae074c0124011802e218a007c011001a005c007801d0bce299a00ecec3000900460028095002e3d2c03e400f800a3b0c38486870dfa304c002813d0176005c3dc8825057e3a3c80a8cf71a4e0f0c0b88223049a01ea006c017000a07ac006800f104a008c533400f801a00140098c2503d6363400b80110dfe003c3588a4f106229645844011800a07ac6c68095002e16dc7a58ae10b7d003e0028013094200346c680170dfa304c6459115088600b2006c009000a393c12b8f0b0ab215942b19029008d002600f801d001e001405d8017001226dc00682b10e121a1c47289c91b7a015423c897913c50026007801d0022001404a80170b6e002451c8ec305962b7c720886f1b9a2b8400d8c148013007c007801d00220d9400280bb002e3d2c86686ff0e0a1c1c38486b10ca61b643438ec3226e209450385e71b1a2d7c00980091451007e00e800f012a02ec00b8aff134d003e002805900ae003c00b80051d8629d400f84991b7a338c38486870dfe1b0c35880bb00c2268c4728a66803f005c00f8a8b001e338c37f80050b1e3b0c10b80a6801327447578f1d18ea377c1c98008803f00142f390951cb2024a007c0a3000a16dc63c804c801b025400b8f4b13f500261dc80bb02de13240648f2307ae00cc006800e800b002401080d30042009c00c800503a6002413181d7003e09cc0188453034e2bec2c384fd221604dc0d68beb00f203f487540318042009c0ec80170bca01ac46d8f090026025400290f519c61bfc35888e1006200d427e8362806b00840028ce30dfe1ac40ec802721ea004c00b85e500d6236c78488e100621bf4609854d0ab23e1c4364031802e084410a86f50ab2151c0188eaf072e215a018c017222a349a00fc021004e004c04a80050bca070487a81d30012098c0eb81d919c61bfc3588017190e007c07c81a72186) (ReplayFast.packedGroup 4 0xb0c794850f0e4615ec375401189de17e2005c0050022008c440801f10fa0124010800310ca002c02d801c803f000c00c80210baa306c761847901fe216400b802e8007000c00f4011800a008c40a40058a2a00842ac834d0032152c2a7856f0b12084400c80051b1615bc021835c800300044634005800a004201dc01b0539003e00d829d001e011c5fd400f803600ec0258c01001e2c4a025c04100b6012a00bc0170f89013e00b8ea0809b005c48e404b802e444a024c0171395011e00b8d10808b005c87f4043802e409a020c01707bd00162e280048077005c1694039802e20e201ac017107500ce00b88068057001401485df0a7627ac2a9802a8063000447c402d80022232015cc2513b500a600088b4804f00142e48010804b01b4008401f8022008403640018056000401e88628037027c0024015800a14ec4a54001817600544308013000a150429a8865002e20c415b801f000245443378a1880030014000829b0bc2306c4ed4015800a027c40680171062066c15b801b0d010046002809f000a15040028535053a001c01f8b0b0052001c14e803f16160044001913080233f940144007800a0054002809f1a2100060008017004a3442000c017004a0b4c002802508aa17840008c5d0042009c22d8b0b005a09c400380112262)) (q (ReplayFast.packedGroup 3 0x21439040018036010401e80190052000c0168001001b00140084009803600c4006803d0012005400f805300a213bc2d280051d6a33440274009803601042ce80050bb60074390802f009600ac36f80091d2d0036018801b008e00f403a803b007e02ec021805b1622009c5fe800d001d010e00e801b102500c6021801b0092164c01e8881102a216400585a10aa6122402b82af0e39000e0018030801f000c007402b800600aa014c003005100560018014805b000c0164053800624ca020c0030081006600c8c2480a3000c49f404b8006276a000c0030001010e0018864805f000c4f5401f8006248200ec00503be) (ReplayFast.packedGroup 2 0x42000400d803d0046001c05d8039006a015c00680328003008c0048001003200f400d800b0036205402b87d5002e00dc096801280030004012801b000601342ce8005009e006439389f70d0e0b940c9815f0089000e01e801b003a204c00d805b008e13bc002859d0bb6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23814 : (runProg 6 (evenMask 217) (s23814,get4 s23814 0) p23814).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  intro h12 h28 h63 h64 h76 h82 h84 h90 h93 h94 h99 h104 h109 h116 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s23814 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4778 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u117 Z1056 117),(R Z5511 u93 93),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2171,(R Z7787 u104 104),Z2171,Z2171⟩,Z3353⟩,⟨⟨Z268,(R (R Z4889 u12 12) u76 76),Z268,Z268⟩,⟨(R Z1366 u28 28),Z5670,(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u62 Z2358 62),Z3614⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z5024,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1659,(R Z6813 u104 104),Z1659,Z1659⟩,Z2560,Z3860⟩,⟨⟨(R u71 Z736 71),Z5242,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u116 Z1860 116),(R Z7338 u104 104),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u121 Z2955 121),Z4343⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4817 u12 12) u76 76) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1137 7),(R Z5537 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u99 Z2220 99),Z3412⟩,⟨⟨(R u71 Z318 71),Z4928,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5725 u109 109),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u63 Z2404 63),Z3675⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z5092 u84 84),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1729,Z6888,Z1729,Z1729⟩,(R u116 (R u99 Z2645 99) 116),Z3882⟩,⟨⟨(R Z780 u12 12),(R Z5287 u109 109),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1943,(R Z7447 u28 28),Z1943,Z1943⟩,(R u63 (R u57 Z3031 57) 63),Z4443⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4839 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1174 71),Z5591,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2253,Z3452⟩,⟨⟨(R u7 Z339 7),(R Z4966 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1558,Z5769,Z1558,Z1558⟩,Z2455,Z3733⟩,⟨⟨Z654,(R (R Z5140 u84 84) u109 109),Z654,Z654⟩,⟨Z1757,Z6973,Z1757,Z1757⟩,(R u120 (R u116 Z2709 116) 120),(R (R (R Z4020 u12 12) u76 76) u109 109)⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z5433,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u7 Z1993 7),Z7597,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u116 Z3102 116),(R (R Z4734 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z4861 u12 12) u76 76),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u57 Z1254 57),(R Z5625 u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2289,Z3531⟩,⟨⟨(R u1 Z398 1),Z4991,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1614,Z5855,Z1614,Z1614⟩,(R Z2501 u104 104),Z3778⟩,⟨⟨(R Z701 u94 94),(R Z5214 u109 109),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z7163 u104 104),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,(R u120 (R u117 Z2852 117) 120),Z4195⟩,⟨⟨Z932,Z5457,Z932,Z932⟩,⟨(R u57 Z2086 57),(R Z7733 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3302 126),(R (R (R Z4756 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4801 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1098 u18 18),(R Z5516 u93 93),(R Z1098 u18 18),(R Z1098 u18 18)⟩,Z2180,Z3372⟩,⟨⟨Z290,(R (R Z4907 u84 84) u93 93),Z290,Z290⟩,⟨Z1384,(R Z5681 u109 109),Z1384,Z1384⟩,(R u62 Z2365 62),Z3620⟩,⟨⟨(R u90 Z483 90),(R Z5034 u109 109),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u65 Z1694 65),Z6835,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2584 u18 18) u52 52),Z3864⟩,⟨⟨(R u71 Z745 71),Z5258,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1894 u53 53),(R Z7359 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u121 Z2962 121),(R Z4384 u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4821 u12 12) u76 76) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1145 7),(R Z5545 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u99 Z2226 99),Z3420⟩,⟨⟨(R u71 Z324 71),Z4932,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1470 u61 61),Z5733,(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R u63 Z2413 63),Z3692⟩,⟨⟨(R Z545 u67 67),(R (R Z5108 u84 84) u93 93),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1739,Z6920,Z1739,Z1739⟩,Z2652,(R (R (R Z3977 u12 12) u76 76) u84 84)⟩,⟨⟨Z794,Z5301,Z794,Z794⟩,⟨Z1957,(R Z7463 u104 104),Z1957,Z1957⟩,(R u121 Z3046 121),(R Z4521 u109 109)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4843 u12 12) u76 76),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1187,Z5599,Z1187,Z1187⟩,(R Z2264 u12 12),Z3472⟩,⟨⟨(R u7 Z343 7),(R (R Z4971 u93 93) u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1564,Z5781,Z1564,Z1564⟩,Z2463,Z3739⟩,⟨⟨Z667,(R Z5150 u84 84),Z667,Z667⟩,⟨Z1762,(R (R Z6996 u28 28) u104 104),Z1762,Z1762⟩,(R u117 Z2764 117),(R (R Z4032 u12 12) u76 76)⟩,⟨⟨(R u65 Z849 65),Z5437,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2019 71),Z7619,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u116 Z3117 116),(R (R Z4740 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R Z4868 u12 12) u76 76) u109 109),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u121 Z1276 121),Z5633,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2293 u76 76),Z3550⟩,⟨⟨(R u65 Z421 65),Z4996,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1637,Z6744,Z1637,Z1637⟩,(R Z2505 u104 104),Z3784⟩,⟨⟨Z705,(R Z5224 u93 93),Z705,Z705⟩,⟨Z1831,(R (R Z7252 u28 28) u104 104),Z1831,Z1831⟩,(R u120 (R u116 Z2909 116) 120),Z4212⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5466,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u121 Z2112 121),(R Z7742 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 Z3306 126),(R (R (R (R Z4760 u12 12) u76 76) u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4806 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u82 Z1103 82),(R (R Z5524 u93 93) u109 109),(R u82 Z1103 82),(R u82 Z1103 82)⟩,(R Z2187 u122 122),Z3378⟩,⟨⟨Z294,(R Z4914 u84 84),Z294,Z294⟩,⟨Z1390,Z5708,Z1390,Z1390⟩,(R u126 Z2388 126),Z3641⟩,⟨⟨(R Z488 u76 76),Z5042,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6848,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R u82 Z2596 82),Z3874⟩,⟨⟨(R u71 Z751 71),Z5266,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1924,(R Z7388 u104 104),Z1924,Z1924⟩,(R u62 (R u57 Z2970 57) 62),(R Z4395 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4828 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1158 71),(R (R Z5560 u93 93) u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2238,Z3427⟩,⟨⟨(R u71 Z331 71),Z4954,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u62 Z1509 62),(R Z5753 u109 109),(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2432,Z3708⟩,⟨⟨Z621,(R Z5121 u84 84),Z621,Z621⟩,⟨Z1746,(R Z6927 u104 104),Z1746,Z1746⟩,(R u99 Z2659 99),(R (R (R Z3995 u12 12) u76 76) u93 93)⟩,⟨⟨(R Z805 u76 76),(R Z5421 u93 93),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z7578 u28 28),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R u121 Z3059 121),Z4532⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4850 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1206 u56 56),Z5603,(R Z1206 u56 56),(R Z1206 u56 56)⟩,Z2271,Z3505⟩,⟨⟨(R u71 Z363 71),Z4979,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1600 u93 93),Z5796,(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R Z2477 u64 64),Z3757⟩,⟨⟨Z682,(R (R Z5166 u84 84) u109 109),Z682,Z682⟩,⟨(R u99 Z1796 99),Z7055,(R u99 Z1796 99),(R u99 Z1796 99)⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z4067 u93 93)⟩,⟨⟨(R u65 Z856 65),Z5444,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2035,Z7657,Z2035,Z2035⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z4744 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4874 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5655 u109 109),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,(R Z2318 u61 61),Z3575⟩,⟨⟨(R u65 Z428 65),Z5007,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1649,Z6764,Z1649,Z1649⟩,(R u121 Z2535 121),Z3823⟩,⟨⟨(R u7 Z714 7),(R Z5229 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u99 Z1846 99),(R Z7283 u104 104),(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R u57 Z2933 57),Z4232⟩,⟨⟨(R (R (R Z992 u18 18) u28 28) u52 52),Z5475,(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R u121 Z2125 121),(R Z7758 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3321,(R (R (R Z4766 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4813 u12 12) u76 76) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5532 u93 93),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R Z2210 u35 35),Z3385⟩,⟨⟨(R u7 Z308 7),Z4924,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u90 Z1421 90),Z5712,(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R u126 Z2394 126),Z3663⟩,⟨⟨(R Z518 u12 12),(R Z5063 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1713,Z6870,Z1713,Z1713⟩,(R (R Z2637 u35 35) u52 52),Z3878⟩,⟨⟨Z772,(R Z5277 u109 109),Z772,Z772⟩,⟨Z1931,Z7425,Z1931,Z1931⟩,(R u57 Z3021 57),Z4428⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4832 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1167 71),(R Z5572 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2245,Z3443⟩,⟨⟨(R u7 Z335 7),Z4959,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u62 Z1520 62),(R Z5762 u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R (R Z2450 u109 109) u127 127),Z3716⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5131 u84 84),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1752,Z6937,Z1752,Z1752⟩,(R u116 Z2700 116),(R (R Z4001 u12 12) u76 76)⟩,⟨⟨(R Z809 u76 76),(R Z5426 u93 93),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u7 Z1981 7),(R (R Z7592 u28 28) u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z3092 u52 52) u64 64),Z4649⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4854 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u120 Z1228 120),Z5611,(R u120 Z1228 120),(R u120 Z1228 120)⟩,Z2279,Z3521⟩,⟨⟨(R Z386 u104 104),Z4984,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1604 u127 127),(R Z5818 u109 109),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2487,Z3762⟩,⟨⟨Z691,Z5210,Z691,Z691⟩,⟨(R u99 Z1808 99),Z7073,(R u99 Z1808 99),(R u99 Z1808 99)⟩,Z2825,(R Z4091 u109 109)⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z5452,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R Z2054 u56 56),(R Z7707 u104 104),(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z4751 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4881 u12 12) u76 76) u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1358,Z5663,Z1358,Z1358⟩,Z2348,Z3593⟩,⟨⟨Z440,Z5015,Z440,Z440⟩,⟨(R Z1654 u94 94),(R Z6788 u104 104),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u121 Z2547 121),Z3835⟩,⟨⟨(R u7 Z722 7),Z5238,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u99 Z1853 99),Z7320,(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R u57 Z2945 57),Z4325⟩,⟨⟨Z1044,Z5489,Z1044,Z1044⟩,⟨Z2157,(R Z7765 u28 28),Z2157,Z2157⟩,Z3339,(R (R Z4774 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4782 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1070 u93 93),(R (R Z5513 u93 93) u109 109),(R Z1070 u93 93),(R Z1070 u93 93)⟩,Z2173,Z3355⟩,⟨⟨Z269,(R (R Z4892 u12 12) u76 76),Z269,Z269⟩,⟨Z1372,Z5673,Z1372,Z1372⟩,(R u62 Z2360 62),Z3615⟩,⟨⟨(R u90 Z472 90),(R Z5029 u109 109),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u1 Z1666 1),Z6814,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2566,Z3861⟩,⟨⟨(R u71 Z739 71),Z5245,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u116 Z1864 116),Z7340,(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u121 Z2956 121),Z4347⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R (R Z4818 u12 12) u76 76) u93 93) u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1139 7),(R Z5542 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u99 Z2223 99),Z3413⟩,⟨⟨(R u71 Z320 71),(R Z4929 u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1450,(R Z5726 u109 109),Z1450,Z1450⟩,(R u63 Z2407 63),Z3689⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z5095 u84 84),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1734,Z6892,Z1734,Z1734⟩,(R u116 (R u99 Z2647 99) 116),Z3883⟩,⟨⟨Z782,Z5292,Z782,Z782⟩,⟨Z1945,(R (R Z7448 u28 28) u104 104),Z1945,Z1945⟩,(R u57 Z3032 57),Z4447⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4840 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1175 71),Z5592,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2254,Z3469⟩,⟨⟨(R u7 Z340 7),(R Z4967 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u63 Z1560 63),Z5772,(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2458,Z3735⟩,⟨⟨Z656,(R Z5141 u84 84),Z656,Z656⟩,⟨Z1759,Z6979,Z1759,Z1759⟩,(R u116 (R Z2716 u84 84) 116),(R (R Z4023 u12 12) u76 76)⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z5434,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u7 Z1997 7),(R Z7600 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u116 Z3105 116),(R (R (R Z4737 u12 12) u76 76) u93 93)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4862 u12 12) u76 76),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5626 u109 109),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R Z2290 u76 76),Z3545⟩,⟨⟨(R u1 Z401 1),Z4992,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z6309 u28 28),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R Z2502 u104 104),Z3780⟩,⟨⟨(R Z702 u94 94),Z5215,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z7176,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,(R u120 (R u117 Z2854 117) 120),(R Z4197 u93 93)⟩,⟨⟨Z938,Z5458,Z938,Z938⟩,⟨(R u57 Z2089 57),(R (R Z7736 u28 28) u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3303 126),(R (R (R Z4757 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4802 u12 12) u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1100,(R Z5519 u93 93),Z1100,Z1100⟩,(R Z2183 u122 122),Z3373⟩,⟨⟨Z291,(R Z4910 u84 84),Z291,Z291⟩,⟨Z1386,Z5687,Z1386,Z1386⟩,(R u62 Z2367 62),Z3633⟩,⟨⟨Z484,Z5036,Z484,Z484⟩,⟨(R u65 Z1695 65),(R Z6839 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2586 u18 18) u52 52),Z3866⟩,⟨⟨(R u71 Z746 71),(R Z5260 u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u117 Z1900 117),Z7364,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 Z2963 121),(R (R Z4391 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4824 u12 12) u76 76) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1146 7),(R Z5546 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u99 Z2230 99),Z3422⟩,⟨⟨(R u71 Z325 71),Z4935,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1471 u61 61),Z5738,(R Z1471 u61 61),(R Z1471 u61 61)⟩,(R u63 Z2415 63),Z3694⟩,⟨⟨Z599,(R Z5116 u84 84),Z599,Z599⟩,⟨Z1740,(R Z6922 u28 28),Z1740,Z1740⟩,(R u99 Z2655 99),(R (R (R Z3979 u12 12) u76 76) u84 84)⟩,⟨⟨Z798,(R Z5418 u93 93),Z798,Z798⟩,⟨Z1959,Z7464,Z1959,Z1959⟩,(R u121 Z3047 121),(R Z4523 u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4844 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1193,(R Z5600 u109 109),Z1193,Z1193⟩,(R Z2268 u12 12),Z3475⟩,⟨⟨(R u7 Z344 7),(R Z4972 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u63 Z1566 63),(R Z5790 u109 109),(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2467,Z3741⟩,⟨⟨Z676,(R Z5151 u84 84),Z676,Z676⟩,⟨Z1763,Z7003,Z1763,Z1763⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z4041 u12 12) u76 76)⟩,⟨⟨(R u65 Z851 65),Z5438,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z7623 u104 104),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R Z3120 u122 122),(R (R Z4741 u12 12) u76 76)⟩⟩,⟨⟨⟨Z194,(R (R Z4869 u12 12) u76 76),Z194,Z194⟩,⟨(R u121 Z1277 121),Z5636,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2294 u76 76),Z3551⟩,⟨⟨(R u65 Z422 65),Z5000,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1640,Z6748,Z1640,Z1640⟩,(R Z2506 u104 104),Z3787⟩,⟨⟨(R u7 Z707 7),(R Z5225 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1833,(R Z7253 u28 28),Z1833,Z1833⟩,(R u120 (R u116 Z2911 116) 120),(R Z4221 u109 109)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5467,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u121 Z2117 121),(R (R Z7743 u28 28) u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3317,(R (R (R Z4761 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4807 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1105,(R Z5525 u93 93),Z1105,Z1105⟩,(R Z2188 u122 122),Z3380⟩,⟨⟨Z295,(R Z4919 u84 84),Z295,Z295⟩,⟨Z1391,(R Z5709 u109 109),Z1391,Z1391⟩,(R u126 Z2390 126),Z3656⟩,⟨⟨Z493,Z5049,Z493,Z493⟩,⟨(R u65 Z1703 65),(R Z6851 u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u116 (R u82 Z2602 82) 116),Z3875⟩,⟨⟨Z758,(R Z5269 u109 109),Z758,Z758⟩,⟨Z1925,(R Z7413 u28 28),Z1925,Z1925⟩,(R u62 (R u57 Z2971 57) 62),(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4829 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1161 71),(R (R Z5561 u93 93) u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2242,Z3428⟩,⟨⟨(R u71 Z332 71),Z4955,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u62 Z1510 62),Z5754,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2434,Z3710⟩,⟨⟨Z625,(R Z5127 u84 84),Z625,Z625⟩,⟨Z1749,Z6929,Z1749,Z1749⟩,(R u120 (R u116 Z2693 116) 120),(R (R (R Z3996 u12 12) u76 76) u93 93)⟩,⟨⟨(R Z806 u76 76),(R (R Z5423 u93 93) u109 109),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1975 u118 118),(R Z7588 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u121 Z3060 121),(R Z4559 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4851 u12 12) u76 76) u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1207 u56 56),Z5608,(R Z1207 u56 56),(R Z1207 u56 56)⟩,Z2273,Z3512⟩,⟨⟨(R u71 Z365 71),Z4980,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5797,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R Z2478 u64 64),Z3758⟩,⟨⟨Z683,(R Z5172 u84 84),Z683,Z683⟩,⟨(R u99 Z1799 99),Z7059,(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u62 Z2789 62),Z4071⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R Z5446 u109 109),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z2041,(R Z7688 u28 28),Z2041,Z2041⟩,(R u126 Z3202 126),(R (R Z4745 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4876 u12 12) u76 76) u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5656,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,(R Z2319 u61 61),Z3579⟩,⟨⟨(R u65 Z430 65),Z5010,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1650,Z6775,Z1650,Z1650⟩,(R u121 (R u117 Z2538 117) 121),Z3824⟩,⟨⟨(R u7 Z716 7),(R Z5230 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u116 (R u99 Z1847 99) 116),Z7294,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,(R u57 Z2939 57),(R Z4313 u93 93)⟩,⟨⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R Z5481 u109 109),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R Z2131 u109 109),(R (R Z7759 u28 28) u104 104),(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3322,(R (R (R Z4770 u12 12) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4814 u12 12) u76 76) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1129,(R Z5533 u93 93),Z1129,Z1129⟩,Z2212,Z3386⟩,⟨⟨(R u7 Z309 7),Z4925,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u90 Z1424 90),Z5715,(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R Z2396 u109 109),Z3665⟩,⟨⟨Z519,(R Z5071 u84 84),Z519,Z519⟩,⟨Z1723,(R Z6874 u104 104),Z1723,Z1723⟩,(R u116 Z2640 116),Z3879⟩,⟨⟨Z774,Z5278,Z774,Z774⟩,⟨Z1936,(R Z7434 u28 28),Z1936,Z1936⟩,(R u57 Z3022 57),Z4429⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4833 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1169 71),Z5587,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2247,Z3446⟩,⟨⟨(R u7 Z336 7),Z4960,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1553,(R Z5763 u109 109),Z1553,Z1553⟩,(R (R Z2451 u109 109) u127 127),Z3722⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5132 u84 84),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1753,Z6940,Z1753,Z1753⟩,(R u120 (R u116 Z2703 116) 120),(R (R Z4003 u12 12) u76 76)⟩,⟨⟨(R Z810 u76 76),(R Z5429 u93 93),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u7 Z1986 7),(R Z7593 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),Z4651⟩⟩,⟨⟨⟨Z164,(R (R Z4857 u12 12) u76 76),Z164,Z164⟩,⟨(R Z1229 u84 84),Z5612,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2280,Z3524⟩,⟨⟨Z387,Z4985,Z387,Z387⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5821 u109 109),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,Z2490,Z3763⟩,⟨⟨Z693,Z5211,Z693,Z693⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z7097 u28 28),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,(R u63 Z2842 63),(R Z4092 u109 109)⟩,⟨⟨(R u90 (R u82 Z910 82) 90),Z5454,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R Z2055 u56 56),Z7708,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z4753 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4883 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1362 u28 28),(R Z5664 u109 109),(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R u62 Z2351 62),Z3595⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z5016,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R Z1655 u94 94),Z6789,(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u121 Z2548 121),Z3854⟩,⟨⟨(R u7 Z723 7),(R Z5239 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u116 (R u99 Z1854 99) 116),(R Z7322 u28 28),(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,(R u57 Z2946 57),Z4327⟩,⟨⟨(R Z1046 u53 53),Z5494,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2159,(R Z7771 u104 104),Z2159,Z2159⟩,Z3341,(R (R Z4775 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4799 u12 12) u76 76) u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1076,(R Z5514 u93 93),Z1076,Z1076⟩,Z2175,Z3357⟩,⟨⟨Z270,(R (R Z4896 u12 12) u76 76),Z270,Z270⟩,⟨Z1373,Z5678,Z1373,Z1373⟩,(R u62 Z2362 62),Z3616⟩,⟨⟨Z473,(R Z5030 u109 109),Z473,Z473⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6831,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,(R Z2581 u52 52),Z3862⟩,⟨⟨(R u71 Z740 71),(R Z5250 u109 109),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1871,(R Z7356 u28 28),Z1871,Z1871⟩,(R u121 Z2957 121),(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4819 u12 12) u76 76) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1141 7),(R (R Z5543 u93 93) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u99 Z2224 99),Z3415⟩,⟨⟨(R u71 Z321 71),Z4930,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1461,(R Z5727 u109 109),Z1461,Z1461⟩,(R u63 Z2409 63),Z3690⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z5102 u84 84) u93 93),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1735,Z6917,Z1735,Z1735⟩,(R u116 (R u99 Z2649 99) 116),Z3885⟩,⟨⟨(R Z783 u12 12),Z5293,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1949,(R Z7449 u28 28),Z1949,Z1949⟩,(R u57 Z3033 57),Z4477⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R (R Z4841 u12 12) u76 76) u109 109),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1182,Z5596,Z1182,Z1182⟩,Z2256,Z3470⟩,⟨⟨(R u7 Z341 7),(R Z4968 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u63 Z1562 63),Z5774,(R u63 Z1562 63),(R u63 Z1562 63)⟩,Z2459,Z3737⟩,⟨⟨Z657,(R Z5142 u84 84),Z657,Z657⟩,⟨Z1760,(R Z6993 u28 28),Z1760,Z1760⟩,(R u117 Z2757 117),(R (R Z4027 u12 12) u76 76)⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R Z5435 u109 109),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z7607 u104 104),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u116 Z3106 116),(R (R Z4738 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z4863 u12 12) u76 76),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5627 u109 109),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R Z2291 u76 76),Z3546⟩,⟨⟨(R u65 Z415 65),(R Z4994 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1629 u28 28) u64 64),Z6457,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,Z2503,Z3782⟩,⟨⟨(R Z703 u94 94),Z5216,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1818,(R Z7192 u28 28),Z1818,Z1818⟩,(R u120 (R u117 Z2855 117) 120),(R Z4199 u93 93)⟩,⟨⟨Z943,Z5459,Z943,Z943⟩,⟨(R u57 Z2095 57),(R Z7737 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 (R u120 Z3304 120) 126),(R (R (R Z4758 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4803 u12 12) u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1101 u18 18),(R Z5521 u93 93),(R Z1101 u18 18),(R Z1101 u18 18)⟩,(R Z2185 u122 122),Z3375⟩,⟨⟨Z292,(R Z4911 u84 84),Z292,Z292⟩,⟨Z1388,Z5691,Z1388,Z1388⟩,(R u62 Z2368 62),Z3635⟩,⟨⟨(R u90 Z485 90),Z5037,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z6843 u28 28) u104 104),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R u116 Z2589 116),Z3868⟩,⟨⟨(R u71 Z748 71),Z5261,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u117 Z1903 117),(R Z7365 u104 104),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4392 u93 93) u109 109)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4826 u12 12) u76 76),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u7 Z1148 7),(R Z5552 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u99 Z2232 99),Z3424⟩,⟨⟨(R u71 Z326 71),(R Z4952 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1473 u61 61),Z5741,(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R u63 Z2417 63),Z3696⟩,⟨⟨Z609,(R (R Z5119 u84 84) u109 109),Z609,Z609⟩,⟨Z1743,Z6923,Z1743,Z1743⟩,(R u99 Z2656 99),(R (R (R Z3980 u12 12) u76 76) u84 84)⟩,⟨⟨Z800,(R Z5419 u93 93),Z800,Z800⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z7479 u104 104),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R u121 Z3048 121),Z4525⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4847 u12 12) u76 76),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1199,Z5601,Z1199,Z1199⟩,Z2269,Z3501⟩,⟨⟨(R u71 Z361 71),(R Z4973 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1584,(R Z5791 u109 109),Z1584,Z1584⟩,Z2472,Z3752⟩,⟨⟨Z679,(R Z5163 u84 84),Z679,Z679⟩,⟨Z1764,(R Z7022 u104 104),Z1764,Z1764⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z4043 u12 12) u76 76)⟩,⟨⟨(R u65 Z853 65),Z5441,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R Z7647 u28 28) u104 104),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u62 Z3192 62),(R (R Z4742 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4870 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5638,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,Z2310,Z3572⟩,⟨⟨(R u65 Z424 65),Z5002,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1641,Z6749,Z1641,Z1641⟩,Z2507,Z3789⟩,⟨⟨(R u7 Z710 7),(R (R Z5227 u93 93) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1836,(R Z7260 u104 104),Z1836,Z1836⟩,(R u120 (R u116 Z2922 116) 120),Z4225⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5468,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u121 Z2119 121),(R Z7744 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3318,(R (R (R Z4762 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4808 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z1108 82),(R Z5526 u93 93),(R u82 Z1108 82),(R u82 Z1108 82)⟩,Z2189,Z3382⟩,⟨⟨Z296,Z4922,Z296,Z296⟩,⟨Z1392,Z5710,Z1392,Z1392⟩,(R u126 Z2391 126),Z3658⟩,⟨⟨(R Z514 u12 12),(R (R Z5059 u84 84) u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u65 Z1704 65),Z6852,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2613,Z3876⟩,⟨⟨Z761,Z5270,Z761,Z761⟩,⟨Z1928,Z7414,Z1928,Z1928⟩,(R u63 (R u57 Z3019 57) 63),Z4425⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4830 u12 12) u76 76) u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1163 71),(R (R Z5564 u93 93) u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2243,Z3430⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4956,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u62 Z1515 62),Z5759,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R (R Z2448 u109 109) u127 127),Z3712⟩,⟨⟨(R Z646 u93 93),(R Z5128 u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1750,Z6933,Z1750,Z1750⟩,(R u120 (R u116 Z2697 116) 120),(R (R Z3997 u12 12) u76 76)⟩,⟨⟨(R Z807 u76 76),(R Z5424 u93 93),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z7589 u28 28),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R Z3069 u127 127),(R Z4623 u109 109)⟩⟩,⟨⟨⟨Z160,(R (R Z4852 u12 12) u76 76),Z160,Z160⟩,⟨(R u120 Z1217 120),(R Z5609 u109 109),(R u120 Z1217 120),(R u120 Z1217 120)⟩,Z2274,Z3517⟩,⟨⟨(R u71 Z366 71),Z4981,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5800,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R Z2480 u64 64),Z3759⟩,⟨⟨Z687,(R Z5176 u84 84),Z687,Z687⟩,⟨(R u99 Z1802 99),Z7069,(R u99 Z1802 99),(R u99 Z1802 99)⟩,(R u62 Z2790 62),Z4079⟩,⟨⟨(R u90 (R u82 Z899 82) 90),Z5447,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z2052,(R (R Z7692 u28 28) u104 104),Z2052,Z2052⟩,(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126),(R (R Z4746 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4877 u12 12) u76 76) u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5658,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,(R Z2320 u61 61),Z3589⟩,⟨⟨(R u65 Z431 65),(R Z5013 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1652,(R Z6783 u28 28),Z1652,Z1652⟩,(R u121 Z2541 121),Z3825⟩,⟨⟨(R u7 Z719 7),Z5235,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u99 Z1848 99),Z7295,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u57 Z2940 57),(R Z4315 u93 93)⟩,⟨⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R Z5482 u109 109),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨Z2136,(R (R Z7760 u28 28) u104 104),Z2136,Z2136⟩,Z3326,(R (R Z4771 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4815 u12 12) u76 76) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1132 7),(R (R Z5534 u93 93) u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u99 Z2217 99),Z3388⟩,⟨⟨(R u7 Z315 7),Z4926,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1427,(R Z5717 u109 109),Z1427,Z1427⟩,Z2401,Z3666⟩,⟨⟨Z535,(R (R Z5088 u84 84) u93 93),Z535,Z535⟩,⟨Z1724,Z6878,Z1724,Z1724⟩,(R u116 (R u99 Z2642 99) 116),Z3880⟩,⟨⟨Z778,(R Z5285 u109 109),Z778,Z778⟩,⟨Z1937,(R Z7444 u28 28),Z1937,Z1937⟩,(R u63 (R u57 Z3029 57) 63),Z4431⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4836 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1171 71),Z5588,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2248,Z3447⟩,⟨⟨(R u7 Z337 7),Z4961,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1554,(R Z5766 u109 109),Z1554,Z1554⟩,(R (R Z2453 u109 109) u127 127),Z3726⟩,⟨⟨Z652,(R Z5136 u84 84),Z652,Z652⟩,⟨Z1755,(R Z6961 u28 28),Z1755,Z1755⟩,(R u120 (R u116 Z2704 116) 120),(R (R Z4007 u12 12) u76 76)⟩,⟨⟨(R u1 Z823 1),Z5431,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1987 7),(R Z7594 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3094 u28 28) u64 64),Z4653⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4859 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u57 Z1248 57),Z5615,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2282,Z3525⟩,⟨⟨(R u1 Z389 1),Z4986,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1606,(R Z5823 u109 109),Z1606,Z1606⟩,Z2493,Z3775⟩,⟨⟨Z696,Z5212,Z696,Z696⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R Z7132 u28 28) u104 104),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R u63 Z2843 63),Z4095⟩,⟨⟨(R (R u82 Z913 82) u84 84),Z5455,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R Z2056 u56 56),Z7719,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93)⟩⟩,⟨⟨⟨Z247,(R (R Z4884 u12 12) u76 76),Z247,Z247⟩,⟨(R Z1363 u28 28),Z5665,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u62 Z2354 62),Z3596⟩,⟨⟨(R Z462 u12 12),Z5019,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1656 u94 94),(R Z6808 u28 28),(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R u121 (R u117 Z2550 117) 121),Z3858⟩,⟨⟨(R u7 Z725 7),Z5240,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u116 Z1858 116),(R Z7333 u28 28),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u57 Z2947 57),(R Z4339 u109 109)⟩,⟨⟨(R Z1049 u53 53),(R Z5509 u93 93),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2166,Z7772,Z2166,Z2166⟩,Z3351,(R (R (R Z4776 u12 12) u76 76) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4800 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1079,(R Z5515 u93 93),Z1079,Z1079⟩,Z2177,Z3359⟩,⟨⟨Z271,(R Z4906 u84 84),Z271,Z271⟩,⟨Z1379,(R Z5680 u109 109),Z1379,Z1379⟩,(R u62 Z2364 62),Z3619⟩,⟨⟨(R u90 Z476 90),(R Z5031 u109 109),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u65 Z1692 65),(R Z6834 u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2582 u18 18) u52 52),Z3863⟩,⟨⟨(R u71 Z742 71),Z5251,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1893,(R (R Z7357 u28 28) u104 104),Z1893,Z1893⟩,(R u121 Z2961 121),(R Z4377 u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4820 u12 12) u76 76) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1143 7),(R Z5544 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2225,Z3417⟩,⟨⟨(R u71 Z322 71),Z4931,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1469 u61 61),Z5732,(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R u63 Z2411 63),Z3691⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R (R Z5107 u84 84) u93 93) u109 109),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1738,Z6919,Z1738,Z1738⟩,(R u99 Z2651 99),Z3886⟩,⟨⟨Z787,Z5298,Z787,Z787⟩,⟨Z1950,(R Z7450 u28 28),Z1950,Z1950⟩,(R u57 Z3034 57),Z4485⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4842 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1184,Z5598,Z1184,Z1184⟩,Z2259,Z3471⟩,⟨⟨(R u7 Z342 7),(R Z4969 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u63 Z1563 63),Z5777,(R u63 Z1563 63),(R u63 Z1563 63)⟩,Z2461,Z3738⟩,⟨⟨Z663,(R (R Z5149 u84 84) u109 109),Z663,Z663⟩,⟨Z1761,(R Z6995 u28 28),Z1761,Z1761⟩,(R u117 Z2761 117),(R (R Z4031 u12 12) u76 76)⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z5436,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u71 Z2018 71),Z7608,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u116 Z3114 116),(R (R Z4739 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z4866 u12 12) u76 76),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5632,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R Z2292 u76 76),Z3547⟩,⟨⟨(R u65 Z418 65),Z4995,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z6549 u28 28) u104 104),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R Z2504 u104 104),Z3783⟩,⟨⟨(R Z704 u94 94),(R Z5222 u93 93),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1829,(R Z7217 u28 28),Z1829,Z1829⟩,(R u120 Z2858 120),Z4203⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5465 u109 109),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u57 Z2099 57),(R Z7738 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u126 (R u120 Z3305 120) 126),(R (R (R Z4759 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4805 u12 12) u76 76) u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1102 u18 18),(R Z5522 u93 93),(R Z1102 u18 18),(R Z1102 u18 18)⟩,(R Z2186 u122 122),Z3376⟩,⟨⟨Z293,(R (R Z4913 u84 84) u109 109),Z293,Z293⟩,⟨Z1389,Z5696,Z1389,Z1389⟩,(R u126 Z2386 126),Z3637⟩,⟨⟨(R u90 Z486 90),Z5040,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z6844 u28 28),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R u116 (R u82 Z2590 82) 116),Z3873⟩,⟨⟨(R u71 Z749 71),Z5263,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1919 u109 109),Z7373,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4393 u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4827 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1149 7),(R (R Z5559 u93 93) u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u99 Z2233 99),Z3425⟩,⟨⟨(R u71 Z330 71),Z4953,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u62 Z1504 62),Z5745,(R u62 Z1504 62),(R u62 Z1504 62)⟩,Z2423,Z3707⟩,⟨⟨Z620,(R Z5120 u84 84),Z620,Z620⟩,⟨Z1744,Z6926,Z1744,Z1744⟩,Z2657,(R (R Z3984 u12 12) u76 76)⟩,⟨⟨Z804,(R Z5420 u93 93),Z804,Z804⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z7568 u28 28),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R u121 Z3058 121),Z4527⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4849 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1205 u56 56),Z5602,(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2270,Z3503⟩,⟨⟨(R u71 Z362 71),(R Z4974 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1585,(R Z5794 u109 109),Z1585,Z1585⟩,(R Z2475 u64 64),Z3756⟩,⟨⟨Z680,(R (R Z5165 u84 84) u109 109),Z680,Z680⟩,⟨(R u99 Z1793 99),Z7024,(R u99 Z1793 99),(R u99 Z1793 99)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z4044 u12 12) u76 76)⟩,⟨⟨(R u65 Z854 65),Z5443,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2023 71),(R Z7655 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u62 Z3193 62),(R (R (R Z4743 u12 12) u76 76) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4871 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u90 Z1317 90),Z5653,(R u90 Z1317 90),(R u90 Z1317 90)⟩,(R Z2316 u61 61),Z3574⟩,⟨⟨(R u65 Z427 65),Z5006,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1642,Z6760,Z1642,Z1642⟩,(R u57 Z2509 57),Z3792⟩,⟨⟨(R u7 Z713 7),(R Z5228 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1839 u35 35) u52 52),Z7268,(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,(R u120 (R (R Z2928 u104 104) u118 118) 120),Z4227⟩,⟨⟨Z976,Z5474,Z976,Z976⟩,⟨(R u121 Z2123 121),(R (R Z7754 u28 28) u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3320,(R (R (R Z4763 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4811 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u82 Z1114 82),(R Z5530 u93 93),(R u82 Z1114 82),(R u82 Z1114 82)⟩,Z2196,Z3384⟩,⟨⟨Z298,(R Z4923 u93 93),Z298,Z298⟩,⟨Z1393,Z5711,Z1393,Z1393⟩,(R u126 Z2393 126),Z3661⟩,⟨⟨(R Z515 u12 12),(R Z5062 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1712,Z6859,Z1712,Z1712⟩,(R Z2635 u52 52),Z3877⟩,⟨⟨Z762,Z5271,Z762,Z762⟩,⟨Z1930,(R Z7418 u104 104),Z1930,Z1930⟩,(R u57 Z3020 57),Z4427⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4831 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1165 71),(R Z5567 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2244,Z3441⟩,⟨⟨Z334,(R Z4958 u109 109),Z334,Z334⟩,⟨(R u62 Z1516 62),(R Z5761 u109 109),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R Z2449 u109 109),Z3713⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z5130 u84 84) u109 109),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1751,(R Z6936 u28 28),Z1751,Z1751⟩,(R u120 (R u116 Z2698 116) 120),(R (R Z3999 u12 12) u76 76)⟩,⟨⟨Z808,(R Z5425 u93 93),Z808,Z808⟩,⟨Z1977,(R Z7591 u28 28),Z1977,Z1977⟩,Z3071,(R Z4627 u109 109)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4853 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u120 Z1223 120),Z5610,(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z2276,Z3519⟩,⟨⟨(R u71 Z368 71),(R Z4983 u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5817 u109 109),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,Z2486,Z3760⟩,⟨⟨Z689,Z5209,Z689,Z689⟩,⟨(R u99 Z1805 99),(R Z7072 u28 28),(R u99 Z1805 99),(R u99 Z1805 99)⟩,(R u62 Z2792 62),Z4083⟩,⟨⟨(R u90 (R u82 Z907 82) 90),Z5448,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R Z2053 u56 56),(R Z7693 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u63 Z3231 63),(R (R Z4749 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4878 u12 12) u76 76) u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1341,Z5661,Z1341,Z1341⟩,(R Z2321 u61 61),Z3591⟩,⟨⟨Z436,Z5014,Z436,Z436⟩,⟨(R Z1653 u94 94),Z6785,(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R u121 (R u117 Z2544 117) 121),Z3830⟩,⟨⟨(R u7 Z720 7),Z5236,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u116 (R u99 Z1852 99) 116),Z7298,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,(R u57 Z2941 57),Z4319⟩,⟨⟨Z1023,Z5488,Z1023,Z1023⟩,⟨Z2151,(R Z7763 u28 28),Z2151,Z2151⟩,Z3337,(R (R Z4773 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4816 u12 12) u76 76) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1135 7),(R Z5535 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2219,Z3390⟩,⟨⟨(R u7 Z317 7),Z4927,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u90 Z1433 90),Z5718,(R u90 Z1433 90),(R u90 Z1433 90)⟩,Z2402,Z3672⟩,⟨⟨Z538,(R Z5089 u84 84),Z538,Z538⟩,⟨Z1726,Z6880,Z1726,Z1726⟩,(R u116 Z2643 116),Z3881⟩,⟨⟨(R Z779 u12 12),(R Z5286 u109 109),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1942,(R Z7445 u28 28),Z1942,Z1942⟩,(R u63 (R u57 Z3030 57) 63),(R Z4439 u109 109)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4838 u12 12) u76 76),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u71 Z1172 71),(R Z5590 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2250,Z3451⟩,⟨⟨(R u7 Z338 7),Z4964,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u63 Z1557 63),Z5768,(R u63 Z1557 63),(R u63 Z1557 63)⟩,Z2454,Z3729⟩,⟨⟨Z653,(R Z5138 u84 84),Z653,Z653⟩,⟨Z1756,(R Z6972 u28 28),Z1756,Z1756⟩,(R u116 Z2706 116),(R (R Z4011 u12 12) u76 76)⟩,⟨⟨(R u1 Z828 1),Z5432,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u7 Z1992 7),(R Z7596 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z4733 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z4860 u12 12) u76 76) u109 109),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u57 Z1253 57),Z5618,(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2285,Z3528⟩,⟨⟨(R u1 Z392 1),Z4989,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1609,Z5838,Z1609,Z1609⟩,Z2499,Z3776⟩,⟨⟨(R Z699 u94 94),Z5213,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z7148,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,(R (R Z2848 u53 53) u56 56),(R (R Z4135 u84 84) u93 93)⟩,⟨⟨Z926,(R Z5456 u109 109),Z926,Z926⟩,⟨Z2083,(R Z7723 u104 104),Z2083,Z2083⟩,(R u126 (R u120 Z3301 120) 126),(R (R (R Z4755 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨Z267,(R (R Z4887 u12 12) u76 76),Z267,Z267⟩,⟨(R Z1364 u28 28),Z5667,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u62 Z2356 62),Z3613⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z5021 u109 109),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R Z1658 u94 94),Z6810,(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u121 (R u117 Z2551 117) 121),Z3859⟩,⟨⟨(R u71 Z733 71),Z5241,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1859,Z7334,Z1859,Z1859⟩,(R (R u57 Z2948 57) u61 61),Z4341⟩,⟨⟨(R u117 Z1053 117),(R Z5510 u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2169,Z7773,Z2169,Z2169⟩,Z3352,(R (R Z4777 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23814 ok23814)
