import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s14627 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 303125) (lf 811091) (lf 126457528238156)) (node (lf 1695883) (lf 44535120453701) (lf 3359063) (lf 1044942874816839688)) (node (lf 8043618172539877081226) (lf 1531270608053633044) (lf 13691347020) (lf 1044949473765752868)) (node (lf 1044931881915941000) (lf 1585320401457315872) (lf 11543314476) (lf 1044931881915941000))) (node (node (lf 2483134469) (lf 104466155389082) (lf 1007707) (lf 131955757547606)) (node (lf 11879456905) (lf 8043708269824413548682) (lf 3457381) (lf 6125012663782550487052)) (node (lf 12819112095) (lf 53332287348821) (lf 1138788) (lf 7674737355146901635140)) (node (lf 26941055131685) (lf 195719848542276) (lf 112162668904506) (lf 26941055131685))) (node (node (lf 1188959098322862084) (lf 12953567408) (lf 3440925) (lf 936825696562053132)) (node (lf 5704425491) (lf 6375989323) (lf 3391859) (lf 7674593213570546450452)) (node (lf 12953329809) (lf 122610245001371) (lf 105563586068508) (lf 1044953874094030918)) (node (lf 4228243499) (lf 16108036264) (lf 14362869846) (lf 4228243499))) (node (node (lf 95117487743109) (lf 46734412161093) (lf 3473723) (lf 7305577260705321746440)) (node (lf 14563942537) (lf 8855446076609906966672) (lf 10470121500) (lf 7674755344256643710998)) (node (lf 6778363941) (lf 12913153249393488019486) (lf 1573032) (lf 6778363941)) (node (lf 132504104607919) (lf 1925351) (lf 1008926169741606984) (lf 132504104607919)))) (node (node (node (lf 1335429) (lf 319511) (lf 1859795) (lf 119860995244116)) (node (lf 1695919) (lf 44535120453641) (lf 3440987) (lf 7674755336560062316552)) (node (lf 15944730714125) (lf 1761367) (lf 14228217940) (lf 8191237165519779430438)) (node (lf 58827831877675) (lf 15101272225) (lf 119858310889516) (lf 58827831877675))) (node (node (lf 10000375941) (lf 4094124061) (lf 1827007) (lf 128657491050586)) (node (lf 7674638256168252833928) (lf 44535388921925) (lf 3359083) (lf 7305631306099873546252)) (node (lf 14966579355) (lf 14564384981) (lf 15704612970) (lf 7674755369545411149892)) (node (lf 24741897609229) (lf 1612353544697692230) (lf 123157785346106) (lf 24741897609229))) (node (node (lf 221195) (lf 6644392003) (lf 3178785) (lf 972868787232243750)) (node (lf 14295474325) (lf 14966972615) (lf 3219847) (lf 7969876226739257507860)) (node (lf 8265006124671624773776) (lf 1794253) (lf 10469572636) (lf 1044957173300052048)) (node (lf 12819226795) (lf 1630370142498668586) (lf 128655746220132) (lf 12819226795))) (node (node (lf 112711552966797) (lf 116561924366530) (lf 3547567) (lf 7674521149379438624776)) (node (lf 118757994446984) (lf 5839167571) (lf 11543830572) (lf 1044949473094664218)) (node (lf 94569275629700) (lf 15101321375) (lf 14228455508) (lf 94569275629700)) (node (lf 106114751766673) (lf 1892527) (lf 1035951066443415624) (lf 106114751766673)))) (node (node (node (lf 1204363) (lf 11585104751533025091626) (lf 2023543) (lf 126458065109076)) (node (lf 3288473613) (lf 48933166948361) (lf 3211615) (lf 7231790286609372577804)) (node (lf 10478020865789331144716) (lf 122610110881943) (lf 14630469643) (lf 7969930282029413957674)) (node (lf 129204227498147) (lf 1859683) (lf 128654404042796) (lf 129204227498147))) (node (node (lf 13221798021) (lf 1564735) (lf 3482023) (lf 128657893703776)) (node (lf 12013707411) (lf 1495239061920104516) (lf 3506539) (lf 7969876222341210996748)) (node (lf 53328528777233) (lf 1794139) (lf 11275567132) (lf 8191291225207982391364)) (node (lf 792728653582860428) (lf 128108608413863) (lf 131953878499386) (lf 792728653582860428))) (node (node (lf 1269899) (lf 15235326147) (lf 3178801) (lf 936856482887630916)) (node (lf 10256777031044682629126) (lf 53331750395977) (lf 3441021) (lf 1044949472692011028)) (node (lf 12013838499) (lf 1843357) (lf 119857237147676) (lf 12013838499)) (node (lf 1450033) (lf 129207784521898) (lf 16107700336) (lf 1450033))) (node (node (lf 81605370723245044590002182) (lf 116561924366468) (lf 3457357) (lf 7674593206973476683784)) (node (lf 50031738740763) (lf 14698602707) (lf 12483387450) (lf 8191237162221244547104)) (node (lf 1035923583015338118) (lf 14967038111) (lf 1376356) (lf 1035923583015338118)) (node (lf 132504104607913) (lf 24696987696) (lf 15704342600) (lf 132504104607913)))) (node (node (node (lf 1597587) (lf 105015911211163) (lf 2023655) (lf 123159664394326)) (node (lf 10805715085) (lf 50033081294923) (lf 3514795) (lf 5682272791614206427148)) (node (lf 6375596055) (lf 9076798002144061571270) (lf 15033171979) (lf 8191237171017337569328)) (node (lf 8633859947400709554314) (lf 15772475619) (lf 981886979388538938) (lf 8633859947400709554314))) (node (node (lf 1237127) (lf 12819325103) (lf 3162383) (lf 16107044964)) (node (lf 14161207443) (lf 14027432139) (lf 3441009) (lf 7305604288900155785236)) (node (lf 123708011454623) (lf 12765696389844702937114) (lf 102265050841116) (lf 1044957172494745668)) (node (lf 96768634421388) (lf 132506789404841) (lf 1053954475876499532) (lf 96768634421388))) (node (node (lf 42334217707533) (lf 14161633475) (lf 3506485) (lf 7231754255613330292744)) (node (lf 10805764245) (lf 132506252353681) (lf 3383707) (lf 7453367393773962166294)) (node (lf 15235080355) (lf 1826911) (lf 128653330300956) (lf 15235080355)) (node (lf 106114751783085) (lf 16175161519) (lf 116554944118856) (lf 106114751783085))) (node (node (lf 1433745) (lf 963883583311200390) (lf 3424597) (lf 7453367386077380771848)) (node (lf 120409073901723) (lf 46734814781461) (lf 1105992) (lf 7305793448880598712356)) (node (lf 128104984289445) (lf 53332690018337) (lf 102266124582956) (lf 128104984289445)) (node (lf 8855301943827497287824) (lf 16175145137) (lf 8855419052257054507084) (lf 8855301943827497287824))))) (node (node (node (node (lf 1106053) (lf 4093943829) (lf 1666398940256026706) (lf 128656551526476)) (node (lf 1695879) (lf 48933166964805) (lf 3408215) (lf 7674737322161552801800)) (node (lf 1286173) (lf 1531272257522401300) (lf 14227767303) (lf 7305793449980110340134)) (node (lf 1400875) (lf 1585320401457250336) (lf 112161729380396) (lf 1400875))) (node (node (lf 9463472261) (lf 102816283967642) (lf 1007675) (lf 123159932829786)) (node (lf 11879587985) (lf 8634058124478226456714) (lf 3506533) (lf 6272586616372495335436)) (node (lf 14966595743) (lf 48934106603593) (lf 15436177510) (lf 7969885260326791331908)) (node (lf 33538393350187) (lf 195719848542244) (lf 116560715481146) (lf 33538393350187))) (node (node (lf 11342585993) (lf 12953567392) (lf 3473693) (lf 972859991139221526)) (node (lf 5704491029) (lf 1712335) (lf 3506547) (lf 7305793440084505690132)) (node (lf 15100813457) (lf 999919527894007962) (lf 1053947876390813724) (lf 7969930299621600002122)) (node (lf 12819243183) (lf 1925227) (lf 119859653148762) (lf 12819243183))) (node (node (lf 95118293082253) (lf 55530505183301) (lf 3506491) (lf 7674512142180183867400)) (node (lf 87970997764232) (lf 1080987069898670224) (lf 102265856811066) (lf 7305631313796454940698)) (node (lf 94569275629730) (lf 12913148743045081579550) (lf 1376328) (lf 94569275629730)) (node (lf 106114751766697) (lf 1925327) (lf 1053962166686400584) (lf 106114751766697)))) (node (node (node (lf 1597573) (lf 4228177943) (lf 1859763) (lf 123159530176596)) (node (lf 7600842271574581133446) (lf 48933166964745) (lf 3473755) (lf 7969930263337716285448)) (node (lf 18143888187405) (lf 52232775720983) (lf 14362402902) (lf 7674737338654227218470)) (node (lf 90068884478223274941366282) (lf 15101206689) (lf 123156845821996) (lf 90068884478223274941366282))) (node (node (lf 11074117765) (lf 499757) (lf 16510599358) (lf 131956025983066)) (node (lf 1543675923) (lf 44535388921869) (lf 3391851) (lf 7231862344203410636812)) (node (lf 12819095703) (lf 15101272279) (lf 16107233392) (lf 7969903274725300846660)) (node (lf 33538393350181) (lf 15638257891) (lf 12483067962) (lf 33538393350181))) (node (node (lf 352267) (lf 13356277955) (lf 3162411) (lf 936842189236469802)) (node (lf 14295408773) (lf 1695943) (lf 3375485) (lf 7674737328758622568468)) (node (lf 2886000675) (lf 1794205) (lf 112160655638556) (lf 1044957173836922968)) (node (lf 1433771) (lf 13355992207350703931434) (lf 1572964) (lf 1433771))) (node (node (lf 7526974222789667537028) (lf 954875284410613892) (lf 3490121) (lf 7231862342004387381256)) (node (lf 118757994430600) (lf 6107603027) (lf 11543863340) (lf 1044953871141240858)) (node (lf 783718705347707014) (lf 14967070935) (lf 14362673238) (lf 783718705347707014)) (node (lf 132504104607917) (lf 1080992568866095278) (lf 15033172040) (lf 132504104607917)))) (node (node (node (lf 1335435) (lf 11585104751533025091610) (lf 7986798679) (lf 128657088397396)) (node (lf 3288473609) (lf 48933703852041) (lf 3342687) (lf 7305577262904345001996)) (node (lf 10478020867438799912972) (lf 119311441649815) (lf 14630871130) (lf 1044953872214982698)) (node (lf 129205167038635) (lf 6913040483) (lf 131952938975276) (lf 129205167038635))) (node (node (lf 73735) (lf 12953575611) (lf 3383707) (lf 131956428636256)) (node (lf 14161191059) (lf 1495239061920104460) (lf 3539307) (lf 8191237151226128269324)) (node (lf 1297089471455674384) (lf 52232909840411) (lf 864785696924467228) (lf 1044949475913236548)) (node (lf 96768634470564) (lf 15504007367) (lf 12885721160) (lf 96768634470564))) (node (node (lf 1400971) (lf 13624729795) (lf 3211569) (lf 972885279906660420)) (node (lf 14429642899) (lf 62127843418185) (lf 3473789) (lf 7453250300183650320406)) (node (lf 15235063971) (lf 1745101) (lf 123155772080156) (lf 15235063971)) (node (lf 1369121227842879504) (lf 16175161575) (lf 981896874993221704) (lf 1369121227842879504))) (node (node (lf 1187979) (lf 56630687899719) (lf 3490125) (lf 7969741112153366380552)) (node (lf 102815008792731) (lf 14430134467) (lf 1572999) (lf 1044949473497317408)) (node (lf 97318121824421) (lf 8265145767599913156766) (lf 15436415078) (lf 97318121824421)) (node (lf 132503030800529) (lf 202317723467824) (lf 16107044936) (lf 132503030800529)))) (node (node (node (lf 1597603) (lf 102816351084699) (lf 2023639) (lf 14362116182)) (node (lf 11879456909) (lf 58829174317131) (lf 3375461) (lf 7231799293808627335180)) (node (lf 6375858207) (lf 9076798002144061571222) (lf 15033524320) (lf 7969876249829001691198)) (node (lf 8633913991695816810634) (lf 15772442819) (lf 102261292859450) (lf 8633913991695816810634))) (node (node (lf 1368199) (lf 12819325087) (lf 3211535) (lf 128658296356966)) (node (lf 12013756563) (lf 112713566560397) (lf 3457393) (lf 7305631310497920057364)) (node (lf 10805813393) (lf 12765696388194831515674) (lf 918839887569453084) (lf 7674755370644922777670)) (node (lf 1433647) (lf 16108036326) (lf 13691781196) (lf 1433647))) (node (node (lf 42334217805837) (lf 15235375299) (lf 3522869) (lf 7453115184498247565320)) (node (lf 10134659209) (lf 1080987069898670284) (lf 10469212167) (lf 7674728322658879438870)) (node (lf 12013887651) (lf 53332690034775) (lf 131951865233436) (lf 12013887651)) (node (lf 132503030849709) (lf 1974503) (lf 1053958868151468104) (lf 132503030849709))) (node (node (lf 1695889) (lf 1035941177349128326) (lf 3473749) (lf 7674728314962298044424)) (node (lf 6862900449933387776138) (lf 48933972254741) (lf 1138760) (lf 7674728330355460833316)) (node (lf 128104447385737) (lf 53332689952801) (lf 105564659810348) (lf 128104447385737)) (node (lf 12550824099) (lf 132506722107568) (lf 119860458373196) (lf 12550824099))))) (node (node (node (node (lf 1138821) (lf 169328817504276) (lf 2023651) (lf 131955086458956)) (node (lf 1433759) (lf 40136939708425) (lf 3490135) (lf 7969885227341442498568)) (node (lf 18143888236565) (lf 14295802005) (lf 14228185172) (lf 7674728331454972461094)) (node (lf 32438747504683) (lf 1585320401054597152) (lf 116559775957036) (lf 32438747504683))) (node (node (lf 11074084997) (lf 499771) (lf 25502367804) (lf 14630551642)) (node (lf 14027071633) (lf 8634058124478159274122) (lf 3539301) (lf 7305604284502109274124)) (node (lf 10671579287) (lf 53332287348809) (lf 15704580202) (lf 8191246189211708604484)) (node (lf 26941055131661) (lf 1603336999258325028) (lf 117660227125306) (lf 26941055131661))) (node (node (lf 756683911430455428) (lf 106115624206496) (lf 3490077) (lf 936838890701586468)) (node (lf 5704425477) (lf 13893198023) (lf 3449251) (lf 7453367392674450538516)) (node (lf 15101075617) (lf 1843419) (lf 12886179868) (lf 1044949476315889738)) (node (lf 1450159) (lf 1630370142498865226) (lf 14631305306) (lf 1450159))) (node (node (lf 112711552868493) (lf 55531042054213) (lf 3522875) (lf 7231799291609604079624)) (node (lf 972865490509791368) (lf 1080987069898653840) (lf 1376391) (lf 7969759136447480545306)) (node (lf 92370051022980) (lf 15101321431) (lf 13691584588) (lf 92370051022980)) (node (lf 97318390276241) (lf 1925295) (lf 1080983764853276744) (lf 97318390276241)))) (node (node (node (lf 1204359) (lf 1531963) (lf 1728691) (lf 1035944469373681748)) (node (lf 1187857) (lf 48933703852101) (lf 3490139) (lf 1044949471886704648)) (node (lf 10478020867438799962132) (lf 103367511432038939215151174) (lf 14362001419) (lf 7969930279830390702118)) (node (lf 102816082665643) (lf 123709622460577) (lf 11543543852) (lf 102816082665643))) (node (node (lf 13221601413) (lf 499741) (lf 3195139) (lf 15033204832)) (node (lf 10134659219) (lf 42336231399437) (lf 3441003) (lf 1044925282898968588)) (node (lf 14966579351) (lf 15101272277) (lf 16107044875) (lf 8191264203610218119236)) (node (lf 26941055082509) (lf 16577798375) (lf 126456320278586) (lf 26941055082509))) (node (node (lf 614411) (lf 13624713411) (lf 3457325) (lf 936845487771353136)) (node (lf 954848892909928580) (lf 1827023) (lf 3391869) (lf 7674755343157132083220)) (node (lf 11208532131) (lf 1843413) (lf 116558702215196) (lf 11208532131)) (node (lf 1433767) (lf 15772442795) (lf 15436611686) (lf 1433767))) (node (node (lf 7527046286980976582794) (lf 112163408068740) (lf 3375437) (lf 7231871349203642138632)) (node (lf 1269787) (lf 6107619411) (lf 12483354682) (lf 7674728328156437577760)) (node (lf 8486285992611741450374) (lf 14967070927) (lf 14631108698) (lf 8486285992611741450374)) (node (lf 132503030833297) (lf 1974385) (lf 819272) (lf 132503030833297)))) (node (node (node (lf 1597579) (lf 11585104750433446215706) (lf 974951) (lf 131955623329876)) (node (lf 5436219409) (lf 12101460473106039095364) (lf 3375457) (lf 7453151215494289850380)) (node (lf 4228128799) (lf 122609976631447) (lf 15033171975) (lf 7674728336952530599984)) (node (lf 129205167055019) (lf 7181475939) (lf 12886425658) (lf 129205167055019))) (node (node (lf 188423) (lf 12953575599) (lf 3178761) (lf 15435874404)) (node (lf 10403111059) (lf 1495237412451287052) (lf 3375473) (lf 1044949472155140108)) (node (lf 12953329823) (lf 12765696389844703002698) (lf 94568469331996) (lf 8191327254005001420868)) (node (lf 96768634470540) (lf 16577781959) (lf 1572936) (lf 96768634470540))) (node (node (lf 1663115) (lf 14161600707) (lf 3424565) (lf 972891876976427088)) (node (lf 14429708439) (lf 62128917192781) (lf 3506557) (lf 7674611229068567592982)) (node (lf 11476983971) (lf 1745053) (lf 10469802012) (lf 11476983971)) (node (lf 11216124826914795126800) (lf 1974507) (lf 13690830920) (lf 11216124826914795126800))) (node (node (lf 1187975) (lf 118211393151171) (lf 3375445) (lf 7969849198544423469064)) (node (lf 102814874558611) (lf 14430134419) (lf 1572875) (lf 1044953871543894048)) (node (lf 128104447402121) (lf 1843297) (lf 15704850538) (lf 128104447402121)) (node (lf 132504104607889) (lf 202317723467824) (lf 116561923440716) (lf 132504104607889)))) (node (node (node (lf 7158066364012550996100) (lf 104466155454634) (lf 16577781975) (lf 126458199326806)) (node (lf 14026940557) (lf 58829979623499) (lf 3391845) (lf 7453160222693544607756)) (node (lf 10805829787) (lf 9076770979996205891734) (lf 1106020) (lf 7969930293024530235454)) (node (lf 8633913991695749628042) (lf 15772442787) (lf 1053944574500208698) (lf 8633913991695749628042))) (node (node (lf 1630343) (lf 864796144299262110) (lf 3326231) (lf 131956831289446)) (node (lf 14161240211) (lf 13758980237) (lf 3482023) (lf 7674566191972782178324)) (node (lf 12953329821) (lf 14967070923) (lf 954868684588482588) (lf 7969930297422576746566)) (node (lf 3288719403) (lf 15638249640) (lf 1053958873923010644) (lf 3288719403))) (node (node (lf 80999653353768227677749252) (lf 8338874188302428700867) (lf 3359035) (lf 7674476113383164837896)) (node (lf 10805747849) (lf 1008921229322190992) (lf 10470088732) (lf 1044942875756363798)) (node (lf 15235113123) (lf 53332690001999) (lf 11544100908) (lf 15235113123)) (node (lf 106114751783081) (lf 1974479) (lf 14227767368) (lf 106114751783081))) (node (node (lf 1302667) (lf 1035945575395639430) (lf 3490133) (lf 7969876220142187741192)) (node (lf 8043492070650799079562) (lf 1531272257522516036) (lf 13691314252) (lf 7969876235535350530084)) (node (lf 792726454291169416) (lf 53332287299617) (lf 1053947877464555564) (lf 792726454291169416)) (node (lf 12550824083) (lf 1007715) (lf 123158993305676) (lf 12550824083))))) (node (node (node (node (lf 1204357) (lf 516119) (lf 2023603) (lf 117661971955796)) (node (lf 1695903) (lf 48933703852103) (lf 3359067) (lf 1044943974328483848)) (node (lf 18143888236557) (lf 972894631594852500) (lf 14227767307) (lf 7969876236634862157862)) (node (lf 32438613270563) (lf 15101321377) (lf 117659287601196) (lf 32438613270563))) (node (node (lf 13221568645) (lf 4094124077) (lf 2023615) (lf 126458467762266)) (node (lf 14027202705) (lf 1679437) (lf 3359079) (lf 7674539165976971395084)) (node (lf 12819095707) (lf 53332287332425) (lf 15704342539) (lf 1044943978355015748)) (node (lf 33538124898341) (lf 195719848296484) (lf 119859250413626) (lf 33538124898341))) (node (node (lf 106507) (lf 12953452704) (lf 3522845) (lf 936839990213214246)) (node (lf 14295408787) (lf 1695947) (lf 3187075) (lf 7674728321559367811092)) (node (lf 123708011454609) (lf 1794261) (lf 1035913683047874588) (lf 1044953874765119568)) (node (lf 11745452199) (lf 1630370142498865194) (lf 15033958496) (lf 11745452199))) (node (node (lf 112711552835717) (lf 55531042086981) (lf 3350935) (lf 7305586267904576503816)) (node (lf 118757323341960) (lf 1728595) (lf 1376395) (lf 1044942876024799258)) (node (lf 94569074278532) (lf 15101321423) (lf 116559507652692) (lf 94569074278532)) (node (lf 132503030833321) (lf 1892559) (lf 14630469704) (lf 132503030833321)))) (node (node (node (lf 1597575) (lf 34638576050203) (lf 135255098540210) (lf 14227898452)) (node (lf 2214731789) (lf 44535120437257) (lf 3539291) (lf 1044953869933281288)) (node (lf 10478020867438799962124) (lf 103367511432038939215151126) (lf 14630838362) (lf 7674728333653995716650)) (node (lf 102815948431523) (lf 1013431976446263456) (lf 126455380754476) (lf 102815948431523))) (node (node (lf 11074183301) (lf 4094009373) (lf 3416479) (lf 126458870415456)) (node (lf 10403094675) (lf 44535388872717) (lf 3457387) (lf 7674728317161321299980)) (node (lf 1318945) (lf 123159866687700) (lf 16107266160) (lf 7969930296323065118788)) (node (lf 11068316684945203691532) (lf 15638257863) (lf 128655343566906) (lf 11068316684945203691532))) (node (node (lf 1155211) (lf 14161584323) (lf 3522861) (lf 972881981371777086)) (node (lf 1237015) (lf 1712209) (lf 3416479) (lf 8191291198819703324692)) (node (lf 11476967587) (lf 1843405) (lf 117658213859356) (lf 11476967587)) (node (lf 1564847) (lf 15772246187) (lf 15705047146) (lf 1564847))) (node (node (lf 7527046286980775231620) (lf 116561454579844) (lf 3440973) (lf 7305658325498614562824)) (node (lf 50031738724379) (lf 14430150867) (lf 12482723851) (lf 7969876233336327274528)) (node (lf 1035923583082487942) (lf 14967038159) (lf 15033761888) (lf 1035923583082487942)) (node (lf 106114751733905) (lf 24696987728) (lf 15435874376) (lf 106114751733905)))) (node (node (node (lf 1335443) (lf 105015911276715) (lf 974935) (lf 119861129461846)) (node (lf 9731940489) (lf 1663051) (lf 3408225) (lf 7674512144379207122956)) (node (lf 6375612447) (lf 122609976533143) (lf 15033491552) (lf 7969876242132420296752)) (node (lf 6862972516324592599178) (lf 7181492323) (lf 954865381221662778) (lf 6862972516324592599178))) (node (node (lf 1122439) (lf 12953575583) (lf 3195149) (lf 15704342628)) (node (lf 12013723795) (lf 1495239061920055308) (lf 3408241) (lf 7674521155976508391444)) (node (lf 15100813471) (lf 12765696389844703002650) (lf 864793393505976348) (lf 1044953873959813188)) (node (lf 95119165653132) (lf 15503777959) (lf 112163071754316) (lf 95119165653132))) (node (node (lf 1155085) (lf 15235342531) (lf 3473717) (lf 127557308473424)) (node (lf 963857191810515078) (lf 62128917192777) (lf 3539325) (lf 7305793441184017317910)) (node (lf 12013854883) (lf 1679517) (lf 126454307012636) (lf 12013854883)) (node (lf 97318524526761) (lf 16175161551) (lf 981901273039798344) (lf 97318524526761))) (node (node (lf 1302673) (lf 127008023044291) (lf 3391829) (lf 7305793433487435923464)) (node (lf 120409073885339) (lf 1744981) (lf 1573003) (lf 1044957170078826528)) (node (lf 97318121808009) (lf 53332690018385) (lf 16107503728) (lf 97318121808009)) (node (lf 8855234388183685070992) (lf 16175145169) (lf 117661435084876) (lf 8855234388183685070992)))) (node (node (node (lf 2483101701) (lf 104466155454618) (lf 1007723) (lf 128657222615126)) (node (lf 10805715081) (lf 129206375243971) (lf 3424613) (lf 7674521151578461880332)) (node (lf 10805829783) (lf 1777753) (lf 819211) (lf 1044953873557159998)) (node (lf 1417261) (lf 1053968771877191842) (lf 12482838586) (lf 1417261))) (node (node (lf 1122313) (lf 106115691323553) (lf 3375389) (lf 131957099724906)) (node (lf 1220629) (lf 6376005711) (lf 3359091) (lf 8191075026037589147668)) (node (lf 106113677893777) (lf 14698504347) (lf 1008911880117026844) (lf 1044949476047454278)) (node (lf 3288719399) (lf 131957033582760) (lf 14228652116) (lf 3288719399))) (node (node (lf 81000834017446539126980612) (lf 1613893) (lf 3440955) (lf 7231790284410349322248)) (node (lf 14563942549) (lf 1080978823360118928) (lf 10469212171) (lf 7674737329858134196246)) (node (lf 1351717) (lf 53332690001951) (lf 12483625018) (lf 1351717)) (node (lf 132503030849705) (lf 1974447) (lf 14362001480) (lf 132503030849705))) (node (node (lf 1433739) (lf 1035945575865442438) (lf 3539285) (lf 8191237149027105013768)) (node (lf 8043618172539944263818) (lf 1531272257522515988) (lf 13690830859) (lf 8191237164420267802660)) (node (lf 1044931881915957384) (lf 1585320401457315920) (lf 12886310956) (lf 1044931881915957384)) (node (lf 102266595197074) (lf 1007699) (lf 13691027532) (lf 102266595197074))))))
set_option maxRecDepth 524288 in
private def p14627 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1cc0278015000a014c00984fb04d60b7416882610fae1c3c357816b034a06a438a81730df51f5e16882610e0a082436d469f87261d4234dc7d70d3e0aa434d47d785560ab436d44cd85aa13323eac1f102b11f4e0a282428da70a743e986d28d43099c1d046998d32082435047d3840e05723e8c4030f9f11f417e47cd844e108c26147cb884a111c08847c9853a03423e3c2eb05fd0f1e14e83c68f63116c23f44bb89761ec4278801100fa1f1c06b43ab8756103a3e3c4e104521f1c232821301de1edc28947c78452108c21244bb897613da353c4c108620fba170c52f0a360204039804f00a2140417086a68f8b013c0028053002606d40db81e302c91f0e2578460897708c412084bb03e2139a25dc4f1046209040e887b109c208a421184bb0a5d1a9e16a805b0d4d1f0626084a1074112ee25d84c08f7f12bc1e247bd872a0e8a21dc43b07891eee027805303d606d20aec423044e05723dcc42308b91ede02a80510f6b0bc41b583428f6704f412147b189e21ec409e84f68f63108c1ab83510a02146c11284f709ce091c0e881f10a5e0b543cd47af83a20fca3b9c77309a11eb63cc82fc8867127421783fd074505760c4843282b7056c0ae840e8de30ddc1b046ef8dde0ddc1be86f08ddf1cd41bd86ee8f57028c3d4c12101151e9e051812301151e961658278847f04840e1823f04791a461ca83a4876f0aac154869080bf0edc0b840218042017a3d1c1c30479114e018801c83ab07a40d6c0650369017e15581ad00be114c0ea4089811201ec0b6800900891e8609280b501ad1e7e1c983a28f3b0ba419082fe8eff0e4c3bf446d874211a4256427188da0ad2134c269001609c23cdc4c108620fd23ccc47d09851e5e225849d0f2b0e8420082fc8f270bbc1834791898212bc1e3478f8326088a236c4a708d9122626a82eb0ee612223c6c1f1048d1e2e22384248877129c26541db83b610ea3c4c3df01151e1e06181108f0b07ac123478383d609123c0c4c9087d1d9626584c904291d8e026804709b106be0b081ae8eaf013402584d68e53078c12044d985aa0aca26bc395078d1356175833a876b013c04c808a876700b40354311869e0a8a011c02300d503ae06b831101d5095e1d983b5081d095612b8255081d134e165827a899f106c1b2842a823f00e408f43d787ae022a219c4330421131e39487570e75062e00d826c8297052c025818a898b05440b344bf85961d5a25ec15307491216242840284a3092c136424f84a2093c207449f88e6130a0c5c1bd03151126005844887970a4c3b14041806601021e3c41f07950f1620f83c68673107c1e2433588420ce2068c4210669017e023805e80bb011c02e4035806a034224cc2d50561084621182108677108419d433788420cda10ac4230429084e211821288d3131424f4071898e01c2232c46908c9116e234845a889f11a4227444788d2111a246c4990919121624c848488fb126423e4473893211ca235c49908d5111624c8444895f12f42574471897a11c2250c4bd094112a626c84be894f1364254449389b2129a233c4670925109626b84248987135421244c189a61092201c4c3080512fe25f840288ef07241ea823303390a862108476832f014c0cb427f80aa0a82037c04f00dd05ae01d816a82e300ec0b8416d807605b20b7c03b02dd0676029819c8333014c0cc427b807a09ea06bc03901ad01ae027806a80db013c03640bd80a202f207ec05101f903ee02880fa84fb00f413e4279807a09fa0e9c03d04f1055601d81548317074c0c5444d897a1132224c01b02cd0e361c682e282ef0064003826e808b00dc0224025804a05da08fc11f0115066e029819a85470154151443b83da022a152c055054910e60a2824480e310e4038442d899e1304201413380e211240994001800201c421d842c829f053c0da447785da0d6c19b444b899e11da0e9c44b0eca074a22ec213086710cc22e44c989b2117221bc4c9086d1d4620184250ea212fa3bfc3a30957100c255849a8efb054c1d144d189a21092229c4370992114a3bdc13d048d10ee264843a88931dec22440ff80a203fa255c4d9097d05a626784aa82c7058c00481688203014405a810088a3074c03884510ef7131c21c44bb87e210c621884ba82b30514123415782ae0564207477981de04323b8c0a5029110ce21984cb89961092266c77706fd0c36209827306190e0e21283830ee213321c0c3810eef125c217c42f099a10923bac15100391dce23c82fe8ee3133c24b4441888211e62628478890f121c26c843e8edf123424c84628edb1364243448189b212023b5c21f044207ec0cc445585ca103a1cfc4c508a907860fa81e101150b9600b8019073d065e0e4819685b70b6c03d82e48ed30c8c3b3c2e905f91ac635881ad0e2d0b16119821e84a7094c1624765898e11421b9c07700f60dcc20d831c8ec70a1c3434761874e054e212849f098a13420a8c15102a6103a3afc40508120c6a3aec12306e51d6e042814882ef00dc050817700891d6620c83ba858b015416282a08eaf00f4125827a8eab0cd43a9c425090e1d4626c84ca8337072c0cd43c988420a741e4449d899e12720e3c421053a0cea05ec0bd01f905560aa81c702e11d3e210835b05da0cd214ac32505a20a523a6c2d305ae17f214ac2730529) (q (ReplayFast.packedGroup 6 0x3c306481b8f9e1b52408c2650e1e1f3e3e784a28e2b0f74151457d85d2185a299c06f0e2a003c152829706ae172c402822d045614ca152c2330fe60b1c1ef857d05491c56037860d858e0a8a2e4c22b098516f6193826505f916e617587ac8b6f08ac40e45b384ca16d22bec01b03310c4613383108af703f42a1c0170331150611987f28a7b030c40786908a772044251406f869201ba19fc41509510bd60f88240856b0994181411380ae044a0f9c1cb0439077e0f981df011501be1a5833f056a14f42de8297100a107c1ed829700de183215ac2f506960cfc15a8543067e0d2c2a085330a7608ac40d42b5867e0bd415a80c3045a16e42be88210b910ad617a833f052e107c11684c308e620142db857b00b60ad413085b280df0e5c38a402b805601ba410c161103f099c405c80b040920760b088069037099c40cc395083e1f0240bc4690fb92056015806a85eb0bd419f85be901f129422d820485eb0cfc2e7834b067e151417a833f06920a5c20f85cb0b76099c11684c3098211cc250880e90270274035481188fa0c0a407c7dd056a057c406c057036d1b3e19385ee85eb0cfc17a469985a21a6219fc23308560cfc3f742f583060d2c14b880105ea1b3c2e7480b88b2116c23e842507fe0c0217ac3db0b920bd431a47998f320c0a0d6c2e90ee505ee1338766801f05ec1a4800f00aa1fcc11d83dd03591fce3f9842a8ea30bb43a84809843a049c07e4807883e0e543be41ad839e06b2402c41f072a1c520d6c1db035a022a220c4410f391e4620d840e8edf12b423486d48ecb1dbc10a45c3844a1652244c00b02c9003e007848882f70d5c0bd448981060a920bdc34902f612222b3c3010a7f11f42514489858e072c0ce801b054902d609280b501f9109e05282e284b708cc3b2417b82f60d243b282c7084e0a9412c825b091111de1c987c086231e6418042fb896e0fba17ac3970f210af616b83ee82f70b1c0bd42b9803a07f417a840e82f70d2402a82a5001e0bec0bd847703b505ee0c78349054a002c17d8019019a096c12c82bd02ca0c4429f82b908ee0fec0bd832f01ae039a29fc41b0913103c10b842a88ef08ec2158407043d0af615e81b885f70d241528019049a11dc14b80ed01fa04742e181e706220ae40c185cf05f614f42b342fb8b9e006400580cd030614fc17d84890a89170e1a482bd1009122611680c30d9e12242e14805854a0ae40dc818f07f6006407e811d024a002c066816502f6038a23bc18f08ee1f2a401c22504290ea613983a88ed309943b44801845a15123ffc0c30ee51ff62ad80c30c291fee01881b88a7f1fec116853e8ff71b3c3164791883e1e422b3c6cf0acd06960d284ac8fb30c9c2f8453d845a14f23ebc1cb03391f2e0f582408ecb10ac20c83ce8ddf0c9c19085de8d7f089435f46cf883e0e543c846bf88461d9229bc225045a14da35ec22d01861f2a17dc31f0d7a0ddc1be86ef05f61afa35ec6bd0e620de437646bd85f61b3c1bc86bc81d704b4075469984c61a62378c2bf0de11b8e16786e28ef308a43bc47ab8fae1f620e1c1c30f550d06094834080bf073402f47f9844a012402582148fef0b340e5808a8feb108c11284c08fe7101c10e47f1845606ba3f7c40705891fb60e882468fd7005c003816487d7027403643cf858e072c1e783ea8fd3106c178836b06311f9e01780cc8fcb112c17f47dd84ce1a42371c2890fb9102605081f88797102434683cb0d1d10263718408812f184413386008047025c01144d3875e134a3f1c5c7064216fa0a6c14d02e11f860c981b28fbf0bac17e47778eee0e121a0c34101f91f76393828f0e7d19a614086688fb70034001832d01991f6639382910e811f5e142828b0e6d1b8e14582890e8d1aa634382830d01197634482ad0cb9102639f82930e811016204840506391a9635286e302121aa2352c10b020a1a92242c41b09091e5e27481610a3919860b083a68cbf0e4c1d04495807a1254144828f0d85125601e80370cc20a0432f426f801e000c1374485807a00e4177831c890308cc122430d88261214186437f85d20c341bf848109290aee15d824d04fd1c5626084af0671122e257848a890f121c087470f84ca1b561ca83a08da7098c1d046a3864e09943cb42f988020be41d244e3845e138a34cc39307420ac4291c4730945138e02d84b9898211c415b446d872a11b419c449f893e1262170c397067101a603481b4840f11a425c41b182a61e7a0d4c173009e014c0d481b103c6138a0d4c173009e0014029801302ca078c0da41a588d20e8a0b9c4f102e60d4427584e1069e12ec03f804f00260144280805b034a062429483450a2603bc34c83e102e10696027805300a21a8c07783450a2505ce25d805500a613ac0b983470a260d4c28081a50a52062436941a582e60d4c1a3851309d606941aa84e0834b03bc1ea82e082e713ac1138423097614240b982070352148c294852f0a36020403982e300a6069416b84fa8d5f10541cb87508a47015402983d107220e643a884150a4506a60b9851b0a1213ac27d832700aa014c357847b094212bc0d4852907a214841c88265074106a60c481a907891abe10382fd04ca1482103c2eb0692144a0b9c4eb097605ca0d4c39707b6148a0d2c18902ba081c36a41738a02142428d808100fe) (ReplayFast.packedGroup 6 0x1e2e04c806c8d9b10642154697831220b234ac3c50f8608422fcc2290f1502be05780fc805300a440945d3805201aa2dcc5d30b7217e215dc3d1036e0b1c15d468b832606da1ecc1eb07f50f5e1ec83d68d0b164c2c582d50b05114e33e828f0d09081e1c98206835f08b40b08797031206bc084820485c7057c34842df83c6091a15fc19307a1046e210883a80e30afc08d8070839f073c3d4427b807a022c00a827a81130114044889e833b0b7c1a782e28127056c0ce401f8126007a095c12b01ad0eb60ba83b1011209ea127c24f08a50eae1d683aa8cfb1a2c33e82890e5d1a2e14082850d1505be0b7814d03010ede1db86c6855b1a5436682ad0d2d1a5615782a90d29227e005827a913b009c022489b8446049c10e4899826e0e3a44bc15f0fc1225605d80fa91070a2414086809097220c42588909107013c02981b690970014009888302c90c4617583108f171e2c3bc40d1853a212c068489380b60ada448c04f00a606d2352c893112101063528040912708cc0f18172910b20ac442489190561ca40b9488f803600640ff488d83261f84445c1b71113026c03548878b7e030c2a248858f7605ca1d3c2b70a460e9a255c4ab074121fe116854c90db01940dc48678bba030c2a448078aa6030c30547ed85960c620d3c29d034d1e5e0c482148d77048c08e87ee8d73074428746a3846609020c5c00903151a4e1218241059a219a2dbc6a3074d096617882588a4b05043c443418326088410e840b01760d041e8410790ca10aa020c6930d76041c35c401f803e0102228c33101f9065e0ad8196817302e406b4365800e006413641bd803600640ff824e8343012c0de81a108a1029e0a28365014e0e3a1f7c03102cd081e1f782070741143e1ca84a1095e21b41d144fd8fda1e6a01ac119061600d2073c0e709e621fc26e822d09ca14941ea85170a16039c279887f09ba08b429585b70482091c119812f068e0d4c276850f09fa108c1ad82d5070516de29584f309ca078c073887f03a2145c26e822d0a3a1e5c21984b7110a0fd2292c525100e13a42db851c910b0b5c27c48078a4a00ec01b81e302fa057c403851c9107079c0b340e7807200dc0068003065e03a407380cd027a13ca440c4130fa121fe01c8037027a0324071487d81de0a8243dc225042521e6142873290e303a401c8037001a000c4384877819a039a43ac13d01d121ce061830290e3039c09e80cc90df108c254486d909e057c0c181b28d5f107c35741d983d2076404540a7899e08dc11a82c30116029c12341f3839607cc11080bb01f921ae0a388648f130f743c4486990ca10ac121824110cf07143d34865846e08d404548638f561a3a42fc85f0b7d2186175830085bb01d404182dc90bf16d419185c090bb062435f485b80a2014c11140ab80aa02aa41ec077107902ae126801c806b02ac01a485983d606e238fc2250421096612c827e84bb1034205825c85930b2413d471381a603922bec48b0afa1822375c5810b160c9c2c2420f8e261c7c10786ea90af16d42df83270b8d02ce05880b3081d215616888548ba70b5c2dc85d290ab0984193872e90a7018c0da46db80c607a40da46d784ca2062332c6db0cca0a2436b485182c2163a41cc1610ab9097612e8826906b05842c1481b849609f219cc3950671144e13385128eef08cc267475382c2164a2d9c8390995144e13285d489170bac176860683e708e40f941a78672122c19a413f86aa04fc316858d0c1e18dc20f822b0b961c5407680f70c4a1d4c15086f5106a186a0d1c4ab0f3d04fe2d9813f0f6615fa09fc81b034e206c3bb85b3027e0bac1a5876b08361c542f280ed06b20cdc24685c8827f0d2c2e2834b0c52144c287876b08361c542f280f306de04fc0d1862a8b6708cc2bf881b0466069e1a5876b0b9e08ac0b0839509a211a42d983a48347068c21784cb100e12dc25383f10342213a0d1c1a3096e12740b487bd034e213a3b7c76f109d206e2c285b70c251dde3a58776902f107c40b47e385d2206a3bbc5bf0b82173c2bf87e305d2107c11587ad04ce0d5c2dd4403882e100a09fc3df03c204fc045446b88d6128a0d5c32102f5069616a877683470e541f881a303560694427c3950789213619382650fbd1a8e10383f485f70b5c35182fa8f7f13041ca87be9097122c19c46d5860214fc36a484982c21e7a423c29d1009211614e82b0902f205c268484384ce1f7c420c53f074d206e133881a907f0b4c158483d810e0b72179c2f30f2120ee3a986f490731db419b483785aa0fca25ac29d05c1124e24984b48e2b08cc38a478d827a1e3241ac3591063106c2f2482f85d60a74193826105a20bf4158847108f51d2e11987b28deb0bac19b41c785d6071a377c8310dde20ba1bdc7470dea0dec3a54833904e0872418c60b0bd60c8c30c482f8c0e0c942ee482d872e0f12415c05100a608823aec2cd0eb920a61778790904f07ec0fe801c8e2b088402987148fdf1fbc2f248258466090a3b5c421083e18a238ac2330ed6072c11045e5846610aa2dcc2d505a2179209fc13f048915060b0822b0ec114ce21085b885670b5402d82b284b7096c2a0400f8a660d1c00745338a661c52411c39f0409207611585348c1b08ac2bf453386a6003a152c40b043901be194861a801f14cc2e7806f054a))) (q (ReplayFast.packedGroup 6 0xf5c01a85b50e9601d42ef854905d2219c116877287af106c1d443c1806a16d411987d28007000c37a43b5800621a21d4c0030e810e16001869c805f000c01740c78006031a1b6c0031141029600180a486c3000c34941df8006077a19bc00307ad093e001824e839f000c0e742b980060ae2083c003020d0cb6001883283b3000c0ec431f80062192053c003014d0c2e001878884bb000c12e40ab800602aa179c003104d070e00181c283b7000c0ed42b580060ed20f0c00303c1022e001808a803b000c00e420787360bca0fac3e1027d00d601a83490bba000c10380350b6a0ad420d836b0f6e0f7408381f50da50ad615a830b0dde17b42ea85df0fc617c2185c3d5040d068e1c9841303450b7609e87ae840f00d41a48206859f08943534207800616d413485ed006a0ad416d84fb0baa17cc07385eb05aa0b3c103872f0dde106c1b587e90e620b2c1bc810702821bb2103c00309f60cbc20d836b040e17bc1f381c9020d0b3e1e08732856b0d1401a411980061eec3e58785046e149201ac5dd006a167c2f3822500ea0d5c1a785490bd603bc41d842506b20d6c23284b90bbd040621886b907e100d62ea80350bce17b41ea85dd020217c201ac5d5006a04642eb85970bb6176414e82ab844a201208cc035023217b41128267103217c2105c29d08d904662ce859b0b32040614e826708d900d61f085d50bba082c1dd810104d217b413386dd0bde099c076865f0bce128c23e849b0eda0bac26a87df066e0c0414c830b023200d421e846706c21bc41ba82db0e650a96077805b0221082e1f085d504161772108c2d5027a13f2105c3bb04d217b42f985e704ce1b9c175859f01de082c2a3835105b617a416a873284170e4c32f849b00ea0cfa0cac00310d207bc33e417b89821284424415587261d4207cc26708ed03a60c982a5057d039e2ee85130bd901d603a85b481bf1a8429f817a80eb10842f380df00ea0db40738003046620ac3a086a3104a101c3d381950d05039e20f85f081bf01d411980df0fa601d411986cd0fe6055441887ef0f42107c21080e701d217842f183d506a616e2074c075046620c436687ef0f421fcc0aa834701cf1bbc197864f0c92082c32140df800601d411987ef1056037c07380f901d21e240fa8141048903a6418834706921bbc19782db0ca9039e21085e681bf10841a285e680eb108c2cf403d8d9a08c4108403b88421d5201cc2ab0cb100de1428704801b0e5c1d44003807a07442798039006e13940f881e30a5613a4073831f04561b042828003027a038c05f800d065613e428b82d707ea1e6c25b83ff0fc9003636085050a160ba401b8039007a13942798003027a038c05f81e309d208ac073831f104a03a4276400389ba039c01c8037001a000c28280cd0186038c06f8517007a13cc27281f10a5613e403a82d7007509be11480e988461dca073c0e909e600e401b86b710e100f601e826f063e0b3c27982dd065a04bc0a2851701ce12141c284970896137427c85050a3a030c15a432d807200dc006800301c61f6c35b80cc85bb13cc09e824709e509be2798039006e21d416e803d01d209ba16ec039080909be1a982dc807b00f4196826e810711a4041426f8d6e00f206fc4f3007200dc0a280e2807b13cc01e877b09b900f6282803d006e13e4137845309e6125406f8246892b030c01e8037092a1b2c36382850cc51b0619686b781ce12161948484871b09941c9889e865b0cb4074c4f3007200dc0a280e881071084268403b807600e436082090d6d01d6041807507191d2617487d0894b126c25284c9089e116c0d74741846620ac3e146e186b61b82371c05b05a2098c15b41c983de0722343c6870d1a21e439f41c98282091a049c1c901251a1e37188830d0d1b6611686d88def0f5409f46bf81de1afa1bec6f706fa1d22391c7370e820a043a346e185da229236cc873018619ea34ec0c7060d046e114811a8d371a6c36c869d055e1b82068c39701a11c8616382be8763074444b43ad84c620fa0bac6330c420c8430a416d832606d2044c175075a0ec400d808900f205b237ac0530fed1b4e12082470282073a341c23304390b26164875e86ef1a0c379837706f51a0e1bc837a8cfb090443582468bf30e4c369445f808605f2186c32505da0d6c186410d88be118c23c8445091a1f1c08683790de9046e17580ef0846046c3b983790bf112e620d87a908551156163827e880b000c006803710ed0b261648404885f10bc24b826105a20c9c3cc8385021612e207dc89508aa03ea33dc7b10409024e203840d012502de05b812a83e7089421740c7818e032c00e40a5814a228a086c22d021904960f581b2820304940804091847207ca010c091004114f6116853c8cef08b43c343b381320eca017c02f0ee9059e017816688a7114c235c67d05160a1c141867a88a7114c2358291051a1a0a235c721052619da229c4530e450a562358294913f227c3b448a581de16ca3d7c7af048d228e16181ce9143073c26741538726054c369489f8a7e0e8239ec22f09a1114e229873c821b030c086441d883a0c72416c88f04a9204e112820490070e4c35046938d2610aa3e1c2330d2617923d4c231042510b6211842c8f2b0c9c13287948cf3062440142ab8cf60aac33c46d98d361b623cbc25503a5) (q (ReplayFast.packedGroup 6 0x1ac32781b90a810a1e37d80dd04021b1a044c34f069a0d441a283fb077215240738269071e0a4c143803908a61be406e82010d8500e61fd8351069e0e3c269800b0ce60fec2698015068a0d3c12982cb075e0d3407382690372022401c866b106a17fa044c38f013e0db2010c34506a20d341a783ed055a0fec13483b901ce1cd437f87310e32152414982870cfe1c94044802304a61c2435980210e5915262f685d50a9217742f385ef018616d2156c34d069e0fe415644dd850617b42ea85490b02039c26e42ad84d2039c39c40cd800a004427085010a12033406182ac8d7310a43d9445f80ea117a2f4c8390ae1145e2f485f48817145c3c142c784660b1c24a42bf8f1e102c15f46b7872a107c25e43af875e1e920fcc0a303f10dfe16b837e856b0ad40dc45178a2e14720adc15102b50b8631b864f05c1119e21084668143028444e46ad88420d6c26646ab8ab2030c30946a98c22030c2ab469d845a207234ac0c30ad11a4e2c280c30a69044e09781128a8f099c2a3468f81de21ea345c80f0f3d0a5613182950bf11a1e1a9826d060d0fbe0b083ee8be70c8c2f945478ec21344100846908f2151a340c2e9064620422dbc2d30b6d16e6112822d0a710e8611582250af10af62dc83a0801b003415e45f385d222021cdc39b05910a1614283fd07fe1f3c1d245bd864e00d22dcc3ff0b7a128a249c79904020a12006c4930019166e2dc86330b3617ca0adc15b0bb119f62a0867d098212842a0879f02c2160c13185808a83150423b858e8cfb17bc13186008ceb05843374673813201aa2dec47d0b7904963c28141024919c6009800502c903d607a8222876b106c1f183b48cdf208c268448983c61dea017c489005d0b1e163816c8913006c24441f3884607ca336c23706150bce0f1889107b10a7e175841280cf064c345806700ca0a7c02782f311360f92334c393067d129600c80fc87df12943de418b83160fba1ecc3e307b1199e13383008ccb0cc4129466380b61fc226ec16100b61aaa0dfc16100b61ab2010c1bf00410a7e1cd829e82ff05fc26e430d88420c32209c229082504960f58124821b030c086437786b20dda24ac19306821fca13fc193111a001c005834704fe102c404878e84ff0afc390827e858f064c0748221058e125232ec2630069196e1778329070910b61cb809087230e4421643f786d620c21d5c71300390cde3bb8173014d04de09b8143066d095e1d582568577064415d43b7876e0fdc229465587f2195232cc3290f2502f605e80b5063519561fb80a90615193e2ff8625053a18da324c5bb0b9e0a742e243218b52168c19085a487cb0f941f1808a8c87056c3eb45e98bd217f22f8c415082e18722f4c3210bed178e2a9854d0642153a2f0c265006900ee175803a8baf181c30882730bb9039e2eb80e68bbf186c307879d0c590e9e30e8611064218ba17cc269006a1bbc19782db05f1073616983a682e307340b845db8846107c2d745b5872616761758566824f03fc09381290855117e22f808a8acf099c2b386a085f316d42eb872e851b184c2ce85a2850b13043cc87ad09420be2141c72305061ccc143872685070a34141873e806f0a1401b45d9911606ca2ebc5d70c1e098413285fe8baf098c13285f48b731d342eb428f851e19d22d3c4210846169a14fc29f07a112fe25f83ca8b3f062429c42818b720a02147c71d051e1c6a1dbc59f10c50ab615683b70d890a462ec85db05220a3434645db8d020a4c39945d98e6e1d1c147868e8baf17cc2ea82d50bd502960528784850b082433282850cd2199a2e9c453006916e62dc867105221c122dcc293051a19b22dac74d0c0a185442a863284af095c27240a58f760292140c6730e0e0a3c3864133811e04ca01bc037050113963438034851308bc27242818ce219b4140866e806f00dc14782890e0500de01b870a850b0a3c14286de8b3f1eac35440918312024229dc2650a761c3a2cec1890b09166e16886048b330b4c13088928b2f099442087688a8f0e8429fc40106011216075842a831f0bb419f40c98192216c06381fb031e02be111889b015d0abe1b882ae887708cc2424093842e024a209c4231149024620f843a810b0214048432b883e1efa053c32b014d0cb6415832c801b104c006452b86de0f6226ec41906c2091c1f381ef09090f6620d84dc82ff08cc366412587b204920b7c16f02fd149617587c88a3b0f640d94517813206d2285c09d10291416118836089fb0904121813503c1026e04d85d289f720f43b843d9902a06d2052c3d9014a1f2a03dc07b010e052227cc22d0ffd073e0a181ce87d30fa41f3808a89e708c434a44ed85aa138a274c1e302b113960c4829d05da03bc3b2833a890f121c19d440588360dac21543f18312213a03ac1ef03ba022a01ac0350b6a17b403a84e50982128426584c9080a152427d83f10f3e17bc2b184b9883207241f383b487e30fc42b18729046208cc2cf821301de12e2272c405045a152226ec1c9076912e61a385e6892f01e43ad449581e60762157c36f011500e601c865d05520abc32d448582e60c7a236c75d085506561f3819488cf0d6c1c1444b837a09b221ec1b3036e026c0fc440586aa00d21f8c1610b0100d601a85dc878305041854035806a16d41e083f107ae1bba1f8c0350b6a) (ReplayFast.packedGroup 6 0x6c012801d07aa0d1c29b834d001607442d3859b040d002e00480c700120014005401d80360d4c1a381910f8a0ed40f4801d00c2002a00ec01b004a04e400d87c506a60d1c0c88031003900961a9835506520d1c00d841b07c6125411d8429017a020c15f401b86aa009406484f7004a03241a3801b005207942b040298652106c177802901aa021415787ed011500a6194841b05de0c6c04282ae80370ca4012801b068e00a420d82ef0016017c051831b06e2024c15740a388360354069801d01260abc04582750631024e11c818d0429017e20d82ef065200a4012801b0016024c069801d0146092c18c805f03720594182804301d5028e012801b06a600a4049807700f2002c02f834d0cb2036c05481b905b605941ed865502dd024e01480250036002c194835308360bbc18e825105de0ca420d831d004a006c1a9834700521dac0648385036a09dc0c18039100200d406581530b95017e01280c906520d34177807b092e024c051805e8127106c157811f0635017e01480250036002c194835301920d3427d841b013e00d4018801d036a06e402f8093049e0954229400b80161fec32d405f813e01dc194802500360d4c1a380c9069a01ec15184fb100200a41778215030600d401880b3003a087c065805f0496171c32482d10e761d0c145868880bf027c194865904ba036402f828104121a6a065c5ff0656180a064c83104660dac1b8836f105602140ec82af02821202014c02500360d4c063888900d602642408025009e006c06380310051031e027800b005a196a018c01902ee196a014c04f0652009400d835300d60274444803510020d1c3b581bb003a00a41258277052200e40b883bd02fa057c0d885ca80530ca40dd8353069a0d1c035809d013200d420d82ef0632114c1b9830501d5006e19482ef0012006c0fd8687068e0322012c41b05de0094004835302b500961948031004a013c20d82ef03760d4c0638659070a00a441685d2818f013c19483530376106c0de802d0766031c1d5403188360bbc3214025883606dc0da80250cb20d4c018402581960ca41a6841b05de05440128353006a05940f3817905b6112c14840318062112a059c41b01fa086c00c80b306ca095a10ac32d094a08820a7c14f0371081e3cd85d083ef079c2b0419180360642055c0d3016a007405582bf097506461ce819108aa0f42091c423084218241fb85a2807f048c01f418f8842063a0f5c3cb10360a42059c017000e0b9415c40ad815a0b2405941df8ca617ca0bbc17706c9073e116854681bf0e4c06f41c580621312010c22d004105de1a9817683770d4c01141a384c616da0a3c1e9048d04b61cc839a816302c43f340b9825a02e2099c0470265050e40286a705521f0209cc88f040d04de17681a2824b0b4415b85230bf103ee16d864080cb098401a4003837206cc032800281d3051c09c83e8819b089c216408384b2020a05cc315017102ee0e281f6812f0ea42b0409586ee0df41bd4089844a16c2041c253063100fe166808a805f19c401740398b9a00fc01c808280e303a41a0825a807300e411985ac807300e401f84890ae500e62ab8039011200fa01cc0710c2200e431380ef007e18bc086887b0462020e394857280e300e431380ef0452020c211834d0c5e00fc261848d054218741798572807300e41a386108073020c1ea834b0aae0bdc354803f007201c4044c4e90ae501c630e82e905ee0e9c13740398c6a0894041820d007e106c1a482f106d61804038803903220f341e7840f068602ec0ff40838c6a083431d80830c22025414b80cd011210442f880fb05e2025a07dc63b01060254313829d0c020d5c31386110aae1aa41a7811b0c5d033617580cd0c4d02261ca886f09360222066c2e705d2187420d809786960dac2158343046e03ea04ac635055618ea044c70f0bdd020e31a863b010618f41a3862706a6180414e87f508e20eb42f740838c7618d41a9803f068e189c300829d03d608941aa855701de020c43d82150462060c2054083807e118425784d70306049201fc03f0aae163c11780950c6a19f40448421010502561a980898c6a00fc35485570b1e08bc4288071040a180422d842508420d243134083868e189a038c2a70c221aa404b8205101e11641d2847d0a7d00fe1a8863506aa18442c7822b06ae18bc42880970d9e0a1201cc15f0366078c2b94033897e0a4200fc01f02be0d441a6834f071e00cc07380390a02152c2fa853d026e180a01cc34d069e00cc073801f02be0d141a8838f007e051440080390186205c27081370d5500e62ee8609010600e201fc841007e21843338551080208b440783a4807f177443f880f00731a442fc861307a61842019c34d003e057c1a28351069e039c2aa86250c1e08b417580c30cf60c0200fc01f0ac205141c740218186202a00fc351069e0e3c00f81e70f160fe41a68269068a13741658253019a22640ef401f869e0d341348021068a0d441c783fb0772039c2a4828701121bf400f8453004603740dc86b10d261b2200fc34d069e039c1348717012a1bf41a8834507f615241c784d30596094c01c80150e5600fc019804d1132050c0e7801f04f60a3c21a81bb00e10a1e1fd83b90a92039c1348651050e11ac1db84d30596094c00a800b098e05140a181371002)))) (q (q (ReplayFast.packedGroup 6 0x21cc36c856d08fe057c16f844702262162056c0c302c2081422b8459094211f43ca8034814b154430480450b1205842f08020810b189405280450c4600d400e83db06a6185c0428038814b15b43ea85510c4616240b0803507aa18a41ca83530bf6098c16883a50a46224a049c42f0069018e116855080ab0a2c01a405186121bba027c39502850126309803504ca18c435587d905f60c0c31f847b09420f6c32f8038807f09941938049092500c6027816d03ca00fc15f8055006100fe027816d03ca014401f404f809e018c018803f81e60f9200bc1db10a60c2a008c01707aa004420c8039083600d43ac8273007e039c13487a50e4d00fe1a7800c8023106c00683450afa106401c80110822185c30d8421072612a424d86a1069e17da00bc00d069e00d420c8039014a00341a2876b083615f4008841101ce12ac2f9861a802300342b4801109d216fa008c419007200341a286090836181c3078393031e126c4248584801b00441a484190072005c20d800d0c1618642fe80df0c59003601f8011015a00340598093083217d401c85dd052a183a006c22d001a079c1a585b90a8a001424040b38126106401c8017083602cc1c9832f04d200d407381de8167024c056841907aa0ba401c86af0c6d02b620d82f88157001441240938022005c20d86070bee019420d85f7083200e420d809310e611ec250861b015317e401a40938696153a042c2950bf5004620d84190072005c208801101260214305862d0c621a042f540938afa024c3034085883200e40088085014b0e4c1cb8636810b00443b5841b0afa106401c840308fa00d418686090ed21892008c0850836106401c83d50c66188431c862b07260042042c41b083200e4042860b0c0e18243078393061a1772042c41b0afa106401c801708220214049c6170842186c1c9869f067e1dfc23a820305fd021620c8039010a18b420c8039010a189420c8039002e0d6c1bf8034810b0e3401a40338066158201fc571083200e400b841b08220e4c2b080330ad6157c2b4842305d21f441328562802f106c37740058466005c2028145000a0bd41a382f8802f08cc0a0813d0d76005401f84070d060b140e580fd002e02040cc403f846620ac2f28085007d00561f080930029028e21085b2813f05842d5409387aa0eea00ac0150126078c4488729046a08dc0b7809f07c9024e0498141026a005435283e4812700540a0814507aa1a8c0b983b5014611240c582db04fa024a051c18101ba0b6c2cd86d104021c0200ac3bd002a058c2b2855d0ae204f4298878b037d00561de8005046608fc00a40a183c6001204bc71504661a8c1d48825000a077420386bb0af61a0a049c03509ca0384141408b87ce1064074824703b207a41b4810681031ca4002406b83da21b2004c51d0fae0024035814e80ff0c9c304407d82a207140b38306809b16fc0cf8337024608ac0cf84cb094e01f403f88310e2a08cc1fb813f010a0dc407e8543009901fe30985a307e2183a03ec1230456183c0b081b100530f8401c400180520002039c6030b0606242d040718256038a024c26507fa0af2022c4e90ad900de119804900e100ce1198004802b00d4052857702b21a8c2b7855f05ae108c16740138c361b84312400d86961a72002c5610066090c09a8241000a005401b846d0832139c0ec80390ad6004c2bb856f07c615d40068034806f15840198037000a15b43d9841b012e157c005836109c20a7c2844037800a15b400a856f06b20d6c215841b0ad500ce0098561048609040a080ba802b1f4c2b040138ac222141ee84fc80230c3401a40058ac2022c09a8405000a05041f48033077e15840458135080a0f04002c011002a01f404080d703a615840398005008a01fc009816b010200541a38885033a00d41a4826b006d00ce1a383450ac2101419786ef00660144029882b041e06a2019c347068a1584202832f011604d40a083e90126028c16182cb006a028401940a384f20784213803503d602860508282812709042b0408b84861582041c2650b7d017e1a2862c809b03fc07e80070429012e3e6847309b1012611982c703261fcc031822102520f92023c33d001d00a601484f48063064c110823b07c900a60188029069a141c1a284df00920134023851109aa123c223867680630d44014c049009a011c01485110062141c26a848f088e012c27782330cee1ecc26f404b809a012401485110062141c26a848f08ca1fe2018c0290a220124026804706aa137c1168031021e121c21f82ed0eda132428683350ff2106c1ac85e509dd00c628c80290a220d54024804d009604bc018833b0e9e0cd4173850d06b20de4194841b003a20c42158127032e1b92018c48f08ca1fe441284ee805301240238519005213bc3fc8463088a00c426f8677068e141a018c02909de1fe423084af08e2147c3ab852706ae0f5427f87630a5900a61fb850d00520d2c26f40298092011c1a385070186110433b402586aa16fa005c35505de106c00d8029004a00c41a3808b001604e4194805f015a020a045c151073a0aea041c13903fe02ac096879080bf0ca4005801b004a04e4177868680630f8400d402980360f8400d8025027200a4414800b08360bbc19483530cb2056c05681fe80530e641ce83290cb612ec164400b86a6) (q (ReplayFast.packedGroup 6 0x46437b800c803f01ac023834900ce007c007857f0b8e15142dd805b006a0204009406b87b600e2023c3d5002601ac1ed8039000a0e5c007801d00ce011c01a406b800a00740338353002616ec32e820a80cf007c00683d5012d007e1ea801f03ce001408c80131002107c28784c080c30a0c01a402182ae05c200bc015048d003600683d50009003601a8061002e0084007858b00260f6c01c83530b06003434c40178042004c00b806707b600e400781610f1a00d43cf84a308e603342d485390dc60d4c2d0402180d6019c00b83db00721e3401a801302c21e7c24d84a707e2168c010853880d7003c0308067002e1614009878d006a1bac349853a80cf165403083db0072006c216857e80c300d400981190036018400586d70b7d01861ed85f1002600e420f801b0d3e04642e080130d020bb400e83470b7d017e279842a80a70dac00e4017802e007c2f4401b8b8604641d0401780260f6c01c8393074612843fa855e801f0d3c1a6800f0bea004c1ea8005002e160c0b083510a96144c29e4017801e04641a785ba801f0d1400e801307b60f5401c8005053a0ce425684690151003614e806e800f017c08c800d001e0f54002835500360d4c2dd8017036606dc2ec80230136001c038401782320d54400801302be197435b400f801a046400781f70365003e007800d02be08ec1ea8005109604641ee801700a5015e0fe80f480a7004c2dd8801102e16fa007c357002600d41a4801d001e0464029800507a600e41c9808300ae019c0af83a5094611f4426880710c1015e08c85be808f200421084d10f8211e413280470c15014e00783c300a5003600681e7003d014e1a4801d0232001420f83531002134423c85c7008f004c42685be801b00341ab819300a608ec05d806b0615003608c85bb006a064c009826300ae001410b821900a6003c030834b004608ec1a3804704d200343da830b07ba0cbc04e87970ba5018608c81b902be0d2c1ca841f100212f202bc193000a004c1ca80350306046400e85bb078e098c03084ad00ae11a40504061872a0a741e3826304e1007e08c8560801f01ec11d889106a20d341a2834f00be039c13480990a3a06d40d982d90046018405681fd016210a41ea800f003e038c12e831301ad02b611180af016a038a04cc0130306064c3b7800480f708ec1ee884b03b5017e02f807b03ce00ca03dc05f024204643d1405f8232048402f83df0479017e0568121023222440598497029201ec04c805f02da057c05dc00500260e5408c8801083e1df2059c1210276224418540ad87160e1c1c4801e8043099401040a185c606e2024c5c908e60212002c5cf002615d400281610b2213a402440058aea004c2e7800509d20cdc30f80350b2e0d3430940058b9e001402480a10b5e025e04b80aa814300142ba80130b9e15641168529084606c425c8038809300142ac822d002601242ba85cf0e5208c411985db0b5e1174049c0ef00dd02061318124800b00142d782250bb614a42ba85cf027a0b7c35c859102fe00e40bd8012800b0d4409f83570b9e001424081e30ae901be1a3801c80bf04840e182b480971a4c14680c30b3e1aaa01dc3230069004e2e5801300760d3c316403b80260d4c0654013807616ac009858d01ba18e42ff80810c6e01bc2aa805b0126183c061805f06ea1f34025885d08fa0a5c32780ed0f6a177a02fc013010201bc2aa80930c1e030c2c680dd007616ac115805f01c1024e040806f0aaa00ec06f85aa810315c400a85210392034c121403b816602aa009c013046600ec1a480050142120201dc013007608b42aa8357000a02ec240403b802602f406e8521006e18dc20f862d09961db4052801d00160d4c30d864f0e9d004e009862d09d215c2009c5ab084602b406e803b06960d242aa85ff0026024a01dc5ab003a00ec2aa80ef084602b42128465042608c4040403b803a16ac21180ad0a420d5c26187f5084a1234257846501b20b8432780390e9e106430d800b07ce00ec1ac803d020e060c36d40d986ae005406c40e18bfe016c31c801d01de0444221803508e2166206fc0dd00260d3431640dd8ae207c42908241039219b2035c15f00d5024e049860e81b30b7c2b840d58f660724069c23707c900ee01d860e80df0d4403740d184620572037c62d0c6e17fc1aa834b0c1e0074417803480270d1c31c84230bfe08a4261848d084a111c16a801d002603bc43e806f09c60342037c25f00de016c068c00b0b1901be08880bf00de1e4a065c0cb06ae1552065c60f0186172c05985ab0193046c02240c787b610ac01c835901a102f6119834f000a091405dc1e30ae102ce1a980a4812f0d2404b40ad844a16aa03fc3450039018e20b854e808b0d2400ec01d008a1714244856c808b011400e85c50f1a15b2022c6250b12058402285fb0c56018c01a81a303a21a8c2e240638c4a162411580450bf6169c2688469006a098c330404586ae007201fc2d3006900762e280350c4a01fc00e8589008a0d4c01f404582c215442fd826300b6073200ec625007e018c00e83530c2e17ec131856d09d2188c14a881900720f84314403f8c4a15443048063006a099401081610b1200fc0228622814b00441d440858b3200d203fc62b00c602142a886250c12030c0528623015a162401a807f04ca) (ReplayFast.packedGroup 6 0x7443bd853905660a7400b8004805f168400783a1000e16c4015807f0b52130416a8431005e0b742ca402f8056003c003807f0b6215e42d485a10a72025c276402b8062165401884f1083e001401980d5000e00c42d885a1084201fc2d482d5001e15e401783eb0056027c322402f8062003c29c803b000e16c42d0842100fe00bc2d440318156107c02b8004805f0b5407d400f805e003c2d080310b860014009865d103100c6017800f006213a42af4031805e003c2af802f000a003c2d08489000e16c42d482d5083e16e4353400f8156001402485bb00de003c400841f098212bc0184049801e2004002841f009201fc2dd85c700aa0a5c2df80070102174202ac41f001e01fc2e38801084a116c261847d088a221c008800f100216fc3ce85450b82011c0298205003a057c21580ed0432203433b4049801e20040028013108e16ea018c29d0672004a017c04900b600bc018805506ea01b202ac04300a9018600385d08063010c017880107c200e413f815f0062004a02dc595002a0b7c2af4049806601242ca807f00ce015600983e100720e4c0178801000e17442dd85c705aa0154260805b03a220dc25b849d00d610ca02dc1930786067c28e816d0fc201e4046850b029a1934323814b0c950156250843107460ec41fa40338066157a017c7c5005d012600a82de804f010c003802707ae1742016c4210089009e1eb8023001615fc2df85c70a8a009c02285bb00ae001420f8048804f108400f805b09f1008e005834f00e900662fa80c30a95002e005801905de106c194807c80330064003834d06a6166a00cc35300320d3400382da80330d4c00c8355004e196405f806f0842002c34e8013005a197437d80230d4e1d4a016c8350cdd008e37d8023077217a2013c02700160282013c25f00262064002806f084211dc0144023800e0eea00cc06f00321994194873f0e8e018402a824d04da009c34640198e8a1c040098095005a006438080130cba1ccc125800b06aa0ca43a3873f00aa1a3401186b50cae004c177869d02c214d405686d101b6107403d402d86521c04009802d0e66197404ac00b106900b61aa8747069a0c141b2826d0da2009c016868d0d6a015439f80ad0a96154c04a829d025e02a4002409581ca0c5c04a40a98cae1bcc05486e906660e0c00a8800815b042c08486f30dd202a608e845081430e84021869c813b14bc2e880d50aed026e1f38106810f0e5c01c40838b7e217c03282fc8103019424f4075802616ec03f85bf05d600941338057110e1b54002406d8026171c03f842100da16ea038c1b1007101b6012880107c200e407c85be80af004c01288010b76015c2e3834d00fe221c2df84210621015e2dd802500262004036857f02c201c4037842100ae00a2038c0251002221c40f85be80db16ec009802500da10841fe83ff00de221c2b385be80db16ec01285450026200426584c10eda1284036859500e2073c2df407180de002c43e85c080db16ec1f080390f3e01ae401815f04fe16fa034c2d50b75018e29c80c30b4500961ab85bb00d2018c033802500b3019402c406986a2171a031c5c30087010c033405b8b7a1bbc02686ea80af05ec2bf4043801e0d4409f805b001e0d5400f84210086132c01c80130726015a02dc60d06ae00544124057867e00e200fc2eb003e122a021c00f06a207d2018c4210361007e0268584801f0d5c1a8800f046600c4003835500ce004c2dd841f053a17442e385bf05d6099c24c849f08de11a423c87dd0406199a007c74b06ae003c0c1801300620e541e284b1091a010c076806b003e16ea021c0130062003c10f840708560d64033839503060f14258848d0b761494012401f838e0092007c01300620e54110821d01da01ac203800f00d210ac1ac81a70b75003e003835103a20874203840d044201ac0798057105600c4007801f03ca0fa401c8357008616ea00fc007087a10240fc801f090a038a018c005006200ca02cc5bd0a65010e25a8169096e174441b85c6806f0d3c0218039006e13a405583a0806f000400984e900b2004c274839300021054345816100fe00dc210865d0b0e0bb425540598b0620d4115868a8087004c01c83930002159403f834d0b3a15a201dc03b0af101062f080128077016c2d04001828a026c1a8834d017e13a4020803700fe004441282eb0186138429c854f010600ec031800106b20d9c03a84390876010c07180cf017202dc187840f0722120a000c09b069a0d4401b80410186018c2a7803b104a14e426d80c5018201fc21080070ffa13a4349834f0102152c118803f00ca1f7c3a4847b08ea11c426482b1056e21ec38f8299049201640788185030e0002020c09b02b207bc1a8834d0a9a142427480bf006e01fc412808300e201d416583e7069e175c03680408107021c03b83690105026e1a6835101331a5429840978cba004a044c65d09c5020e18f808188560d34008407b88ee00e201ac325006901c619880fe803b0d0c00e406b81ee0072033c34b0039011e178801c806f13a419b402f800e00da00dc01b0111007e3f5802e801f075c019400d82c2004a003c01f001e011c1ab83550b7616fc003857f00260d2c0b0801d10ae210a003c047003e00341aa85bf00220d5c2dd834b000e0f5400e800505d6031a023c01f001e))) (q (ReplayFast.packedGroup 6 0x4ca001c019044a108c212845b041a007400480210022006c006837106de14ac0ec801702be000a00dc019084608940108359003a0024008804506ea122c20985e3070204bc16f853080230024022802106b2007400884230032089426084a1003e104c27085350a0a057400d80048043004c2118019044a132c2648011003a10ac118871f030621ec0048021008a03bc01181e30a61008e004801d03aa00440d988910136057c0384021884608942658009004200141f080450072007c33440218846006411284cb0992004421582310e3e002410683c3072a0244025828d019214d2003c007003a029400c855b0b62002c31980090c2a14bc00e8011008a03bc086850510f5007600a80251002130c23e88870b7e00740208300803b16fc175800e8037004c424802880330d5c00440178132081200ac02d0011003e0228008801b002c00484e10a36142427880c30191002e1a78009801a002c00b837500a20022006c00b003600542a68503002e0034007842306ea0024112801905aa132c26484d1073e13042188011099a06941ac835f06ba04c4215823107e61c7c3dc81050342204a00ac017001e108c1ba800b0012006c112801909a211e400a4019861217d428b80190359006e00b80090612002c1ba801b001e0834003801d02e6008428b856501aa0b6c2cd832f033601cc38840218036003c2118017001a083400e83a10421007600d8489002e0024005800f0846089426884790aca15a400ac1ab0025003600a800d000a003c003852f003615dc2448593031200aa00ac00d000a0024003800b0c2a0ba4007801708461ff43ce847d08060e54009400d8012001c005861505d2005c1ba830902ea003c211802f09f2156a004c01b000e003400e852f0c42002400a80228013001c00e801b001a003c106857705be078c0a08008803b00340058017001e008430385f7044a0b54013801d0009009e00680210036005416f856a8043006c01080150f8a008e0a383b48043003c00987f502020012004c48900110036011800f041a0e8421180270fea132c25784c9001a00140108697031200e435f8053007900860068005002e00c4007820d0742002c1ba80070b061614342801c801b003c2118017001608341d084d1073e009c081801100360f8c006858509d61a4c1da811b102601e403b804702be157422f83e1004100360078423001613441cf804d01860032018c0270206003c10683a10016001c30287fd0b2618544108012805f001c04e402b8036003c10683a10016004409e86b902fe021c02f40278036003c01780270a02152c2c18565027a03540158242805f003c00580110036001c297855b0b2615dc35c80d5085600ae0688004804f006c015853509c214c401383d90009009e007800b0fea12bc00883c302ba08c40138053085500ae00d801705aa003c0f984b705b9008e007820d0742002c00b801b0846001c30385f70c42161c16a84c303e611cc25b808505ba153a005c00f0846002c01182250fea134426584a1089a0e7c26483550a9e00ac2c38013109206bc01c83e1000900ae011800b0ad6006c011800b06aa153c00782250846132c26487290462024c43d402386aa01bc176801706b6003c11280070826156c011854a801b00344094023806a1ab200dc00f041a170c00b85bb0036002c03085c1006a1ab4037401b801e08342e1801706ea0184003859b003600142dd85bf003b108c26584c909a211e4260847100b216f403281a5099a1e64439849f056e1d9c3d68117011e0d64062829705360d8c1738491003a10dc076867900b9006e00b8375000e166c16d826901ce1ccc1f083ba802f001c00b85d1000e005c319802b099e08c4302807f001e083400d800100460d442c9855b0d1e1e04152402b800e005c302863300fe003c31080310b2600cc2ad802f051200ac0024033800e005c1a886328063001c00b85d10047001c00b863309d215da00bc017000a008c017800f002600c42fe82250846013a018c4e9006e139c045402f802e171c0028013001e16ec03f829d041a170c4024023802e008c2e3857f000a01fc00781890fea12bc1e485ba804f001400781890791008e00b8005001e008c01c8037019a162a011c017000a004c1ca800f041a0e8420c80230bfa162c0c4805f07e21ae42598553089e198a011c00f0026001403f800106a20d3400f80e70daa16141f7854c802f009c00b802f001e08340118173069a00dc00881948047004c03f84230afe0f8401c802302c204dc2e040178026009c03f800f0846089401784e907c2005c01c85f102aa1702017c56100570f8401b40278b8e15bc007851b002a0b7c06a85530b16108c00380130bfa166c0444017801601b2007c017005e01fc05585c7005600bc00b80ab001e010c34e84c308fa009c2e0806f0b7e221c3ce402f805e005c01880ab0a8900c60218016805f00bc007822d002e009c015803100c201a42bf84c3091a170423382a10026041433a4031805e171c015800f045a130c23e802f0b760d3400f800f002e009c041402f8156005e01785a1001e15e427880070b6200cc2ca80170b52000405385a5069a00fc17685a300ca0c0423d8471108a224c00280d50a71005e015800f0742168400385b1098210c4261847305aa1654017857907e6) (q (ReplayFast.packedGroup 2 0x16e400085db0982000c2bc80050202004a007c001001a157a001c003001b029400e40038006005400080190a72018c11588230e79000e04f80018006003400c801d0002201a006c009001e0d3c11280190846130c22284cb09921db4001860b0a2a154c17587790d7e03bc34780a3067604540e086bd0582) (ReplayFast.packedGroup 1 0x241a9800f00060074000800d0016168c278801900c616e4004804507b2108417583210ee5000e0038019001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14627 : (runProg 6 (evenMask 217) (s14627,get4 s14627 0) p14627).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h27 h28 h46 h52 h54 h64 h76 h90 h94 h100 h110 h114 h119 h124 h127 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u91 := (R u27 Z1341 27)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u28 (R u27 (R u26 Z1395 26) 27) 28)
  have u20 := (R u28 (R u27 (R u26 Z1396 26) 27) 28)
  have u60 := (R u28 (R u27 (R u26 Z1398 26) 27) 28)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u63 := (R u127 Z3211 127)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s14627 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R u28 (R u26 Z1302 26) 28),(R u57 Z2945 57),(R (R Z5745 u60 60) u124 124)⟩,⟨(R u71 Z326 71),Z1819,Z3716,(R Z6861 u52 52)⟩,⟨Z651,(R (R Z2161 u46 46) u58 58),(R (R Z4548 u60 60) u124 124),(R Z7559 u52 52)⟩,⟨(R Z1022 u92 92),(R (R Z2477 u46 46) u64 64),(R (R (R Z5256 u60 60) u100 100) u124 124),(R Z1022 u92 92)⟩⟩,⟨⟨(R u1 Z41 1),(R (R Z1497 u94 94) u125 125),(R u62 (R u57 Z3130 57) 62),(R (R Z5814 u60 60) u124 124)⟩,⟨(R u71 Z366 71),Z1919,Z3780,Z6919⟩,⟨(R u71 Z739 71),Z2243,(R (R (R Z4688 u60 60) u114 114) u124 124),Z7798⟩,⟨Z1077,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z5540 u60 60) u124 124),Z1077⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),(R (R (R Z1654 u92 92) u94 94) u128 128),Z3454,Z6083⟩,⟨(R u26 Z450 26),(R u7 Z1992 7),Z3835,Z7102⟩,⟨(R u76 Z801 76),Z2336,(R (R Z4985 u32 32) u114 114),(R Z7828 u52 52)⟩,⟨(R u7 Z1143 7),(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R (R Z5623 u32 32) u60 60) u124 124),(R u7 Z1143 7)⟩⟩,⟨⟨Z285,Z1723,Z3594,Z6741⟩,⟨(R u76 Z590 76),Z2080,(R (R Z4116 u60 60) u124 124),Z7278⟩,⟨(R u26 Z882 26),(R Z2426 u63 63),(R (R (R (R Z5125 u20 20) u32 32) u60 60) u124 124),(R u26 Z882 26)⟩,⟨Z1217,(R u127 (R u119 Z2862 119) 127),(R Z5680 u100 100),Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u28 (R u27 Z1349 27) 28),(R u121 Z2961 121),(R (R Z5766 u60 60) u124 124)⟩,⟨(R u71 Z332 71),Z1825,Z3737,Z6869⟩,⟨Z657,Z2189,(R (R Z4584 u60 60) u124 124),Z7609⟩,⟨Z1032,(R u110 Z2493 110),(R (R Z5290 u60 60) u124 124),Z1032⟩⟩,⟨⟨(R u65 Z66 65),(R u62 Z1510 62),(R u127 (R u119 Z3257 119) 127),(R (R Z5833 u60 60) u124 124)⟩,⟨Z386,Z1925,Z3801,Z6939⟩,⟨(R u71 Z746 71),(R u76 Z2272 76),(R (R Z4716 u60 60) u124 124),Z7803⟩,⟨Z1082,(R (R Z2634 u52 52) u55 55),(R (R Z5570 u60 60) u124 124),Z1082⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u1 Z1678 1),Z3469,Z6435⟩,⟨(R u76 Z479 76),(R u71 Z2021 71),Z3868,Z7148⟩,⟨Z808,(R u126 (R u110 Z2382 110) 126),(R (R (R Z5000 u60 60) u100 100) u124 124),(R Z7846 u52 52)⟩,⟨(R u71 Z1169 71),(R (R Z2743 u54 54) u55 55),(R (R Z5639 u32 32) u114 114),(R u71 Z1169 71)⟩⟩,⟨⟨Z293,(R (R Z1759 u100 100) u114 114),Z3620,Z6759⟩,⟨(R (R u76 Z597 76) u92 92),(R u57 Z2086 57),(R (R Z4246 u60 60) u124 124),(R Z7390 u52 52)⟩,⟨(R (R Z916 u90 90) u114 114),(R u127 Z2437 127),(R (R (R Z5155 u20 20) u60 60) u124 124),(R (R Z916 u90 90) u114 114)⟩,⟨Z1222,(R u127 (R u119 Z2869 119) 127),(R Z5688 u100 100),Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1469 u25 25),Z3018,(R (R Z5781 u60 60) u124 124)⟩,⟨(R u7 Z337 7),Z1833,Z3752,Z6893⟩,⟨(R Z677 u46 46),Z2222,(R (R Z4643 u60 60) u124 124),Z7678⟩,⟨Z1056,Z2507,(R (R Z5308 u60 60) u124 124),Z1056⟩⟩,⟨⟨(R u65 Z71 65),Z1553,Z3335,(R (R Z5848 u60 60) u124 124)⟩,⟨(R u65 Z421 65),(R (R Z1945 u46 46) u54 54),Z3808,Z7012⟩,⟨Z773,Z2295,(R (R (R Z4919 u20 20) u60 60) u124 124),Z7809⟩,⟨(R Z1123 u94 94),Z2649,(R (R Z5584 u60 60) u124 124),(R Z1123 u94 94)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u65 Z1695 65),Z3545,Z6611⟩,⟨(R Z515 u12 12),Z2041,Z3876,(R Z7165 u52 52)⟩,⟨(R u65 Z845 65),(R u126 (R u110 Z2390 110) 126),(R (R Z5034 u60 60) u124 124),(R u65 Z845 65)⟩,⟨Z1182,(R (R Z2770 u118 118) u125 125),(R (R (R Z5650 u32 32) u60 60) u124 124),Z1182⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z1764 u100 100) u114 114),Z3675,Z6813⟩,⟨Z615,(R u121 Z2121 121),(R (R Z4416 u60 60) u124 124),Z7465⟩,⟨(R Z969 u91 91),(R u127 Z2446 127),(R (R (R (R Z5181 u20 20) u60 60) u114 114) u124 124),(R Z969 u91 91)⟩,⟨Z1226,(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R (R (R Z5703 u60 60) u100 100) u124 124),Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1487,(R u127 (R u121 Z3055 121) 127),(R (R Z5800 u60 60) u124 124)⟩,⟨(R u71 Z362 71),Z1873,Z3763,Z6901⟩,⟨(R u7 Z723 7),Z2236,(R (R Z4667 u60 60) u124 124),Z7709⟩,⟨Z1072,(R u121 Z2544 121),(R Z5524 u100 100),Z1072⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u127 Z1594 127),Z3382,(R (R (R Z5860 u60 60) u114 114) u124 124)⟩,⟨(R u65 Z428 65),(R u110 Z1952 110),Z3828,Z7061⟩,⟨Z794,(R Z2319 u46 46),(R (R Z4977 u60 60) u124 124),(R Z7815 u52 52)⟩,⟨(R (R Z1128 u94 94) u118 118),Z2699,(R Z5604 u32 32),(R (R Z1128 u94 94) u118 118)⟩⟩,⟨⟨Z263,(R u65 Z1703 65),Z3569,Z6723⟩,⟨(R u76 Z573 76),Z2076,Z3881,Z7266⟩,⟨(R u65 Z853 65),Z2401,(R (R Z5052 u60 60) u124 124),(R u65 Z853 65)⟩,⟨Z1210,(R u119 Z2855 119),(R (R Z5666 u100 100) u114 114),Z1210⟩⟩,⟨⟨(R u71 Z321 71),(R Z1813 u100 100),Z3710,Z6857⟩,⟨Z641,Z2145,(R (R (R Z4506 u60 60) u100 100) u124 124),Z7539⟩,⟨Z1009,Z2461,(R (R Z5233 u60 60) u124 124),Z1009⟩,⟨Z1233,(R u119 Z2911 119),Z5729,Z1233⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u26 Z1305 26),(R (R u57 (R Z2948 u25 25) 57) u58 58),(R (R Z5748 u60 60) u124 124)⟩,⟨(R u71 Z329 71),Z1820,Z3718,Z6864⟩,⟨Z652,(R (R Z2162 u46 46) u58 58),(R (R Z4581 u60 60) u124 124),Z7605⟩,⟨Z1023,(R (R Z2478 u46 46) u64 64),(R (R Z5266 u60 60) u124 124),Z1023⟩⟩,⟨⟨(R u65 Z62 65),(R (R Z1498 u94 94) u125 125),(R u62 (R u57 Z3131 57) 62),(R (R Z5821 u60 60) u124 124)⟩,⟨(R u71 Z368 71),Z1921,Z3782,Z6920⟩,⟨(R u71 Z740 71),Z2244,(R (R Z4704 u60 60) u124 124),Z7799⟩,⟨Z1078,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z5549 u60 60) u124 124),Z1078⟩⟩,⟨⟨(R u76 Z184 76),(R (R (R Z1655 u92 92) u94 94) u128 128),Z3455,Z6219⟩,⟨(R u26 Z459 26),(R u119 (R u71 Z2013 71) 119),Z3840,Z7145⟩,⟨(R u76 Z802 76),(R Z2347 u125 125),(R Z4987 u32 32),Z7833⟩,⟨(R u71 Z1163 71),Z2719,(R (R Z5626 u32 32) u114 114),(R u71 Z1163 71)⟩⟩,⟨⟨Z287,Z1724,Z3595,Z6743⟩,⟨(R (R u76 Z593 76) u92 92),(R Z2081 u100 100),(R Z4136 u20 20),Z7300⟩,⟨(R (R Z912 u90 90) u114 114),(R Z2427 u63 63),(R (R (R (R Z5136 u20 20) u60 60) u100 100) u124 124),(R (R Z912 u90 90) u114 114)⟩,⟨Z1219,(R u127 (R u119 Z2865 119) 127),(R Z5683 u100 100),Z1219⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u27 Z1358 27),(R u121 Z2962 121),(R (R Z5772 u60 60) u124 124)⟩,⟨(R u71 Z333 71),Z1827,Z3738,Z6874⟩,⟨Z663,Z2196,(R (R Z4614 u60 60) u124 124),Z7613⟩,⟨Z1046,(R u110 Z2495 110),(R (R Z5296 u60 60) u124 124),Z1046⟩⟩,⟨⟨(R u65 Z67 65),(R u62 (R u26 Z1518 26) 62),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z5835 u60 60) u124 124)⟩,⟨(R u1 Z389 1),Z1928,Z3803,Z6951⟩,⟨(R u71 Z748 71),(R u76 Z2275 76),(R (R Z4722 u60 60) u124 124),Z7804⟩,⟨Z1087,(R u119 Z2640 119),(R (R (R Z5575 u60 60) u114 114) u124 124),Z1087⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u65 Z1689 65),Z3517,Z6475⟩,⟨(R u76 Z481 76),(R u119 (R u71 Z2022 71) 119),Z3873,Z7153⟩,⟨(R u1 Z823 1),(R u126 (R u110 Z2384 110) 126),(R (R Z5010 u60 60) u124 124),(R Z7849 u52 52)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z2744 u54 54),(R (R (R (R Z5641 u32 32) u60 60) u114 114) u124 124),(R u119 (R u71 Z1171 71) 119)⟩⟩,⟨⟨Z295,(R Z1760 u100 100),Z3658,Z6798⟩,⟨(R (R u76 Z598 76) u92 92),(R u57 Z2089 57),(R (R Z4248 u60 60) u124 124),(R Z7393 u52 52)⟩,⟨(R Z964 u91 91),(R u127 Z2439 127),(R (R (R Z5163 u20 20) u60 60) u124 124),(R Z964 u91 91)⟩,⟨Z1223,(R u119 Z2874 119),(R (R (R Z5691 u60 60) u100 100) u124 124),Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1470 u25 25),(R u57 Z3032 57),(R (R Z5784 u60 60) u124 124)⟩,⟨(R u7 Z340 7),Z1836,Z3757,Z6894⟩,⟨(R Z678 u46 46),Z2224,(R (R Z4644 u60 60) u124 124),(R Z7683 u52 52)⟩,⟨Z1058,(R u57 Z2509 57),(R (R Z5310 u60 60) u124 124),Z1058⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u127 Z1583 127),Z3341,(R (R Z5850 u60 60) u124 124)⟩,⟨(R u65 Z422 65),(R (R Z1948 u46 46) u54 54),Z3809,Z7013⟩,⟨(R (R Z783 u12 12) u32 32),Z2310,(R Z4924 u32 32),(R Z7810 u52 52)⟩,⟨(R (R Z1124 u94 94) u118 118),(R u119 Z2651 119),(R (R (R Z5592 u32 32) u100 100) u114 114),(R (R Z1124 u94 94) u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u65 Z1698 65),Z3546,Z6615⟩,⟨(R u76 Z523 76),Z2042,Z3877,Z7232⟩,⟨(R u65 Z847 65),(R u126 (R u110 Z2391 110) 126),(R (R Z5040 u60 60) u124 124),(R u65 Z847 65)⟩,⟨(R (R Z1203 u20 20) u32 32),(R u119 Z2852 119),(R Z5655 u100 100),(R (R Z1203 u20 20) u32 32)⟩⟩,⟨⟨(R u71 Z318 71),Z1773,Z3677,Z6814⟩,⟨Z628,(R u121 Z2123 121),(R (R (R Z4462 u32 32) u60 60) u124 124),(R Z7481 u52 52)⟩,⟨Z997,Z2449,(R (R (R Z5185 u20 20) u60 60) u124 124),Z997⟩,⟨Z1227,(R (R (R Z2902 u54 54) u55 55) u64 64),(R (R (R Z5705 u60 60) u100 100) u124 124),Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1490,(R u127 (R u121 Z3056 121) 127),(R (R (R Z5805 u60 60) u114 114) u124 124)⟩,⟨(R u71 Z363 71),Z1874,Z3775,Z6909⟩,⟨(R u7 Z725 7),Z2238,(R (R Z4668 u60 60) u124 124),Z7772⟩,⟨Z1073,(R u121 Z2550 121),(R (R Z5526 u100 100) u114 114),Z1073⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u127 Z1595 127),Z3384,(R (R Z5864 u60 60) u124 124)⟩,⟨(R u65 Z430 65),Z1957,Z3829,Z7075⟩,⟨(R u76 Z795 76),(R Z2320 u46 46),(R Z4980 u32 32),Z7818⟩,⟨Z1129,(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z5606 u32 32) u60 60) u124 124),Z1129⟩⟩,⟨⟨Z267,(R u65 Z1704 65),Z3570,Z6725⟩,⟨(R u76 Z574 76),(R Z2077 u100 100),(R (R Z4113 u60 60) u124 124),Z7267⟩,⟨(R u65 Z854 65),Z2402,(R (R Z5054 u60 60) u124 124),(R u65 Z854 65)⟩,⟨Z1212,(R u127 (R u119 Z2856 119) 127),(R Z5668 u100 100),Z1212⟩⟩,⟨⟨(R u71 Z322 71),(R Z1814 u100 100),Z3712,Z6858⟩,⟨Z646,Z2151,(R (R (R Z4508 u60 60) u100 100) u124 124),Z7541⟩,⟨Z1012,Z2463,(R (R Z5241 u32 32) u114 114),Z1012⟩,⟨(R u121 Z1279 121),(R (R Z2930 u118 118) u128 128),(R (R Z5730 u60 60) u124 124),(R u121 Z1279 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R u26 (R Z1313 u25 25) 26) u58 58),(R u121 Z2955 121),(R (R Z5750 u60 60) u124 124)⟩,⟨(R u71 Z330 71),Z1822,Z3722,Z6865⟩,⟨Z653,(R u110 Z2180 110),(R (R Z4582 u60 60) u124 124),Z7607⟩,⟨Z1025,(R (R Z2480 u46 46) u64 64),(R (R Z5275 u60 60) u124 124),Z1025⟩⟩,⟨⟨(R u65 Z64 65),(R u62 (R u26 Z1507 26) 62),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u58 58) 62) u64 64),(R (R (R Z5826 u60 60) u114 114) u124 124)⟩,⟨(R u71 Z369 71),Z1923,Z3783,Z6925⟩,⟨(R u71 Z742 71),Z2247,(R (R Z4714 u60 60) u124 124),Z7800⟩,⟨Z1079,(R (R Z2585 u54 54) u58 58),(R (R Z5557 u60 60) u124 124),Z1079⟩⟩,⟨⟨(R Z190 u100 100),(R (R Z1656 u94 94) u128 128),Z3456,Z6383⟩,⟨(R u26 Z460 26),(R u71 Z2016 71),Z3861,Z7146⟩,⟨(R u76 Z803 76),(R u126 (R u110 Z2377 110) 126),(R (R (R Z4989 u32 32) u60 60) u124 124),(R Z7835 u52 52)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R (R Z2740 u54 54) u55 55),(R (R (R Z5630 u32 32) u60 60) u124 124),(R u119 (R u71 Z1165 71) 119)⟩⟩,⟨⟨Z289,Z1726,Z3596,Z6756⟩,⟨(R u76 Z594 76),(R Z2082 u100 100),(R (R (R Z4182 u20 20) u60 60) u124 124),Z7339⟩,⟨(R (R Z914 u90 90) u114 114),(R u127 Z2433 127),(R (R (R Z5146 u20 20) u60 60) u124 124),(R (R Z914 u90 90) u114 114)⟩,⟨Z1220,(R u127 (R u119 Z2866 119) 127),(R Z5684 u100 100),Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1447,(R u121 Z2963 121),(R Z5774 u114 114)⟩,⟨Z334,Z1829,Z3739,(R Z6876 u52 52)⟩,⟨(R Z675 u46 46),Z2210,(R (R Z4615 u60 60) u124 124),Z7623⟩,⟨Z1051,Z2498,(R (R (R Z5301 u60 60) u114 114) u124 124),Z1051⟩⟩,⟨⟨(R u65 Z68 65),(R u62 (R u26 Z1519 26) 62),Z3319,(R (R (R Z5841 u60 60) u114 114) u124 124)⟩,⟨(R u65 Z415 65),Z1931,Z3805,(R Z6957 u52 52)⟩,⟨(R u71 Z749 71),(R u76 Z2281 76),(R (R Z4723 u60 60) u124 124),Z7805⟩,⟨Z1088,(R u119 Z2644 119),(R (R Z5579 u60 60) u124 124),Z1088⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u65 Z1692 65),Z3531,Z6515⟩,⟨(R Z491 u90 90),(R u119 (R u71 Z2023 71) 119),Z3874,Z7158⟩,⟨(R u65 Z840 65),(R u126 (R u110 Z2386 110) 126),(R (R Z5019 u60 60) u124 124),(R u65 Z840 65)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R u119 Z2758 119),(R (R (R Z5645 u32 32) u60 60) u124 124),(R u119 (R u71 Z1174 71) 119)⟩⟩,⟨⟨Z297,(R (R Z1761 u100 100) u114 114),Z3671,Z6810⟩,⟨Z599,(R u57 Z2095 57),(R (R Z4414 u60 60) u124 124),Z7463⟩,⟨Z966,(R u127 Z2441 127),(R (R (R Z5170 u20 20) u60 60) u124 124),Z966⟩,⟨Z1224,Z2878,(R (R (R (R Z5696 u60 60) u100 100) u114 114) u124 124),Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z1472 u25 25),(R u57 (R u27 Z3033 27) 57),(R (R Z5786 u60 60) u124 124)⟩,⟨(R u7 Z344 7),(R Z1839 u52 52),Z3758,Z6895⟩,⟨(R u7 Z713 7),Z2228,(R (R Z4665 u60 60) u124 124),Z7707⟩,⟨Z1064,(R u57 Z2512 57),(R (R (R Z5519 u32 32) u60 60) u124 124),Z1064⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u127 Z1588 127),Z3351,(R (R (R Z5855 u60 60) u114 114) u124 124)⟩,⟨(R u65 Z424 65),(R (R Z1949 u46 46) u54 54),Z3826,(R Z7029 u52 52)⟩,⟨(R u76 Z790 76),(R Z2316 u46 46),(R (R Z4935 u60 60) u124 124),Z7812⟩,⟨(R (R Z1126 u94 94) u118 118),(R u119 Z2656 119),(R (R (R (R Z5596 u32 32) u60 60) u100 100) u124 124),(R (R Z1126 u94 94) u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u65 Z1700 65),Z3566,Z6675⟩,⟨(R u76 Z526 76),Z2044,Z3878,Z7233⟩,⟨(R u65 Z849 65),(R u126 (R u110 Z2393 110) 126),(R (R (R Z5045 u60 60) u114 114) u124 124),(R u65 Z849 65)⟩,⟨(R Z1205 u20 20),(R u127 (R u119 Z2853 119) 127),(R (R (R Z5661 u60 60) u100 100) u124 124),(R Z1205 u20 20)⟩⟩,⟨⟨(R u71 Z319 71),Z1802,Z3707,Z6852⟩,⟨Z631,(R u121 Z2125 121),(R (R (R Z4463 u32 32) u60 60) u124 124),(R Z7484 u52 52)⟩,⟨Z1006,Z2454,(R (R (R Z5188 u20 20) u60 60) u124 124),Z1006⟩,⟨Z1228,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z5715 u60 60) u124 124),Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z1495 u94 94) u125 125),(R u121 Z3058 121),(R (R Z5809 u60 60) u124 124)⟩,⟨(R u71 Z364 71),Z1879,Z3776,Z6911⟩,⟨(R u71 Z733 71),Z2239,(R (R (R Z4686 u60 60) u114 114) u124 124),Z7787⟩,⟨Z1075,(R u121 Z2551 121),(R Z5528 u100 100),Z1075⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1600 u91 91),Z3430,(R (R Z5866 u60 60) u124 124)⟩,⟨(R u65 Z431 65),(R u110 Z1959 110),Z3830,Z7077⟩,⟨(R u76 Z796 76),(R u110 Z2323 110),(R Z4981 u32 32),Z7823⟩,⟨(R u7 Z1132 7),(R (R (R Z2716 u100 100) u114 114) u124 124),(R Z5613 u32 32),(R u7 Z1132 7)⟩⟩,⟨⟨Z268,Z1706,Z3589,Z6726⟩,⟨(R u76 Z583 76),(R Z2078 u100 100),(R (R Z4114 u60 60) u124 124),(R Z7270 u52 52)⟩,⟨(R u65 Z856 65),Z2406,(R (R (R Z5071 u20 20) u60 60) u124 124),(R u65 Z856 65)⟩,⟨Z1213,(R u127 (R u119 Z2859 119) 127),(R (R (R Z5670 u60 60) u100 100) u124 124),Z1213⟩⟩,⟨⟨(R u71 Z324 71),(R Z1815 u100 100),Z3713,Z6859⟩,⟨Z647,(R (R Z2157 u46 46) u58 58),(R (R Z4546 u60 60) u124 124),Z7542⟩,⟨(R Z1017 u92 92),Z2472,(R Z5243 u32 32),(R Z1017 u92 92)⟩,⟨(R u121 Z1280 121),(R u57 Z2942 57),(R (R Z5736 u60 60) u124 124),(R u121 Z1280 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u28 (R u27 Z1347 27) 28),(R u121 Z2957 121),(R (R Z5759 u60 60) u124 124)⟩,⟨(R u71 Z331 71),Z1823,Z3733,(R Z6867 u52 52)⟩,⟨Z654,(R Z2186 u122 122),(R (R Z4583 u60 60) u124 124),Z7608⟩,⟨Z1028,(R u110 Z2484 110),(R (R Z5283 u60 60) u124 124),Z1028⟩⟩,⟨⟨(R u65 Z65 65),(R u62 Z1509 62),(R u127 (R u119 Z3255 119) 127),(R (R Z5830 u60 60) u124 124)⟩,⟨(R u71 Z370 71),Z1924,Z3784,Z6927⟩,⟨(R u71 Z745 71),Z2253,(R (R Z4715 u60 60) u124 124),(R Z7801 u52 52)⟩,⟨Z1081,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z5564 u60 60) u124 124),Z1081⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z1658 u92 92) u94 94) u128 128),Z3458,Z6431⟩,⟨(R u76 Z470 76),(R u119 (R u71 Z2019 71) 119),Z3866,Z7147⟩,⟨Z804,(R u126 (R u110 Z2380 110) 126),(R Z4997 u100 100),(R Z7844 u52 52)⟩,⟨(R u71 Z1167 71),(R (R Z2741 u54 54) u55 55),(R (R (R Z5636 u32 32) u60 60) u124 124),(R u71 Z1167 71)⟩⟩,⟨⟨Z292,Z1729,Z3613,Z6757⟩,⟨(R (R u76 Z596 76) u92 92),Z2083,(R (R (R Z4184 u20 20) u60 60) u124 124),(R Z7375 u52 52)⟩,⟨(R (R Z915 u90 90) u114 114),(R u127 Z2435 127),(R (R Z5151 u20 20) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1221,(R u127 (R u119 Z2868 119) 127),(R (R (R Z5685 u60 60) u100 100) u124 124),Z1221⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1461,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z5777 u60 60) u114 114) u124 124)⟩,⟨(R u7 Z336 7),Z1831,Z3741,(R Z6879 u52 52)⟩,⟨(R Z676 u46 46),Z2212,(R (R Z4642 u60 60) u124 124),Z7662⟩,⟨Z1054,(R Z2505 u128 128),(R (R Z5305 u60 60) u124 124),Z1054⟩⟩,⟨⟨(R u65 Z69 65),(R u62 Z1520 62),Z3331,(R (R Z5845 u60 60) u124 124)⟩,⟨(R u65 Z418 65),Z1937,Z3806,Z7011⟩,⟨Z758,(R (R Z2289 u100 100) u124 124),(R (R Z4724 u60 60) u124 124),Z7808⟩,⟨(R Z1101 u54 54),(R u119 Z2645 119),(R (R Z5582 u60 60) u124 124),(R Z1101 u54 54)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u65 Z1694 65),Z3534,Z6587⟩,⟨Z493,Z2030,Z3875,Z7164⟩,⟨(R u65 Z843 65),(R u126 (R u110 Z2388 110) 126),(R (R Z5027 u60 60) u124 124),(R u65 Z843 65)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R u119 Z2761 119),(R (R (R Z5648 u32 32) u60 60) u124 124),(R u119 (R u71 Z1175 71) 119)⟩⟩,⟨⟨Z298,(R (R Z1762 u100 100) u114 114),Z3674,Z6811⟩,⟨Z609,(R u121 Z2112 121),(R (R Z4415 u60 60) u124 124),Z7464⟩,⟨(R Z968 u91 91),(R u127 Z2444 127),(R (R (R Z5176 u20 20) u60 60) u124 124),(R Z968 u91 91)⟩,⟨Z1225,(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R (R Z5700 u60 60) u100 100) u124 124),Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1484,(R u57 (R u27 Z3034 27) 57),(R (R Z5794 u60 60) u124 124)⟩,⟨(R u71 Z361 71),Z1871,Z3759,Z6896⟩,⟨(R u7 Z714 7),Z2233,(R (R Z4666 u60 60) u124 124),Z7708⟩,⟨Z1070,(R u57 Z2518 57),(R Z5522 u100 100),Z1070⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u127 Z1589 127),Z3373,(R (R (R Z5858 u60 60) u114 114) u124 124)⟩,⟨(R u65 Z427 65),(R (R Z1950 u46 46) u54 54),Z3827,Z7048⟩,⟨(R u76 Z791 76),(R Z2318 u46 46),(R Z4966 u32 32),(R Z7813 u52 52)⟩,⟨(R (R Z1127 u94 94) u118 118),(R u119 Z2658 119),(R (R Z5602 u32 32) u114 114),(R (R Z1127 u94 94) u118 118)⟩⟩,⟨⟨Z247,(R u65 Z1701 65),Z3568,(R Z6683 u52 52)⟩,⟨(R Z545 u91 91),Z2047,Z3879,Z7265⟩,⟨(R u65 Z851 65),(R u126 (R u110 Z2394 110) 126),(R (R Z5049 u60 60) u124 124),(R u65 Z851 65)⟩,⟨Z1209,(R u119 Z2854 119),(R Z5664 u100 100),Z1209⟩⟩,⟨⟨(R u71 Z320 71),Z1805,Z3708,Z6856⟩,⟨Z635,Z2136,(R (R (R Z4464 u32 32) u60 60) u124 124),(R Z7486 u52 52)⟩,⟨Z1008,Z2459,(R (R (R Z5190 u20 20) u60 60) u124 124),Z1008⟩,⟨Z1231,(R u119 Z2910 119),(R (R Z5723 u60 60) u124 124),Z1231⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1496 u94 94) u125 125),(R u62 (R u57 Z3129 57) 62),(R (R Z5812 u60 60) u124 124)⟩,⟨(R u71 Z365 71),Z1903,Z3778,Z6912⟩,⟨(R u71 Z736 71),Z2242,(R (R (R Z4687 u60 60) u114 114) u124 124),(R Z7792 u52 52)⟩,⟨Z1076,(R Z2556 u114 114),(R (R (R Z5530 u60 60) u100 100) u124 124),Z1076⟩⟩,⟨⟨Z141,Z1640,Z3451,(R (R Z5869 u60 60) u124 124)⟩,⟨Z440,(R u7 Z1986 7),Z3833,Z7079⟩,⟨Z798,(R u110 Z2330 110),(R Z4984 u32 32),(R Z7825 u52 52)⟩,⟨(R u7 Z1135 7),(R (R Z2717 u100 100) u124 124),(R (R (R Z5615 u32 32) u60 60) u124 124),(R u7 Z1135 7)⟩⟩,⟨⟨Z270,Z1712,Z3593,Z6740⟩,⟨(R u76 Z585 76),(R Z2079 u100 100),(R (R Z4115 u60 60) u124 124),Z7273⟩,⟨Z864,Z2408,(R (R (R Z5113 u20 20) u60 60) u124 124),Z864⟩,⟨Z1215,(R u127 (R u119 Z2860 119) 127),(R (R (R Z5678 u60 60) u100 100) u124 124),Z1215⟩⟩,⟨⟨(R u71 Z325 71),(R Z1816 u100 100),Z3715,Z6860⟩,⟨Z649,(R (R Z2159 u46 46) u58 58),(R (R Z4547 u60 60) u124 124),Z7543⟩,⟨(R Z1021 u92 92),(R (R Z2475 u46 46) u64 64),(R (R (R Z5245 u32 32) u60 60) u124 124),(R Z1021 u92 92)⟩,⟨(R (R Z1282 u90 90) u91 91),(R u57 Z2943 57),(R (R (R Z5741 u60 60) u114 114) u124 124),(R (R Z1282 u90 90) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14627 ok14627)
