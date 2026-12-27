import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s33281 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375473) (lf 8559982885914686996500) (lf 90117)) (node (lf 3422871587) (lf 105560230330379) (lf 8560081977201117233194) (lf 3422871587)) (node (lf 128107132035271) (lf 119860189937736) (lf 128107132035271) (lf 128107132035271)) (node (lf 140203773452495) (lf 828739306377019400) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 684626317392527492) (lf 1008889888743620632) (lf 101165136347158) (lf 684626317392527492)) (node (lf 97318390292621) (lf 1144040758518464614) (lf 1044949475510779966) (lf 97318390292621)) (node (lf 123709085556937) (lf 94565114216492) (lf 123709085556937) (lf 123709085556937)) (node (lf 136905708339384) (lf 6272640657369000624136) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1812111379) (lf 15436177510) (lf 936839992293244954) (lf 1812111379)) (node (lf 136902151184537) (lf 105563585773596) (lf 136902151184537) (lf 136902151184537)) (node (lf 69825364451407) (lf 1144026463994478646) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195163) (lf 5534689831825006821388) (lf 3195163) (lf 3195163))) (node (node (lf 972878684850667668) (lf 102263641554998) (lf 114362765885472) (lf 972878684850667668)) (node (lf 6644342851) (lf 11543167020) (lf 6644342851) (lf 6644342851)) (node (lf 128108608643271) (lf 7114244180) (lf 128108608643271) (lf 128108608643271)) (node (lf 3195205) (lf 8191102043237306908684) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1138823) (lf 3187075) (lf 936838892378947604) (lf 1138823)) (node (lf 10773132750418740527108) (lf 112159514869836) (lf 999900284157935664) (lf 10773132750418740527108)) (node (lf 8560226109437932765320) (lf 15435874388) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 202317388120112) (lf 936830095480487944) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 42334217805837) (lf 864776894657298443) (lf 936842191048097814) (lf 42334217805837)) (node (lf 4228243495) (lf 702645111867277336) (lf 1044953874094161990) (lf 4228243495)) (node (lf 6107586627) (lf 5771804724) (lf 6107586627) (lf 6107586627)) (node (lf 140204310257855) (lf 7305676339897124077576) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 29139004465171) (lf 837764092583575563) (lf 972885281986871322) (lf 29139004465171)) (node (lf 12819325083) (lf 8043555121041219354652) (lf 12819325083) (lf 12819325083)) (node (lf 1144036915530023070) (lf 1144040757645852726) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3227941) (lf 8781316788803793485836) (lf 3227941) (lf 3227941))) (node (node (lf 8043492070650799079562) (lf 123154362794038) (lf 972874287541518372) (lf 8043492070650799079562)) (node (lf 55530505150531) (lf 12885426228) (lf 55530505150531) (lf 55530505150531)) (node (lf 8781695141208057757862) (lf 9371981942711529554020) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3342667) (lf 891813890684928012) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483134469) (lf 83571943604235) (lf 999900282278887444) (lf 2483134469)) (node (lf 127005338427555) (lf 139647037456468) (lf 882809992917844030) (lf 127005338427555)) (node (lf 1679437) (lf 139652607492186) (lf 1679437) (lf 1679437)) (node (lf 1859795) (lf 972859992011096072) (lf 1859795) (lf 1859795))) (node (node (lf 81605370723245044590002182) (lf 1144000076588236828) (lf 7305766419586253045782) (lf 81605370723245044590002182)) (node (lf 4362477615) (lf 139648178307096) (lf 4362477615) (lf 4362477615)) (node (lf 136904298930377) (lf 1117002666804314164) (lf 136904298930377) (lf 136904298930377)) (node (lf 3514795) (lf 909828288926007304) (lf 3514795) (lf 3514795))) (node (node (lf 85772108734596) (lf 94567060553772) (lf 101166210138144) (lf 85772108734596)) (node (lf 35738356244527) (lf 85767678771228) (lf 35738356244527) (lf 35738356244527)) (node (lf 7181492323) (lf 1026922976736215098) (lf 7181492323) (lf 7181492323)) (node (lf 3178801) (lf 7305604284502109274124) (lf 3178801) (lf 3178801))) (node (node (lf 86321998758028) (lf 102260219002891) (lf 828759099599880230) (lf 86321998758028)) (node (lf 1026930679425286276) (lf 704566) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1117020816129425608) (lf 747680009770287126) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3473755) (lf 972888579582279692) (lf 3473755) (lf 3473755)))) (node (node (node (lf 73735) (lf 83571943833624) (lf 999913476418420756) (lf 73735)) (node (lf 837764100167843978) (lf 1144034161448697946) (lf 114362766786634) (lf 837764100167843978)) (node (lf 7449731147) (lf 1026915279751774252) (lf 7449731147) (lf 7449731147)) (node (lf 7986798679) (lf 101164196823048) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187857) (lf 13422878792) (lf 1044953870872936470) (lf 1187857)) (node (lf 3557187619) (lf 864774696976515096) (lf 3557187619) (lf 3557187619)) (node (lf 122610245001371) (lf 1144040757645852724) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 8191237149027105013768) (lf 3244303) (lf 3244303))) (node (node (lf 18143619768341) (lf 112159514787892) (lf 108863999754272) (lf 18143619768341)) (node (lf 1144019871287689374) (lf 1035913683047972892) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 128108474425541) (lf 1035933474525855808) (lf 128108474425541) (lf 128108474425541)) (node (lf 3391803) (lf 999876089398689804) (lf 3391803) (lf 3391803))) (node (node (lf 14966841503) (lf 1144016568994218042) (lf 8191237165519779430438) (lf 14966841503)) (node (lf 927851487757353094) (lf 12483117114) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 893005) (lf 107764488560708) (lf 893005) (lf 893005)) (node (lf 3457381) (lf 7305586274501646270484) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 155659) (lf 3506545) (lf 101165002129428) (lf 155659)) (node (lf 11476967587) (lf 1144019866924613643) (lf 7453340383171314171946) (lf 11476967587)) (node (lf 119311039013061) (lf 13422641224) (lf 119311039013061) (lf 119311039013061)) (node (lf 131407076245678) (lf 936825697433911304) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 900803498022609030) (lf 1116976279532273688) (lf 114359275880470) (lf 900803498022609030)) (node (lf 97318390243469) (lf 1144050653854679160) (lf 936857587298123844) (lf 97318390243469)) (node (lf 1008921229322191048) (lf 8265123224305089069100) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1007723) (lf 7231871349203642138632) (lf 1007723) (lf 1007723))) (node (node (lf 10134659219) (lf 16644104312) (lf 7305676349792728727578) (lf 10134659219)) (node (lf 16644513944) (lf 119857237147676) (lf 16644513944) (lf 16644513944)) (node (lf 105785658228184424664121374) (lf 7114227766) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3375389) (lf 6124985642184786214924) (lf 3375389) (lf 3375389))) (node (node (lf 1269787) (lf 105557411676171) (lf 127557845188640) (lf 1269787)) (node (lf 97322144410151951708749891) (lf 112161729380396) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 131407277777063) (lf 1144034160575987796) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227975) (lf 7453250294686092181516) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1204363) (lf 3416479) (lf 7231871355800711905300) (lf 1204363)) (node (lf 125355869642914) (lf 9060401236) (lf 8560145030894435418160) (lf 125355869642914)) (node (lf 58829979623499) (lf 14630469718) (lf 58829979623499) (lf 58829979623499)) (node (lf 974931) (lf 5682272789415183171592) (lf 974931) (lf 974931))) (node (node (lf 81000834017453136398098442) (lf 85770967351324) (lf 7305703369191469744150) (lf 81000834017453136398098442)) (node (lf 11879702695) (lf 10200989720) (lf 8781695123058330501190) (lf 11879702695)) (node (lf 46734814781461) (lf 864793387331960884) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204243140798) (lf 8560054936911655288840) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 46730922074117) (lf 94567060373548) (lf 8191246166121964421146) (lf 46730922074117)) (node (lf 105015911276699) (lf 837755296490618908) (lf 105015911276699) (lf 105015911276699)) (node (lf 193520556818464) (lf 864793388674187322) (lf 193520556818464) (lf 193520556818464)) (node (lf 3227943) (lf 6493929530858903093260) (lf 3227943) (lf 3227943))) (node (node (lf 1286173) (lf 9060565046) (lf 114361558663204) (lf 1286173)) (node (lf 46734143692805) (lf 704564) (lf 46734143692805) (lf 46734143692805)) (node (lf 1908841) (lf 101164197568520) (lf 1908841) (lf 1908841)) (node (lf 3391829) (lf 7453340366678639755276) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630814725) (lf 9060122635) (lf 972881983049285652) (lf 4630814725)) (node (lf 126455515504774) (lf 123154362794070) (lf 999903583229689918) (lf 126455515504774)) (node (lf 114912724082885) (lf 126459138850916) (lf 114912724082885) (lf 114912724082885)) (node (lf 991349) (lf 6125012661583527231496) (lf 991349) (lf 991349))) (node (node (lf 1433745) (lf 1105972) (lf 936856484699471894) (lf 1433745)) (node (lf 4362477585) (lf 8043555118842196099096) (lf 4362477585) (lf 4362477585)) (node (lf 136354476007624) (lf 5772050484) (lf 136354476007624) (lf 136354476007624)) (node (lf 3211529) (lf 1071957875511640072) (lf 3211529) (lf 3211529))) (node (node (lf 47832447000599) (lf 1144008871808172043) (lf 118758396182560) (lf 47832447000599)) (node (lf 69823216705591) (lf 85769020948508) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789635) (lf 1144016568390074426) (lf 15369789635) (lf 15369789635)) (node (lf 3309873) (lf 8559982881516640485388) (lf 3309873) (lf 3309873))) (node (node (lf 4228128799) (lf 102263910219834) (lf 882806693175001126) (lf 4228128799)) (node (lf 43435608825923) (lf 15435874358) (lf 43435608825923) (lf 43435608825923)) (node (lf 59930564976683) (lf 765696606900404250) (lf 59930564976683) (lf 59930564976683)) (node (lf 3244383) (lf 1071971069919608844) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1122439) (lf 837753097467133963) (lf 1044953870738718740) (lf 1122439)) (node (lf 26941055131661) (lf 1144037459110920203) (lf 130855843856494) (lf 26941055131661)) (node (lf 14027448523) (lf 981879282806997036) (lf 14027448523) (lf 14027448523)) (node (lf 16712130791) (lf 909801896485847048) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214731785) (lf 1106004) (lf 765696601867157530) (lf 2214731785)) (node (lf 12550824083) (lf 1035911484024717336) (lf 12550824083) (lf 12550824083)) (node (lf 122060489179290) (lf 102260353220662) (lf 122060489179290) (lf 122060489179290)) (node (lf 3178773) (lf 8191246156226359771144) (lf 3178773) (lf 3178773))) (node (node (lf 1261025489527685140) (lf 9328836660) (lf 891817184522125344) (lf 1261025489527685140)) (node (lf 1581121) (lf 85769021210652) (lf 1581121) (lf 1581121)) (node (lf 1044961022799544484) (lf 8486529204579442917448) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3522875) (lf 828752500785184780) (lf 3522875) (lf 3522875))) (node (node (lf 53330676293661) (lf 105562176651328) (lf 8191246172719034187814) (lf 53330676293661)) (node (lf 1035941177349128326) (lf 12885590080) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315497005) (lf 122058139721822) (lf 7315497005) (lf 7315497005)) (node (lf 3408231) (lf 8559964871516177481748) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548883) (lf 3252619) (lf 909808493555613716) (lf 548883)) (node (lf 12013854883) (lf 1008916276754251848) (lf 936857585553293354) (lf 12013854883)) (node (lf 119310502109321) (lf 13690912844) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449976937) (lf 5534689829625983565832) (lf 7449976937) (lf 7449976937))) (node (node (lf 352267) (lf 10470121500) (lf 828752501456273430) (lf 352267)) (node (lf 1433647) (lf 702645108377616408) (lf 1044949475913433156) (lf 1433647)) (node (lf 1008921229322158224) (lf 8486529189186280128556) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 208915397509228) (lf 972868788104249352) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10403111059) (lf 17046683659) (lf 972874286870429722) (lf 10403111059)) (node (lf 34638576050203) (lf 10469851164) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195679) (lf 126450683002934) (lf 123710025195679) (lf 123710025195679)) (node (lf 3490077) (lf 7010429357724455305228) (lf 3490077) (lf 3490077))) (node (node (lf 85232590831888008332066826) (lf 5637586955) (lf 828755800930730020) (lf 85232590831888008332066826)) (node (lf 15235326147) (lf 123156845821996) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526599) (lf 119853881704534) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375433) (lf 828759097855049740) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1597587) (lf 3539325) (lf 7231916391796985692180) (lf 1597587)) (node (lf 125355869642884) (lf 119856096297044) (lf 936857585955946544) (lf 125355869642884)) (node (lf 99740291233317385855918090) (lf 868438) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1007667) (lf 6272568599774962565128) (lf 1007667) (lf 1007667))) (node (node (lf 7527046280383705464964) (lf 981870486713761803) (lf 882806692101259286) (lf 7527046280383705464964)) (node (lf 12819226795) (lf 10201235480) (lf 127557846040680) (lf 12819226795)) (node (lf 1531287650685190164) (lf 102261695397940) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3195139) (lf 7305703361494888349704) (lf 3195139) (lf 3195139))) (node (node (lf 83417800140907063963435012) (lf 94563771711499) (lf 765702099425329184) (lf 83417800140907063963435012)) (node (lf 1532077) (lf 85767544537116) (lf 1532077) (lf 1532077)) (node (lf 123709958062288) (lf 9150485882748046737466) (lf 123709958062288) (lf 123709958062288)) (node (lf 3162411) (lf 972859992279531532) (lf 3162411) (lf 3162411))) (node (node (lf 18143888187405) (lf 139647037456438) (lf 8560172045895129923620) (lf 18143888187405)) (node (lf 125907571876035) (lf 15435874356) (lf 125907571876035) (lf 125907571876035)) (node (lf 7047274569) (lf 666609718919331852) (lf 7047274569) (lf 7047274569)) (node (lf 3539285) (lf 936856484028383244) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221568645) (lf 9060401163) (lf 8560172037099036901396) (lf 13221568645)) (node (lf 58827831894059) (lf 9329000534) (lf 114362364133444) (lf 58827831894059)) (node (lf 114362968260804) (lf 15435907174) (lf 114362968260804) (lf 114362968260804)) (node (lf 2023543) (lf 7305604282303086018568) (lf 2023543) (lf 2023543))) (node (node (lf 1695883) (lf 442379) (lf 936857584211116054) (lf 1695883)) (node (lf 864788446912544912) (lf 900803493190074392) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1117015867454455960) (lf 7114227764) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3326217) (lf 936853185225015304) (lf 3326217) (lf 3326217))) (node (node (lf 84023517438318590189256710) (lf 9328574516) (lf 101166881308704) (lf 84023517438318590189256710)) (node (lf 96114251527134608588390430) (lf 837755299711893532) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1876069) (lf 8265123235300205346880) (lf 1876069) (lf 1876069)) (node (lf 3473717) (lf 792710503452639244) (lf 3473717) (lf 3473717))) (node (node (lf 4228112407) (lf 1008908580441292858) (lf 118759605190694) (lf 4228112407)) (node (lf 56630151028807) (lf 105565599039546) (lf 56630151028807) (lf 56630151028807)) (node (lf 109412288176133265261609002) (lf 101166076616740) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3408225) (lf 5682272796012252938260) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122313) (lf 864774700667502616) (lf 7231817313704694988822) (lf 1122313)) (node (lf 26941055082509) (lf 1117018060974129252) (lf 1044957171689521246) (lf 26941055082509)) (node (lf 13893198023) (lf 837764095804915756) (lf 13893198023) (lf 13893198023)) (node (lf 1693419988264583272) (lf 1044909887320227848) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 11879456909) (lf 1138774) (lf 891797393312579610) (lf 11879456909)) (node (lf 11363716796102272647188) (lf 83569997955096) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332690034775) (lf 102261695397942) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211543) (lf 118761215557640) (lf 3211543) (lf 3211543))) (node (node (lf 119307280507017) (lf 123154631229492) (lf 114362363183136) (lf 119307280507017)) (node (lf 175926222913568) (lf 981870487788011548) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029942616135) (lf 9371981927318366765128) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375425) (lf 8560027917512914272268) (lf 3375425) (lf 3375425))) (node (node (lf 87046200935750735069642768) (lf 105558888153099) (lf 1044949473900167206) (lf 87046200935750735069642768)) (node (lf 57729259986953) (lf 125357211287616) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523735143) (lf 5460866824533992112136) (lf 8523735143) (lf 8523735143)) (node (lf 3391851) (lf 828747003763834900) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1044916484389994516) (lf 1138821)) (node (lf 1351717) (lf 1117002667811340360) (lf 882806693846089776) (lf 1351717)) (node (lf 128107132035209) (lf 704596) (lf 128107132035209) (lf 128107132035209)) (node (lf 202317522370664) (lf 6493920521460625080328) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 1400971) (lf 85771235524636) (lf 7231871356900223533078) (lf 1400971)) (node (lf 7449485359) (lf 702645110390882328) (lf 972888583474593862) (lf 7449485359)) (node (lf 6107603027) (lf 102258474139700) (lf 6107603027) (lf 6107603027)) (node (lf 14093884496544902529086) (lf 6494019600652427411464) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14161240211) (lf 94567328546860) (lf 999900282681540634) (lf 14161240211)) (node (lf 11585104751532957843482) (lf 6862963500321660567580) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1144037465621479630) (lf 1035947767908483126) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3244321) (lf 936830095748923404) (lf 3244321) (lf 3244321))) (node (node (lf 120409073885339) (lf 9328836662) (lf 828759099465662500) (lf 120409073885339)) (node (lf 14161633475) (lf 136350985551916) (lf 14161633475) (lf 14161633475)) (node (lf 131407143297191) (lf 1026940568922259546) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162443) (lf 972874285930905612) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409359877) (lf 3441023) (lf 882806691967041556) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 7114227723) (lf 1044949474571255856) (lf 10846928735012479320070)) (node (lf 8043708269824413548682) (lf 125358956118106) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 111830139851395718072385586) (lf 7231799291609604079624) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 385031) (lf 85771235967004) (lf 118759605059606) (lf 385031)) (node (lf 16040583343) (lf 125354526933016) (lf 1071984269159415912) (lf 16040583343)) (node (lf 52232641372183) (lf 1144019866924613684) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293443) (lf 8560081958509419560968) (lf 3293443) (lf 3293443))) (node (node (lf 702645114753925252) (lf 1008900880973791243) (lf 891802890870751264) (lf 702645114753925252)) (node (lf 1417373) (lf 1144000075715215388) (lf 1417373) (lf 1417373)) (node (lf 1859683) (lf 1144016568389894202) (lf 1859683) (lf 1859683)) (node (lf 3375405) (lf 6272586616372495335436) (lf 3375405) (lf 3375405))) (node (node (lf 86322065875085) (lf 864793392365174842) (lf 1044949473765949476) (lf 86322065875085)) (node (lf 125907840311429) (lf 12482723894) (lf 125907840311429) (lf 125907840311429)) (node (lf 136904835916005) (lf 693635714730115092) (lf 136904835916005) (lf 136904835916005)) (node (lf 3490135) (lf 972886380558991372) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074183301) (lf 702645114081869848) (lf 8191246162823429537812) (lf 11074183301)) (node (lf 90068884532267569981440010) (lf 1008926172627337306) (lf 118760544862278) (lf 90068884532267569981440010)) (node (lf 114362968211596) (lf 17046683754) (lf 114362968211596) (lf 114362968211596)) (node (lf 8121147447) (lf 738665108095631368) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433759) (lf 12483387450) (lf 118761215672342) (lf 1433759)) (node (lf 105564995960976) (lf 864774695634255896) (lf 105564995960976) (lf 105564995960976)) (node (lf 12765696389844703002698) (lf 126450683002932) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3260685) (lf 7305793433487435923464) (lf 3260685) (lf 3260685))) (node (node (lf 83573018345606) (lf 105562176487476) (lf 118759067353120) (lf 83573018345606)) (node (lf 140200551866543) (lf 864776897476165660) (lf 140200551866543) (lf 140200551866543)) (node (lf 59930162274341) (lf 8412724209487914467392) (lf 59930162274341) (lf 59930162274341)) (node (lf 3408183) (lf 891789696731185164) (lf 3408183) (lf 3408183))) (node (node (lf 12819095707) (lf 102261695397899) (lf 972881984257245222) (lf 12819095707)) (node (lf 98530627489893313900199942) (lf 119859250413626) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315742821) (lf 118758396878886) (lf 7315742821) (lf 7315742821)) (node (lf 3539297) (lf 6272568606372032331796) (lf 3539297) (lf 3539297)))) (node (node (node (lf 79791760533807327459983364) (lf 83571944112152) (lf 8191048005539336503318) (lf 79791760533807327459983364)) (node (lf 11068532857727317475340) (lf 126453166194790) (lf 936857586895470654) (lf 11068532857727317475340)) (node (lf 16040714439) (lf 8412634126500250615852) (lf 16040714439) (lf 16040714439)) (node (lf 136905775456441) (lf 7305649318299359805448) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14027202705) (lf 15301927012) (lf 1044919782924877850) (lf 14027202705)) (node (lf 65424633159703) (lf 94568469331996) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332690001951) (lf 1026926274868150326) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326231) (lf 999917873659625480) (lf 3326231) (lf 3326231))) (node (node (lf 119309428007061) (lf 136348502523956) (lf 909835981346619424) (lf 119309428007061)) (node (lf 106115624272048) (lf 1026906484061798428) (lf 106115624272048) (lf 106115624272048)) (node (lf 61029808136231) (lf 1026932872340865100) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506497) (lf 7231871351402665394188) (lf 3506497) (lf 3506497))) (node (node (lf 2885984291) (lf 1026926277217255488) (lf 8781650069469870669862) (lf 2885984291)) (node (lf 114912455614661) (lf 139650862661696) (lf 114912455614661) (lf 114912455614661)) (node (lf 61030076833839) (lf 6051162634893771505672) (lf 61030076833839) (lf 61030076833839)) (node (lf 3162479) (lf 7453178241490100633620) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 155653) (lf 3408241) (lf 8781343814799604269076) (lf 155653)) (node (lf 6644097059) (lf 1116998269764829248) (lf 855785095679164458) (lf 6644097059)) (node (lf 114912455614601) (lf 123158724870216) (lf 114912455614601) (lf 114912455614601)) (node (lf 140203773452463) (lf 7010393326728413020168) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7379382255801213173892) (lf 1026904286984699928) (lf 855766396733489174) (lf 7379382255801213173892)) (node (lf 95119232770189) (lf 136348770959466) (lf 999917877283504190) (lf 95119232770189)) (node (lf 114912724066449) (lf 1026915279752052780) (lf 114912724066449) (lf 114912724066449)) (node (lf 136905708208312) (lf 6494001586253917896712) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 5570207763) (lf 1106026) (lf 972868789312208922) (lf 5570207763)) (node (lf 12886417560) (lf 109961632350236) (lf 12886417560) (lf 12886417560)) (node (lf 69825364418639) (lf 5772050486) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244315) (lf 5682263784414951669772) (lf 3244315) (lf 3244315))) (node (node (lf 7969822186296669536392) (lf 102258474139659) (lf 14497218592) (lf 7969822186296669536392)) (node (lf 5033746499) (lf 102266124582956) (lf 5033746499) (lf 5033746499)) (node (lf 128108608643239) (lf 1026940568519524436) (lf 128108608643239) (lf 128108608643239)) (node (lf 3227973) (lf 8560036924712169029644) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1204359) (lf 3219847) (lf 972867689397911572) (lf 1204359)) (node (lf 10773348923200854310916) (lf 1008918476045942860) (lf 7305766433879904206896) (lf 10773348923200854310916)) (node (lf 8560262138234951729288) (lf 868436) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 958563) (lf 972858892499451912) (lf 958563) (lf 958563))) (node (node (lf 80999653353768227677749252) (lf 900805696709787676) (lf 8191120063133374562326) (lf 80999653353768227677749252)) (node (lf 7449468967) (lf 9371648634557661675544) (lf 1071975471858434118) (lf 7449468967)) (node (lf 14698569923) (lf 119852807667764) (lf 14698569923) (lf 14698569923)) (node (lf 140203773386943) (lf 7453250292487068925960) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 46732801122323) (lf 864785690750451723) (lf 7453376403172240179226) (lf 46732801122323)) (node (lf 12550824091) (lf 8486276978811053899804) (lf 12550824091) (lf 12550824091)) (node (lf 1843297) (lf 136347495776310) (lf 1843297) (lf 1843297)) (node (lf 3309861) (lf 5682272791614206427148) (lf 3309861) (lf 3309861))) (node (node (lf 8043618172539944263818) (lf 123151745204235) (lf 8560081973902582349860) (lf 8043618172539944263818)) (node (lf 46734412161093) (lf 13422362676) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076843046387410583718) (lf 1117018059967381604) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457357) (lf 114361558466572) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630618117) (lf 85770966892555) (lf 1044936278552674324) (lf 4630618117)) (node (lf 95668720124038) (lf 139646433132555) (lf 891817192172601406) (lf 95668720124038)) (node (lf 42336231399437) (lf 125359358771296) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859763) (lf 8191029983444245594120) (lf 1859763) (lf 1859763))) (node (node (lf 1187979) (lf 11543830572) (lf 972881983183503382) (lf 1187979)) (node (lf 35737416605713) (lf 774702702281457688) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709622395033) (lf 112155823800372) (lf 123709622395033) (lf 123709622395033)) (node (lf 3547567) (lf 114361558433800) (lf 3547567) (lf 3547567))) (node (node (lf 1237015) (lf 94567328989228) (lf 882796790993436704) (lf 1237015)) (node (lf 69823350956091) (lf 981870486713974812) (lf 69823350956091) (lf 69823350956091)) (node (lf 6913024067) (lf 9371972912422530613306) (lf 6913024067) (lf 6913024067)) (node (lf 3211569) (lf 7453178237092054122508) (lf 3211569) (lf 3211569))) (node (node (lf 1302559) (lf 102263910203450) (lf 936845490656772134) (lf 1302559)) (node (lf 1026932878448541828) (lf 14630469686) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108541542600) (lf 855766400827375638) (lf 128108541542600) (lf 128108541542600)) (node (lf 3490139) (lf 8560199054298754662412) (lf 3490139) (lf 3490139)))) (node (node (node (lf 188423) (lf 83572212269080) (lf 1044949472692207636) (lf 188423)) (node (lf 837765199679471754) (lf 1035951068658057312) (lf 14497218744) (lf 837765199679471754)) (node (lf 6375989319) (lf 1035922479140732972) (lf 6375989319) (lf 6375989319)) (node (lf 7986798647) (lf 855758700152094728) (lf 7986798647) (lf 7986798647))) (node (node (lf 1140957193) (lf 13422911560) (lf 1071975468637208598) (lf 1140957193)) (node (lf 3557187603) (lf 864774698452910104) (lf 3557187603) (lf 3557187603)) (node (lf 120410684874907) (lf 864793387331960886) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260687) (lf 7453376393276635529224) (lf 3260687) (lf 3260687))) (node (node (lf 13745439023113) (lf 9060384820) (lf 13960151072) (lf 13745439023113)) (node (lf 9371810785588751483038) (lf 85769021194268) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 128108474179749) (lf 9371981922920320254016) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440955) (lf 1044912086343483404) (lf 3440955) (lf 3440955))) (node (node (lf 999903581552459926) (lf 1144016568389681163) (lf 8560172046994641551398) (lf 999903581552459926)) (node (lf 8486430125394151096454) (lf 136351925076026) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 892973) (lf 108864000188486) (lf 892973) (lf 892973)) (node (lf 3506533) (lf 936831195797438484) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 286731) (lf 3359091) (lf 855765297221861396) (lf 286731)) (node (lf 12013838499) (lf 918844284206678088) (lf 8191210146121038413866) (lf 12013838499)) (node (lf 128107132035269) (lf 136352864600136) (lf 128107132035269) (lf 128107132035269)) (node (lf 139654017433774) (lf 972854494452875272) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 1138699) (lf 1143997877296545816) (lf 118757322391574) (lf 1138699)) (node (lf 11879686285) (lf 1144050654123114616) (lf 972886384317087812) (lf 11879686285)) (node (lf 8265082710607389065360) (lf 8412697176895033917484) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1007707) (lf 7305658325498614562824) (lf 1007707) (lf 1007707))) (node (node (lf 10403094675) (lf 16643981323) (lf 7453250302382673575962) (lf 10403094675)) (node (lf 136352328261784) (lf 123155772080156) (lf 136352328261784) (lf 136352328261784)) (node (lf 105785658228184424395685918) (lf 139646433132598) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3391773) (lf 6272559594774731063308) (lf 3391773) (lf 3391773))) (node (node (lf 50031738724379) (lf 105562444922934) (lf 1071984262045827104) (lf 50031738724379)) (node (lf 13356277955) (lf 11543412780) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288199) (lf 1144040757645852756) (lf 135805324288199) (lf 135805324288199)) (node (lf 3260743) (lf 936842190377009164) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335435) (lf 3441021) (lf 7305658332095684329492) (lf 1335435)) (node (lf 1026915284114751620) (lf 5772050443) (lf 936856486444302384) (lf 1026915284114751620)) (node (lf 58829979639883) (lf 15033172054) (lf 58829979639883) (lf 58829979639883)) (node (lf 974899) (lf 675614713043927048) (lf 974899) (lf 974899))) (node (node (lf 112710479126669) (lf 85771235786780) (lf 936845489583030294) (lf 112710479126669)) (node (lf 12819243183) (lf 102264782405656) (lf 999913480042299466) (lf 12819243183)) (node (lf 1531287650685304900) (lf 918836583665713204) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 140203706269886) (lf 828759097586614280) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 46732801155093) (lf 94563637493771) (lf 1044949473094860826) (lf 46732801155093)) (node (lf 105015911211163) (lf 864776894657495068) (lf 105015911211163) (lf 105015911211163)) (node (lf 193520556818464) (lf 864793388808405050) (lf 193520556818464) (lf 193520556818464)) (node (lf 3260711) (lf 7231799293808627335180) (lf 3260711) (lf 3260711))) (node (node (lf 18143888236565) (lf 9329000502) (lf 936853187104063524) (lf 18143888236565)) (node (lf 55531042086981) (lf 14630469684) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274597) (lf 891787500862357512) (lf 7047274597) (lf 7047274597)) (node (lf 3424597) (lf 936853185493450764) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9463472261) (lf 9060139019) (lf 7305793440084505690132) (lf 9463472261)) (node (lf 25841543503907) (lf 123154631229526) (lf 1044939579503476798) (lf 25841543503907)) (node (lf 114912724082829) (lf 15301689444) (lf 114912724082829) (lf 114912724082829)) (node (lf 958565) (lf 828747002958528520) (lf 958565) (lf 958565))) (node (node (lf 1695889) (lf 425995) (lf 972885281718435862) (lf 1695889)) (node (lf 11215908654132681342992) (lf 8412490000317058220056) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123159866572952) (lf 119852807913524) (lf 123159866572952) (lf 123159866572952)) (node (lf 3227913) (lf 7231979435594699227144) (lf 3227913) (lf 3227913))) (node (node (lf 47832446984211) (lf 1144008872681259052) (lf 1044926379994693664) (lf 47832446984211)) (node (lf 96111964126363120197550110) (lf 1144000075715231772) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369789603) (lf 9371864829330008408128) (lf 15369789603) (lf 15369789603)) (node (lf 3375413) (lf 8781343810401557757964) (lf 3375413) (lf 3375413))) (node (node (lf 6375612447) (lf 981886982408585274) (lf 891813892429758502) (lf 6375612447)) (node (lf 47833655337027) (lf 868406) (lf 47833655337027) (lf 47833655337027)) (node (lf 61030076801067) (lf 91267719807008) (lf 61030076801067) (lf 61030076801067)) (node (lf 3318163) (lf 999917873928060940) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1237127) (lf 837753102903230488) (lf 8560289130689348747284) (lf 1237127)) (node (lf 59926672416811) (lf 1144037459983581280) (lf 122060287705182) (lf 59926672416811)) (node (lf 14027448519) (lf 1026915279751790636) (lf 14027448519) (lf 14027448519)) (node (lf 17114783975) (lf 114358336356360) (lf 17114783975) (lf 17114783975))) (node (node (lf 3288473609) (lf 688139) (lf 101165404782618) (lf 3288473609)) (node (lf 102266595197074) (lf 83569997938712) (lf 102266595197074) (lf 102266595197074)) (node (lf 120410617757850) (lf 981886979388424246) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195157) (lf 8560181037701221892104) (lf 3195157) (lf 3195157))) (node (node (lf 84122774184073) (lf 119855827861556) (lf 114361960480800) (lf 84122774184073)) (node (lf 35738356162593) (lf 8265123215508996046876) (lf 35738356162593) (lf 35738356162593)) (node (lf 125909249589412) (lf 9150611991234194735176) (lf 125909249589412) (lf 125909249589412)) (node (lf 3244351) (lf 7305649320498383061004) (lf 3244351) (lf 3244351))) (node (node (lf 53330676293657) (lf 105558753935371) (lf 936859784308146214) (lf 53330676293657)) (node (lf 1646665) (lf 12885606464) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 1044939575007182910) (lf 1957999) (lf 1957999)) (node (lf 3424615) (lf 693635708623208468) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548899) (lf 3375481) (lf 114359141662740) (lf 548899)) (node (lf 15235080355) (lf 1008916277022687304) (lf 972886382572257322) (lf 15235080355)) (node (lf 128106595131529) (lf 125358016593996) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976881) (lf 5682263782215928414216) (lf 7449976881) (lf 7449976881))) (node (node (lf 614411) (lf 774704907143184412) (lf 936838892513165334) (lf 614411)) (node (lf 3288719403) (lf 7084252369413516525592) (lf 999917877686157380) (lf 3288719403)) (node (lf 1008921229187940496) (lf 1026915280154820652) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2089087) (lf 8191102041038283653128) (lf 2089087) (lf 2089087))) (node (node (lf 12013723795) (lf 17046790270) (lf 855785094605422618) (lf 12013723795)) (node (lf 32439015923739) (lf 136349911810076) (lf 32439015923739) (lf 32439015923739)) (node (lf 140202833862863) (lf 136347495612470) (lf 140202833862863) (lf 140202833862863)) (node (lf 3522845) (lf 7231790286609372577804) (lf 3522845) (lf 3522845))) (node (node (lf 85232590957989897410068490) (lf 9328820278) (lf 7305676355290286866468) (lf 85232590957989897410068490)) (node (lf 13624729795) (lf 125355869110316) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526567) (lf 1144040757645852758) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408201) (lf 7231916387398939181068) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1597603) (lf 3359103) (lf 7305703368091958116372) (lf 1597603)) (node (lf 30239724199971) (lf 123154631229524) (lf 972886382974910512) (lf 30239724199971)) (node (lf 99740291233317385788735498) (lf 16643981398) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811091) (lf 6493929528659879837704) (lf 811091) (lf 811091))) (node (node (lf 253969) (lf 981870490002604060) (lf 891813891356016662) (lf 253969)) (node (lf 16040452267) (lf 10201251864) (lf 130856380924014) (lf 16040452267)) (node (lf 52232641470535) (lf 1144016568389681204) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227907) (lf 7453277314084833198088) (lf 3227907) (lf 3227907))) (node (node (lf 83418980732527781374738436) (lf 94567328825388) (lf 792723697592205344) (lf 83418980732527781374738436)) (node (lf 1532061) (lf 981870486713958428) (lf 1532061) (lf 1532061)) (node (lf 15101313240) (lf 9371864826031473524794) (lf 15101313240) (lf 15101313240)) (node (lf 3195179) (lf 8191029985643268849676) (lf 3195179) (lf 3195179))) (node (node (lf 1279039888305635348) (lf 139646432886795) (lf 936857585150640164) (lf 1279039888305635348)) (node (lf 125907840311491) (lf 868404) (lf 125907840311491) (lf 125907840311491)) (node (lf 8121032805) (lf 747674511809495052) (lf 8121032805) (lf 8121032805)) (node (lf 3359063) (lf 972885281047347212) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10000375941) (lf 136348770959367) (lf 7453376399873705295892) (lf 10000375941)) (node (lf 58827831861283) (lf 136348502523990) (lf 118760410644548) (lf 58827831861283)) (node (lf 936861435992506508) (lf 136354877866086) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523817079) (lf 7453178234893030866952) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302663) (lf 1138742) (lf 972886381230080022) (lf 1302663)) (node (lf 105564995961004) (lf 1035911484024455192) (lf 105564995961004) (lf 105564995961004)) (node (lf 1794139) (lf 136347495596084) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 972881982243979272) (lf 3178765) (lf 3178765))) (node (node (lf 84023517546408279848181766) (lf 102263641554996) (lf 882802288551657504) (lf 84023517546408279848181766)) (node (lf 140200686117051) (lf 9371783744745506291740) (lf 140200686117051) (lf 140200686117051)) (node (lf 55531981545509) (lf 8412697187890150195264) (lf 55531981545509) (lf 55531981545509)) (node (lf 3506485) (lf 101164465258508) (lf 3506485) (lf 3506485))) (node (node (lf 6375596055) (lf 1026922976333217803) (lf 999900283486847014) (lf 6375596055)) (node (lf 56630687899719) (lf 109963645616186) (lf 56630687899719) (lf 56630687899719)) (node (lf 109412288176133265261412394) (lf 101166210785318) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3440993) (lf 675621310113693716) (lf 3440993) (lf 3440993)))) (node (node (node (lf 40133852209157) (lf 900803497418096664) (lf 7305604289999667413014) (lf 40133852209157)) (node (lf 59926672416805) (lf 1117018061242564708) (lf 1071984267011932264) (lf 59926672416805)) (node (lf 14966972619) (lf 7527136367765052981292) (lf 14966972619) (lf 14966972619)) (node (lf 206716307161204) (lf 6272631650169745866760) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14026940557) (lf 14630838362) (lf 909811792090497050) (lf 14026940557)) (node (lf 1387172460461588500) (lf 1143997876692238360) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 69825498701915) (lf 918839882200645686) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227927) (lf 999913475613114376) (lf 3227927) (lf 3227927))) (node (node (lf 119309428007063) (lf 125353654517812) (lf 118760409694240) (lf 119309428007063)) (node (lf 12953575609) (lf 9150566931048665137180) (lf 12953575609) (lf 12953575609)) (node (lf 61029942616103) (lf 1117002666804592712) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408193) (lf 6272640659568023879692) (lf 3408193) (lf 3408193))) (node (node (lf 87046201075363972919787536) (lf 105562445103168) (lf 999917875672891430) (lf 87046201075363972919787536)) (node (lf 57729259970569) (lf 126456722931776) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927727) (lf 5534653800828964536328) (lf 7449927727) (lf 7449927727)) (node (lf 3441003) (lf 7010456383720266088468) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 1071938082556870676) (lf 1204357)) (node (lf 29140078338083) (lf 1144024265575612488) (lf 891813893100847152) (lf 29140078338083)) (node (lf 128107668906121) (lf 14630469716) (lf 128107668906121) (lf 128107668906121)) (node (lf 1657385143260479536) (lf 828743704423596040) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1663115) (lf 85770967105564) (lf 936839992024809494) (lf 1663115)) (node (lf 3154468903) (lf 8043483061248158040088) (lf 118761216065606) (lf 3154468903)) (node (lf 6107619411) (lf 105557411676212) (lf 6107619411) (lf 6107619411)) (node (lf 14093884496544902398014) (lf 828755799051681800) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 7748434236364146507923) (lf 94561624227851) (lf 7305766421785276301338) (lf 7748434236364146507923)) (node (lf 11585104749883086422042) (lf 7527046286976412385308) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1008928926708908190) (lf 1117012562409111606) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277089) (lf 972858892767887372) (lf 3277089) (lf 3277089))) (node (node (lf 120409073901723) (lf 119855827861558) (lf 7231916400593078714404) (lf 120409073901723)) (node (lf 15235375299) (lf 139649520484396) (lf 15235375299) (lf 15235375299)) (node (lf 135805189808295) (lf 1026943867457142880) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195211) (lf 8191147079233580695564) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483101701) (lf 3473791) (lf 891813891221798932) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 9329000532) (lf 999917876343980080) (lf 10847144907794593103878)) (node (lf 927853687049044106) (lf 126458467762266) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023651) (lf 7305586267904576503816) (lf 2023651) (lf 2023651))) (node (node (lf 385055) (lf 1116978478555529244) (lf 999900282413105174) (lf 385055)) (node (lf 8781505959783715651750) (lf 126454038577176) (lf 8781695136252470034526) (lf 8781505959783715651750)) (node (lf 12618104422856248672326) (lf 918844280247222324) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3318163) (lf 855785093397463048) (lf 3318163) (lf 3318163))) (node (node (lf 85772108734610) (lf 1008900883859898412) (lf 114360215437344) (lf 85772108734610)) (node (lf 105565599924380) (lf 837755296490635292) (lf 105565599924380) (lf 105565599924380)) (node (lf 6913040483) (lf 1144016568389910586) (lf 6913040483) (lf 6913040483)) (node (lf 3440941) (lf 828747003226963980) (lf 3440941) (lf 3440941))) (node (node (lf 10537361557) (lf 900822189115768890) (lf 999917875538673700) (lf 10537361557)) (node (lf 1026932878649893058) (lf 12885426230) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 128108608659657) (lf 81372115107860) (lf 128108608659657) (lf 128108608659657)) (node (lf 3359067) (lf 8191246158425383026700) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221666949) (lf 10201653272) (lf 936859783100186644) (lf 13221666949)) (node (lf 6862972516324592599178) (lf 119856096428122) (lf 999907981276201030) (lf 6862972516324592599178)) (node (lf 1695823) (lf 94563637559340) (lf 1695823) (lf 1695823)) (node (lf 8523800679) (lf 747672307484590088) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695903) (lf 12886007872) (lf 999913476552638486) (lf 1695903)) (node (lf 105564995944592) (lf 83568521297944) (lf 105564995944592) (lf 105564995944592)) (node (lf 12765696389844703002650) (lf 1026940568519524404) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3326221) (lf 7453367386077380771848) (lf 3326221) (lf 3326221))) (node (node (lf 86871620378758) (lf 105557411659787) (lf 1044931877552914464) (lf 86871620378758)) (node (lf 140200551866527) (lf 9371810766343270563868) (lf 140200551866527) (lf 140200551866527)) (node (lf 107598678076773038304280644) (lf 1008911876761583680) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3424567) (lf 909804095509102604) (lf 3424567) (lf 3424567))) (node (node (lf 14966579355) (lf 102263910383674) (lf 8191210143922015158310) (lf 14966579355)) (node (lf 98531217785703672605851654) (lf 123157785346106) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742797) (lf 101166881873968) (lf 7315742797) (lf 7315742797)) (node (lf 3375461) (lf 6493929535256949604372) (lf 3375461) (lf 3375461)))) (node (node (node (lf 9740205138888510980100) (lf 981868290710913048) (lf 738672804677025814) (lf 9740205138888510980100)) (node (lf 11068532859376786243596) (lf 1117019160485757030) (lf 972886383914434622) (lf 11068532859376786243596)) (node (lf 16040845519) (lf 918828889097732140) (lf 16040845519) (lf 16040845519)) (node (lf 136905775325369) (lf 7453223270889304653832) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 936845489248239752) (lf 15301959780) (lf 7305649328194964455450) (lf 936845489248239752)) (node (lf 11437512784544503578662) (lf 10469408796) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701903) (lf 1035933474257109046) (lf 69825498701903) (lf 69825498701903)) (node (lf 3408153) (lf 1044953869933412360) (lf 3408153) (lf 3408153))) (node (node (lf 119309428007049) (lf 136348770959412) (lf 114362497417248) (lf 119309428007049)) (node (lf 1597507) (lf 1035913683316555804) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 1035940071595622476) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522881) (lf 7453232280287582666764) (lf 3522881) (lf 3522881))) (node (node (lf 3422855203) (lf 1026926274868150283) (lf 828759099868315690) (lf 3422855203)) (node (lf 119310502125765) (lf 112163608428616) (lf 119310502125765) (lf 119310502125765)) (node (lf 69826438291535) (lf 6124949611188743929864) (lf 69826438291535) (lf 69826438291535)) (node (lf 3244399) (lf 936833394820726804) (lf 3244399) (lf 3244399)))))) (node (node (node (node (node (lf 286725) (lf 3457393) (lf 765693303332274196) (lf 286725)) (node (lf 6644129827) (lf 1116998270033264704) (lf 114361558712362) (lf 6644129827)) (node (lf 128107668906183) (lf 125357748158536) (lf 128107668906183) (lf 128107668906183)) (node (lf 139654017630414) (lf 7305541231908302716936) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 900799099506311300) (lf 1035911486239457304) (lf 882787994900365334) (lf 900799099506311300)) (node (lf 11611234445) (lf 139646433312779) (lf 1044953873557291070) (lf 11611234445)) (node (lf 123709085556881) (lf 1035922479141011500) (lf 123709085556881) (lf 123709085556881)) (node (lf 136904768684216) (lf 828753600028393480) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 1812127763) (lf 868363) (lf 8191102050933888303130) (lf 1812127763)) (node (lf 16644571321) (lf 10469670940) (lf 16644571321) (lf 16644571321)) (node (lf 105784551419033653416149022) (lf 119852807913526) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277083) (lf 666609712812425228) (lf 3277083) (lf 3277083))) (node (node (lf 972878684850667656) (lf 102263909990454) (lf 127557308317728) (lf 972878684850667656)) (node (lf 5570617411) (lf 105564659515436) (lf 5570617411) (lf 5570617411)) (node (lf 135805726957799) (lf 1035947767908483156) (lf 135805726957799) (lf 135805726957799)) (node (lf 3162439) (lf 828755799320117260) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335431) (lf 3375485) (lf 8191093040436098662420) (lf 1335431)) (node (lf 10773348927598900822020) (lf 1026932874287022156) (lf 7453340386469849055280) (lf 10773348927598900822020)) (node (lf 8560262142083443753096) (lf 16643981396) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1007735) (lf 8191020976244990836744) (lf 1007735) (lf 1007735))) (node (node (lf 81000833945388945089052676) (lf 918820094950866972) (lf 828759098526138390) (lf 81000833945388945089052676)) (node (lf 7449600047) (lf 94568200896536) (lf 8560289158177139441734) (lf 7449600047)) (node (lf 14698569875) (lf 126450682740788) (lf 14698569875) (lf 14698569875)) (node (lf 140204243271902) (lf 936842190108573704) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 29139004497941) (lf 864785695783780396) (lf 936857584479551514) (lf 29139004497941)) (node (lf 12550758555) (lf 774704904928591900) (lf 12550758555) (lf 12550758555)) (node (lf 23623114846) (lf 139646433312822) (lf 23623114846) (lf 23623114846)) (node (lf 3162407) (lf 675616912067182604) (lf 3162407) (lf 3162407))) (node (node (lf 8043618171440365453450) (lf 126452897726518) (lf 882806693040783396) (lf 8043618171440365453450)) (node (lf 55530505183301) (lf 13690830900) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870068535266164902) (lf 675614719150833672) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490125) (lf 999900281742016524) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2483200005) (lf 1105931) (lf 1071957876316946452) (lf 2483200005)) (node (lf 1035923583015338118) (lf 119855827861590) (lf 114361961480254) (lf 1035923583015338118)) (node (lf 59928551710733) (lf 126458870415456) (lf 59928551710733) (lf 59928551710733)) (node (lf 1728691) (lf 8559964864919107715080) (lf 1728691) (lf 1728691))) (node (node (lf 1187975) (lf 11543085067) (lf 8191210135125922136086) (lf 1187975)) (node (lf 4362477613) (lf 7527046284777389129752) (lf 4362477613) (lf 4362477613)) (node (lf 136904298930329) (lf 1026932871938015284) (lf 136904298930329) (lf 136904298930329)) (node (lf 3383707) (lf 118759604944904) (lf 3383707) (lf 3383707))) (node (node (lf 30238650343447) (lf 1116987274648551468) (lf 891803990382395424) (lf 30238650343447)) (node (lf 69823350956087) (lf 1008892084880850972) (lf 69823350956087) (lf 69823350956087)) (node (lf 6913024035) (lf 9371981919621785370682) (lf 6913024035) (lf 6913024035)) (node (lf 3244337) (lf 936833394283855884) (lf 3244337) (lf 3244337))) (node (node (lf 2214846491) (lf 102263641784378) (lf 972874287675736102) (lf 2214846491)) (node (lf 1026932878649892996) (lf 15033172022) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 136355080093896) (lf 118757323137046) (lf 136355080093896) (lf 136355080093896)) (node (lf 3539291) (lf 999913475881549836) (lf 3539291) (lf 3539291)))) (node (node (node (lf 319495) (lf 83571943850008) (lf 1071971070456479764) (lf 319495)) (node (lf 1417261) (lf 123152416636939) (lf 122059750834270) (lf 1417261)) (node (lf 7449731143) (lf 837764092583657516) (lf 7449731143) (lf 7449731143)) (node (lf 7986667575) (lf 882780298318970888) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214731789) (lf 13691314252) (lf 738675003700281370) (lf 2214731789)) (node (lf 3959873587) (lf 9371846792941266337816) (lf 3959873587) (lf 3959873587)) (node (lf 122060489244874) (lf 918836583665713206) (lf 122060489244874) (lf 122060489244874)) (node (lf 3293455) (lf 936857583271591944) (lf 3293455) (lf 3293455))) (node (node (lf 18143619768329) (lf 9328820276) (lf 14497021984) (lf 18143619768329)) (node (lf 1144019871287591070) (lf 1144000075715477532) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 127558718603460) (lf 1116998268758081600) (lf 127558718603460) (lf 127558718603460)) (node (lf 3473723) (lf 6125057699778824273932) (lf 3473723) (lf 3473723))) (node (node (lf 35736342732825) (lf 900825487650652224) (lf 936857585284857894) (lf 35736342732825)) (node (lf 1035937878814244998) (lf 139650460008506) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693645) (lf 13960151157) (lf 7315693645) (lf 7315693645)) (node (lf 3539301) (lf 972859992816402452) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548875) (lf 3391859) (lf 882786895388737556) (lf 548875)) (node (lf 15235063971) (lf 109960223178824) (lf 8781505956480817807402) (lf 15235063971)) (node (lf 114912455598217) (lf 139651399532616) (lf 114912455598217) (lf 114912455598217)) (node (lf 1144045712428351662) (lf 8190984947447971807240) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 106507) (lf 10470088732) (lf 999881586956828694) (lf 106507)) (node (lf 11611185293) (lf 85772107743256) (lf 118761216049220) (lf 11611185293)) (node (lf 941365585509941392) (lf 8486484153190006341676) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1007675) (lf 7453232278088559411208) (lf 1007675) (lf 1007675))) (node (node (lf 12013707411) (lf 16644137080) (lf 936842191316533274) (lf 12013707411)) (node (lf 136352328261784) (lf 125354795368476) (lf 136352328261784) (lf 136352328261784)) (node (lf 105785658223678075989245982) (lf 119852807929910) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3440925) (lf 6493920523659648335884) (lf 3440925) (lf 3440925))) (node (node (lf 50031738740763) (lf 109960223064118) (lf 828753601907441700) (lf 50031738740763)) (node (lf 13624713411) (lf 11543429164) (lf 13624713411) (lf 13624713411)) (node (lf 135805324288167) (lf 136347495776340) (lf 135805324288167) (lf 135805324288167)) (node (lf 3293511) (lf 972870987395973132) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597579) (lf 3473789) (lf 936839991890591764) (lf 1597579)) (node (lf 125355399856260) (lf 9328836692) (lf 972885283463266352) (lf 125355399856260)) (node (lf 99739700883462732043010058) (lf 15301640278) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007715) (lf 6051207670890045292552) (lf 1007715) (lf 1007715))) (node (node (lf 6346382602072256233604) (lf 85770967367708) (lf 972874286601994262) (lf 6346382602072256233604)) (node (lf 16040468655) (lf 105563317338136) (lf 1044953874362597450) (lf 16040468655)) (node (lf 1531287650685304852) (lf 102260219002932) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3162371) (lf 7010555456314998652936) (lf 3162371) (lf 3162371))) (node (node (lf 46732801187861) (lf 94567328809004) (lf 8781650062872800903194) (lf 46732801187861)) (node (lf 855786745484361882) (lf 900805692213329948) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 23623114784) (lf 8412580091001303466042) (lf 23623114784) (lf 23623114784)) (node (lf 3309863) (lf 7453160222693544607756) (lf 3309863) (lf 3309863))) (node (node (lf 18143888236557) (lf 136348502523958) (lf 936856485638996004) (lf 18143888236557)) (node (lf 97926090784102505085681668) (lf 15033172020) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273498697) (lf 114358337101832) (lf 57731273498697) (lf 57731273498697)) (node (lf 3473749) (lf 8191210129628363997196) (lf 3473749) (lf 3473749)))) (node (node (node (lf 10000343173) (lf 102263641554955) (lf 936856484565254164) (lf 10000343173)) (node (lf 32438747504683) (lf 125353386082390) (lf 1071961177267748926) (lf 32438747504683)) (node (lf 112713566560397) (lf 136354743648356) (lf 112713566560397) (lf 112713566560397)) (node (lf 958549) (lf 7010456377123196321800) (lf 958549) (lf 958549))) (node (node (lf 1302667) (lf 1138740) (lf 8191237156723686408214) (lf 1302667)) (node (lf 106114751783085) (lf 8486276976612030644248) (lf 106114751783085) (lf 106114751783085)) (node (lf 136354476007576) (lf 125351037141044) (lf 136354476007576) (lf 136354476007576)) (node (lf 3260681) (lf 7305766411889671651336) (lf 3260681) (lf 3260681))) (node (node (lf 47832447049751) (lf 9060139060) (lf 891806189405683744) (lf 47832447049751)) (node (lf 96114251527134608856891422) (lf 7084387479601361141788) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 15504007363) (lf 981890277923536960) (lf 15504007363) (lf 15504007363)) (node (lf 3391797) (lf 747674506507845644) (lf 3391797) (lf 3391797))) (node (node (lf 2080595991) (lf 981886979388424203) (lf 909828290939273254) (lf 2080595991)) (node (lf 56629748359235) (lf 16643981366) (lf 56629748359235) (lf 56629748359235)) (node (lf 61030076604459) (lf 108859503460384) (lf 61030076604459) (lf 61030076604459)) (node (lf 3342687) (lf 8781650055176219508748) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1368199) (lf 864774700399067160) (lf 693636808134836246) (lf 1368199)) (node (lf 24741897609229) (lf 1035953267949748324) (lf 127557845844072) (lf 24741897609229)) (node (lf 14966989007) (lf 1035922479140749356) (lf 14966989007) (lf 14966989007)) (node (lf 2039929) (lf 118756382867464) (lf 2039929) (lf 2039929))) (node (node (lf 3288604689) (lf 1138772) (lf 855768595756744730) (lf 3288604689)) (node (lf 1387172460461703204) (lf 1143997876692221976) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 999919527894007962) (lf 1026922976333217846) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227925) (lf 8781541966586139164680) (lf 3227925) (lf 3227925))) (node (node (lf 101715094462613) (lf 119852807651339) (lf 1044939574134423584) (lf 101715094462613)) (node (lf 175926223028272) (lf 8412697168098940895260) (lf 175926223028272) (lf 175926223028272)) (node (lf 127558718357668) (lf 1035937872572366920) (lf 127558718357668) (lf 127558718357668)) (node (lf 3309887) (lf 936838891842076684) (lf 3309887) (lf 3309887))) (node (node (lf 53330676293649) (lf 105562445086784) (lf 118761215803430) (lf 53330676293649)) (node (lf 57729259987013) (lf 119859653066816) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960551) (lf 14497218683) (lf 7449960551) (lf 7449960551)) (node (lf 3457383) (lf 6125012668180596998164) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 118757188173844) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 1026930675263766600) (lf 1044953872215113770) (lf 12013887651)) (node (lf 128107668971721) (lf 126457528238156) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449944113) (lf 666607513789169672) (lf 7449944113) (lf 7449944113))) (node (node (lf 1155211) (lf 85770967089180) (lf 972867689532129302) (lf 1155211)) (node (lf 3288719399) (lf 7379400274593406222360) (lf 1044953873959944260) (lf 3288719399)) (node (lf 1728595) (lf 1035922479409578028) (lf 1728595) (lf 1728595)) (node (lf 69826438225983) (lf 8560036922513145774088) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161207443) (lf 94567060111404) (lf 891813891624452122) (lf 14161207443)) (node (lf 11585104751532957909034) (lf 139648446742556) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 140202833862815) (lf 139646433148982) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178785) (lf 7305577262904345001996) (lf 3178785) (lf 3178785))) (node (node (lf 120407194837147) (lf 9060401206) (lf 972870989006585892) (lf 120407194837147)) (node (lf 14161600707) (lf 126455380754476) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941383) (lf 8412724223781565628506) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424585) (lf 7305703363693911605260) (lf 3424585) (lf 3424585)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 936845489448812564) (lf 7158066364012550996100)) (node (lf 56628540137507) (lf 125353386082388) (lf 936859784979234864) (lf 56628540137507)) (node (lf 113813212455107) (lf 17046683734) (lf 113813212455107) (lf 113813212455107)) (node (lf 811059) (lf 828744803935240200) (lf 811059) (lf 811059))) (node (node (lf 385041) (lf 1035913685531148316) (lf 909828289865531414) (lf 385041)) (node (lf 12819226791) (lf 119856968712216) (lf 1044957173300133982) (lf 12819226791)) (node (lf 52232641470487) (lf 105558753935412) (lf 52232641470487) (lf 52232641470487)) (node (lf 3252619) (lf 936845488643506184) (lf 3252619) (lf 3252619))) (node (node (lf 86321931657363) (lf 981879282806915083) (lf 101166075904032) (lf 86321931657363)) (node (lf 1581229) (lf 1035913683047710748) (lf 1581229) (lf 1581229)) (node (lf 15101313232) (lf 981886979388637242) (lf 15101313232) (lf 15101313232)) (node (lf 3244331) (lf 8781325796003048243212) (lf 3244331) (lf 3244331))) (node (node (lf 1279039888305635340) (lf 864793392096739386) (lf 972886382169604132) (lf 1279039888305635340)) (node (lf 125907840344261) (lf 16643981364) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258185) (lf 747674512212148236) (lf 7047258185) (lf 7047258185)) (node (lf 3408215) (lf 7453376395475658784780) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11074117765) (lf 136348502523915) (lf 936857584076898324) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 139647037456470) (lf 999906881764573252) (lf 90067113590792198824411146)) (node (lf 114362968260748) (lf 139653412798566) (lf 114362968260748) (lf 114362968260748)) (node (lf 8121147495) (lf 936833394015420424) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433735) (lf 12483354682) (lf 8191246163922941165590) (lf 1433735)) (node (lf 97318457409680) (lf 83569997676568) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232909905995) (lf 139646433132596) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195149) (lf 8191210127429340741640) (lf 3195149) (lf 3195149))) (node (node (lf 84023517546408279781031942) (lf 102258474123275) (lf 891809487940616224) (lf 84023517546408279781031942)) (node (lf 140200686117039) (lf 864776895999770652) (lf 140200686117039) (lf 140200686117039)) (node (lf 59930430971973) (lf 8486484164185122619456) (lf 59930430971973) (lf 59930430971973)) (node (lf 3522869) (lf 855760899175350284) (lf 3522869) (lf 3522869))) (node (node (lf 6375858207) (lf 1035930177937129530) (lf 1044936279760633894) (lf 6375858207)) (node (lf 56630687883331) (lf 12482936890) (lf 56630687883331) (lf 56630687883331)) (node (lf 109412288167125515646877738) (lf 101166210834470) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3490145) (lf 6051207677487115059220) (lf 3490145) (lf 3490145)))) (node (node (node (lf 40133852274697) (lf 83571944095768) (lf 936833394954944534) (lf 40133852274697)) (node (lf 11068532859376786292772) (lf 1144039658738401380) (lf 972885284402790462) (lf 11068532859376786292772)) (node (lf 16040714443) (lf 8043645201829859950636) (lf 16040714443) (lf 16040714443)) (node (lf 206716307144808) (lf 6493992579054663139336) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 11879456905) (lf 14630871130) (lf 114359544315930) (lf 11879456905)) (node (lf 30239992635415) (lf 1008889886529028120) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332690001999) (lf 105558753935414) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277079) (lf 1044949471886901256) (lf 3277079) (lf 3277079))) (node (node (lf 101715094446217) (lf 126452897726516) (lf 999906875724562464) (lf 101715094446217)) (node (lf 106115691389105) (lf 8486511165991677591580) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731273252903) (lf 1144024264971468872) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440961) (lf 828753600296828940) (lf 3440961) (lf 3440961))) (node (node (lf 1335331) (lf 981890280943468608) (lf 1044953871946678310) (lf 1335331)) (node (lf 1477237857281687620) (lf 12885770304) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 8523735087) (lf 5682227753418909384712) (lf 8523735087) (lf 8523735087)) (node (lf 3457387) (lf 7231817312605183361044) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 6493992585651732906004) (lf 1335429)) (node (lf 55528894275619) (lf 112159246417996) (lf 114361558761520) (lf 55528894275619)) (node (lf 8560262142083443769540) (lf 15033172052) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 202317522370608) (lf 7231790284410349322248) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 1155085) (lf 837755301926486044) (lf 972868789043773462) (lf 1155085)) (node (lf 4228243499) (lf 8412417942723020161048) (lf 1044949476047650886) (lf 4228243499)) (node (lf 5839151171) (lf 112155286749236) (lf 5839151171) (lf 5839151171)) (node (lf 140204310388959) (lf 7010528434717234380808) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1220629) (lf 94567328563244) (lf 8781505947684724785178) (lf 1220629)) (node (lf 12819325107) (lf 774704903452196892) (lf 12819325107) (lf 12819325107)) (node (lf 1144037465621479582) (lf 123152416636982) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3178789) (lf 8191020978444014092300) (lf 3178789) (lf 3178789))) (node (node (lf 120409073868947) (lf 119852807667723) (lf 7305703376888051138596) (lf 120409073868947)) (node (lf 1613893) (lf 442420) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394310) (lf 1035951066711900256) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244363) (lf 8560081960708442816524) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630585349) (lf 3506559) (lf 114361558532116) (lf 4630585349)) (node (lf 10847144912193109417990) (lf 136348502523988) (lf 1044953872617766960) (lf 10847144912193109417990)) (node (lf 981897982156300426) (lf 14630600794) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023635) (lf 7453160220494521352200) (lf 2023635) (lf 2023635))) (node (node (lf 647199) (lf 1116978478823964700) (lf 1044936278686892054) (lf 647199)) (node (lf 1450033) (lf 10201415704) (lf 1450033) (lf 1450033)) (node (lf 12618104422856248672278) (lf 109956800512052) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3449251) (lf 882806691161735176) (lf 3449251) (lf 3449251))) (node (node (lf 83572884127876) (lf 1026915279751708683) (lf 118758261948448) (lf 83572884127876)) (node (lf 1564735) (lf 864776894657511452) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 8412697184591615311930) (lf 7181475939) (lf 7181475939)) (node (lf 3457325) (lf 7010456379322219577356) (lf 3457325) (lf 3457325))) (node (node (lf 10537361549) (lf 900822184887795723) (lf 1044953871812460580) (lf 10537361549)) (node (lf 918844288368394372) (lf 13422362678) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136904835915977) (lf 101165002874900) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391835) (lf 8560181039900245147660) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221798021) (lf 774702701744422923) (lf 8191264177221939052564) (lf 13221798021)) (node (lf 783720904639398026) (lf 1117012563684425818) (lf 1044943977549987910) (lf 783720904639398026)) (node (lf 5302214727) (lf 94563771777068) (lf 5302214727) (lf 5302214727)) (node (lf 8523800663) (lf 765686706262507528) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695919) (lf 12885426187) (lf 1044949472826425366) (lf 1695919)) (node (lf 3691421747) (lf 83568655515672) (lf 3691421747) (lf 3691421747)) (node (lf 12765696388194831515674) (lf 1035947767908483124) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162383) (lf 936856483759947784) (lf 3162383) (lf 3162383))) (node (node (lf 86871553228934) (lf 105562444922932) (lf 104465953177632) (lf 86871553228934)) (node (lf 864796144299262110) (lf 918820093004709916) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 107598678076773038304280612) (lf 1026926275271098432) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522871) (lf 114358604791820) (lf 3522871) (lf 3522871))) (node (node (lf 12819095703) (lf 1116994971229945914) (lf 936856485773213734) (lf 12819095703)) (node (lf 98531217821735768226848774) (lf 125356808634426) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315742765) (lf 118759067967536) (lf 7315742765) (lf 7315742765)) (node (lf 3391845) (lf 828744804740546580) (lf 3391845) (lf 3391845)))) (node (node (node (lf 9740205143286557491204) (lf 981868290979348504) (lf 747680004065984534) (lf 9740205143286557491204)) (node (lf 97318390292645) (lf 1117019160754192486) (lf 8191246185913173721150) (lf 97318390292645)) (node (lf 123709085573325) (lf 94563772039212) (lf 123709085573325) (lf 123709085573325)) (node (lf 136904835801273) (lf 972867688592605192) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1204243) (lf 15436144742) (lf 828753601236353050) (lf 1204243)) (node (lf 11437512784544503578646) (lf 10469425180) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701855) (lf 105560230330422) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522841) (lf 1071975467697684488) (lf 3522841) (lf 3522841))) (node (node (lf 828746454143238280) (lf 139647037456436) (lf 118760543928352) (lf 828746454143238280)) (node (lf 4765294659) (lf 9371981903129110954012) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 119852807929940) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3547567) (lf 936839991353720844) (lf 3547567) (lf 3547567))) (node (node (lf 6644080675) (lf 1035933476472012864) (lf 7305703380186586021930) (lf 6644080675)) (node (lf 128106595147973) (lf 13422461000) (lf 128106595147973) (lf 128106595147973)) (node (lf 69826438291503) (lf 6272523563778688778248) (lf 69826438291503) (lf 69826438291503)) (node (lf 3285391) (lf 972862191839690772) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 792714901499150356) (lf 548869)) (node (lf 11208532131) (lf 1144019867529101376) (lf 999900283755282474) (lf 11208532131)) (node (lf 119310502125705) (lf 126457259802696) (lf 119310502125705) (lf 119310502125705)) (node (lf 139654017630382) (lf 7453115184498247565320) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 900803497552822404) (lf 83572212711448) (lf 891795194289324054) (lf 900803497552822404)) (node (lf 11879686309) (lf 139647305891946) (lf 8781650082664010203198) (lf 11879686309)) (node (lf 123709085524113) (lf 94565114232876) (lf 123709085524113) (lf 123709085524113)) (node (lf 1040507) (lf 7010510420318724866056) (lf 1040507) (lf 1040507))) (node (node (lf 5570224147) (lf 1138794) (lf 828755800259641370) (lf 5570224147)) (node (lf 136352328261784) (lf 10469687324) (lf 136352328261784) (lf 136352328261784)) (node (lf 105785658228184424664186910) (lf 126450682986550) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3326235) (lf 6051198665889813790732) (lf 3326235) (lf 3326235))) (node (node (lf 972878684850651272) (lf 105562176487478) (lf 122060286967840) (lf 972878684850651272)) (node (lf 6644359235) (lf 109962706092076) (lf 6644359235) (lf 6644359235)) (node (lf 131407277777095) (lf 119853881704532) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211591) (lf 7305676342096147333132) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597575) (lf 3391869) (lf 828753600833699860) (lf 1597575)) (node (lf 94569074278532) (lf 112159515033676) (lf 972881984928333872) (lf 94569074278532)) (node (lf 1663051) (lf 17046683732) (lf 1663051) (lf 1663051)) (node (lf 974947) (lf 8559955857719852957704) (lf 974947) (lf 974947))) (node (node (lf 81000834017446539126980612) (lf 918820095219302428) (lf 7231916392896497319958) (lf 81000834017446539126980612)) (node (lf 11879702699) (lf 10200973336) (lf 8781650087062056714310) (lf 11879702699)) (node (lf 119860928987282) (lf 139646432886836) (lf 119860928987282) (lf 119860928987282)) (node (lf 140204243271870) (lf 972870987127537672) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 46731190542357) (lf 918828891312324652) (lf 972886381498515482) (lf 46731190542357)) (node (lf 105015911276715) (lf 85765531271196) (lf 105015911276715) (lf 105015911276715)) (node (lf 193520556818464) (lf 7527136375461634375738) (lf 193520556818464) (lf 193520556818464)) (node (lf 3211559) (lf 6124994649384040972300) (lf 3211559) (lf 3211559))) (node (node (lf 8043618172539877081226) (lf 126453166161974) (lf 891813892295540772) (lf 8043618172539877081226)) (node (lf 55531042054213) (lf 688180) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870067985174806694) (lf 747672312786239496) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375445) (lf 7305766414088694906892) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630683653) (lf 94567060045835) (lf 7305766418486741418004) (lf 4630683653)) (node (lf 126455045701766) (lf 119856096297046) (lf 118760007991358) (lf 126455045701766)) (node (lf 1495254455082893380) (lf 15033253984) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 135255098540210) (lf 693629111553441800) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1302673) (lf 11543863340) (lf 7305793441184017317910) (lf 1302673)) (node (lf 3288702993) (lf 774702704428941336) (lf 3288702993) (lf 3288702993)) (node (lf 136903761928345) (lf 1144026463994478644) (lf 136903761928345) (lf 136903761928345)) (node (lf 3178761) (lf 999900281473581064) (lf 3178761) (lf 3178761))) (node (node (lf 47830836387863) (lf 1116987274916986924) (lf 114360349671456) (lf 47830836387863)) (node (lf 69823350956079) (lf 1035913683047727132) (lf 69823350956079) (lf 69823350956079)) (node (lf 15504023779) (lf 1116994970223198266) (lf 15504023779) (lf 15504023779)) (node (lf 3260721) (lf 972862191302819852) (lf 3260721) (lf 3260721))) (node (node (lf 2214846487) (lf 102260353220619) (lf 855785095410728998) (lf 2214846487)) (node (lf 1630279) (lf 15301640246) (lf 1630279) (lf 1630279)) (node (lf 136355080077512) (lf 1071939182941552662) (lf 136355080077512) (lf 136355080077512)) (node (lf 3211615) (lf 1044949472155336716) (lf 3211615) (lf 3211615)))) (node (node (node (lf 581639) (lf 837753102634795032) (lf 999917874464931860) (lf 581639)) (node (lf 26941055131685) (lf 1144037459715145824) (lf 127557308973160) (lf 26941055131685)) (node (lf 7449862223) (lf 94563771793452) (lf 7449862223) (lf 7449862223)) (node (lf 17114800375) (lf 891787497707929608) (lf 17114800375) (lf 17114800375))) (node (node (lf 3288473613) (lf 13691347020) (lf 747682203089240090) (lf 3288473613)) (node (lf 12550824099) (lf 981868287690965016) (lf 12550824099) (lf 12550824099)) (node (lf 122060489244826) (lf 102260219002934) (lf 122060489244826) (lf 122060489244826)) (node (lf 3326223) (lf 972886380290555912) (lf 3326223) (lf 3326223))) (node (node (lf 18143619751945) (lf 9060401204) (lf 122058139484192) (lf 18143619751945)) (node (lf 1144019321196232862) (lf 1035913683047989276) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 127558718603428) (lf 1117002666804412488) (lf 127558718603428) (lf 127558718603428)) (node (lf 3506491) (lf 6493992581253686394892) (lf 3506491) (lf 3506491))) (node (node (lf 53328528777241) (lf 900825483422728203) (lf 972886382303821862) (lf 53328528777241)) (node (lf 1035941177416278150) (lf 109964048269376) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7315693613) (lf 13960151163) (lf 7315693613) (lf 7315693613)) (node (lf 3359079) (lf 8191029990041315360788) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 286739) (lf 3473779) (lf 891794094777696276) (lf 286739)) (node (lf 11476983971) (lf 109960491614280) (lf 972885283060613162) (lf 11476983971)) (node (lf 128107668906181) (lf 13690896460) (lf 128107668906181) (lf 128107668906181)) (node (lf 1144045712428351662) (lf 8559919828922833928200) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 221195) (lf 10469212171) (lf 1044917583901622294) (lf 221195)) (node (lf 792728653582860428) (lf 6346382606463792283672) (lf 999913479639646276) (lf 792728653582860428)) (node (lf 1008921229322190992) (lf 9150566939844758159404) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1007725) (lf 936839991085285384) (lf 1007725) (lf 1007725))) (node (node (lf 14161191059) (lf 17046757502) (lf 828759098794573850) (lf 14161191059)) (node (lf 1531963) (lf 126454307012636) (lf 1531963) (lf 1531963)) (node (lf 140202833862875) (lf 125351037157430) (lf 140202833862875) (lf 140202833862875)) (node (lf 3473693) (lf 828743704692031500) (lf 3473693) (lf 3473693))) (node (node (lf 85231410240267290920763402) (lf 9060384822) (lf 972868789983297572) (lf 85231410240267290920763402)) (node (lf 14161584323) (lf 119858310889516) (lf 14161584323) (lf 14161584323)) (node (lf 128108608413863) (lf 1008926169741606998) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342663) (lf 8560054939110678544396) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335443) (lf 3506557) (lf 936842190913880084) (lf 1335443)) (node (lf 1026915284114751620) (lf 119852807913483) (lf 8191237171017337569328) (lf 1026915284114751620)) (node (lf 99740291179273090748661770) (lf 15435874390) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1007699) (lf 6124994647185017716744) (lf 1007699) (lf 1007699))) (node (node (lf 7526974222789667537028) (lf 85771235803164) (lf 855785094336987158) (lf 7526974222789667537028)) (node (lf 11745452199) (lf 112160387203096) (lf 122060287901790) (lf 11745452199)) (node (lf 12544308434414017740820) (lf 1035930175722176564) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3187075) (lf 7231916385199915925512) (lf 3187075) (lf 3187075))) (node (node (lf 46732801122309) (lf 94567060389932) (lf 747687700647411744) (lf 46732801122309)) (node (lf 1581243) (lf 918820090991247388) (lf 1581243) (lf 1581243)) (node (lf 123710025179345) (lf 8486367067296275890234) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326247) (lf 936831195260567564) (lf 3326247) (lf 3326247))) (node (node (lf 15944730714125) (lf 136348770959414) (lf 972885282657959972) (lf 15944730714125)) (node (lf 97926681079912863791333380) (lf 15301640244) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8121032807) (lf 666609718516678668) (lf 8121032807) (lf 8121032807)) (node (lf 3490133) (lf 8781505939988143390732) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074084997) (lf 112159246352395) (lf 8191237155624174780436) (lf 11074084997)) (node (lf 58827831877675) (lf 126452897726550) (lf 891820490707484740) (lf 58827831877675)) (node (lf 114912724033677) (lf 139653278580836) (lf 114912724033677) (lf 114912724033677)) (node (lf 958517) (lf 7231817306008113594376) (lf 958517) (lf 958517))) (node (node (lf 1433739) (lf 1105974) (lf 8560172038198548529174) (lf 1433739)) (node (lf 106114751766673) (lf 83566508015640) (lf 106114751766673) (lf 106114751766673)) (node (lf 136354006106264) (lf 126450682986548) (lf 136354006106264) (lf 136354006106264)) (node (lf 3293449) (lf 7453340364479616499720) (lf 3293449) (lf 3293449))) (node (node (lf 84022336846697872777953286) (lf 3624304651) (lf 1044928579017981984) (lf 84022336846697872777953286)) (node (lf 96114251527134608856825886) (lf 8043618171436002656284) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15504007331) (lf 1144019866924793920) (lf 15504007331) (lf 15504007331)) (node (lf 3424565) (lf 765688905285763084) (lf 3424565) (lf 3424565))) (node (node (lf 6375596059) (lf 1008908580172857402) (lf 114361558679590) (lf 6375596059)) (node (lf 47834058006599) (lf 17046683702) (lf 47834058006599) (lf 47834058006599)) (node (lf 109412288176133265261609034) (lf 108859906113568) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3375457) (lf 8781695091172493295628) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1630343) (lf 864774695634010123) (lf 828747003898052630) (lf 1630343)) (node (lf 59926403964965) (lf 125351439925259) (lf 130856380727406) (lf 59926403964965)) (node (lf 16040730831) (lf 94565113970732) (lf 16040730831) (lf 16040730831)) (node (lf 1693419988264583272) (lf 999873890375434248) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 9731940489) (lf 1106006) (lf 882790193923620890) (lf 9731940489)) (node (lf 1387172460461703188) (lf 981868287690981400) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1826911) (lf 1035930175722176566) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 936859782294880264) (lf 3162391) (lf 3162391))) (node (node (lf 119307280507029) (lf 119856096297012) (lf 891820483057057824) (lf 119307280507029)) (node (lf 175926223028256) (lf 8486484144393913319452) (lf 175926223028256) (lf 175926223028256)) (node (lf 1892455) (lf 9150620998433449492552) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 972867688861040652) (lf 3350935) (lf 3350935))) (node (node (lf 87045020344130017658339344) (lf 105562176667712) (lf 999913477626380326) (lf 87045020344130017658339344)) (node (lf 40136939708425) (lf 123158187999296) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523735147) (lf 127557845344360) (lf 8523735147) (lf 8523735147)) (node (lf 3359083) (lf 6272586620770541846548) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 999880487445200916) (lf 1106053)) (node (lf 15235113123) (lf 1035937874518523976) (lf 855785096081817648) (lf 15235113123)) (node (lf 119311039013001) (lf 13691076684) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315726385) (lf 6124985639985762959368) (lf 7315726385) (lf 7315726385))) (node (node (lf 1269899) (lf 85765396856843) (lf 828753600967917590) (lf 1269899)) (node (lf 4228259887) (lf 7526974227183351070744) (lf 1071975471724216388) (lf 4228259887)) (node (lf 5839167571) (lf 1116987273641803820) (lf 5839167571) (lf 5839167571)) (node (lf 14093884496544902529118) (lf 8781397851398063046664) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12013756563) (lf 94561490010123) (lf 114361558581274) (lf 12013756563)) (node (lf 11585104751532957909018) (lf 774704901304713244) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202699612319) (lf 1008926169741606966) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211553) (lf 7453151215494289850380) (lf 3211553) (lf 3211553))) (node (node (lf 120407060603027) (lf 5771804683) (lf 8560054952304818077732) (lf 120407060603027)) (node (lf 15235342531) (lf 11543593004) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941351) (lf 8486529214475047567450) (lf 135805726941351) (lf 135805726941351)) (node (lf 3457353) (lf 936845488911941644) (lf 3457353) (lf 3457353)))) (node (node (node (lf 872488965) (lf 3408255) (lf 855785094202769428) (lf 872488965)) (node (lf 56628540203047) (lf 126452897726548) (lf 118761215885360) (lf 56628540203047)) (node (lf 120410282221763) (lf 123159932829786) (lf 120410282221763) (lf 120410282221763)) (node (lf 679987) (lf 7010438362724686807048) (lf 679987) (lf 679987))) (node (node (lf 647185) (lf 85769020735499) (lf 114361558548502) (lf 647185)) (node (lf 16040452263) (lf 123155503644696) (lf 1071978771064406110) (lf 16040452263)) (node (lf 47834326425623) (lf 981890277923356724) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260675) (lf 972874285662470152) (lf 3260675) (lf 3260675))) (node (node (lf 702645114753925252) (lf 981879286095626284) (lf 855774093314916384) (lf 702645114753925252)) (node (lf 1581213) (lf 85769020932124) (lf 1581213) (lf 1581213)) (node (lf 15101264080) (lf 102261695610938) (lf 15101264080) (lf 15101264080)) (node (lf 3309867) (lf 6125012663782550487052) (lf 3309867) (lf 3309867))) (node (node (lf 1279038238836817932) (lf 864793387331960843) (lf 999913477492162596) (lf 1279038238836817932)) (node (lf 125907571875973) (lf 17046683700) (lf 125907571875973) (lf 125907571875973)) (node (lf 8121032777) (lf 675621316220600340) (lf 8121032777) (lf 8121032777)) (node (lf 3424599) (lf 936857583540027404) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221601413) (lf 702645113813434392) (lf 972886381095862292) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 139646433148939) (lf 114362498351174) (lf 90068884478223274941366282)) (node (lf 112713499443340) (lf 16643981418) (lf 112713499443340) (lf 112713499443340)) (node (lf 8121147479) (lf 972862191034384392) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695879) (lf 12482723851) (lf 8560181045397803286550) (lf 1695879)) (node (lf 864788446912544912) (lf 1143997876691959832) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232909840411) (lf 119852807929908) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 8781505937789120135176) (lf 3244301) (lf 3244301))) (node (node (lf 711652314142883974) (lf 102263909990452) (lf 114361020842016) (lf 711652314142883974)) (node (lf 140200686117023) (lf 8043645193033766928412) (lf 140200686117023) (lf 140200686117023)) (node (lf 57731139018789) (lf 9150566950839874437184) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359031) (lf 882782497342226444) (lf 3359031) (lf 3359031))) (node (node (lf 10671579287) (lf 1035930178205564986) (lf 1071957877524906022) (lf 10671579287)) (node (lf 56630687948871) (lf 12482953274) (lf 56630687948871) (lf 56630687948871)) (node (lf 893035) (lf 118758396829734) (lf 893035) (lf 893035)) (node (lf 3514795) (lf 6124994653782087483412) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9739988966106397196292) (lf 83572212531224) (lf 972862191973908502) (lf 9739988966106397196292)) (node (lf 11068532859376786292748) (lf 1144039658134208523) (lf 8191237178713918963774) (lf 11068532859376786292748)) (node (lf 14966972615) (lf 900814490588217388) (lf 14966972615) (lf 14966972615)) (node (lf 136905775456473) (lf 828752500516749320) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14026940553) (lf 15033491552) (lf 118757590827034) (lf 14026940553)) (node (lf 34638307581975) (lf 9371981900930087698456) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701911) (lf 105558888153142) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293463) (lf 1071971069651173384) (lf 3293463) (lf 3293463))) (node (node (lf 119307280490633) (lf 9329000500) (lf 1044942872669356064) (lf 119307280490633)) (node (lf 12953526449) (lf 1008892085552283676) (lf 12953526449) (lf 12953526449)) (node (lf 56631493189671) (lf 112157300260940) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473729) (lf 7010510422517748121612) (lf 3473729) (lf 3473729))) (node (node (lf 2617548835) (lf 1008911876090232843) (lf 8560289140584953397286) (lf 2617548835)) (node (lf 1477237857281687560) (lf 136352327729216) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 69826438324327) (lf 630578716770140168) (lf 69826438324327) (lf 69826438324327)) (node (lf 3539307) (lf 7305604288900155785236) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1597573) (lf 3539321) (lf 828752501322055700) (lf 1597573)) (node (lf 55528894341157) (lf 112159514853452) (lf 118759605272624) (lf 55528894341157)) (node (lf 7969930299079227113608) (lf 15301640276) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 202317522337840) (lf 7305577260705321746440) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 42333143932933) (lf 864776899422322716) (lf 828755799991205910) (lf 42333143932933)) (node (lf 7449468971) (lf 8486204919017992585240) (lf 999917877820375110) (lf 7449468971)) (node (lf 5839151123) (lf 5637586996) (lf 5839151123) (lf 5839151123)) (node (lf 140204310388927) (lf 7231889363602151653384) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 46730922074131) (lf 837764097751072812) (lf 7305793443383040573466) (lf 46730922074131)) (node (lf 12819325099) (lf 774704903586414620) (lf 12819325099) (lf 12819325099)) (node (lf 1144037465621381278) (lf 1144039658134208566) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3195173) (lf 8559955859918876213260) (lf 3195173) (lf 3195173))) (node (node (lf 6862900449933387776138) (lf 119856096297014) (lf 936845490522554404) (lf 6862900449933387776138)) (node (lf 46734143692867) (lf 12482723892) (lf 46734143692867) (lf 46734143692867)) (node (lf 9076870068535266394278) (lf 9150621013826612281444) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260747) (lf 882806691430170636) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1409392645) (lf 3539327) (lf 118759605043220) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 136348770959444) (lf 1071975470382039088) (lf 88859811120685952352403462)) (node (lf 981897982089117834) (lf 136354072559706) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023603) (lf 936831194992132104) (lf 2023603) (lf 2023603))) (node (node (lf 647215) (lf 1144000076319801372) (lf 1071957876451164182) (lf 647215)) (node (lf 35737416622125) (lf 136349643374616) (lf 35737416622125) (lf 35737416622125)) (node (lf 12618104419007622332438) (lf 1026930672914726964) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3482023) (lf 891813890416492552) (lf 3482023) (lf 3482023))) (node (node (lf 85771907383428) (lf 1035922481624170540) (lf 792724797103849504) (lf 85771907383428)) (node (lf 35738356244535) (lf 85767544553500) (lf 35738356244535) (lf 35738356244535)) (node (lf 6778806339) (lf 981886980462428218) (lf 6778806339) (lf 6778806339)) (node (lf 3522861) (lf 7231817308207136849932) (lf 3522861) (lf 3522861))) (node (node (lf 10537312397) (lf 102263641767994) (lf 828755801064947750) (lf 10537312397)) (node (lf 8412634141899923931268) (lf 688182) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835899593) (lf 114359142359060) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440987) (lf 8781541968785162420236) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1105927) (lf 774702708119928856) (lf 118761215655956) (lf 1105927)) (node (lf 837765199746654346) (lf 1144034161180262490) (lf 1071965575314260038) (lf 837765199746654346)) (node (lf 6375989323) (lf 981879282806980652) (lf 6375989323) (lf 6375989323)) (node (lf 8523800631) (lf 792708304429383688) (lf 8523800631) (lf 8523800631))) (node (node (lf 7600842271574581133446) (lf 12886040640) (lf 999917874599149590) (lf 7600842271574581133446)) (node (lf 3959857203) (lf 83569997692952) (lf 3959857203) (lf 3959857203)) (node (lf 122610245066955) (lf 1117012562409111604) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211535) (lf 972885280778911752) (lf 3211535) (lf 3211535))) (node (node (lf 1253401) (lf 109960491499572) (lf 107764488110112) (lf 1253401)) (node (lf 1144019871287689390) (lf 981870486714220572) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 107598678076773038304034852) (lf 9371972915721065496640) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3359035) (lf 118756651302924) (lf 3359035) (lf 3359035))) (node (node (lf 14966579351) (lf 1116994971498381370) (lf 972885282792177702) (lf 14966579351)) (node (lf 98531217821735768159698950) (lf 126456320278586) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 893029) (lf 107764488511556) (lf 893029) (lf 893029)) (node (lf 3424613) (lf 7231799298206673846292) (lf 3424613) (lf 3424613)))) (node (node (node (lf 9740205143287027277830) (lf 1008889888475185176) (lf 792716001010778134) (lf 9740205143287027277830)) (node (lf 11879686315) (lf 1144040758250029158) (lf 118761216000062) (lf 11879686315)) (node (lf 123709085573321) (lf 1035922479140995116) (lf 123709085573321) (lf 123709085573321)) (node (lf 136905708339416) (lf 8560027915313891016712) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1543675923) (lf 15435874315) (lf 7305658335394219212826) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 102265050841116) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825364451415) (lf 112157300195382) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162395) (lf 8560289124092278980616) (lf 3162395) (lf 3162395))) (node (node (lf 972861642219094152) (lf 139646432870411) (lf 1044943972181000224) (lf 972861642219094152)) (node (lf 5033730115) (lf 11543150636) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777123) (lf 126450683002964) (lf 131407277777123) (lf 131407277777123)) (node (lf 3359043) (lf 972868788372684812) (lf 3359043) (lf 3359043))) (node (node (lf 2886000675) (lf 1035933476740448320) (lf 972874287944171562) (lf 2886000675)) (node (lf 119311039013063) (lf 13422477384) (lf 119311039013063) (lf 119311039013063)) (node (lf 110621361574202983892762670) (lf 6493884492663606050824) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3309935) (lf 8191048004439824875540) (lf 3309935) (lf 3309935)))))))
set_option maxRecDepth 524288 in
private def p33281 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9ac968540f81b2034c12153e582ca4f92a06c6dd01814dae9b5823a901b20a44068638a8170d0c5dc540987fe1242a03c38b0779501603094048e8b1b2c3a2407f80c201faa02c03b00ed4e860b280e9052a1cb29bbc061007a0fcc03c472d80c24e843e5872d0472003c0029376a743018436786f727414e4e9c9823ca6fb0054060937d0d611cde3e58736a80704249ff540181ba12429ffc06b03be055a3c1c8110f05056603581588f1f1dbc3c753fd86ea0b629c7d38f01814fee0af830880ab015414193f98412089a36fc6df01814fde59b8370a7eb03c416853f3a78607ba9f8c06101c6028c03c93ef8d961b5a12ac31104a94fb624d84f109b54f6e03693daa7d703649f153e9812209529ebc64927ad4f9e41b876190521d829f2c06101d2071c0f7814f0de61c629f1c0c705b10f86037846b07160f829f0c05902794ed615482d899a30254078828927692cde40b877495ab4f8456a8cd1024e2cda9f0d3e1024a04ac5b153e195d604b455046718ce24f7e34888151052209a9cec0c701a64e729eec06b02120562339c649093219ca360c6c10f5d4f6e154935ca7b32d440968d36a7af194c33847bd90521ef29eac4010919205e40c88168dcb1b9406053d38f721f5c41e47a990521ea29a3c64f05be0bba985c73126160b2a3afc36d268e1d7a34dc65d09ee1a6a9e8c2df05d94d4e1728349062d20ce41a883326a54f3e32482df062e1d7c41a88130ce14f3623780de8d7703bc35d53cb90421cc2987c04f261d4f2606d80dd06cd4f1e0ff8579047d4f164088728a7871c64365c8110d954eee03293baa78305940f753bf80c603049ca8154a77b20d43af53bb807201da36ac8230da94b4631c869125a2202a9dcc6c50d354ede96387daa6df18e49b787daa76b015405653b3812201940ff93a504ae4ec6393873390461cca9c9d3930e514ebe03293a4a75b07140d693ab818202949c7c6dd10421b4a35dc095009602b2357c7250e5a1abc35d86c70f1a4e3a3c4c6e101811ad606086dd0dc21abc35a86c70f124e3e9c7807aa75320443c453a78e5a1f2c3c653a583fe08ea9d1c38309720f7a9d0c0770006053a9cfc04f25d91d0e16586d510461d0a9cec04d01014e6e04d846901bd4e669ca80c0a7234e4406046f390221bca9cbc5ef15814e56379939390221b829c8c6e32606053a3a4c6bb0e914e3e00383da8ddf2084377538d80c600ec0748165271701dc9b2c0c126ca1b1a9c4c2b5270f01b412147058ffa1c129b9d3730e494e160e6814ea7072084392538180d20202380c8230e014dfe23985208f0b20843c2537d90461b7a3cfc7050ffa1e7a9bdc71503e1068e04b81a2a6f3031c16846f58dea1ff43955377829e01dc9bac6ef26e7208436353718e2e1bae41186eaa6df20d44054231813208c297bc09b25ed4db635d872c8fe320a43f8536b8e5a030435d86e484630ac412f42298452007411841a7812e069a9b4c1ff0471069e08881a6a6cf0b2c060874126cb208436e5363818e4d860648366a6bf01b415a935d840e090a043c069010d201630d86bf8d7e20129add2c90cdd4d66037838b07c94cce00f8033044d4b7602892dc904b1a64362c8330d8a1d7641286908a63025c0d3436188ee14c21afc36101b20d7a361c6c30eb9084e999875e8423084410986468ce712b43d786730d831b0440e535783ce149a9aac0ab08b14d4e329874ea6a320543a6c8290e994d3e326849709594d3633083d309754d2e06e851ea6731a442949339104d4d261058034a68f1b143b853458a4e193424b87d30f5612b29a1c65f0d354d060f5836ea67f1dc43abc8350ead4cf6292933b8f524ce641487d0a66f07a41b7474f8d0e1a6a35ec74f06de1af43ba533590664cce41a874aa6630bbc106c691041a1d3a997c6490ce54cb60a482fca6571c343d5c8190f554ca633386a68f7720d43dd53278d7a1d6c17e532589764c8e3d387b3906a1eca990c8190e9d4c7e10b82b304b94c76332814909794c6e158825aa6331a1c34b8619262f20cc41a88008927149440b88190fa5122624480cb09254c5632f834505f54c4e326849709554c4600d803107793ece7d9827124594c3e034841b010d4b7e1c992dea61b026c2388393087d4c2e4108740a613031c065851aa60f01bc1f053058f164c0e3fe86f48b0316042c58646a603077c0ae52ff81a2035c01a52fd8bbe192c2af92fb8d221f7c106c8191055082e105820d0c8d4be6037847107c14bde239843ea5eb01bc33f866907d14bce23d80dea5e3043c25352ef806204fa976c06908320212975c4c10d094ba63338682a5cf11b424852e58b8e170c971c6690d054b8603480f50109104e034841301094b7e04d847108714b6604d838d25b11476235806f07f20e2c1f145198a3a036c28c52d588d64b5296ec06901ee103404252db80d203dc2068082a5b311242348438a5af11ac20183e0a5ab100c24852d38d220db441388290ee54b4641a8824a59f0acc12f52cd841e096a3eec8290fb909d613a92cb8d221cf4403882c890f11fc24380dea593204c963c83510654b1632486570ce54b0e320863d0b46167415b8242a583192432c8672a50f178c1628620a4fb1a34172833f0629476e943927d0af2476a95fc68b09e2126c26c466f8c9219ba95ec3d307e9) (ReplayFast.packedGroup 6 0x51ee351947aa92f104404352ed8192031c1ae4fc381ee4bb27dacfb50aea3f0aa4ac0330459524e2359306a9230bb43a6877306d9523e2c383e8a8c3158ca30548d8dea08faa45c15126061adaa44c46b0915521e33e94858ade1712a41d3bd0eb952061c59306a8ff12e40aa547d8fae4deaa3dc2b90c1951e62978490a8ef05d49c0546da8da0d72a3ac38b07d151ce0128226a8e30c3c1ae546f88f20e2c1f1546d85721a92a35c57506fa0f6a163c2c7101d51a623583e8a8cf03741ae546588f2037aa31c5df0fe951861c583fd07815176351851ea89b1a8c15c8364a88b158c1e0543583e250ce29184c8a8471eec26c541f83ba056aa0ec02f027d505e3658076a82703cc22780b0a81b0e2c1e047378e6e095a250c09104ce07e425053f38d220e463bd836e871f0e441c78646a7e3099405653ed8d8a1a5a9e7c04d27014f1e41393b98faa14929ced39d02ad1e9622387a5104d4ece0848156a75b10141f3538582ca4e129d3c67d0b894e8e9d383da89430a4c25052ef803e4bba9c7c08d271d4dae032936aa72701949c953a18d0e4ee29c6c659279d4d4e07293aca687024ca0f5301852a5072357c0670d5d20d60e3938c84ab024412a48318126504a417c067278d20b622f93a2905702349f84829838e5132411c06f288920860e394169033071c9d04811811a508a407c29b2765201e34693528fff016411347fd8d0e4d0a3fcc06b260101ee030807a80ef018403b407d80c201f203cc06100f1174e34485d28bab1a242ea45d18d1217422e7c6890b9d136634584d8831f023c0c7423980ca08e2053c08d014d095e04882568323023c0c84193811e064a1edc06707b5028e04680a2885f024c21743d980ce0f621efc06707bd0f7603383dc847f019411f423b80ca08ea11ec06504790556031815482a3018c0a8415380c6054a0a7c063029d10b6049842c8863024c21840a5811a0292054c08d01510bc632782f085df193c17742f38c9e0bca258c64d096112be32684ae895b193425642ed8c9e0bb212cc09104b110ce04984328d2f1a1c34b43158d1a0c5226ec68b09b9136e34584da86371a3418d43198d1a0c6218bc68d062d19d632486748957193425546998d0e1a622afc64b0abd156e325855a8abb192c2ae408180d602023f5c8190fd51ede40c87b68f2b20643ca475b90321d6a3efc8190fbd1fd6414880e8e1720a438546b390221aca390c8110e411bb640886ec8faf2084a0646ad90421ab23ccc8210ff11df641087988ef71df43bd47698efa1da23aac77d0ea91cfe3be873e8e271df438946fd8efa1bf23eac7d70fa91f0e3eb87c28f731f5c3dc47af8fae1eba3d2c7d70f491c463eb87108fdf201c3fa47ed900e1fb23d1c8070f451e5e40387968fc3201c3f046b9906a1ae21c4c83507111f9e41a87ee8f9b20d43f3476f8ede1f323e5c7cb0ffd1c8e3e587228e371ff438d46b190461ac23c0c8230f011c7e411871e8d2320c43484827905e1a42407c8270d21202e41686908eff20ac3484639901e18e235cc80b0c710e263bf8388802b1ae400a46b78d6e0052359c6b300291ac635880148d5b1ab400a53d181d201849f953bb80ca50ca9c2c10500c64e129d2c1c528b94e7e077804b27014da62359434a63f193c9e8531b8d164fb234dc6870d354c2e04c931ea5f3026498d52d780de4b5a96ac0f725a910e604d843881630254058443b813610ea123c06d048d0916036824484c70264131425b8132096a12ec09904b9097e04c825ea59b02649664261813209821f1c06f07c50576035815c810701a4041408980d20222057c095015d02b604a80ac82af01ac0ab408580d202120d0c0970341067e04b819e834b025c0d243e580de0f921f3c06f07cd4b861c992f88e63013c970472581ee4e7a37fc2b927991286985825684d703b40e281ff011e0a54032810102ce06ac01c93bb0d8e208435686ff0e4a1cc400a945d03224e949b482570a861284189866304d5517e0af93dca7e74fcc03b545d811e04040d5818ea8b7113c246473d900e1cf2a2cc0eb2775056e035815a9eb73d6c0d681ab1e2d3d6e7ad81af2021515e14b80ed06d60b2a1f4c06f07d15156379876aa8a719f4268476d8f961db2394c72910221daa396c1d10e591e863b787a081030134040545190421bfaa27c08d01ce09c402080a2848701b40178242a89b03fc0b0814ea89703c416c43c380620f0aa24c09703b6510a9aec06d26b9511e10382b7270d4b3e04c92cea5b7014496d46e380d2013c04240c18dc60302a22c0f908d6037aa21c0f9288311b406f538fa71e029a5a6cb3b068a2d32040c16b010150fe15682d8a87b0dac0f7543b81224efaa1cc7850d8d50de3808786a86b01b4200858f07cd504e1c19412a7274e4c060543385364da2a18c0f9285950be3c3879b90461e6aa16c099054e037a21ec09b08791b7603080c10dba2084363807b000a4daa9cac0c1272a054221fc09b087d50ae03682a901bd50a606580dd05a9509e17b872ca84b0bdc9df424980da0922a11c037014d508606582d88e6b1b2c39a541f81d61174a08541d81d6118c2ba94108dc31b84060541b8572182a370c6e10d9601ea373c6e70181506613282d4a82f01840b28150a82b031c06c82d4a8271734219541187e21ad603086b484d7)) (q (ReplayFast.packedGroup 6 0x22aa43ec87d00520c0400c81372bbe026404b88771386259417282ef0e961d5c5168665029257cc17e487d912223640148301003204dc067802b270e577caf6887c92df3f4478081ad1fa521f643e82e50132025c4b782ef0e9657c4af9814905ee291c0c58fecabe73f641888fd092df025c4b78969031605247e855f185ca1d5c9de83170316291caf7c665265921f6172809710c621f4177818b0e963f447f693bd05ee0c5aaf6c09b012e13ac24a82e52bce2332af5c7530f5e12b2af4c6650292049c25e93230959579e25695e585de578e3aa87b0abc302540148019012e04f40e050e7803200ac1134f23a1ce0bdc7e8906d03623c8aaefc0cd00520572a41c57f0c8d439e04a809721ce3fb40d88f369b93202c35f861886371a3404c809706363724a4155dd8fde1d92402c805101543a640587e10ab53fbe04a8099012e3ce487481b11fdd267e5308349133d576e06780c305b1541e22e9506abb30064015822caabb16ecaae5527aa4e1742aeac18b14b5570e34687f4ab77175c2f18942a64f1a34add4f55812a025c79ecf551e79402e32c95d49eab570c80581af1ea943b699388389e7b3cf48764ff38eaa3fcaaebc095012e43ac79d81b11fe1575617e932f0d86207a4d5c5dd1355574e2488454aba30b7c99855cf8052006409f55cd806e01e49f788108d831b0425655cb825a255a7a2c1b103563d12ae4c0cf01860b52a99d5330efd571eaa584aaab8b1f743fa862d0ab93fce40f866e9e7b3fcc0d88f3cab8706ac0d68f10ab8306bc7af55bf80ae02c2607cc1f181e0e945fe55bd8c4e18cc25d55bb8bba093c3ae93bd0629085610a82170c8d56e604882930dc956de1038244ab6b554c19c80aea85f11741c183df285e10caad9c06503ee1ab2a63c38b298d56c623083830af20f7aad7c57907b956b60829394ab57024c22f87d6ab530a840ea8788ab4f039c0768df6ab4b0764ad1c32b033d568632d8698ab3f11e41f3559d88d61232acdc2a704fa082412d55658bbe5592419c8331025289695c91f50af24a82505d59b14160e9c512559b87560e8c50a55998c924f7c9605597858a4b4aacac6bf1035564e1818682ab23135c2164f7385260a547b9558f8e0a1b64052558d839a04140c7558b85560d72ac4c7d5104d561e04c82b101bd561607f81051e05560e35886c8a72b018c9ca47358e6a4fa2ac0c2692aff07fc9f4557d80ba158c116557b83f209b49f455798d46182aabbc29303f2099c12b557588ca15c41ed557383ae55c6088815c8fe711c43f95399838e4e640a952f983b20cac158835c902f0cac97c42db8a4a1f443e987a9102e12c425683ed0c5219ba169c2db01920b4aab7d3210ee9483612785ef241955b6299853509861232ab5cbb50b662ebaab4d2c70d2d559e2628684aacb14ec2ae5561892e5582ab1c7d51079558634d84ad0f5620e2aafc4c50a650506085819e8277050400d813aaabb0ed42b2555b88f61832aacc0f3091d555e18086828fe70e4c1f147df8e2606da1e2c7df0fe50eee1dd801f0789555640586bf0c41554e07980b0aaa3015c226838d0779553e33f863b0acd553616e875505d9552e3d78826aa931ea43ee855b0c6612aaaa3c4970f5212aaa9dc5d72a7555161a18318aa870b741a282fcaa83202c3f785d4aa7f1f9c39c553d8ec64c849a3553b8bde174aa9cc7a909ee54de3e88524aa6b0664273454b8a9600d23dfc08f0126545424c87bf2a671eac25655318ca64cbaa97c815265d54b62a58549006954ae31e84e484ef0b1413b5529825a06daa93c7ef1015549619e836eaa474ef438455218d221894997551f8eba0b7c9de831a8f471e8c3e0551d85be0c6aa8dc20904b9546640b87f2aa2f4f7c99741b5811e02340f481b4aa2b126426e478d80ca1e349d4936d2a271e24005823aaa23024c23087d6aa1f006c11347ed87160fec98346398fda18e2a52c1ef294a028aa86c057015d10f621e843f071a1162a85c0590459542636a8786aa0f0e0c1f8950587b650e403d530580c612e4416930502a9540e01f806301ca53fc41495018dde1b4aa7fc1b101450d2e14b836b069553f601e80eb07e601eaa7dc29706d61b943b6834aa9f3039c2218043271d53de01e83ef07b650e403c54f5a46648b61f7922ca9e7012c05754f1855a53be2378608a9db025c289850f01be008c0d054eb814652940f854e981ea104e0288412a9cf074417b814e8233067c0d1811909c9539606e848ca9c7014c09e54e1882e02229d3c415274d537e07c82d4a9bb134c28d459588da147a2c8c031021a043c1f485910b2a191aa6dc6930a4153661cb83950c8d4dce9b9823aa9af4e8c11d54d585560dd4a6454d388d60f8aa68c4f103e1533e0b993fea99b07dca0293730471532e2038082a99303e416c54c787fa0f8aa62c1ad03dd530e03581dd01bd530601b8076a83b0164a0e87fea97f4fbc05254bda67e0db2a5dc01b27014dee377937aa8ef0134a3b54b9855a0b42a5bc2ad05a952d606e848aa96707841ae54b185560784a2152f383c24bcaa57c37d07b152b6084815ca95701741de46ff83ba01ac37f54a982ae00c498354a783e20294a52c6d50e2d528e1c783c0a8f711eca3d54a188ee0fa2979c2b925e5527e23b83e6a93b1bb436b549ba78607c2a4cc477260d) (ReplayFast.packedGroup 6 0x584ab04c98d13422654b04898eac2b01bc0369610ac2701bc03688f711de238447484970a4a1f443e987a90f6e4c4c9a683a711fa23e4b08c5470b45583e06b8667018a01bc01380170d02124492b960f0782580c47783d311c1583e0348ec300de495c92883ef11c1583600b80250459582e5079536ac13125c9a696078a4a58163d987ceac0716e447e5601a4ca57fe06b80c5092157f618095fb919e216c46488e92647125cafb9323263957de095934eabaf106c044434b83920d2aaeac29526d51abe357823aaba707dcae7c2a30475557602580ef0105525e0289496a5ff4bfc1f1554988f20f8aa34c58f2b6d4dce06580c90d46183a96fc29901ce1e22906c211270d481e19980aca40b135c0c952038122023c752832b1ca9441e0e6810502a9428e1cd8646a13f138496f4fef853608fa7c5c11502b93e160778084858f15e404985cd03fe0b1c9b54a8b83760502543c4850a6929ce23a839b087529ae40587ef0b9d1f063f787c094c3062418b4a5b80d601a40bf4a5990ae21d4096886094a3294444a812b11512946093812512c5291e47c821f119128fe03682450056037a51dc66b0d49109632a866e8847108ca348424946301340434a2d8c6a0bc2511c53d0ab52886314862b2bcd283e2ef85b5074e55224d5c54714590ede2f685410b9d0ec61d883b700690f0e00d83c293330d141b7496f8c9e57524afce8523920fbc8e5494ba37e47342e691d6927f16bc48048c1866a028245ec6690d0122e69b9807a90bf42948e082f7242d14a62778528892b1924a8b40a18142236218dc7a70f6612f2050c8772bbe234c050833706361254499885f0d0622e44a1485f912602540148019012e131409c892d10be049c0a4896e9173034406780cd0cd2199c49f860f06ce252c2fb83492499125643b83372bbe033c0668099092a22bc45c824f117a1a0c333836711820d2490148bd8132131442c8149213d125643b833701a2033404b849509a6062c45e86830cce148488c895f049e294427f8a8692bf026404b9106917b00a400c84c50272575a443c09b012a115224ac877066e577c45e895f049e026c04b8a5b14a213a42758a3b09de125431e95e90d061314443495f819e033401480190132480c1b386670d06131409c8f4e917b0cf450f83372b9d114e093934e86370284469899901a2033c0668099128e0c6c52e8fd106ce2a2c30589ab15050c6e4a385e3066e22f4172818b06362a0a050c9990142251c46982e50d1a21dc51f864d08a6283c2f1880b0fde2a0c127895f264e2a2c19e8a2114fa19ac35385eb0ba214e429e8a7301a2030c511955d092128b62dd8564944702645114a218cc615049684a13867a1a9a507c09b012e125424c84eb14b9257e32688a785ca0d24993445381a2030c247845289db09c47c2445390ee266405089470132288c54140a1866e229c4578a31114e21dc05080d1019a025c523851b12bd028643b8095005a00642768933145a1a043418a13141e114c51080a107460ef47cf4a318136025c27784e9114e21dc19b8a51148e24cc04c8097049e22bc0c591069447093c902499f8a76192c96849278136025c27448a7866e234c43b80d1019e033404b88a70a36249c3338367144644649248349133e062c4604a239446296427b8a60944713c427f8a6a926f052485d492790ee034406688a70a36025c49b88ab1466249c518495f8316446249bc87711a6229c49b8a130d02287c06880cd0a36125c5118f8b12c2257a7c5c64d0b520344066851b0d1a13c427b8a610d4a17ac513c5e31b91288eaef80951f4a289c51191d2944f026404b90792146093c5134a23819e0334061809905ee481c924826906ce4884a5b86a4943f033c4c9c02b270d24de06880cd0a36025c49d8893126e249e0c584f12231229e34688770136025c27686810d0613a42778453114e24ec49689270c9a57dc9e348a78d021a0c22980d10186025404c8a130916229c4558a1f01423e2c1278a3a914f114c4c9868d114d284e34186810052006401584c70b7e08ac09c88631fde407a229c09b012a258420a840f08a5258606880c301360254ae9495f94261934346899314460e8cae348a78c9a552c45344ed81a2033404d80970c7a199c28f84ec914f125c9a784ab10c6131c4af812d114e0e8c451495f92c20e8c4af4ff1890214da7f6d2c70d3126ae1a4920c932717a44c949999fda192434689990cb24cbc40a85e30fe9266632489ab0fea2054997865713313fb643b892d066e224c04a80290032025c48c813f025a24768048ff1035a3c3a43bc877121a3fb446c8335123a0cdc1728659125a224c48c812d2bf30bbc3aa881f265d57de2ed8942ab9f573c791cf4f1eaa0c4479155f58fc21d42af9c2dd024a0bbaaf8c2dd05dd57b604a809703813fb67f688d8abc316cc47d47df8fbe1a42791c095012e3c8c7aa55d5841a4c7a7f7c8cd043e23ea18dc24f06353fb619b95cf11223d3c12789069fa3026c04b850f09d13d3e04c8fef1e9e06b40d790049e9f3fbc04a80991e1606ac7a74a27abaa22e24c9c5dd144d21de18095e110ed2616af1887c92a310a426c487d893212b243bc30110c621f44c2895113260b7c17787530f5e4d3c4cc48639fa23fb4431812d10ed3fb6093812512c93f4642c88990256))) (q (q (ReplayFast.packedGroup 6 0x1e249d483df00220e1c1c293bf05f20bd4b30c66f0d72204ab1cc0691c4a01ac0bf96392cb714bc71042db87d6035c06280690a460b6cb2d84911c411e2e3c593a926061e240048150acb7148cb2d565f866e04dab2ec3ed1db9596eb2d810705b60fac06b80c500d212442688ef0acb70b6c1f580d7018a01a4b2d84911d85596e0bc82db00d2035c06283eb09223bc2b2cc5470acd22ee45d81e91405595e2e385c52cab151c2b5565387a208eab28c08f26a5584e19b830c85b70b6c2d49613092619d2b27c79b0e4d08960fb8295007603a40b2881900ee0bd436386c905de4e0c38f8225047614ec2ad564b8542509ab09c1071211542e03590d902ca460a2d2c5632a150b6e16d964b07d6035c062806f0b4a584c248929aac27041cb0945a587e20b6cb2583eb020e035c062961309224ac22d0c5a50c76168216dc3eb01ae031403782db0922415216dc10705b549b692c83f124d9593685c816522c9592e1f580d7018a58e4b24c49124c5591e92b964587de4942a22c027002e511216dc90905b623a2b21c1bf015959060118017037604fab06c5632c1958fe01b80a52c7b505c36b549183625242878d63d21e206bc7ac563d836206ac7a0563b80de01ac8438163201d4e6617b82a1273158e61f59633820e1322b09c17909a158261c1842cab5b0734ad6560381a6008c0d083330a61580624c84ab0f4e1eec9de84db03564e940f78341062957ee06a80d306e60d92ab4c8150e9a0bb2a7bc2f72721384e7238e151be206b47094e47a9ee37dc0d78e46a9ef06c40d58df4a93b087c2f3855ea9230294a4e8132a773008c00b815f027a21fa95bc013000a5412959c6670d014abe1d787810d914a9e24b934ca507008c00b84c7027947e61e9903a9bb3071c3eb487f80d601a48fc4809a80a1b1c11b87d68a570b74a4843d786fa53da083d2a702be0f5c43f852b0cfe16a494192af0b7e16f408388f7119e232447e88f905ba2024523d5652bea0bb2404c8cf11f20354069806f00d6291c461880921a60bdc93d8dd786620d72404c5df0af2087630c93b91011041e00b8025045a031406a82d907d601bc036806b00d2017c7488dd923da42748f38dd7231e4714205803b01d6477c03c8845119e232447e88f906fa154c2ac86c70cc60b7410e86ad020e4b42957c87f0cfe035c06980c500de01b40358069004e005c2488ef121b247b494d88cf11c20bdc1f7927f251a513495985792c060f02953d28306064a9a949c06d00d601a4748909d02ca452243fc0d701a621fa941d2a7060257ec47743d7a54e14ac03590df07ae0c04b0d43d78a5601bc94f806d23e601ac86f92af11de3be406a80d300be2114467814d02960bdc95b928306ca199c33f96250b7a102c91d88fd25260a54075823507ae0f5401e937ca56f14ac95b4ef980d23be295dc2f529214a9e29592a724d54ade06b80c509224aba953c0d701a61a0c43fc6670a3d14ae06b80d30a56147c43f51f99daa47e470d806b00d24a960b08e34a3f301ac76a91e980d2398276aced502ca059c7ee4ed5a012058c8404a63847e1bd40aa4a499c7e058471049378046005c09e487f926e21fc0af806b2bfe586c86d49fd82ca459a4ddc16302ca405a4d0c06b00d2390c17b8ed4926f21fc069852b01ae147c4dd806b13fa268450889a5126e293a4d0c52b01a6035c28f89bb13fa19ec43f80d30a56035c28f89bb11de23a44d09323119127f606b80d500de01b42b7860d13cb27948fb91e90ae247e24f2c9e5254a15cc95349e58aea15e495d49bb8cfa1054932487f8a56035c06a80d310fe26ec2b789e5082a131c306851f111617c495b49e590fe14ac06980d70a3e19f4b0049bb90fe19f429580d701a603144dd88850b7a124428f9264937721fc33e852b01ae034c263851f2c0121fe43f84c7137619ecb0949a180de01b44d089951362269432e85a50a4a17acab487ce9377131c2958a11137658244d249bb8a56284406980d70a3e131c06a963913760d9492489fd13ca198c1e98a4893cb286c1a289e493fb27f41a28a7e9423035c06a806f00da19a44eac60b0b4926ee069852b01ae147cb1c84c70d0219443348a11249229244dd83d314fe0d2419789d49377034c29580d70a3e49242638a1b06920cbc4dd4a4981a6035c28f806d14aa292452785250f9e4b1c34b85790ae247da508c33d1422298c1e98a552c662922531ca7f2c66298a508ca1b2c662842b1cc06f24b558ce328963690ff14ac06b80d310fe222cb1988652c72147cb1d833d2c621ff2b1dd24906920cbc433563990ca14ac44580d701aa034c4368365068a147c9245637ac621d3ab1ac5f10d2d58ce295888b10fe19ec432865f2c6658c434b563380de01b42f585a50be22212b18d3b9107958be1a287fd2c5b0db4b15c77b107d58a63a682eeac0b581498e562782ca059c7f15619a6421f4ab07d615078157f64429615110514aeb0c960f10b623bc47b88e92bfa236c0f5852b0fa21ea4afb88c8ac4b035406282d894b3294452c49bf937e254c0958866ac47578c9a35619ac1e199c03586812c321054b0d90b6ac430bdc432561f80de01ac03490b31d7e05948b0561d910a21cc1e98878ac37216c4778149119d5866b0784caac2f01ac03490b71d8605948b1560f898e583c26386670cfa) (ReplayFast.packedGroup 6 0x21e2112c22502891d0e94583f3254116961f783f12529089627785332c4a0facaff8375044a3e94231806d00d6017c8c191ed21b249fc0748165097221449cc422587d657fc13f420380de01a47734145840640b450e81450a6e0354062806b00d2008c00b8225030a0b6cb2f82d685b7008c00b8339026d089606a891e828b40b450e8537205a28743a1822507de0354069806d00d614cc0a2917324a6432c8ef922d01d205940e38295284e49d4afd837306ba1a8c190831f252e448490784650af2023c163c1ff26d505168168a1d0e86089429983f101aa034c037806d00d60514936918923ea438491e80e902ca071c14a9427250a57ec1b9835d0a1e1a8c18f92d9257248549568465058d05161018a1d0e860894036806b004a051484590ad213a169414a909505b63dcc798827111850b6e035806d213a07dc07480d300be008c00b833106722a2c09b907702be023c0e294050d8e4e0cb2987d6828b080c50e874305b60fac069806d004e005c0128145238a45642d280e902ca071c8d0803b03ee501436386c90d9a4f2c38f871b03e207cc1b48f7f04ca0cc41118a8b0aa244441df81ad089e3e627bfc1a900da47147b9833b1f320c3c0d69111064a47fc2d6c29b2af505161018a1d0e860b6c036802501d605148a492930b4a071c8c7803b00ee1b3438d81f103e60da41b591d90b5a0cc41908f73220606b47bf45ad81aa034c1ae41458e86089450e82031ebe11042248ff3089e09942d6814501263f027f9c2031186436c93b4f5f87d658fa2d6c295004a110422481451ebe3f042d2845d106a3dba0a2c29501d6017c0128037014e1b5c36593c500ee05942d2913d03ee0f440a28238844b2874112827f80de4a6a112c203143a1d0c7f980d300de01b4035925921a6479c8be80e902ca071c11292a104fe48cc14a942724f60dcca268615254509fe037802506ee09cc8da803b00de01b48f380d5018a01dc36386c927061c7c16b81f704ca09fc11192130b5a1ffe14d93ae84e70a1c3ff42258e862874035806f21a640b47f9917d02ca03a416d8225251600f403b806b00de434c8be81c702ca03a403691e701ae035406980c500be009c36386cd0e3607c40f981a906d25324919829506d649ec1b2944d0a1e53b495191272a2206b494c8fb9089610e2112c5a9143a01ac03790d304061d0c8be81c702ca03a403691e705b60354012839d0b4a0fd48da8793007607dca0287dd0e9a1b24366871f0e3607cc1b494c92466206411295f104e60882947c8c324ef0b1446d52558046005c09f522f858a280a8dbc2712c7a204286dc023002e0cdc09f4ff380de4a7a3a1ca1d0e863e960348ef08e8728740348ec507d6035c062874309193aa6198819e922b3aa4134892e8e87080c50e874312290f4614a81f704e20f427b9c0c5002e590a1e8d38f014e0f4436b8dd7a78a08ea4a0c35d1d99245648a83eb00de01a47738e6d1dbe0fb477d806901aa034cb2b891f1d6e250446d82c506d6230c6eb8ed29283008c00b8337060204da48fc37729911d0e1018743122b008c00b80250ffe0ce409f4743840628742208449089e1d0c06a80c5122a0b6448f49158406008c00b8915066604fa48ac44f1282080c0118017027e0ce448a48478cce19fa3a1c32f108e1d0c01283350ffd211e03483771d6d1d0e1b48335128201a4ad380d5004a096c4238f731f4a39f40208743014d3e960368069052a0a4c7404f7380d2569c037806d00d6017c7028df71c0e37cc7b981c708ba4d9a4a0c0d500d20094132825b1f4a37e41338dfc92533fccaf8491f80d23ada48ac929123e24544a0864d0d1a4d1c2eb820c9f4b09a41388e72943b40b410180691f4a2874297905d1d8d28d606a80c505a928767d2806921b6080a505ca0b143a0e9451a50dba0ba3b0a835d5bd0af53e9681682031f4a0fbc1ce806f21b614bc83550db80de008c00b90592c8d3e96816820305b60fac037806d00d6017c8278fa50a5e436c07491b702f24944b209257216e445c8e783f1011e04149339445235200ec0fb94050d8e1bbc35683cb104146de49b8202a1b741748b14fa59f4a24dc0bc9166a0d7417492d4fa580de008c00b8fa524b641660bc813c9f4b413c1f583f11f4a4162834d27729aa48ba7d2cfa524aa41760bc89369f4b03a40138017077a1104227893702f2590488c8e251f494166074806b0046005c947926521b64ad40bc81c7288a04e48db81a929365012827c023002e057c09e502f87d61322816c2db11ed409631582ee9fff0bdc93c4203840601bc7ff9054a04320543d484b0a02f009c00b83bc9fff01bc1019059137614bc82b49bb87d657fa101c3eb01ae031410183f1137641a4831947920d526ee16d88f707d6080c1f782db018a01b40358027002e26ec7ff8fe3205a413480980e9038e589ca2283c12042154401d81f7280a1b24366871f0e36088c0f881f304ca06a41b480ad06763c640d6826d1ff60c948174fff80d601a42978fe5202a05fc7f3c16510b526ee03590611fce413c80b89bb01d258fc22084492c7241747ff845d0706580c269842d0f3a51143659405204958fe06b80c5091958e60748441089e3c74712c1ad2c7d080e0348e2507d658e4101810709a2388a101c0692cb6388a100c20304021ae21c2c5790546)) (q (ReplayFast.packedGroup 6 0x314037806d00d6008c00b81a9036206ac8f290d11f6e44940e380ad033e09941878e1d19a20a048d99211280a07dc14d87349c3b008c069819f061e01ac03790d100da47949188e1d28b2509c363927927965694abf92109c3b01bc011829505420a6c91195a523f9385e36380769c23516414a93649c1f0354069832106b9377e06980c50046005c0de8ea9015925161f580d701aa034c062806f00d625140e381c50392072c859907321824354b01837306420d8c2878490928b0fac06b80c50922054c0a2816701d200e44a294170e31282e00b947285a30354062837705a125162918153028a059c07480d501a60314037802303e207cc0d481b106d22514878819f06620c847d3836b05a23e524a2c1a9018a005c057844f089603140d48017015a06ac0b380e90072034c037806d00d6017c0118285051a0cc40cf912321f6442488f90ff20e60dfca0280ff10361b2230fc1b10c3d206e04881ff0d611b6e01f861f81ca02921fbc6ed0e0508960bf888882a701a403781531dc9080e0d894a682a7054c034806f00d638ec0a28e6702c2089410183f7098a01bc0348eeb0b6e24221fbc06900de3bac75f83f7111219ec2d885b52bf90fde03780690b6e3baa112c06900de08947734385807e0394a4842258b5201a40378ebf07ee1e5c40d867500d201bc33e806b1c7601b474589ad05ee3b34a6a8eb101aa034c1b9835d245e0cc44a2415387d6035c062849100d201bc772414587d6035c062814509220e140348ec302a60e1411282da8a1701a473542db80de01a47728273acba3bd2112c2db044a05e40a283eb28a505161c28225028a09cc034905d1c2909ce0a2838523d1051630f8523070a054c0a283eb00de01a40e582731c363afc75e846306fa3b0c28586db1c0206fc92a46db8db6035c062806900be008c04680e500861b9c150829b091a3aec74d8441014a06a40d695a51c95142e034806f1d7e01ac71a84b908c6035c06a878f0ede0f7c285856f0af21a4c3068ec884e70e14112806f00d209cc82e8e1e84e705141128153070a09ca497c06b00d238fa48ac3eb14150b6e0348e2084e701ac03482db04e63844722817924aa19f4b0942db80d20fb482e8e1c84e712e406a8069004a24bc6ef8e171c4e383c0bc925504e60b6c1998eb904b6245270bc017004a19f411383350609377e00b8025051a089a497c4b907d6377c0348e271cfe15b40bc82db125e259c10f8a4c8c3f0e14112806d00d23a1482e8e16870b0894037806d070a187c8e5905d2055187e30f803d070a08940a2806f1fbe148c7f181cb1fce40ec92a806b00de42cc07481a91bc13f9e074852300de01ac82e8fe11fce40a46f081a9204140a61bb837320663f54823502180de031400b80ad1e2a01ac7f0816520a603a419d8de1284e06b482383211fed3f9e037806b1fc2059482980e901aa034c19a8331284e0d748234fe380de403c82e91609fbf26ec1c2822500de495c82e90549fab0bdc40c4de182ca526c03b4ddf8cfa595a50ec271014d187e0378153070a493c112904b02f201ac8638fe722dd0f462a38564870b0e141f7815300d60f447ef816520190f46827838587e20fbc0a28153044a0fac06b80c500de0f447ea9647092201b48e48de11bbe12e40e9846300be21e48af84c501d2214450e8a53070a19d4aca861e9fab0514112815307de0fc41e8806d1faa05e48149077143a40c27eac145044a054c1f783f107a224de25c887887a301ac011801721623f7c867867d02f2222433a88150e9a04dc43093470666219a0a9c3eb004e005c1de8153044a008c00b905907a1230e03580690396074c71543d182a6051449b88c30882118c06a806b1fc6113c7808fd303960f4448f8fda87a301ac0348e1101c600dc1f88fe900da3f5c02f8017004a0a541e8938f20423f5283bc3772c4940861328563045524de037893720424152829c06d00de40ac14a82a12066411c816c3752c4940860a9905d04493fce127927c9f8317c42bd4f738be20d14ad0493782a608940a283eb137641740378027002e403c49b83bc9c4b0ccc0d0493780d201bc70f806b1fc2059407481d30a4613bc06984410892113c8298f150126117c01b89371fee389408c81a9294d3896034806f1c3e03a40358fe100da40ac06a80c500be0c3c197833106420b5c823903305ee53ea49bc16501d238920a9c3eb00de009c00b8153077a1104227893720763dcc7d04f7f8eaa0bca7b9c06900de3afc071961f22c259047129114926f054c1f58027002e0ef42248069028a13bc03589371c3638d476084b92c82392c27484d7148924de7b983f102a60fac0138017077a1124112814509de01acaff89370972590485a906f09d2135c4794937873a24dc2628a2914a6408433a4f7380d205140358fdd097205f4404c87f10f1054e034814507d601b4035805f1ee6118c76190b7239e0fc40e984b924ce51148d4961722c600ec07480770d8e1e14377815310420024008880907bd3dce037925684ff07a42964225828a01a41128f731de209fc036806b23da436491b950b14393dce0a289bb1e6313bc2994a8b8cde4d441774a1d88c6017c0e984b910a2000e07582950fae4e54363800300ed230e25c88ee844b051403482251d8a01bc92c806b00d242e425c81852c9a) (q (ReplayFast.packedGroup 6 0xfc41f7814502be0a047f183eb01ae031402f81fb1eda12440e380e90072057c07f80d5004e005c291852f046607f41de844104060b4475494e71f5a53547cd42d181d2035406286f326061c6436681f3280a0da416c8f9d288a3d9a0fec1c701fe07f4379871903e207cc0d8836929923e4a119c523038e03a406a80c5002e3d640fe86f326061c6436681f103e650140d48369015a0b64146919a83fb3aa4a73906883f7071c074814d02a60fc41f781450072057c14080ff07d601b4aff852f098a07ec0fe8ea91eb247820fec52301d2031403680170de61c640f881a9015e02b422791e3051a595a0fdc2810a5e148c0e3814501fe054c03681fb1ef247840d8937b1d5107ee140852f0a46071c0a280ff02a60fac036805f004e005c1de8441089208cc1689445040636d46d98f7b1f023d9422e838309723aa452986f10df219d43cd86b10f1e205421681fd03f620b426a865510190b4607f8f8323ee187ca808ea8846702340498f7a829b054c0a2803905023f8c0af814d1bb203a411982d100ee0fbc03691dd01fe0fac06b80d30d8e1bbc3be8ea91042405c8f783cb079e1104226851b23d6134c21642d181d20fbc02f8f6d05a23784668907724553786a028de099a3017c7b683eb007203fc36386ef1042405c1e5844d20ee48d48cf80932b650b4602f8f6d07e2334491c828905a13db60e380e901fe516414a86c70d961bbc9c1882107a60f3ca894cd1838e03a41f780ff00be583483b922b28b20a5436386cb108a1e2437783cf104108ce1f783f1046633447d8960d1f8d33461f883ef00da33448f8960d23b9334610c80e900720fac6688076846703a41f8803901fe01b402f8f6d046647c405d91b89edb03a406b80d300da3df47b694050d8e1bbc9c18ea91042539c7e283d31f56147cae986a31f91378683b919e99a306c404681c701d200e407f805f0d8e1b243668cd10dde1bac38d8295054220a409892bb03dd02ee04680ba9bb30fac1f783f1007203fc036805f22e2451c8c28dd91eba0234071960d227602ee0fb80bb280a0f2cac14dd99bb2583489d4dd980da451c01c805f03ee405c22690772302455c04983832b06516205dc1f7011a038ca0286c70dde4e0cad98151079a02ec11d42338cfa40ba0a6c52307d60fbc1f8815f04660534b128dd8911b23a4446812d1191376601c80c500da009c00b9157247248ac8e180e9038e0f04a228551233e50140fb8de10d9206a40d8871f1f2e4fc4111414d82be0da401c88cf11d223bc464814d025a4f4483b91568467148c01c815f01fe01b402f80eb00ee376436386cd06d21c6c467884511de05341e583cf03e61ab43eb8233228d3766075852307e200e40af80ff00da01dc36386ef1bb247c48c294e7038e378494081ab1c1e44aa6ecc0eb02be00e403b86c707de01b402f8fe72c1a211447791dd22e20f3c14a8dd89fcf03ac01c80770d8e4e0c37780ff00da3f9c1f791dd22e246b414a90289fcf03fc075803900ee1b1c37786c90daa4e0c29183eb00da009c00b83bd078211042b08fe7228e071c6f0861f03563df46ef91009fcf0a54a7385351fce45ac8d59029904207dc1e9823a9fcf0354069802700460d941ae850f0d420c7425386468503051408e8a5b050205140b1885a9e8f06c40d58f469f4b04b45144281828a054c08e806b00d23f9c0bf8281079e21e2140cfe700d2051408e806b02fe2104736806d1d223f8c0a983eb05020bdc7698fa5038e01b40348e9101fe035c062805f29aa3adc14a80ed01824e5438d84b91df2124406a80d3018a01a429181f303e20da40d481ab06ca53b472b42819082071c034806d1d2203fc1f580d5018a017c41486f120524e4407280ed1de2382c75b8f591dbe0df4023881b1d4e0a0416a502980da01a4748829505423adc8168ed2a0430dc47ffc52d0faa1de27f3c069028a05847364fe3828a047443f8069028a01ac08e817d10b53f7e01f808d01fe071c30f80e50dae1b4c37986b30fae08cc0a74f5981ae0314a2d47238e46088a775c0d5018a3af6a64833505a93ae6224848c9d53074c73fc4b902a1387e013801708920ef270ec2710145373e1f584ce9b9b0b141b8484fa5120fcc94e4735850e282a0a9c06f0e6a45840a9907722a9054e0a2806f00d61cd484380ff00da451408e81532c76034c0119459052a1b1c9e586ef29ce45a442781a91b9a3d6487895a5033e453418795809b9b05140a9873500de458442781a900d6421c07f811d2c7601b48a294590d8e1bbca7386cf0e921b2438f9383052a03ac01c83eb018a005c05680af04ca0b2c1b7877b1b9a45fc1f9917b089e45ba6e6c06d00de4514b1d8dcd1b9e01a40358e1d22720a0c42d914d02fe521c9d74e1d84ca07dc11189458bbe1a42427c06f00d6421c07f811d2c7601b48a294590d8e1b2437586d501d600e41f5805f026645ec4a2916f07460e7c052881b1eb2453402a91392b66024c427844b22f125160378027002e0ef4220844f014a3d6239ac9450e6a38740a9814502ce0fac037806d00d64794868923128b20a5494d884519a1387639a894502a60514037806d00d6495c8f290d101fe58941b483751ffe4f92668c1c701fe059c074805f0d8e1b3437787d70e3620840f8852309ea58ca39ac94502a605140b380e901a6) (ReplayFast.packedGroup 6 0x14bc25c8ee107da3bfa374c05505020fac33684ce85070a047f182830dd1206e24c84aa8dd30fac02a82811fc6054c0a2881b0dd2058c0138017078222a4b0a867b099d22a60368069114a22a42ba8e5a915328dc0958974914b01a4738484b8f521f442964845926e041a40dc14502c21ba602a82811fc6054c1f58027002e1ba433d960f2c391ba602a83eb099e0a0226ac03f04050a0e33e80551b9d05360fb95d481770ddc1864055850205147f18153017601540a6828285a34db411d428382be0fac036806900be009c00b84d505a23a3c735828308820ef2168c4d507d60e740af901708823bac16846dbab1214b2168c03f011a03fc036806900be0b4472d8e831d1a071c0d880e50c3e11741c194910dae1b4c36c86ed0de61acca28877d0fae1c6c0988ea905c210b4149960085a302741f5806900be0a0c72f8e692b4e0a5422e838305a2074c737852f2c650b4602f8283007e027404680ff00d2008c9c882d105ee1b5440d8e63014a39740d495a51c8d0a0e01f808d01fe071c07282830c3d13560af80ff07d6035c069806d00d2017c26a8f59202e381c6fb8dfb0882024c22e8383038e3bac6ff80ed052a208416884b90f363834216850b8a5e537226ac0691cd6135483b8eb489ab0fac0e380691dde1174049806d1d1e057c07f805f01da0a5441084d5272212e417b8ed12c66148c0f881f303560da47078e54829b01541f58027002e0ef47f1907702990a0e36b86d50de60b440a880bf07963f7a0a6c84500aa0fac70f80bb00d239ac02a844d08820fac70f80bb00d2053470441fb89c206820a6c1c70176057c0a280ff02a601b4034805f0362039436d86d505a23a3c14a8eb480ab02ec140814502a607ec0a680551376057c16d828301fe148c29786e906fa011c7af81c700d21104225850b016e118c1018e0c8a1701b4034805f0a163a0c7ef8dfe8a17071c07f806d00d203b41018dfb0a163832374c1c700da01a47448eaf1dc20a5407684b908c64e52141c0ff07d603140368069002e396c72f82952bfe14bc73781d308c612e49ca95a7089656d202ac153050202ec0a682db03f63f8c0af814501fe01b4034805f05061ba422e838300aa3a247328eaf1d960a540e380ed29ed015607f806d00d2017c023884b1cb6397c731829503a2539c17b93910de2569c358881b03ee397402a8e589097011c07f806d00d2017c0e3884b1d5a3a0ca7382f705421bc49c886b1103603940fb8e991bfe015473a484b838e0fb407f83eb00da01a402f80ed10963a54743867d06d60a5c26a943303e5212e07681c701fe035c062805f052a4e4441084b928f22682374c3eb00da01a402f8e691d1a3acc76781c701da0a541b584d503e6148caff428382a602ec0a682db03f6057c0a280ff01aa01b4034805f004a1ba47348e8d1db63acc0e3837d008e03b414a82d10e021b54358881b03ee3a8c73d8283102e096c729830f03565632141c265050653fc70346e99fc6054c14080bb029a07ec0a280d501a611741b986e906ba031400b8331240d1ba616d815f01fe0fac06b80c500da01a422b848b0a5e1ba47448eaf1dc20a5425c8e651043071c07693948dd3115c0698023002e009448a86e92c060c84272819f0c820ce4113856a8dd304740348e47038222a41d188a48a17074c25c80ed052a4e5216dc08f011a024406a80d300d2008c01282db1bea37f4192825b0672067a16dc08f0126031403480171bbe56d42258e5285a31bc416886de829b054c05d806903f63ad41408fe3028a1ba47048821029a0a5428580ed038e057c07f80d300d2008c16d94e705ee1bdc379876d0e320d2c0f7830f035206ac0cf8e5485b701a416d867d0a16071cb2e815f01fe0fac02f85c70b8a151c51a81ef09aa01a47688dad011e2154901884b10924e344264a35818a005c0d480ad051a15aa410c069017607ec0a98eb50a16035c06a836b104211942318ef71da255e4779482180d202ec0fd81531d6a0a047f181450a160dac0a6829501da0b6c33e81c702be03fc1f5806900be3b74768837d008e211426a86df10363a94a1a8069004606a40d595a51ca91ba60a980bb029a01a40fd8eb5052a142c07681c702be051407f805f011a00fc0d884d503e207bc291836b1dba3b441be88210fae3f7c37483a30265208603480d701a611942318ef728ba3bca26ac7190e2a1bcc3eb82d1879e05420fdc0bb05023f8c0af814507d601a4775850b05b6071c33e8a352c4a595c13283690512382401f81b101ca52920a6c06d00d23a3a05dc2811fc6057c0a9814507d60fbc0a681fb01763d64168907722a50b460368f59228603fc06b80c505a102ee0fd814d02a60fc41f781450072057c1f5806d0176452c8a18f4d2c1a405c071912f08823bac8db913e817705347f180d5123e07ec0a6828102a6051426a80bb01c603ac7a840bb87d6405c220815f01fe035c06280bb28b21b1c3778ea9104251e47b04821a8b21b2436a80391042029a05dc3f1007203fc02f8f5122b602ecb0691329043099407f94590d8e1bbca7386c90daa0fc401c805f0046009405d80a504d206a40d788212c1a43e48b68817229d208689b91312b4a439226ac1fb029a054c1f781450502057c07f83eb01ae03148a982d1a8b21b1c3778ea928f245d20fdc14d02a6))))) (q (q (q (ReplayFast.packedGroup 6 0x3eae32b95169f3700bc018826301ba10fa6bac0d901b635d21b1c2b103b20d8a3dec7bd2a6d3e5e07b80849f2700c400f813c9f0b4fdc9974673825619ca7bec65f068a1a627bcc6890a821954b304f6d8c9e57427b3c7af0fc53d9623a82b31ae9169e33585a69aeb098c019843e876f19546ba83b6884b16bc2124f61876a26aa7afc39d0ac93d660eb8111034139a699788150e9a1ea47344f518d7a57c27a6c7f50efe205499090250cdd3ca62dc85471e513d1e29d85ab0bbe43a21e8c5b907a13cceaa584ae9e5f200c30c4f2d8cfa3982795c65b2c693ca6334859c9ac317c46b04aa3825a04ac5514a93825a04ac5494f2789fe4922792c01f045935a66b4818484275474109931e906720cc9974eff87a615ea77bc12d269d3bce1d393129ddf169c2cf85bd260d212e09681e910964d3a775c3b50ad53b7699082ee99a719243268cd29da317c4ad04ecba64257c2268c57509a13ad60be88609d6712c4757d5e305e539663258e589d4b07a40d94e95882a3a52751c20f055e098a74ac3ff0b4139ee33386a89cdf042c09f4e5d8bae397272cc6890bb23962734c4ad0c6e0bba731c68d2a3d39762ef8b789cb314f4aa04da38bbe368a33ad3df0ce932c6346868919611b6e0f486da948f16ac5234e5581ca53aa729c17302b1391e346938c840703b410144d581ca1352721c65b1f8138fe04692de9c7b0194ad44e3983a64c122c8c4790b2136d63218db4943b010450e474387e259722d2c5a50e8538c60e792049c5b1194ad74e2b81f25672714c4972bd1387e01f94fe9c3b05d41814255853a0952418c45d106120be14f882e905b019c416482b806e20aa0fdc1db03f5187e01f861e876f175c1db4e118b565592707c3450ff938360f0944c9c1303ccada482980c620a2408c0e31021381e0258f849bef0abc9664df58af21aba6f9c08f012254726f0c47b0566037a51cc4770fd906de0db812d1471377e10f82788e771cec990873f0c9e0bb431886909bb30aa41244dcf805e006c1164db5865a0cc49854db3840e091a6d6c5df0ab535d6a8c932e9adf0594b254d6d81d61aba6b5d37500f135a60ad94ad030d3346133945697f711d415986088d5f4adc3574a3583fe3fba505c059027d26ee2f18c8093433d1cae090f6915316d445449758b6a16c42db8d9e926f24dc6b885ed1ae924de2f885ef1ad924be2d78c06922b03d416c48c3980a22a62db8c4c914b0eac1d38bfa908b16ac2da85b31add1e7e6b585af1ad11ba60b884172ab9181e0fb82a10471181607794f284570824115457d8a9e00d2268c65326b61a5a1b9c367065e0d921a6c5872a910c962c4824885b72be4586821f15f50a0e0ee83648503181406e860684e717c434c88390eb61fac17d86350af908ce343868d069907f602b80ac831f03d4aeb41538112021c065801f260d05162f2855a81770b7496840558af2573a013c06b004e01540a280bb00d204740bf908b02ce216a05dc06b00d23902013c02700aa054c1f580d7018a02ec1f78491125d02ee7f1802700d601a402a8153028a0fac06b80d5018a01b402f8025017638bc71581fd1c7238fc2458f59088211246f98e3d007e06c422e83830c3e1b4ca28877d085a134cb018e29020207149a9818f05360c3c1318e30817701ac08e803907e226ec05d90dd2c1a424c844962701d2501436386c90daa08cc83b90aa84674e0c035806d213607dc14a823b079a080c7978ddf20ea023c08095b2840706c470e402780aa3f8c0a98145004e08cc29780d501a601ac1018281038a07240e5907904e64312140c06b01aa034c84681cf03aa41b4841827386420dcc1ae420387e20fbc01c852f00d60fac036805f0406421483e908f211a3d6477584631e4a41fc04680e3052a1b7c3eb86d50e3e1b1c03b960d20f607dc1388e1d024a0882101c3ef0a5e0fac036806b00be03a40b382032c7e09cc86690991e56118c7758ddf214e41c414a9459011e4d92139c06b00da017c7ac84491e4e3ccc7968eeb08c6024c7088f288407059c07480390a46080c2208f5e8467009c297806b00d201540a9814507d638ac72188c304e60b6c1198df284e7118c0358069018a005c7ac95b51bbe38e4220844b1c520df471e81010356135c216879f032108ce035806900aa009c0a9852f1c86230c2318e2b028a00fc07281b100d201ac0368e2f00be3bac71982950dbe1b5470e80a31c5a099450541fd81aa01ac0348025012202340478e311be638a4142832504b5009e02a892f07d6054c02a80bb00d63f8c0a2811d01aa01b40138017004a00e41f890dd21364224b1380e9078251142a8909303ee5014364871f0446099483b90ab04ce097485040bb80d624bc1f790c880ab054c141827307de07f48b882811fc6054c13983ef07e20a0c0fe92910cfa01b48ee814502c6015402f8f6d017648aa0fec055028a09cc0b1815305020fac2688055028a09cc0b1884102a60fbc141828101fe3f8c1f580d500da017c291852f0dd203a442291e11eda08cc0fe4845828a09cc0b1815300aa24da374c06d00be45d48a181d308c612e4775800322a509ce1418055050205147f1815304e605846e780690cfa22941f68e6484e70154140815307d609cc268c84509a109ce141805505023f8c0a980690dd2222433e827310f2) (ReplayFast.packedGroup 6 0x135cb0440ef8c7a18fc08d40b181de02c2719c16702c238ca8ffc7010d9147ee2cb8646a32b12642574ed589ee4f1a730ced51cc24a9470d519185be4f4a7cccba717460e8c5d24f8d84ce0db26a4c68d0d123522276d1fb09da46427b7cf6f23fe3e6413691a09edf3dbc13382711f193dbe7b7826923294f4e1a18316a7a30cfc65352ad832e4ab28f4c0c723d14ebe02e8564a6f303649bc4209841209829c7c1d70222055a9c6c1d90a61084e1278212a6e300bca874e419c82405471181651fc9422e07f81509c834dc4720816721154dc60b081631cd94d96158826284af173412b46bd8d7a0bb2669c64f19a54d6e32f9542a6af12e4ad6535386860dba9a8c3ed1dcd4d16923926b0d2a49ba99ac63d21fd33c61a18cf0a6632f3c5f2833f17f14b7e96f940b17754c6e08a864694cf299c932531980ae504a985c1df03094c1606480cb0c1d3de63248f78a5f711b424552df868a0d245e852d1804e23828f5c65323d5000e0328002a4d30d0c3a793e7063117de67e85f719f5299e93486952489297e5338a5f09e22952731c64f1cc54b361a1834519d14b26923921f06d6459295fc2eb071d34a602d813c99eb34a41a48cf4a5771d6c41c410d821a043c32351818d02460433f52b98256405a95bc5b90cd2168a4e7c9cf09ee2712649cc931ef94ad61a18ed0a55b1294273529586862e7a654cc9b069232a221ec4a3087510d622a843d086a4bda949c0c9018e0d92913c53d0b9d430e28795349dff17b477f4fb39f6646ba824d22721863b4c8ec904900c6074c0b18002a4ab120426746978cba495434b528b8cd21304944c5bd0cfd3fc62608ff0a5031314aab46c5868a1b147684c7d893231f293fc847256649e62628302a4ef121423e80de8afb19247d5454d8a9a15f2936c65d0292383c92ad3d3097920ce3298832a2ab13bc8aa508183d60524840524f8cae1964686430b82be0c2a91ec77d0da5429e32c90a68f47578c25744db89b61d2a223c7a3088d3fb6a1187da90033fb44005237843e2e6a91ac4f1278d37363fa87731b9948be32e865f18cd324e99a906c8a570b1429547e58cba197c650473f8bae324a13cc21f293a09e439f87e48eef0b14943877706d9366634586891b31283e5078f2ea45b0acc9945223a68255bc17752118e9a1bea906d32908f639ea903c4730a351f063e085cea40b01bca3252038256454a8fbc2dd148d31e633395928bcb31e42f2455f9ece157a8fac12b2bc93ace0958eb2a3e30adc90651ef898e47b218dc497063547b62df8846a3d74cbc96486988eef1afc3bb51e981b6122a8f2c4ef20e5478e08a8158a3c3581429251dd8bd60cf499451c5858a2fa28e1c1610a4d46de1628beca357196c98c519f858a201226dc7bb09b5466ea9c9312a31f19fc18084caa313131c1808684a3070cf473d5181898e0c0a8bcc3a320f145d62f78f7c8c370b1430d5171858a37728b6c02f0066129a83ac12b20e90b0e3e68800857f0b0c15f80c0a2d72e441628beea2d3032c28f51598d121fd28abc4ef0a4945562f586a4a2a70b74898514f843215a28a6c5470ad1452627786a8a28f1c1435b514389264cba89fc01d00660ef2897d12f0eaa0bb4318862b2a2d26ee2eb89ba84e7197c139513d892e41e289dc02710e544e60348184a26f13dc991472da1724744762921f207e491c15082f702c603ac39647bda63613c43de45d18a8217b42e851338cb2195c65046758b6e2e8a174c6490ce90b9e17382e9006944c63279330a25f207ca90512b88ae44960798490a24704cc9b881f0a23f0d4c3545115871a10ea888c4f10f7a4afa884c4f70cba17bc34b4c978bae325a63dc5d718f531be2f18c6ea20758b434c50ff8b46167c87dc479260d43de7be83452c59439632c9024992f178c64b50e189ee4d5a63dc5e10bc631ea649c5e30bbe324a76ecedd0c4a18c4afc50dd80a602b286dc21f17213d4609281e51ea1367e2a08d9e945b4c8451650d5843e2e6276ec6491db9434616e95f8a19f087c5c746718c9219c276ed0250efe18ac76e50cd81da0532865c64f1af143261a292d2a18f18fc2d14c7d893631f2862c3450a55430610f8b84a16b04ac25650a38eaa428a858c3a7095542ae9c385a2a14f0b74406952ea14718ac17650a1825639a284dc1e91ea12b5e0938ad6a13312e478e5095abca12c2818d0310fc5424e27b86968337066c1ad84e70c7a1aa2846c4972bd5152e16e86630d710ee62b685670772152a843d5f505e5420e27b8524a0fb125c83dd5eb2be141e632695c6a0ef193483b8826952b04ac54a4fc99f924b0283bc7af2bed41d6af295f68dfb05243d886fd02d141ce33386a4a0e3087c836c2dd05d941a61cc90a29eff3dfc3484c798bb231e26bcd54d0d2117a623a80de8bcb17a42f385e518f517a664985e91af131e62ee85db18f1417631e84e6a0b304b4734505383d24fca823c34527e539a65108e689ea30d147a8503381e602ba818c7af0961406e26491d0a007400c80d81ad1e4140be252819d09cd40b6234843aa0531d4c3aa87af0d2218bc25750258c9e545a80bc4f726893fbeaa584b09fcf0e4c238843a87230e4441f4d899a0a0d146c44fe3860a05f27efd2fb0ab93f2616e95689f8b036c1b24fc183d22a8250cc02714313eb6324864f12f1)) (q (ReplayFast.packedGroup 6 0x23dc43d932f102a1d8417884ef0c7a139c0c4881d039607b40f4870b0d42222c19f87288d4308cc178887b0c7a13bc2738189103a072c47b81eb03da07a4385866d01aa034c404830710ae54d41ae8867067e1a82404c8f705e221ec32882330c7a13bc2738189103a072c0f681e90e160b7442695f88e1723dc31e84ef0ca24cbc40a870b0ec2210c3a6864900be265427a84f711362214a9a8981131e202434682df0e524c7c1a0951d092e048c097878903f220342a186b2911722b4a9a89c4910b26c433589a4903b194447b932f103a1f542964843836a210a43dc2f109de23dc31e894d2582205440e881f0ec21f543bd896709e225ac43d833f12a654d413f889490f72194a9a895309ce0b945304865a66e2252350c06f00d642bc25c9242893f03fc24f84bc85e3194499786a1102a1ea4178823310ca258c336806b00d21a749a748658ca21a8411982f11012213608e866d00d601a47f14809a65e20543d4934f2bf20b744c746a185e208cc328866d00d601a44b3899505ba57e434ec11d1fc512764f7834513290bc6119849d05e21a4c069866d01ae01ac034851f060e42ec4fe8ec6893b0bc4119886d10660d1443242f18cda08cc178830710120bc4328811d12ce43444ca42f18466034c33688f701ae0c1c1788a070a3e222c0f5916685e3194447b866d04664cbc40e87d510261d5c183806f0cd60bc4430886d110a219442693d30d3a1a8442b833310ce0cfca3282ffa49a15e492142f18cd61944336932f10261ecc3ab88150e9a009c183806b0046005cb0f887f023a04dc43d884d268e1a74178833313010bc616e8149263a0bc485f82ff093a223623281f7274521ee035895921022532426c64900de01b403580691bd242ec92d91d31d8e459c25b8165110a21942bb90a6869f01b403591f305ee437a119d4ed11ee08cc1a7455385ba2234afc434f8ca2450a119c8c911ee53b4119834f0aa623ba339c12d2be1154e328932f102a12e4278855303a613bc47487a9269e04b4339887a9087210c6f99535109921ee19b889a8ce7009c3b0863d0ce604740af836900d601a444688f32a6a05fc27388d52056062417b87288ce70474035806902f9154e2778651265e20543a687a90aa619cc43d88bf10ca226ca8793f0917f2964af8487b932a21e445682dd27e119ce328832f117e0b7c339887927e222b2339c4f110f6266a2a9c651265e20543b084ef0aa619cc4ca84f1133519ce2778651265e20543b0855310f621e45228673145121ee278814910f522fe4e284f11395154e335863d2a6a139c0c4950b0d560cf42a9872910ce05244c0472985be0c5a2a9ca4f132a27142d78e46869f08cc0e988c911ee53b43288a5f069e29542a989cf05be22fca7987292bf122fe16f84d30ca2057c99795f9102a03fc8458fa50ec21bc43808191100e26522a9c8f7069e297c27788c929da194431e9535115a529c16e8fa52bf10d3e11984b511ee13dca7688c90c92194431d92c5102a1d343d4834f13c21a3416f931f101a08645209313073a154c2b58a74869f53b447b92c5102a1ea427b8a5f09de232431e9535117e0d3c9a78a40869f04b4520423391ee08cca75834e8ed701ac89c434fa9da2324119834f13291ca60958a28869f295452f84ef0ca218f416e932f201620541a4874d139e54d44568fa52be108ce477866b0d26232447b94ed0c92194427c84f50466269416e92c520162054409874d0eae0bfc1a78497146d0d3e1b4834f05421ecc01384bf04021ae41c394d6869f0a8434682ed069e07dc6eb876a846723dc27884f929da1a4c27788c90c920da4328806b00d254049978813103a1d5c3d987d5097e0f4c11982dd05fe402c2bb8237214e1a346d295f9069e00e43b586cb00fa059c29642338ca24cbc40987b3097e20543d4874d0c920da44cd950f0e52194403585790aee08cc35c869f1b8d1ca6036806b1b821ae42a089a8846701ac2bb86b91b860bb411987290c0d543e31e82df130254d444d8ef7131d542e06b80d50c11540624b88e8a9ff125c25d44d18af213428a2ca53147a01ac0118017111204f4266814902563f92815c06f00d201b4745817920564514096812f29f703a40f793c3a78601e2a76d4ed121153de47b94e701ae034c28f8a3d0046005c444813d099a04ac83354ed91ee53b4083529187de4a4252fc8f714be13dc2798a44a9e7222c27b8878a9db199c47794eb89ee243a506ca0d09ee286aa73ca8909ee294aa53c99509ee26c2a52c06f00da526e8e594918972474aa43c16302c239c2a3cc68d05be1ae2a39d58300f51b06360866ea8cb0b9419f82faa56f151c037806d256d080e01f8202a8b70584a2d52278bb2489a511c5d9144528760738a1c9c5710047154e1f81ca387a6a4c6871a9102ee32780baa73301949cc539180c64e42a2ec1c929f51e2e031878aa74715e49d18054a8b7071c84554598e561b3403b80050475514e3268feea89b192cae251f5abee0b7c8fa544580b64c4409c54358cce1a9415c8e7aa8674c446945427809a020aa11c66b0c061a9aa0bc12d268d504e2628682a817016c1de53f78a2a14d29f8c1252bf14f961ab835501bd4f7e2878534a7a707a4293535180a2021a77dc0950136115a76fc097013613aa2d2c5a51dbe4d4477d52a588be) (ReplayFast.packedGroup 6 0x6ac79d4981835e43aa4bed0191e3e06b4800496b836206bc87c4963989a43545da495986923cf24a9c99301bd1d1e38d8746929b3b140b290b8814700dc05148f7820a054246ac15f02ad22fe26b8ec691773ba426b8ee2915b071c0b294fa913f537c1bc47458e8a0b2a44dc46909190fe61fc83e0912b0e0c22e83da911700dc03c4885818e036c246488388d2445218bc2e5062d21fe0ef815a840b08147198e1890f702440478f3889433c3478384a11e1521d60198031257d21b60b08f0e90cf06b402080a490cb472c17b924290c3014496d8083082214da42bc0f729c121562a385b90acd214610782af270d2136084939c909303d49da4843809a04f2238c47107260fa2419c78d07b60036006882b80264daa404c50f09cd1f4e15b82488e1704acb1446e18c9e429a282c50503221c043e346398c7215ea350ced1276e384234ec44b2ab119ee3fa93390ee613bc8c1836e8aef135c87e45598af215cc92e4545852a35b227ec5d70bc2305a27dc65f21da1ff2054c38308ba019c04981cd0dce1b7c3d087330daa10b49f4818b015101261bf80490d6d13e603086e089a3026404a828f118d12de01c8101035603a40c891ff00f1127e07b806903c25102249c099055e037a1b8c45d07060f621a7c101038a06420fdc11103f50c560e9947e8613105c07b852f25f50bf60798469089602bc00f8438840b059c0b28fda83db177c507411f8f521e4a02fc8ef029e08cc467805f1192193c16e811f020e211c27786a903da052442d41ed867a041c332806f00da01ac869909d1b8a0bf486c84b30eb257fc40685bd0aee23f208fc11f040a23dc467814900be0c1c436916503d2215c19981ec840b233c08f814900be053c03681ed06a60c24094d1d105ee491a08fc05f00d60c2485c405f919e19940a7823311ee0354069805f099a041c27784f909e21aa419e83710292124c42489630c9a125c24f835d12a60d3c34682e50eb220343b087a9269e4c4c0948127023e0e0418b8315032208148a3449f846623dc88f8959066607ac7ff886489270dc40a48233020e13bc354833d0cca0b7417e87590e9a57c4119810709de1aa45288493066626fa249c0d501a60c3c19b835c86e308cc08384ef0d52009c439928306e20cdc249449da11a4d1a249c87510c2296483e437191ee0354069806f00d621b41ae833310ae29640f4900f09723f4a1a7c6a9223e0cf44a982e505f90a2619e914883db218444481ed10cd080673d84cc83db0b7c346864f0cae4b1440a874d0f524c7c43a8219092e3eac989880d0ab20e7429c856b1105053e100814f11ee4b1448784f70925053e0a7820112ce0a241a78a5513de54c440f877b004e214447b806f00da01ac034805f02be28a47348123025e0dc427e84fb093a0dbc8f5836d03da0a649ca878927521b2c03c8e2f1c5a38ea1b8d53110264b1c7078994851308041448966869f19b42664289945239a47d283371159080647788f7040225e44be84f7020d08061448201029e08cc47b806f00da01ac327834f0cca0b740a48371020e13dc5208497025657dc7ee8db71fc23f5c3d3867d0d7214e42bb85a314fd0dc6100834f0292035c069851f11ee01aca7393fb21750d3e100815f29ee23dca5381068513413c10042258cba43b434d42018402053c47b80271212041c2638a0c840323dc44494f3020d053e14480d701a6147c47b806f00da01ac4878687044a1924329953110264b1c1b884f70d363be494f91f321be419c1a782a1096e134407f81d102c6053c100948c86e30a24035806914b6127a112c90f0512035c069851f046623dc0358069044a294c08384fb06e2127e720887886e3214406a80d3018a01b403580692aae0b641b2849d2091089647b806b00d213dc0838ef921be419c0b1822485e342b425c923285130a2452a897d023a008c00b8a41027e4d3c3d88755268e0ccc4f04289823a035c069851f11ee01b40358023002e009409f813d0352057c47784f71df2041c8f990df004e461c07482f1069e0a847ea94cd247646ec1138265051220ac7e542f189ee20ccab08a3c846708cc178867b020e3eb44bc870b10121a74083865111ee1a843358a7b143226b451e83d507d6215431d806d00d2017c1b888bb2a6e1d343d4906d2626127c3fa868d0666277224fc39d043215642b58a7086e3125c16e85270fa21f4c3ec874d0f521edc3bd906d05de4c4c25e849f06e20dbc02482f71b96396c40680eb0a891a76178867b020e25e44d682dd04661c2c328806b00d228f48a2849709761ed43a6869d05dd207624b96070975202633d810705e22a2411986a111ee19444d683452c6d1c2e178867b020e294a33dc23305e21a8447b80d501a601bc036870b14a6199c3348365294e293c52a8345004e283433d924724f6476433c8575250919ee33388f70046005c33d84c7027a21fca79470b8e160bc448445458a8a51ca385c8f70cce53aa350c8f71406041c3338a0709ee27ba178c2330d42256417884ef0ca218ec31e870b13de261c7e48219265e20543d482dd1f9257e44f4812d2626227c1ce9535136a1a342be85590ad627e2385c8f713ea13c44f746a185e223dc328863b10f64cbc40a874d0f521a8434584f1204a265483682191452206c1ce85590ad62932350c8f30ca2))) (q (q (ReplayFast.packedGroup 6 0x25404b85a90cce460447183f10b590efeaf68021823a234c46f8021019a034406180cf12a616a4466830305ba0bbc0bc874b108e4b1c3ab89131efa4c542f585730b422402129c0cd019e1f2404c80970b524acc1b286810c7e21dc19680cd01a21484067836511be234c48988d911ea23c419f8f2684a325841da8efa8117022cae4825106622302128d5db01170efc2d4808b04a609422d6d0f1131d094e06780cd01860064042938104a60d948f7890c84a7462448642518116094419880190056089c05488c684a3033c06688c106b902a604a8099013f22ec04f8df904ce37fa04fc26904da39d2045c3bf013602540458099012e16a43e485ad0c16214c4d78a83140a183c3fd95df13be22d419f8e4d1d3a380c7678ead1c6e0944127825301ce11741c181cd020a02a4060937d08521c1404f81908ff7033c45989588c1f0efc5418689140a26bc06780990056025c2d48a7d048a1fec30789df065a0cc44bd8643128e159c2ee82191af1183e45a833f0aea3a1a305c3bf0b5a1f2406880cf0b52182c49389ff0c1e18249944927819e00ac2a386692155182e1df80cf005616a43058667124e151c8554927a652034406786088ff736ac2ba8da68c170efc2d6860b124e183e06780d10c1e00ac12287fb14f5249e06780d10c1e2a044d38a790bde0d1476b460b81a2033c3058f28916b026404b8ea1151239423fdc5750ff522ce9ae96588b5b030c00c85a9121a16b42d48a5d14da29d4489834311a6577c06880cf019a008406180950032025c04289532702131c493867f0d0a29c4567866928ee070479188b5115e22cc27f91da94eb16a446c8a5d86622972536c7c911bd29760618019005602149c084c7044e553a3e4c32f11810efe3e483be93af033c06689d68f931f2448649d781420d724acc5a10132025c1968db5218d22d604a8097038222d454089d712b2269a3e4c0c3003216a42d687c8943f025404c8f0b1e0e099c78649d59e0e155c78947c9819e033406180950032026401580970b5202149c084c723120d9416c89d50c7e1f241969477038208b453a8f4f112127562d480c3003202149c08941898e19fa493c67f10ef026c04b863d09d51f262d486848b5b211c959817b27010efe43b85ad077e1f243fd48fb86924e823fdc0cf01a21834067802b048a026c746809911f63a5c2b88a78877f033c01582450136026434983bf0f923a0474688fb1d2e11741c18571053e17fc53687fb275216d41ed43bf877e1f262ba8900877f00a406680cf005609141df815d1c5d0efe067802b048a026c746845d012a37ec04b8e4901323a04349806701a203340458105039a0efc74986a31d0e0a741888e910f92146c26981930e0a03040738e8329e23a3a3e4c52f1d1d0efe04b8e49039a026c746838308ba00b400c84b909ae14343e487c727521e6c1ec842d07d60fb422083bf1d1123ee74085cd1d2d22fe0d681f090ef21dc48685a90cd203440678a1f13a9228e06880cd0a3d21de2d68877121a16a495989411cf64ca42d492b3108e19ac06180cf05b20064015822d01a203340108095005a025c2d48953060646042d18179098a0f049738db503821d0c53a8f4f114521de2d4887725662a0c04d80991d363b0445f85cd1d9122fe43b809b1d82025c72585a925661a8c49388bf14b921de2d6890d11f60d4c43b482d905a50dc71848fb8b52211c33588fa94eb241c268824f11b123ee06880c3005a00642d48303230213144b083bf09221d0c47148bb9bfa39cc1388e988b5b23ec2d680971ca2026475080cf018622ec53f8a750d463b3418889df065e0cc450282d7128e0b147584a7f917629fc76f8acf81a203342904a8986223b3253fc0cf019a191453a8a7f06e71a8c1b94a7f812e394404c8ea11d9a0cb453f48bb812e394404d88ba94ff0c444ef4a7581323a8404d8ee31dda173454145ad8b5219a4340856f0b5a250619788768b5b033c01593871d16006453a80991d4216b49d887fe8b5b026475081ff012e394404a8e05019e033413685ad04aa0c3c4a048fb920216ac47d48bb89d222ec52e4a7b9dda15cc7454a75845a39e2538c0d1019e211c3054a61806600c41754a5f82f6525a52dc6890bae1252408d3ef102129665678adb025a2a4252ac12d15f9294602e94950781293e86d8c4285db18d41764a4da8720dc244dc44b01e6226a522d36f0ab529060fb8a3d852a08ea51bd43900f928a6227950c943304b45854a13a3aa42f417b924a941f17b430c4a0d8d1214f405d44df867e1a3496943998732137c21f4a078bd6284a501c68b0efd27f62d88efe8e8b1d14a0249ef81fe071c89140b1809602c24c3c4990a7a0eac0a284291fd9260624b932492a3126c4a843a193de26044c3400784e2004c00387270daa1c7c50e82230bbe14fc1d090e893f355dc2f687fe821f042c08784e693eb16ac2f891aa93df06c44c349e9836206ac79b49e1a48615d48e349dd9ac634bc1a48cfa939f11946fa49cb807a0dfc22192af01c601ea4e2c2810c1211ec35449bf8566098a4dac46b07cd1d7e93e833f0ebd26c69f286a8933358ac4cc49a9935206bc0d58f5693533cfc0d890ee931f263c78a49a5ab96270a4cdd493003e02124cacf1b1ffa06b480a49939fea06b4806498fa01e06b47fb49879ea6) (ReplayFast.packedGroup 6 0x78e0a1818903c6023c3c580db1be2503c01982071e0e0fa42cd8835042211841cc8f168f17036414f8f0b041e4e1a042c1e11e0a224c78e4025804a256478a4025803a02141f59381041e3c2c790829f056a00bc2b78465004a0f743c589d51e011e2e0af8f05056a050c0e3878b01da3c3478c841729920dd40c04025805e275478080250972078478e40259e0212e478e802b004a255e06f846d1e3110ee1078f0b040e3c1c015802513ba166421d89571e292776019802b004a226478a84b91e3a3c6c97981e1134a259407d49db8526269478649d583ba05724e8c8511e1527260af89c3a70e00bc0ac49778c2a3c3248cc3eb07e60f8c1c58f12847f15bc78c82af1e160aa478682b71e42018c14880dd019256e44b887cb275208fc2ff86150b9a3c7c78b858f1e2a0f741ef83eb06fa2464246423f81ba036434986951e3a003e4bb851e8017074403182f700121e249df93c5001e08fa004c0090016298a4dcc23f0dea441a4d7c28f04ce2e1a4c5c99903e510ee21d898b1be110ee0fc82190b323c542c48f1f0ade0384065803b07e201eca8386c91e2e269438f8f0d04ce088c4ea838d1e32112421d49ab82264c6a4d3c1f9053608ea4d2c0f91e312686a3d8f209333057c0b281571e01257625c895c932b0ffc78d498fa6be3c1a4c5c0f71e310046008801302a21bd411d497b80d203d406f49778a5e3c6a4b9c1c9052e1f5a4b8c091053a1e224b4c29505363c34a188f0a92cb11bc351852f0a3d25861c992d69203074c0e7890092bb05747804959803a00cc78d8407260e032c0424957a5e6426224fc463093e3c724a9c4190111251e1be8f12928707247824941a6ba3c1a49fc17125b524ee9708f14858f024416349339e164be4781492d838e0714480c9011e01249e39289258c2a3c7a48ecf1b02f63c3a441c4491105127e22e8f171e32026c24f491988923c4a36ec5730dba22e6000800b1171244e9708f16921b056c78781731e352406ab98f0291eb15e41be846507bd1ca6a9e87288b0b1614a4143fd87fa0d32478d28d07de3bc2460c68911810e861d0891c91db0d0c5ea48e793ba351419f8d2091c7347c6af833f1a85237e46f8cf9069234b246fc345068633b246cc9dd068a0d0c67748d381d24f02466c87115d9231e46388cd163a04ac58b48cd824a049c62d48c7958e2a3c0968ac28153126c05448c18d161a3469f48bba0b6110c78c48b586fa55d2459c0e32b9922be02d813e8dbb0a8c36e48ab839a4c0c382871b02a253440c8489d954e2ac40968a8c913311e41f4489388ce20d2448c44b1fcd0f6600883d8910319fc93c868090ef2a7c5b0812b166921c65518ad7167121ae435887103d6079c580487197de0794585486b956e2ab40f48a8c90b305ec42b4117822e067a429c0f7284d1f2669d8d15067e353a3e0cba121822fc23d2c3370275136607a817b01110b5e028808484a703d404440d1803a00cc1e0402180425784010825301a21a2c32484d91ec226ac1ce88e7120e10a42ed87a484a7094c47140d1813600a400c809701a2047409f88f509d60ccc19c86412b760b5c01086490b521f243e085b3073a15944b947c99dba00823e0cfef12c90b5e346868913b5094e2db802081a323d44838021012a025c0e087c111220b5c7a7864901a21a242eb85cd04a623343bf932110a623b43e488d890a727b409695f113151f2609687c906a6506c8014253812a025c0e087c11122175c344885304a62332429c33111b1094e010864904a63eac4994253804219243fd833d0f92269412947c98136026404b832d0c8a13aa3e0c095012e0704448868d119a0b7c48388ed0bae1726096913089b324fc01043139342265216bc09b012a025c7ad82d721e606c47a142d78136025404b8f5b1ff1094e89882df11b108be4cc8e0e815310a42ed87c109b10086486802101a200b405483e8819f0fcc82640a981a200b401093070f9219a42d489410152214c04a8097003200a409e81c110c6026c42c80cf05ae094c16f85c913a208bc4ed40cf90b20064014813d012a025c0e0886310e2033c43582df12e222640f48f4f06263faa435c9571392270c83b886a90e3025404b81c10d1a36e46d88dbb035a227242cc95d13e621c44f691f513710b5e04a8097003200a409e81c110c6094c17787530e9a1c443b985c905ae22044e88a3323ea292a2e4c859115e22ac8fa889c85af026c0f48f4f1d4a40441b785c90622276a129c095012e070404d8971113225dc117c1e91e9e172480840cf812a025c00c8029027a0704431913112d22594066d34f0c9a552a054c85301520334198809b012a00a400c80971232249449d8333128604fc449892d03d204b47a790110b9a400a066c0a910a602540148019012e16a453884c7027a07041988919124a24ec499892d1096224a054c2650042033c06185a906660b5c13280d1019a00b4014801900564bd426384070fda04fc0ab8863135608bc0548a1f04a609b4134901c90a70084068802d121a4c1c94583e8909f18fc321859c8ff7178cacb460f849e1d7a305d15d02ca42ba1dfc163206d022e2d483f1109d008604580211219094e04c8f4f200a3f640b2885880431f2406780cd04a6237c46983bf11220084305836512260d147aa460b8f92094c01083bf1122)) (q (ReplayFast.packedGroup 6 0xbdc419882f1e3a3c6c39387011e32142c0c94013932a3c540778f090af2243478080fd004600a4012801301c20f6c53680df1e323c3417b846d08d23c447878f1d1e2e0dd4a38882c8027265478a846501de3c242bc890d1e0207340478063128e1b94373936d0f1e29c453a8f0d124e01546f88013000a0f7c0a4938a94eb243478080ef1e1229c478782f71e220dd4a648f1894e3265478a8465121a3c040e68947011e03bc7848579272529b64ca8f15121a3c0407e80230052009407080df1e3211b42348f1d1c723c5a077c0ef14c700bc123411b88da14bc28d40ef805e4e242b78f1101de3c7c2c4811a8b3b2434780808f00c616723e5c90d1e02023c03183110b3b5174782411b932a3c547908465121a3c040e6808f00c6251c07e8031005e00944ff8f0d07b64e1c42886df0dca037478587010f960c440c984d3087e3c5c2e68e310bfe536c78e40ef921a26540c485a901de0adc12140ef81de213c2ce86410235297615582b11e1a3c2c1ed82c694973c44ac38f0a94672434780802300520094a5880f91e2250ac17b8f08932b26542358f18847301ec0028238944f071c78248b991724e4a4cac0311e32265498346f58dea28d250fc025140b208c78c49ff8552090a4f9c703278a07fc17b823893db00940ad492787b615e40a68f07124e3c62486c0251219277e0f189dd84aa37c20f1c1e31e312726a6a8f0e9387139c21f49b9804600a401280e101be25c62378f1892d3098c198825c92b30c3c1314947852200bc9c389468b27164c8fd494780463c2448fcf1905463c84012846f12d1235646a8f00880b101478d491d8802524a419c2a3097215e44dc478b92863c4213ec2a704f91b7615c80f527f910ee15693cc84af0a7c12b43999bb23c221c9d36d146900960128f18869b0fac20d84111e3e51ac789429b88c60d3478a4025804a37c40f1cf0f10b23c6a012c0251e1201940e181e31e3e0e4c78881dd03b2078436e8f051e023c0cac28f1d01d2023c1cc829b1e2a0d3478794d507c23c347898295007a4e2a1a6c46708be3c841a68f1685370e4c78881d91e06023c78280e903c23c740ee8f012b0a1b740128f090386036423184b91d52000c9ab93031e1a0a6c3668f0b280a09f4783439987d6102c2008f131e2a00f46b58ea88727078c78f80251e12070c06d80c701b20a843c58f0103ae077c7818f1d1e0a023c074839908763c3448e83930e2a20ca1c9c0251e1201940e195ab0fae3c5c23384631e423c54200834d87260d3248ec369299110ee1cc8f0501d2078c78f81c301b6031c1b5843b106707cc2918491082a3c6a21dc3990f163c0478280e903ae3c0c04781df1e3a009478482a100ca070c38a871b0fae5164231856f08763c521ccc78b1e023c1407481d71e06023c0ef8f1d004a3c2415081e31e3e01940e18daf1b62057c1cc8f1b1e1e19f44ac8f1508c61f5c3a088331e1a289ca2b483381b2247a3c5c0251e1203647828fd51e1a1d7e48f8f0e84fb09f4a6f41e383c609560748f0483c724740128f090386078c78a857507e220cc1508f110dba09549ba807e83c70094784891d03861e2c78b8093132a078c1cc8f1b1e421b74788875f1e0243ec0188e531e1d1d7e15082f7272615bcacf46dd83ba3c140b28f0083c726543c58f170dba3c7448e80db1e36078c9bb87ed1e25078e04980251e1201940e180db018e1b1c36686cb0dde5144ad5871b1c7a0a6c14a8f1103ba07640f18f051e023c0c248958509ae148c0c9875f03e5250610a8262923b02dc36e88939e3a118c4498f148dbb009478481c303be078478086dd1e21224e22f8f170f17265497046dd9ade3c1221dc45f08e23c5a207c3ff13690f6e0768f0484ab070c0ee81d903c23c04ac28e7f1e390846075940483c707740ec8f0511263c02012c02507b637c2012c02501b227240f180251e0a03a40eb8f0303ba3c4406380d900ee1b1c36793cb0e924e1c42881f5040e3c2c7838cd104aa506478641e381b200ec4a0402587b63c147808df101d205940128f21281e081c783803b00ee1b1c377840f03c60842207c1c303b210ecac28150804b37c41cc802487b7031c06c9387003a24749c0421184223c7a1cccf1b1e0a057c06c81651e020e644e18f088733036c0af86dd07323c7c0b28f011e1e19f44ac8f1501d2070c03081dd1e220a940eb8f03011e1e249d4878b099e0fac207894707b5256620284ce8f1715bc2bc93ad1e290e661cc8f1a8dbb166478d43998b32057c06c83991e1202144e18f008b3311942308f151e323c5c2cbc3ff25c10e6615181c31e0a03a436e83eb07e20fcc78a8f1307c23c62042c1651e0900962f580c701b24e1c4288249040e3c2c7838091053e0e6404280251be10e664288f0b053e024406c9387040e3c1c00e8249018e3c3c1cc938102f63c6a1cccdf103c620d478f84650b1e3c52108c0db01b2162430441e38f16078c7908df101d23c440e180db01b201849ed8f0700761f4c9c3885100ee15bc2cb85991e161b2c1088f1512e2541c2318f1707323c72449d3851e051e2e06c8f0d0e8b37c4788836b052e03a49ae8f070e8a09941338f0b041e09720f1c9771be203a40f18f0303b61e2c78e846727b63c1c41a859b90a2024478541e38f16070c6f8808f03c63c542b884652821) (q (ReplayFast.packedGroup 6 0x20c419e87990f0a16a47868dd90ade17fc1ef84ff0cba178431093170e9d02fe2988f02816f072cad540b388023c7c0108025104625da02ac4631e2a100414d4029801e224a009c0f90875003e7828df102ca003c0098f0d069a02dc05f806d1e120bdca6687351e0d003e0148025001e0ab4a214029801200ac00c802d0136008478b8f1f08ba3c542c3840125fd004e0b280b7017a0024012806d1e123f540138f1100fe383436683690e36262c2918012801f3c146f88f0d00523c240078df1001605943a2400f88b60094351800e8053059405b80bd017e00240128fd51e2238341b480130a46262ca3d871b0ade5162009c6a308b6147a005c2b705723c247ea8f10801300c44ca8f1500263c0c004845b08c611741238f1c8013004c781890d1e02251c07e8023005200940048f1d0472002c02a8f2101de11ec06f8f19289203dc7828f0d1be205944104055932a3c5411f8f090af2002478e800b00aa08e44868f01128e289c006400b847208fc78489951e2a24347808947033a02cc11e8f210af2002c78882b11e161ffc78c872f0f1e56c447a8f1725b23c4a059c0dd047208fc78480091e3a265478a890d1e0203f405983db1e323c3451982ad054e05547908f0b0dee15e41c9423d847208fc784890d1e02251c07e82b905663c4478581d105ee50ea0cec239047e3c240048f1d00263c0c4868f01128e03f42708f170126067411e8f2105723c440e89424847b06740098f0300123c742708f1709a608e411f8f09132a3c544868f01128e15e4005942f1e2217341588f0a833b037411c80091e3a243478080fd01660f6c78c8f0d14660ab415381551e423c2c378879b033908e611f8f0900123c744ca8f15004a3c6c11c83db00aa3c6478680dd0a5e28cc15682a70a363c847858579146a593c0ce4239921a3c04513830b047e3c2411c8f11132a3c540048f1d047a08fc78480131e0624347808063128e00bc163936b1e1607dc195881725f23c1cacd826506d24d9c786423d8ade15e44d04239932a3c544868f011e3608fc7848063128e03f417b823d062a3c84077878927221b2c9e2815f06e615d41e98f1f0c0e08e41a88f0686e7251c11f93931e110d469878df0862b08fc78489951e2a251c2bc93930617002478e80131e0600c40498f17048711cc121423d80123c740098f030062037411e8093048f3c5c121c4e1087d08f611f8f09121a3c0403189470f124f1411e8f2105664eec785423d932a3c544a38579047908fe782824314c6002478e82af1e160adc7908091128e0aa478683db121a3c0403182b51e22074437387a1033a1f5c38a86e50eda0374012836b047e074428d85210a461a4c0f9814906a106760098f03132a3c5426984e110623c5a02ac023005200940708956801300bc0048f0927123c440048f0913fe3c341ed890d1e02074c4ca8f15097200bc123823f270d00264868f0100120bdc1858f108013015478689951e2a06747908579062a243478081d30972251c07e8a6d00124efa185cf0500aa3c344ca8f15033a3c842bc831509de004c781890d1e02251c07e80251e1e0dd497c83651e1641cc048830b01d224546f8430b83a612e41859394862b265478a890d1e0203f415382ab1e163c4417b86f506290d364e48f10833b015478682ad01de067478240ef80263c0c018802f0122024c78580ef1e2d067602a8f0d055a26e44868f0103a6265478a84b9128e03f49ca93bf02ca21b417b8df10dba3c4202ac90d1e02074c4ca8f150972018c4a380fd00360f6c02a8df11e0a0dcc790819d272a1b9c0af878f1e360d34043419d805e0244785819d137d0dce1ed890d1e02074c4ca8f150972251c1a5c579001906760098f03132a3c544868f0101fa0c3c1958f1105ee0c54a2a834a80ab0f6c4868f0103a6265478a84b900263c0c4a38031005e00342bc8f2100aa02440498f0b1e2e0acc077c47504c6067421f4055921a3c044a381d3132a3c5425c80fd010a4e52006c78d001a0f7a009c9951e2a24347808063128e023c0e680ef1e12127c786805507b615bc0098f1d0972118c373878f10560f7a009c50d1e22127c786850b004a004c1b98f208a1b127c78680ef1e12243478082f70b39127e0098f21004600a401282ad093e269406f449f802625c4790405580263c844b889951e2a2434780802500263c84786850b093e03bc78482f71e2220b478e84b90052008c06f83db039a251c04780630f961b9c3b78031260a1a4c28684d309ae0152416c02900464dcc06f47cb921a3c040778f09093e0bdc7888f0d0a16004c79089951e2a008c014802508b6118c06f93731e39127e786850b01de3c244ca8f15121a3c042ce8f110f96127c6f888191e091f2e786859d1e220f6c0098f21121a3c040e6808f132a3c544a380fd277e12e4a3d8f1c8b3b142c1ed80ef1e1200bc41687cb0b3a2564785482f86d63c12416c90d1e02008c014802508b6037c78c80f71be23f54782450b87b6004c79080ef1e12243478081cd132a3c544a380fd0062037415c82b31e223c2c17b831113e61f2c0c9845d09a6015621f8f16802703bc784890d1e0207344ca8f15128e15e4232801300aa3c341ed8a7105ee29747884055802603744ca8f1501de3c244868f01039a03f401282a705563c2c78881ff0622) (ReplayFast.packedGroup 6 0x96048808f126500364868f01001603840f18df11e2207447828165001a592c784400d83c637c4006800f80763c1c103800b01924e1a006c90d1e023c440e881e31be2018400580e1001a0024012823d271500364868f011e22166c78482f711a1002e78c800b04723c54037807b01de3c2414a81e31be20f6c030802508d6003c006802101be0acc7858091017e1e2416386cb0ade53f428e8f12817f003c11c8f1500de11ac012800d0042037c15c878a801f090411c8f1504aa003c78b8f2104723c54235802500de0904123878b2b0e3c2c2e680ef1e1207fc005807b052a00243ff87270e661e6c12c830f091a110421884d3031a02fa123c00f1e2e024c11c8f1508d6002c037807b01de3c2414a83db004a095c16382471495095e11c8f15048209562b789b4848f002c03d80ef1e120a540f18df107b60184004802526d64e4c00282f711aa4e2a120cf2104723c5403d84011249003e11c8f1508e203bc0078e951e35003e11c893a80173c6c4868f0104723c54037807b03c637c401285991e42003c78e845f1e323c5c9cd800b1e09003e2cc8f21121a3c040f1800f1e3108e611c823f925a3c1211cc009004a057478c807b01de3c2414a81e31be20f6c78082390ade0904790800d047e118c0ea424183c637c403d80ef1e123c0478c829507b6273c232834b07d612e478d8f1d0a5e4b9a11ccf0100f603bc784829503c637c41ed806104723c842bc8465069623fc9b593930fae00140a48e1684733c0478c807b01de3c240f18df1001a15d41f888ff0a8a4c040eac00f1e3903be78c80ef00f607541f582af1e16024415a8f11056e3c8414883db03c637c430a8f1f0802102c78a8f1308ca00f44a184f883ab03bc15b8f2100f624940ea93691e2907560ea823911063c5a11cc0ef055e3c2c15b8f210b9a075415a8f1100f60f6c15e8239105e128211cc2072af907560f18df11e260fbc0ea80ef055e3c2c03d82bd1b6626bc78341d581de0adc7908465055e037403d83db03c637c42b7824103aa3c5c18a8f13007a0df41f7950483ab3c8478582bd03c637c42e68c0907de3c4cabe8f07051e099c5cb40ef80da009478c939b1e2e07540778f1483ab3c64036802508d6037c01680211e3e163c20094d281df3c64036802501de3c74236849301be3c2c010800d047103be78c807b03c637c407783f1001a3c8448082990706117404983db03c637c40308009004a1e249d481d512ba0f7a0eac29907b6078c6f880612a221b1c00480250ade56dc783823d280903be22e80931e3201b403d83db03c637c41238f1f001a3c8414c80ef0d6a13e42b7803b2b6e3c1a077c1e31be2002401281d503a63c4478080ef02ae1b1c0af807e848f01ec0f18df1004a008406f846f1e4215c414c8901268501ee03d8f1884733c842e6890680f73c34012807b1e3e091c23582551e120b34037942d1e1607fc200800d1e4208e4169826504fa1c9c3998257122509f616989a7050e3c1a12ac2a90b1e28fa123c2cd061601ec78f8f19048e3c540f18df104aa3c5c18a8f1307de3c5403d8f1f048e3c6412a8f17062a3c4c1be800d04fa3c8218ac40b1d7109560f18df104aa0c5213ec465274622340ff8f0704fa3c2a18ac09300f63c640068f2105463c5423281e31be201844e482d905a60a9c132878b1e161b942e681ff0e6d0c2e9da8f08848f091c78c42cd86ee3c3a123c0dd1d7908e611c8f090ade01ec78f8247287e3c842bc8f15059a1fcc78c8e2b0a3a115a123c2391e1215bc03d8f1f048e52dc16a8f2101ba15e478a94c7059a1fcc78c84571c550b3603d84051e3d091e03d82391e120b341238f18853717b462c42478ade3c7c012800d1e4215e478a846b1046100401683e2847315bc6ec407b80f615bc1cc807b004200942b985751e423c54156920480f73c3c03d823901aa4ff211cc1e31be201b4784806b04aa3c0400480251e22074411e964a80f708e479080210b52078c6f88025053601ec78485a10546091ca1680df1e16277415580910ffe3c449e293830d8e0c2c03f815f13da3c0478d81d105ee166445c430b83c637c41f98f131e3628e42cc8e3d1e3901ee01081e31be20094a15830b1e2a4f6c783825500f50c2e1548021143d0a6e14d839880f7078c6f883f10076116c00480252a0e01ec78b86c708e61e1478e895d07b90a6e11c8f2103c637c401282a3048e50b478589dd0ffe4e0c363829b1e2a119411f429b83c637c448c81e31be201ec01e8f131e360e2c1fd83e2848f0a8c01081e31be2009406e845b13be08fc5028f14847f0fc43574239804208e211ec9991e0908e601280131e31055614c878880ab161c304400d801a03dc6f881551e1a3c7c78782391e120a5478283db0012009411e856f0b0e3c5478d84150cfa171c02a86af07de3c4c2b18f0703ee08ec9c186c71332501202ac00900aa3c7400794cf1e0108f678f8f0f274e3c6a11cc0c9064900362378f1f004a08e40aa8f0d052a3c7c7878f0507b611bc00480251e36105433e84910b8a14bc2b785871e3a3c5402a81cb001a12e4780817302ad08e678482b70b1228fa0cec38b07f90556156875e81df4f2c01282b510a23c2c2e680ef1e2a163ca348f072aee3c34122802b140903be9e585cd01de55dc4c740ef88c21df41c185cd085e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19fc31d8568878b288c1e29226863f0c7c751498b949e2eb24bbc977035e06b48094977800206ac7ae437586ea33341d18cc491873e8c073921c915322a42d988c2915322a4605497588ce1184955497184ce3da24b5c6a506cd259604680931e850a6e2f8829a92bb1a9c290495980c6019c854495797320b145fb4953a31645fc2bc914a92a3532406e891e929b282c457856a928f031c064850f06ba1aaa4a1c34f23fe249a1dfc3bf1d7521ee0968f7e865302646f0411783b20ca408b4845818e036c248442590f621145a94085884a5464042493b8d0e432a499c1cb03a6423a496d237176d1566939855923a9249e01c80e902ce01da1d5c3ef0755249604882930f11247e07c8490875752bc01e8a36828b0eac818814487230e447684919a9ea3ada489d313023e0fd21a8c3510f9e1492486c3391625241e2f0875c887710ec1b749018bae2d2247dc5df133d07b62da81ec91ef196454548f58c923d32478c4ef27a5238e4b58f6303563d222ddc5bb2cb1237e3e8877303d64d0446ac2890a4d234e377945a91a30254147436188d60d82466c36f166e4f5a45fc5d7176521c643888cd16ca049466a48b98bde175c6e444db8316136c9a348b58cda0c12452cc99167604b46734893969604b4685488d80ba518243dc84516991d1e07682cb0e8e07ca422c84510f62d6a445d311115d21ee1a48b3c90ef038ca60486d81ee254a433d62310f9214e9e88cb2909b07a4346833f27e521161a1833f169520ce80c9487211d20c6326864f196920be0968f6c905b19343278ba69057175c6bb4817a7b22eca150cecb0e190a76150829d237d181e3038d5b16ee079457a480d94e613923ffc1ab26a51f7e46f88e28f9718fc32289408f3f044c4ea469b86921a6a3ccc3490ff91b160e286c48c37178c30d43e3838a0f8a3c6c1e112c91e2e32e90928edb177c4fa475f81ca219a372c6410dc91d2622e9608824303e4090402582ee00923a2c0f929711cde071888a82d705ac426469d88d21a721a7c1ab069d08e620b82388e6b023443d41a783ae069a399c0f314511cbe34390468def193c89746f58c9a40a2373c6691ddd1b96251933484f3179c13c46dd8bce377a0cdc51703350f8697083e108a91b46324864f19bd03ee27080fa8d9f01649a446c581ca22fa185c1cd11ed08de03286c5061608dc9c546c58f1e1b4403b417582ea214a051c26901451ad62348eb885670acca8d46b187da22d2357c8f12535090631d86430481188624083b508a1182e15a82488c0f181c0f381eb16b1181e7e08ae28bff13dcb1b45e98eb60bea2e8c7f50fa237248aa85248b9b17c46e445c78c921fd22d0c4f711f516763348f292c22511cb2c459b8b7a22f22ccd2e708da031c28f454585ca57ba0aac64d02a9146e309836c8a1b17142b2450b8a6e4b740bf44f9843e291a110c60b1d7504862378490800f07dc03282710082023439380070daa1c7c358944f143a088417185e1024244c225bc28f066226fa250c8010c31127e02d83c0892705241234473a10e384222dd141212e05947424311a37e0c448e3444d8a760512223c64d2a6510ee99f82fa88631964338442f8d1a0b9440644298d0e1b12176c64f10161a443f0875505da1572202c41509110ff60e381f087c7059c25b43dd824a04ac5aa43db8b121f4a1dcc66b0a2618043524399876a15b21a8c6610f661f3483541d188e607420d2c19f034a076c272434b86960d44609409d813a09a42764393a9b24c1a1c6c2b529650dde0178033227e0ee41e04375997e0dce65d83ab19790d46607834b074630121a6c05b29450d2e4528c0e864b21dc1928127025a2b4a192cae9024a333a18ac05729450c2e23184b907bd0b3633586a8858f51b435442af88d210e2143c45f2b2109f6127808484b3042c0d0425780a640ca12ac053015d091e0928169242257c2120d4d907c908fe9668cf6847b08f42d585b1180908f660385b5189100264ba80088477010c07281ad2b1e064211cc17710a5083e027808683c754b42b44145875605120eac45908aa07461c6843e831b17848bc4155824e54ca09bc031003e04da04dc09b00da0adc2f4400f801e3e747b882671f1d03ee0ed920681df0cdc197819e817f176c214844712a102ce4a69164810b175c2e8407f8eaa178c348407b82be04ec730402981da0552012c04d2995003e007920104da468a007c27104d2465a006c1d90381002e2259553003e40b2004c8450f3d000e22695be8003000c78480010016276c4e8400586060c1433e817e8007002c00080c5123d000600081e300f6002c07d80031e2e001478a890d1e02032497080b300523c82001c90d1e02078c230845f000500164868f0103c611942318f19000707547904001921a3c040f18df1010a24347808a27001a00047848003001603840f18df100c2003c9c54003801202440478f0b1e06083cad28339102d00064868f0103c637c4042890d1e02002c07081e31be201846d78db100f63c34002836900021b1c36686cf0e361d2478282cb038e234c2f187d7011e1f7a000c00b01c2078c6f88077047e00040014005801a24347808025144e000e03d8f0d121a3c0400580e10196078c6f880610fae1e249c580030d8e4f14002807f04760fac1e9856f07ce3c5203dc9a50015) (ReplayFast.packedGroup 6 0x11bc4b54715976644cc52d45938e2a164a51bc2dd144d25e624a86570cb2343a0c3c18702120612473c5b312f22c3246cc8d911cd28d63468a338d122f82514cd4b067e34ca501d2df266124be3438a028ceb19d44974a27825a4252406c2dd0b911d0e31d880c822f143c08b86a88117022c3a18ee49153194c34c46759152151c2d486750b6e159c10c8fc9177928961a28c0c895722d40ca850f058d0bc625582f0944721d41de4a1f8bae178c63b4a1b8e961d5c98a44ab8c5e12aa50cd07928a6125c0968ca0942f093c83c86332a4d22a633688a88b3f04b4846454d8a9a167a406c6410a1e20340354a1587661592415c5e1105528462a39611071643fa507cb0117a2062c5f6441d8b5e1072506c5d70bc6325220ec5d70bc235ea1dac3b509021884986841c876300cc1d84a058b5e2ec2501c68918b10ec6018801f076127be2d789ee925f16dc49749ff8a2214d24fec3f11c410ec601085a9076227d642d856493e71a3469c49ef97622c3c82c8c2093db466c61749e1825a111a054c53d0151243e346890e93bf00cc12d49dd830206140268f9693b7286460e49d7a19e2eaa4e8c0c722d1273eaa3883693930e2c87d49c5a16e0594761431588a20c5422a49bf88d60e4a4dcc1e101bd26c62438536935b178450148ef8fea4b4c41b88ee9357185c8104979a0b2307a4b3c6871049243e3448d409213175c62549038d12312a47ec10b0271184630b861121ed23e60b089ee91ef3cc49d048f382920892477c6150d31085610a826091d3192c87448e58a2a14ca249c1e7092523864e286a691b70324a7248cf910a0b1a464cfa324c2110c928482993ae20a245ad38d0a6214543544889858e0034354487994c20e4a194c6c11529055624b8154802f005c19446cf802e1b3a0f1c01703c50dde00b83768a9b005c2a64873802e4e6a009c0170025216e00b952c9083005c4d84829802e4f923f8c01724ed0b9e00b82e68763005c1d847e9802e50b23b5c0172b0d037e00b80de890f005c2434035802e00d238ac01725851b863f887e88c5318a45fe46c1825a049c5684629980a177c5ff8bbd18122e8c24b8665141910f62878809087a13a224ec12d09391896a95806a8aa7046427444bd81aa0ba2178d0790c521252158c0170cd60ee44d84233898a14da0a7c263137e0ac435341238bbe398a06ac689181101a6317812d00d102f630a836c80db0b145c3406b8a1e1a92034c4ad26764f4a02fd44d1005009e2878532804726ac0ab401785e201b4013830110b6017c03682f1004e0c0403580690046005c09e8e4080bf0bc40a792d0804f009c09182f100be035442d4027804e017c178814f01aa02f202fc2f125a2017c119814f0d0502f605e887280bf0bc4036830100bd0e1e2a089fc86cb189431786c085e32324467890905e20cdc03642f18cb2154a0c1c12d20f5048e03580690165035e7b38dac81ab13143b540bd82be008c00b813d06c901be269843880db009c470806f00be02f403684c1121101b6036802701aa23f405e89090b7a2382036c0d700da211c091406d80de01b4508830681af23f406ac18311f20bc4091884701aa15bc06b860d0b562722178c18311f216a448185df0c9617b48ac8f2e830702f4013818311c216fc4844183817a242406b856f00de035403588470c1a243cb0d85f121c504be16e9074820f0cfc7c6927c81a738240e0406f80de4b42062c2dd11ed01be037812f06724a3a037c8ef119e01b406a80c500d601a416c83051192131c16e806f2516557c47e8ff102fe034c472811d121e178428791310d1623ca037c06f00d60bc4083412f817a01ac0348023002e2424263813f02fd048e182806c81a7035c06a86930be2183491f40bd916a01b647480d300da25e405e806d12cd02f603693b900d601a49628497102a1ea4256811d1d6901b69dc92d101a6236c0358069135a0474036817d00bd01b6091812f025a04741f5806d00d6148c0c184c3111221e432b92c5092e207c3bd838709de12f438a80bd294a425a05ec0790d9a1c6c420806f00d61b8405e846303e242ccb10836e8e2b03a40758f848dc301e436686cb0e3638f41b781cb03e112f6037806b00d238d425c8ebe870f4b1440f877b10261ecc32b88410a4601b403484bb097a26e41b7836d038e03b40f887190e2a1b2c3798079105236a47428fc90dc20e1cad949b980da5884a52872d8a5e473a0c1c52307d6060c444887900d601a432b92c521723b1440f877b0e5a071c07493c303e11cb6036806b00d23e141b782bd067a1cb24d6c0d31cd2294c9a787b10eaa57c44d64129825242e24c6c33f04410d96035806902fa398489d40d3a5a2034c974814f898e130402f40d3921e233c46d814f0b7a0354069836501ae183406282d907d60d14037806d00d2485c92692431d76471c16082c9139d053e0a780d501a64acc1b288db004e2744959806f00da263450d8a15068a4adc4dc89e1142d27469598a11004e263450b85ab1371053e97592b3029d2726037806d144926e6036806b142526be2eb8a0e934f14ec2d5855a934b192c7a349a19dea4a4494e46558caa19645e4484f8c8618fc32285a323e2213a0c1c06900d6060a3e5c2b10f95267e43f8999a83e39ea4cac21907311bd637a82ef0c6218dc799498f8b7e)) (q (ReplayFast.packedGroup 6 0x32ce12093590ac9328629295631e5532662f185d7172d3256326864f199932460968c24945b179c5164c818d0e18ca63bc0d720f123a69a7933b21c118ce83c863311d131ce32d8c6f8cba30ba62cc105047531365d9821f172d2ee65dc8aa48c370d0c30d4801874e330a1e2c3a70789186e400861a8ab7177c2ad49f38d0e27ca60bc6871da9273e4e7878a8b9b1a1c2e6405f843e017c94342c3858626ba602c6610be230122afc21f0abd2ba6839849715d1304e97083e108ad303e9db88aa81af18b431780d5216216d406b42c385860e1a602c4f7152528b63438a2c9773087c5534a2d843e192c5164b778bde2eca547c0f708b12096343882491a302644684a899252041a241c48326a928b63bf8a2d151d270ea0a837892530cdc21841cd839a2a2483741cd839a073c85d48f58d9e20ae0198f248ec33e0c2bc8fbc8b6714ec27e44318b661d8447a892908621764344882b177d24a63b0843115f923d63b085d90d1223d23b0cbb3179619644e18928818b2f2c3b080c496bb192ca314b5b8d0e1dfa5acc2dd0d0e44c223ac0f709190e6e23a839a942f193450b423783a608da522c64b1489168632e85a08bff19742ff423b838a08ea473c8e720592d5682e86a496a7177c1764b4d85ba0b7c5dc4b4babea52725a4ce7707de469a530ca6120d12cf635294ef0a692cee2f185e118e5294e5298536966f1a343448d3686ef125c1bb427d84fa3162596c10d12992bd63448c3c8cdf19bc414c337020d19be178866f105216ec57a86710cae340a57ac5bb10522bf4178882b11eb44cc338482b825a23d2414c5d7105119be17886590cde2054083864915ea20acae186710d120cbc69b4b258bae17845ae4af595ea0bc432c866f102a1d343398a5b16212bd65d985d705e219643e586708f4704b43d1867295db1b045d94ae989de4d32408c81110ed1d1e14b836b0e8d2b8e8db8b8e95c309c47dc4adb957a2a9455d827d15552b5e2eb8c6e89a3025426849038bae240a503c5df192113467b784d08b5f2c3c2f68b10849f093c9938a070b5d0d561aa942295a70b145c1455b8b6a156a568c5e3233d26a62eb8da2932750d430440838186020a000c9a913260002524d6271491095e12b8536958f4b3c11886a694eb0d7447041a3834607640ed86a8840b08148038e5f02c641fa43ecac910fa2b1a0d9c1e5036520ce4198a751c4d0d861b083e695172a2c93a4acf87a64962561d30b1ad12a8e5518349068a349a551cce5068633ca54fc45908ae211407b8872952b05740be47c981ba3f1211fc23f0f9117a632f86990bd220e211fc23f06924b346954a938d0e4fb2476c8ed19e916de2db82e8951f192c7ef4a8b9da60fbc93d48258be22092544c1d32231173e9138d9f0b9d0efe1df90ae923f50a448f42f7a16e491417b91ce950711b424648339066059c0b28fe8950316b470983ef1352000454081ad1fe922ee45d904c950340341f7900e94ff00c41e04a7d874e466a53dc46b092129e69468ef107e64ac253ad4871c89021612780848ae315c42b9857524bd15c68e5857123ad27b66228c2113da3152539c0e301d23d4a538d18d1eea09b48df4a6394c63a42536d21b24320fbc75546558caa19c2531d1df07de479a52ed3c9108a4d8424849a1807200dc00041f381d207ca045c08b1341294e2368532949f495cb228ec2949703dc0444a47a93e567c8394a3fa83e21fc3544a15942a494a51dcbbf0292306250cc5b91179285676283ef24b1157e1d3855f1de5156e326880b0fc20e9c2ad863320f107b60f691552c15244e1d1891293df16ac29d8144934f39c47968e6c91cf00c40cf48298bc233fa3ffd1910ffe4d1a083c10711ce2f2a3b0cb25025a3202083c9a7105227bc5d9865905e219bc40a874d103e1dec3b0810717e9269e4148bb30cb20bc433788150e9a0ccc4d38829162128161a48ed093df20a45d982dd067219641788a8b13872c440968c22934f19cc61149959c0e3a124b9c49b09f925be2878a3a92d31a2429e8a4492cb175c3fa490989c2076c9bf44318d1217642184107a0da2e5c0838be09207177c62548e785e21b062eb86c09053175c344959887bb2a4c1ee8ae08d831a2417443298d820ca4596464192d20cb231fc4971ef10dde327947886a70d4c41440a381c6028a015c02b06ed0e6e320839a822f18fc08b48ab8bbe269a3e5c68917651bde2a48a148ceb023c4b24327864e1f2a11bc463046d16be34495268b3b01849c5457d820a22aa282c1cf0a090af62dc859c813b0af404e4377803a0dda2a5c0ed12e50e6e1cd89c289fb193c2a540498126012220ec68d12dd0e1e3308386822f191408b880885e30bc42dd86750b5e107427e857d178116ee3448bca883b0bc42d98bc685e30bc42d9890305e216cc336956b12124392178c41d0b5219d42d784fd0cb2239c34686890b762ecc37b932f043220548a687a9073a0ccc1788d3691cf19d42d784fd2b3110762d78c510d12107450244fd8bae31447b084fc883b196433a85a9092a3f244ca841c830f06140c389d490f747145c54715825a1a248a945bb8e2a27bc2dd86751ec2239a2ddc9ef11ce16bc2d485bb09fa2f2c57e8bbf0d1221ea2ddc6751f9208642dd487b8c92209c3d78a19025a21ec1ce934f04324534688496b88da) (ReplayFast.packedGroup 6 0x4d6426486691421067636686d901d201840478441056601548c6802b0ebe08440ce8f752382475c227955105aa25d414880c087c3016ca0680970216216c4a6805b07160ef40dc83e088b70154234848e8823293439b42b385664502202c3f923950ebe2f991d68657576447a42cba71e425a159c2b31d0a057c160d1d10582105c8e742c180aa022209bc1091a52472401b807107d6257c97091cf29264e3c8e6813721fa06a46af42b380e2059c813945f08b508ae8e881fb882205dc51841ef87c643f2070c1ef075d015602a91ce818706c49bd945a814705c484b405581e603dc7ba8e85059621dc0fd91d701ee3a148a080f31eea03e48e080e10196032436386c90d961b5406182b30146409c160822b07f247241f9805523a908ae1f58e8500c200dc04691cb12be33341f8805b0a9624948ea91c7237e08ac8c68a1d289e11040d481ad2622569487e422b944a158c220822b04ca029a160ce8523a200dc29782c12396257c1f8805b23aa10142208a1d014e463413282690ac608ac8df42c1a3a20fac51c91c91a3e0fcc8ea42b38e824742061c0c323a107be2a88628818707ec8eb80f71d0a45040798f7501f2470406187410146409c19583ff056647340f791d31472347c87d8591003e27d431442b381f247040798f75228203dc74281fb23ae1d0405190270b2e0caa0f7d14103f6475c3a080e101f247040798f7501ee3a1416580a3204e1b3438d86c700c2031c05b82970526471c8df82b303de06a40d690fd0216568a159c0f905824702051c6c90daa06c41018e1f0146463413282b3237d1d060e581c923a61e348e3432ba3961b3438d82cb03f6475c07b8e8500c245040798f7501f2470407080c70656117466691cd0a5e1e3407d91c721fa0daca62432b8d8e02342a591c70f1a474c1ec909702de4eca165c0f71d0a4504063832a83f703dc74280f31eea00dc8a080e10e820b2c8e9891d12be07ec03c815f08b6059ca01902683f724748e584650596474c07c91c1053203dc742806101e63dd4046914101c21b1c0fd87d7038a43f248ed1d10596474c3a091c901f2470414c80f71d0a01840798f75006e45041ff8d6725c2473423084432ca243f40fd8876859745040e580f31eea03dc742846701c203e48e0829923a21d048e480611c7e1b2ca7e91d5082a031c6b2895f0596247497091cd29f209949994d6781ee032c063815f2952116a6b2ce8522821cdc195c15f1acd07ee36486d50d8e1d048e480f923820a6407b8e8500c203cc7ba8037011a45040708d650a961f5c8e381c7212e04446b98443239a13840fd81a70352028c19591be9ae7029c0528269035256948df4d65818e0324061846508c2472c8e6909f09c21fc4984474187f2472c23280f923820a6407b8e8500c203cc7ba8037011a450407080c71ae638fc365859d124e057c6b2845a8597023474280610fae1d0436f86d5006e47048c682cb0b3935ce8a081c5038e43f46b7d573212d359e22d81671acb4ecc8134d478cce41cca5986a68cc7198c1a285f1220534c633484ce998319a433f495d960a2e9c0928ab0802f1dac00b895c905f0354198890d1ae633046b38d310bae20ba691c1071aca348c19f8d468c3b0cf435486a709de17ac99c836b0c391bd632686f49adb1a1c8644d6b988630b46b687cf258e35aa6b6cc43210630b26b5d1091895358e074947c944b158c1dd478b971641d4552432986522ff2222ca2517790afe260853284eb1fc49ef424b89ee58c43c5421b8db2111422f809301ca387c06081ef0436092c15f82749a9f00dc0718d4e9abf0dfc2218d4f850e48f405249b988da26e26a5d0d70cfa434a28cc4d30a31141626b850485cb0b7c1728b9c9a8b548ca944d438bc627824e7c9cf1805350634890a30ce10bee32f82fb25761ff269fc2dd068a488a69dc1eb257134e62a385b90cd243fc9ae80dd056e4c1c79448df8256237c69bc74d0f520bbc31b90b4998b33145f840838cba2f0200cc01901051ffe3bd87550ed21ffa196c68710e236f2173c2e7065934ce2bc84652ba934be033809308ba1e22165c0ed04e2513c0f282ca9a5b057c92388572489001e0fb8007147929e60ad8159018e52ea1edc3db0719097e199825e8b4b29e4a6985a484130ccc1044cf999f20fb41f98e66981f303c795418d892e063241ec4f7092e1e2c34b8837107a1ea43ea91c3269d34ae97089b526b2114243cc879260d349e3278f7e9a3f161cacf492581ce249268ad05917f9343e3398bfc87b31bbc3c284b908c60f64754420ba2da082a685d58b05564f8a65fc393137e32fa67fcb8d058a2faa67dcea724260fbc907438da6520e348394cf9a2de0fc47324cf781ba508267ad17322fa0fbc7364cf3a0d240b2436c86d0a6d29fe00d8a7e992b192c64a4cef819252d23e9c2ab2651182e30587d3265133b68098e6b02c64222673cfa11c020fbc7cf4af7a076386c1f7903895cb2b9457b83d315e52d265a491a499cb11bc8394cd188de1832666d1cb08c6474a662c2c5172532fe23b8534997b2a941628aac939f30346038bfd17fe17c44e74993932641ca4bbc97721ea25dc7a28ffa997717b46e44cb5a93e11c41f2839509c918e62a08638858716c41614ae984da47f23dcc5e30c9a2b4441385eb0f722ba2650c4f71941))) (q (q (ReplayFast.packedGroup 6 0x33340e580590dbe422c148909703ae21ca014c46900aa00a47428417091900a601491cb004a409c159807101d2012c36386cd0e36028c0d481b11eea0bf439984e112be474c1ec8d6e814711a402a848f00fb0acc291852f03e2072c8e9404b81d20094813803908d20acc02a807907d61232014d1cb004a409c15990fd020206ac0e2804b1d0a00e407480290e321c5c365870100f20644051895e8053472c0258e8501d20094813803921fa07140d58469084e0acc02a81f10a46122c1f5840900f20f8c8e486c70d9644443c286ef00520c2ca57909703be3332025d0fd08d2009402a84170612122c8e9807d1eea012c06980ae8103009481384410896187c7ba402980aa21cc2348025204e1c0c9d2802923821fa41558310805300948138101038a1c0c0c884d300aa21cc04091d700524c348e54029838a023c03384650051020615982ad0572470404091c68147134c96c408181da50f203ec025204e00fc046846300ce148c1598101039e06bc8a080e50d8a3954a3e871704ca0a443808191274a134c187824d055e277c8df405b9fce22442408c1280b312e4165803b8972028c8e84037880e05c4a544025a3a2016c01d807d004a47241c58c13281500960408055004a0164742803b1eea00dc07185230566473c297914123a6072c05291cd08be0dfc22180e121fa04240f98135020a1e7209ac369239a014c21684d304b207648e3836b26f24702084c2b30e320416365887681c306b46af40a580b601f49704081a39e099402a802500a60164742803b1eea00dc02d8523056614bc1ff914123a6072c72a8331035a43f4970949302160e540d2403b80aa009402980591d0a0acc86e82550102463401d91cf0a5e112c8a091d3239a0a2c14280e90396117c04991c1237e0a4c2ce408180aa014c14690dc80b7473c03e91cb00aa009402980590a5e45048e980812392016c0b784c5212e12e409a888a80b7014c3998f7500b6009429791d322820acca2288fd0272112487e810f239a06b426b8a9a810300948a0852f23a6015402c8e8501d2472c15983ef007a01e436383d9212e05bc9ee407d804a014c261813a80b305dc9e7405380a606fc7ba405380a606ec87e4053a2820164742803701c6014c8e480250352148c15980550d8a1c6438b86cb0de61b5439b80a507d611048e7807d150614ca03ec025056614bca19940b23a605bc1c5909723960414754405980a608ac8e4405383f600948e88053212e016411c91ce80b3010c1ce81a90a460acc02a8e85239e45041fe87190e2e1b2c36a873726ee02944af91d5088211ac9ea4053a3a200940d4852305660154084816f27fe474c0408e852282072c0f887190d9604dc39b4025856600941f591cf01c247240298059035206e4220844b1eea010c0e6807d1d0907ee0729140839b1cdc07194be8373473c22d805280b3014c8e7805500b2112c12a405980b23a148e7807d8472474202cc0251eea473c029846900b200941f582b3239e014c2348055091e11044598265283901661f58f7505661cdc36486d500aa46342478441116628741328a71238250543f4405381c247248e7802507d601548e6807d0212020474291d1082a05bc8ea81b90272014c02c81cd1ee906e607091c900aa01f40408e85007a473401283eb056606a40dc8f750e6e038c22194be837301f48e8810902de4ffc8e991cd056606e487e84e909ae2ad203ed1cf004a01f420a91d080fb425c8e6807d23a107368c68557139501f607091c9239e0094159823907fe3a148e5845d0756473c01283ff2396018c25c807d23a50676236803d2396008403182b300aa03a40e388ad26ee0f5c363857128a21f5c3c68291238e037c1a081db2b1a43f203ed1cf004a0ffc8e5845d01c2472411c8e85007a475404983eb00fa1b1c3c288950ade15c43c691c72282152ca7891c080fb3a14159807c81c3473c012840923a100968a0819d00aa47440e68e8501d200948e4803d05664bbc09d816f212e473ca4991cb12be0df403c8bff0d9212e43c091d325f61104070419d833a473a0e6c177284d06768e8805504723a1407481fb21fa07340ce86c70efa4b9c24484910d3a474c23591cd23961104952419d804a47248e882391d0a00f4159819d00f1073601291c923a208e4742803d03520acc0e641fb804a47248e882391d0a00f40d482b3037207367ba81cd014a1b5c365819d0e6d073602a8441088647a4677887323990676012805512be29ec8e7403585ba286caf84025a3a200948e5819d239e11248e68383089e3dd422081fb1d0a00d402d81cd23a604fc0d481bb1a9e43f20e6d1cf00aa4b9a0cec489239d04d674282b3089e3dd422491cd08220fc48ea845d070604d4a4283de826b3a1407180370882016c3c386d5014a06a40d68e6f21f900d653f8035004a472c1ce91d1099613240bb8e85026a04342b091d525660fc44e741358cee199c8ea83f1126e0a048eb402580b6503401288af26b200d62a3810d0cd2406a012c05b07160ef4a068251067200949b88135005e016ca068339056600d42a3833304c21fcca37894b157900d602d940d071604342b3858b07c9009602d838b006a04f48e8805b281a0e2c1de833903520f8487e82b300aa28e4012816f23a607347429097228203a42be819d111a) (ReplayFast.packedGroup 6 0x4734012902700aa472c0848d2f005a1bcc02c895e80ab0154024402d8026009481380a52392011c02581cb0052473415981091a5e4ea4365802c8077012401d80130052473405291c906fe009481380470096117c0e582b301023dd402a91cb021234bc03393a90d961e6c21683a3005b01e41b8802d1d090156014805500f902061bf84430c3e48f4216407da9260e5400f8031037a0202033c01300524734025845f0396024c03381090dbd012601d8029239a02948e4837f0096009481390fd09ae0d3c38387a1050e110422183a31eea0f8c7428605067202c201dc025204e02948e48047009600a48e682b3009243f408081ab09ae00ec0994049814a472402581cb005247340129027056601f429180b91eea028c07480ed1d0a4704145804881470acc01290270052473402581cb014a472403e852301723dd48e880a3212e1ba405a40b98886135205ac5230026009481380a52392011c01491cd0096117c0e584ef01260acc74280611ac61e240d486cb1eb201e4272895f0946524a051c07d0a46004c0129027014a47240238029239a012c22f81cb01260acc02a80ff11f2046c9ca81a91eea12e48e594930062007c1ca8081834a0cc4056407da3a2004c01491cd014a47241bf8025204e011c025845f0396024c02a84890922110423591cb00ce04243c486df0de61e0c36a83ad0c3e257c7ba80598dd201640514049837a1aea01dc3f7069d004e02a804900263a1405c802d1336472a016c04b00760b02009c0b5004a409c05291c9008e00a48e6804b08be0acc01683eb00f21b1c07091cb07ae0f648e89097082a030c04091d5238200840098570805b01c405291c9005a0fcc4af91d508d60f9c2c3858b23ae0e4c152829f238e0c9c8df402d814a01c48e880b50522009481391c9008e012c159805500f21b3438d80e3239611aca49802d01be02040be84cb00fa06a419440e3856602d41488029239a117c1eb856f29de0eba040c029239a075c2bb8104809302d40129027014a47240238029239a0acc040909700923a1407e81112396257c071411185220154235949307ce2ffc01683f3298647548e38587054a475a07ec025204e02948e4804700524734025845f05660fac03c86c70f0a52bc8e580e187fe4742024c0490173105c8e840498102425c0129027009203f408090fd03ae055c0b891d08093020484b80c323821cc48c680b9016a02948e4804b039600a48e68025204e0acc02a80e1237e0a7414f81f9238e475c02486ff02421c6c04b80950a4627a40f840e18102425c06191c1052202948e48029239a0094813809901c2475c15291c703ba208c8e591d10dd205c47ba818f0886475430f95090d61038601491cd0096117c0129027002604840eb852321fa06ac28240c380aa0a5c1498299238e46fc8eb80990dfd020601491cd014a472401290270096516c0618e8501023dd47038025204e03fc01491cd08be0acc1f5840301c2472a061d3030d9a00944939026814b012c0129027014a425c061945b26061b3496e89271d09030e25c8404814b4b7406190fd014a134c7ac8333034d02961fc91cb25ba030c87e81110052473405292dd1d0a03a403083eb026a012c22f81cb01260acc6b186df0a461e6c3a484410911044608881d7012e015414880df08de475c14c82a5053e47048e391bf29920cdcad240c39d0a00948138029239a012c26b8942814b04d48e8813721fa025c05281d7018624fc74240c380524734025845f0396009481382b300aa018401c80e900f21b1c36687850efa02dc38d829103e2037c237846b23ae472c1c18371112a13c42fc8432814b012c01290270566425c0528e85007203a403c86c707b21012052c13723a2102401491cd014a3dd422780c317fd04de8e8804b0052473401290270566040426b83e3069e3a1438192db0de605c484b8ea9080904d60129027035206c43998f748237110c1c2404ba3a2012c8e9410981ca03a44ca8f74809701548e7846d00961cb4248404b8212012a069d30328b5012e1f58029239a012c8e5845d00ce024c0129027056601548e491cf08da105c20a8e8523aa03a41eb9377004215c436387410fae0a4406f81db03be43f484b81ab0339012e02a91cf08ee14bca044029a3a2473c2cb811b1eea450401290270362473c06991c9008e474415980290882012c742895f0399046e08d844b239d046e08d91ce8263023c0e281ab1ac5046e8a091d10b2e00a2070cea909721be43c794ae81a7473c8e880e101a5042620491ce820b009481381d703de4502071ca4d00f103861fd92e080fb01f48a040d3889200a48a040a5804a409c1599097038e020405284410c3e135436985230efa1ef43a492d52395029684b8081038e009481382b30186472422184d523a2148c20b80a48187425c01292db07f206048e583092921029602a948925f6526a040c1c7004a409c07f80630362039401f8093056601546e98dd528b6030c37886f32606148c36a86eb0e32187c098844108864724028840d077a4bec1bd91d304361ada025c441084e1124225808123923dd436b86d90daa023407286f30e36029487e896100950296012902705660404362823b22220c2c84b817110ad012e02581db09c2046a051d45b212d012e8e58067004a409c159805523a6)) (q (ReplayFast.packedGroup 6 0xb1c0ec84e908960e82021c049001225bc3018fd10086066c13a4043808600a419d4027800e00a418680490086045c0118007001225bc301850f059a009c33580291fa2130c9ef817b197e1fc40cd81d909d2112c441833b105e2a0448640498046001c2878009059a009c4b78603077219ac0148fd1087a076406f82c7205e27549ef848701ee3f8c26740438012143c3358029255a0ccc021864509562022021c023001219ac19993df0052143c021804908962222024c04300124f7c3358cf28087002428784e90cd60162011c0490086001c00480270cd64f7c011864524aa33ca024c0430a1e043c004866b005213a4024813a8087143c00482cd0cd600a402184e903b20c8416340438012009c9ef84c31fa200a4287810f000e25bc30183b90cd6226c44180230c8a33cc24287f10336012c505813f0676007416c84b6804700244b786030a1e0b3433580291fa220240ec82c70fe2430c0f840079fa200241dc896f0c06001c06f80270982131433593df0fe203dc3a18023008619f42c385b90c520eec02d813b1cc2227457b405b801225bc0038fd10cd6180c9ef87f10772143c21e805980524ab4024c1990955010e01384c5256600a418140078012143c16680290336342c01389ff098a215c00480270982031c4ff850f059a076427486b507a218a444d84271012129402d819b098a25bc2f580290086012464a93e10606001a029ce4f07da3942003c56f256616a42c48a3500a629b46738007169101260148009004e143c166896f0bd61314260819b03b2202427489ff00b6109c44d80c70d6a04ec021c3d10c5207640ee800d1502010c2d4867d1cc22a7454c83c51541010e372935f063e0692004c0090a1e4f7c0a089928013010c9ef814100d6010c9ef802700b20414014850f0136012431e869f09ca2024ab984c30b8a0022024cfd127be016408281410052143c354804901be03dc1ae902f02ba3f8a04dd3df028218ec0f74009860a109c2f5817d01ee026c35a81070aca18a40048a13031101ae06c860880b300a4183810527be009c0838059099e105c7308abe8087143c839802900860c1c355806b0c7a20240ec84e508e24f7c0138fd1020e133c6298487082a0ad409a40438a1e00a4035863d09ca41cc9ef8141004e130c0218333128e55b444d86b50095010e01384c3020a143c355802900d618f440481d92ae61394238907327be1a4c26981f306ba067cac582b5003600c40fc862901de010c2258e088087148c19d8265020e40b462984410b8200244f289531266075c3e386d503f6038470f80a7008641420fdc7611f9d07e601481f3128e009c261850f00d618f4272863b20e64f7c35a850c83e7143c83981050d5600a4035863d10120764ab984e527be0d6443980f71fc5075e2848507079e119c95441418a1e11a42378624820b075c9ef850f03e611f40f7863d1012041435581d906420502082d3df03e6143c23e81ef0c7a139444188090c76120465a8993004e075c11c810f0052182406c81410662282c4a6810483e7075c9ef81f300d611bc0f741f3a7be143c31e84e503e34bbc81641ef8092182403541d783ae18f40dd880883af01242878b3c834b0a3c19d418998a626a45e58d13070e1b842e740ef88920f0a01bc3dd165500a60eb83350a1e0cbc9ef833700522d54355835706a62a1c0d24029866e4f7c0eb832f0a1e00a40638a87034a10f2014c33727be075c19a850f065e3f441588353108239ec31e84e5101206240f780d901de069444184810b8a4dc42b68037125200a20f7c50f03ae3f44158860883af143c19780db27be11a419b8552839f45fc8bb83ef1ce107362f7824a83732d3489841ad9a7221520d5c5b91981069e33384c12b2506964738118833b22941794195825a1bd20c8c3f12095063e9d78566827304e499994d28273534c28e813882cb09042b54139872e15aa09bc5490ad504d62b8855882432e745c0821f178d046e4968c4e82232ee455c410985b6262c0f487c0820b041c18289631692302a080c64d0c9e327a07ec32f26c5039e18d95f681cb193460b40e3824e049464f40e181ca039c8ad40c38a8e15943f682bc8173184446640b7814a041a05ac12d1619029619a873e81470f542a1857a810b34842f68d24810321542dc86f71a7101f61e88855057a0174a0340798bae2012033c345220501669c7887f23c6139a02ac2c51741012e19c833709a6110422b804b0a2e13840e082d3020e255c18294ad00a9012e22c833706720b4c77d84d30882012c273863d0d521a9437f8107060a255c02ad2191f2245448528c59221d012e9568457086e0ce477d8337035211040cc819501be0a4416382d30cd60fa4083830502ba255c90c8f91214a4544910921b12b202340728043038e118c9d540498a1e01ac15c86a880772d3417740379732315c5f1896304262ed2016d0911cee059489a402998962f745c98085189100962f885ef18a1004e8a091cf0096072c01491cd004a409c15980a52392011c00991d1005a0fac20b83ff1d0a472c07480790d9634ba016d1d1002602948e4804b039600a48e68025204e0acc024803b005a3dd407284430c3e02e436b86d30daa13c437980b700ce516c03091cb212e3a1423581d7006d00b602491d10026029402581cb0052) (q (ReplayFast.packedGroup 6 0x1a149718023030208940a185bf04ea17fc125833d0bd6498c2cc934484eb35c4931903f136a28540268fc28287050c01192e30d0a4ba413b826504520a146908da102360b742f38274850b16a45168c4884ef06040a1864f25c64ba46228c55185e2f2462482770bbe168213bd2e3172a0cc45ef42759ba244c2112d2e3073a060497489ec83034b8c0c085e3044a050c9718335190a31b409f812f1599089619a8c7e83030cdc0a1802325c64ba411286870302089434382751a2220345b342758d0e125c5ac89e1168d08966c98d2120fa362a0c0d1531a0d050e0a192e3199d050e9718cd900464b8c9748ca519c2050c5d6956106920cbc6574143a5c61a0c31e802325d2338419b813f166a3294553813b029238a47f284ef09fe55cc2738cdc8047050c9718bb1044a050c9718337030204fc0114181a5d24b8c0a1833703022df40968d8a8047008c5ba4181823a089419b818102864b8c13a812d092e09dc2f78b7a84eb4b8c0a18c2084b3177c60b422582864b8c19b83248303050c9718d7f25c6050c66c812d066e2d9a0a1c275183209d49748c2704b209d408e828503522e9c16e895d065e2f541a48181027e050c1128c1c850b0cdc5828275850a04b413a92e9066e2c52142c27504f74ba45db427584ea0a1419b8afb024e09ea142c275025609ee09f802684eb09d45d4812d04ea0cdc583427789ee09da13ac497023a17c413a8bad107a13dc55382778d2e050c0c04275825a0cdc6508b0a84b309645ce8275066e2efc0968b4104ee32845a24277866e2e745df812d025604fc5484275973a4b8c683812d066e2d1a12cd2e9194e0cdc449418985e206245d942558b0e5264839425197ea2c440f48c468427084c5e2424d855a1f4a036c68d00d9090652780068477178c2e84163a10a39940b1900c84730e9c759422b8cd24a220f7c4c10b7e0c0c342410f8bae32ea04dc5470b720d540878569013600ac9c341998d122592070c95d024e04ac57d40818166009a035c6870fea20dc3b9877f0eb60d146b6836f05920382013c027157208ac11d8aad154e009c55c864b00d62b04343808106622aac19c8a8d0ffe2512040c06b15821a1c55380271572192c55281110bce10743bf8aab26420ccc44e82f280d72a9c0138ab900d60204546406b83de2adc0048ab50cce2a9c035833115560664558406b83de2adc0048ab50d1608ec5568aa7004e01ac55c41ef847207ba035c06b154907be11d852303de21ac5608aad004e2ae432585df0e5e2aa211ccaa7004e2ae4040823b0a4621ac120823904762ab40138ab90c9619ea11dc23b066a2a9211dcaa7004e2ae410f8aa920da1d542f3864b0d2208e63448abc84572a2455f41ef954e009c55c8081957a176419c81110666107455540279566009c55f865714b62af2013c1ef004e2b04040818b898247b2040c18b157602045578ab3000e0f4c2d889131561062e0408aaf03de009c5608009156a1a2c559928b000e0634558408183de3fc40c580811575062e0f780271582002455a8ff1000e15bc6958ab1156616c41e9868b0cce2a9c0c58aad0f722a9419c8331113a219c555418b956a0cdc19787a5151a227455581a303163fda013c22b155e07bc7f88007156619743438ab1092e009c2d485b9157634ac1e985f1154e08ec55285e313c22a341998337047108ee19c813b113a415c33e903a84732ab430d8aaa804f07bc7f8823903de3fc437b802684732acc0038693157632cc1e985b10be20a04954422b83de1a1c55985e1156219340c680070fea4a2c260883715763cc4795421b8d1637220f7cabd04760ce4552822b156e2ac4326821b0d120ccc555880b0fde2b6c1e8839d03de08e49e3423b951a090455e8689047509062eb8abc84772ac4554880d154d08e62f591e5272d08ae2f183391549086e5538abf156241645468339066e0c3426682d3197a487a109cbbb03d22bf2106cb0f179228dc61041cf99f2073a0fdc9852be1075e32581d68147198405141f982e229e20cdc0db033507ce1d8882a83e3002445a41ef8d12285a04cc09909a1075e2ec8968834b178c13b419b81ba25aa0ccc12d0932062c26d82890e5104feab384c50a6e14cc56184191f86277400d87f8822f23cc31b926c81ab16e48a640598bc616da003c00700b20cdc5f3405986d22e8c06a8bd30c9e001c19c8b8700b2178c26f8bbc81ab0ccc003c007181a045c5f38b0301aa2ef42228ba305ba2ff433985c90e961d3496387730a363df2003c007022f2e8c581832f027d001e5fe8ba3000e300c5818be710962ffa003cba30282001c6008bff09362c0c5de8d0f0c52050408b8c07177a03543a584fd0a8230220c4c6491a8105066058ba302820ce468a8b028283302c5c382f10bc612f4605413f97a62ffc24e8bfc822f2154087c5b91a721bdc03e41058c9e1dfc37a9321073a453c17940efa5022202070c2dd1efa383c49d931508ce072c0a640a785a648ca04dc6690b7228442b4406d8bc6209a035c06b0bce087c162827b0c9e083417981b11b9901ae10f85e70e75016e1628bf880b301b45f3404baaba02249a88a8e809341d43189076808740f433e905e805304ac60e40279a725962011c12d183900260148107000e00a402480230012143c166866b004e010c198890d27be) (ReplayFast.packedGroup 6 0x6ee19c81bd032e048c0dd8bdb09ee271a0ddc339037a065c091808f01220c643b287ef0e7a1da434381bb04110696047809106321d9439e808d034908260468091034a28020ddc093012217742ea86230d21048e047808d012228244a4812313c5065e0de8339055e244427b82ca82470a6418c400b811a0244504894913c60a744bf4003801606f419c808d1bee4b3c1b1825f037603640cb84e3042a19a40ae847111fe000c13c812304123ddc2bc8fa684131a5450489e3067e26ca091cfaf1f7e3cd425c823e80070ce412f8261042e032410481bd01260244001856b05123964091400b86720b349678339059a37dc0de808f011a097c10482610192037401982170dce23fc23882d504620acc177857900163cda118c231011e447416482af09ee2442177cdf7011e0acc2bc91008567098410b8231011e024c04680911e82446c00186950ad60aca16ad12d220a15e489442cd811e024439a869d22190b2e047808d012227dc5348bdb12720a64aa242c9811e024c04889f714d22f6c49c8a652a8a1774aee85d28583256c2f18e62837b023c04882c1067206f4164873500164432164c667158d0b060de80fb1cf650d40ec835c837b0ce4333808f012602440de8ac7221506f619c81bd0cce024c0468091158e3e22091c08f012229bc4ec812317650ace53b8e5915090abe4f88a570686271a152cdf312fd0a7e4db8df312b50a1e045800681630ce405842799f023f342bc8fba837735d47cd853081630a141528279251623fc2608093011a0244199853708fe14cc05881bb037a076cab8829f0832100c423852109c23e24751828681631304299833325160abc0df80b12aa6006c3fc829f82fe390414f8aa6855f23fc047808d01223ce433a8df717f63cdc7a585790ae63d042008f48854b3fc413cc27911950a26049808d012224f44fd8a7714de0694a9f953a84f30a94046809106660a24aaf84ef05660b044e089bd055e19a40d5867f13a616a41d382788583557c277808d012237cc3b187650f6e1cf436e82c113e227ec4f389eb254e06ac47f42c1811a024414e42b3811e024c0488923125624c4490891b1be619943b392690f862524a8a800912690ac648d865f24d10abe19989bd138e023c04688ff06c20f4c7dc81bd224d0a962628289866623ac144895b122e2554346864d011a02440d285e325950a26049808d01220a7c09587bf0512273449089b70012278c0d287390fce54ec4ec429f811a0244437885d10d20a766f982998eca0a5e39e81a48527049c553428b8996008a144d53d1be50a1e049808d1f6a3dea142c8cb066e223c047808d065e0a1c6f989c1025a54a49958284850f023c04687670e2254a44754285865e27049a789c684f729246764277992e255c9698bf682230384088402182760084431904283030604a4c404b9fe2012a0c0c477294216f497a414582764f8419c937081c70324a00403b8d1625ca011c33700460c0401380e30276038401d814515fa2bec5858b0502924c8c89b8fe509de266458a41458076038c0118301004e0cdc070813b0302061c0a28bc4830f124c0978c1c8303009c0a28bac8077008c1808027066e038c0c0803b173a2bec7988e288077038c0118301066e060401395f70f621d54070832f0075060601380e1027628ec7f2887f0a65050e3308665179104e60a4812081c70cdc01180e3185a0c0409d8ba9004e3064095833504522e3410f902281c7008c180813b160e2ea40138c1901c6060461540e38356008c180813b160e04e45d48027183204ac7f880e28273008c5d48301004e30645e08c11027230b40a18c30830304ac0a2c1e72029050e09582dd0d12176c0a18bff0b7e19fc31d8104828704ac1d190948273008c6088ba90602009c60c812b186214f409c8c2f0cd219fc2d48144827304ac4f740fd969641c2071c0230602001c19a804b065e388c5a68a2707de417c09c905681674d1caf88c64814b29640718b3f02562c9a011c02325d22edc34280a50b7e008c5d48baf02861db401184ef09ee14cc5d640a5814a008c5d440a5814a001c0a1802319422eb429984ef1e5620e43db92a7174d029613d80238d0a02940598143004616a4af887510e961afc9638a050be218644d785e3065e0cd463840a58d0a03f42df8bc7028602cc3428bc1014a1a1c1ce85a90d06194429d85df1156303c3ed87cd1c8612cc522832f169903f60118143014a03f49719359177a0cdc09d91f9178103f6052868525d20604a7480fd082506060c38d69066a270a059c0a5073a050c011868525d202cc2df8c35189e22ac3f187af269e309a059d2e925c6008c0c080a526b209dc1428143159e2bcc931903f25b64f74059428597fe009c0a490b927ba40fa13bc277050a35a44229262850b1a1405294e904ee4ba41bc832f27924d8cb24427780460cdc09f813b207d06069748bce814b1a1405285bf030102960528bc7014a050c0118335024211ca112cd6b189d02960a180230d0a4ba411285bf066e0b7413b8687050a2c3460f80a50b910a1634385df22a509de62784f9066a2e6a13ad2a3252e0fbc77e42258d0a4b940c0c6830c764b8c0c082250e6215aa112d2e925c60604341863b0ad61b8c07ec0fd06f106060038a15136a498a0a1d2e3030231149718c2f25d2))))) (q (q (q (ReplayFast.packedGroup 6 0x199c5da80b70cce1a2462b40b7816e199c3358c5319a603146198c97092e27845898333066e09dc3ae8d230a8213f45e640c58672199c62b85d7011d02de3338c248117097c045409189da02444b88f9080b305f4013402b866a00ac05b866f066e062419781bb1dd623040a082f115da016417485d7018906ee05b8547066e06ea0c4c219065e0bc419b8188828319b40a0426f8d5211ec35340b7925200ac6cc82f1016e0ba2130ca61087d00ae19a802b0e7e24a4197890f12f100ae33780090cda00ac2648335066e3d840ddc32f05e206ec17489bb117e4164137402b80560cdc197826084df0b7c1378b510bba2c6216fcbb30bba2c5a137c2df04de1774588426f818a2c7c58e863f164509862d48335037632641744189831206ee3468689166e205c1b2402b85e20cd41978def037619bc2b69659073246f4695802b2542098490a865504de283450f83d30bae321a0ddcdef043206260c488bf1f922b5a0c4c4950c92189c32886570cb244cc0c48ce90376319a13dc27b004d0c163308376829b3df47078467068a0b743bd87550d860db41b7906d262a03b40e5814c83f704b40fd42ef8b7219a444042d595be33f468e88df1a110b368988637088d0b2e333918f25650b261f883ed1dc10b0610793510ad50ace5889059184501ae893912107de395a001c00300d50ac6001948a855f000c6b142a9800634ca153c003219908de0018236854b000c2ce42a180064df20a6c00302990a7e0018820853b000c9cc429980061ab2060c003018100560018014852f000c3594289800620d2142d2510ac646a202dc05b173509e6289801684db0ad41548378842b0dcc1d2880083b71a4c10a41d983b2076c73d425f8cfa293a118c94122da098a053c2151872026c62080e707d608c426281ab148e30a412f8ae318760f4c053425f97862eac19c8b090472306a127ccdd1a322dbc6c282398b3e19ca118c09b1882199c44085b9156a30a40738bab04622f0a04dcbab1882199c9408ab50136085461c409b9882039c1f5809b1786039c614823185ba19940a48c1b092e1c2c3da84bf07a630ea10ac2151835085e1d385df0b6a192c33383eb01ae174210ac0e7074e177c2da83eb01ae18ca0f6c23117da306c0f680271756039c4eb823883db039c620866703da177c2da82152502085c2af8c8884630cd45f642179882199c07381ed2502363a10acc410cce039c6658cb703da4a045d64209804631e20ddc5dd05be093a0dac6672301069e09791f519d5065e5b890591b0d039e62080e7187e041c6208bab01ce30fc19b8b0920b2306a073cbab000e065c07341a59b2e4a2c6ca4197832e057c1b486671836237c0d38c36832f065c8f6822b183630e45e18c3b0bbe0b7427c8b8f15ea172419c8b0881cf001c0738bed0046065e263802681cf039c260802317d9039e33381971aa230746c791f51a2e2f6c3328149223e13bc07341979852306cafb91f50f521f445f68bd90cce455c88f4123898e008a058c12b1a6d02762f181e91b99024e134827123250246276809d04da4662047cbcd176a315c5898715184902366488bb48007000c04686590cae265a046c003265e205448286890bae171c001c003050a2372001c003118a0234048808f052e1c3a047c1bb011e023447595291195000e047809302461c3438493210f7606940588003116225b4517812d2be22672091c0b10006023c0468197024622c44b69529145d065e0018285011e0234450819712b5048e001888f011e024c09181a5aa2a137424d8a2a824723ac3e28769011e02340489529129e49f41988954816302c4091897f0246242c00182850012225c4ad8bad036a07a438887792a4a0822091c285011e02340dd8215024627aca94812d0541048e0dd8123042a06940da870d264219cc19889c08247085c00482150376023c04682310ea61c440914231801219cc60e4215842a085e0d280b10662278a10ac009134606ec1428989132206d4096870d0f564d3c4cb41bb8006223a0d2c0030d1a069444b864f1be61da434880030bae22da0d2c1a5011e023410a8009175a06ec60e42158162023c0468a43042a1d9c388952912fd085605882a4834b02c40d2890b011e02440da8709277a37cc18c833d12fe08260da87130fb206f64788e7a834b000c142808f011a069445041bb9a8a37ca0dbc64b128906964ad8df30ece1c440cbd52913d5048ea948c1c81630cc40588093012254ec3fb876902460a1414f412381260244a9d87ef10761fdc3b4808f2a8a45d44c140b1850a0cc4001808f011a024445b89d9140255143b38711036e2eca001c90b050a02c4001400b825634fa001c333000606f419c8093011a02441af800b024624844f18983068a48247d482c5244a0a9c9fa4123867206f4005808f011a02440cb894913660cfc14c83168017023c4db8a0913ee26244038769107e1a6c4f84003811e000c277800b024626dc4c4880727ce1e62091c339000613bc0058123034a235a091c08f01220ac4490400b867206f40054003837a0ce400580910006048c0de8197136e0d7c4c183452415065e19c81bd024602440cb808f0376197493482c0837727c40de83390246065c0d2c3430349065e0478091124624841588948824706f419c8197024606ec49c84f71261) (ReplayFast.packedGroup 6 0x1ac14780090cce0cc411841a382760c4c7208aa1153a2a644c38a96832f037c3b5922c832719f413b807b1139033e83180cf1c4101ae03584c1098a55740b6c66706720cd444084c50cfa199c51f814682d313143338a3f0606051e03d8026824b130429780f319ca1232057c233060501ae19c88d10a661454289812501920cc403580071fe2095c28a884725d2008c30280af00360574002412581be03cc29b406b80d61ccc29b406b8412234433383eb0a66144c43c884700460f6c00481a31c0e057c28a85a925d2099429186af14c60bf4079801701be051c0b6806b19ea33ec0e281ff12320a44076812515160ae413a82a91a963b9c94c91b508c20a220a3c15f0012148c416802b00d633d467d8a0f123207fc0e2829100ca1a2c076836b15160ae413a82a920ae3b9c94c826b085604c2092c1c90e8d02ce3c987910e9a1f340598bb318ba0e1c63140e7982611ac89240c190520302062c5e316b5030617886c105662eca00ac2d1002902ee0138a03044101ce2449250805700ac19b80728173008c18140b1a67a57da039cbed00e62eaa053c5df0d0e193c05d40739786193c1b4802b00e62e3c57185e309be0ccc5ec40758b62001a039c3390055019e32d8966805701cc61f8bc300ea019c5d5802b0005019e05380b8805702c401585df0bc6322a015c0b900ce02c406084c5005606ac57185e318d231d46468663014d030603985e3191d02c6198802b17da02c40398c3e816302c42ef8c38816302e403384c503562eac61d8bd916120b54053406780ce009a04dc3a7000d01ce0158bed17560314620924f00e60d146c49059168501ce99786870c922054409881f0fea4b1c3bd851b1151019e033866f013601cc03380b9000e02c45b686211ec2109c5b783b716e102c65d5807500ce01cc07390a11ea2341204dc43100cd01d60158bec80cf01cc00380b9005601d4260809b00ce030465b81251aa616fc1da8b3b01610496033802b018232dc092809b18ea01cc00380b900ea4a2c6aa821f08e503060a3807301ce019c04d86870181051e03381e500e6001c05c80752516039c7a8834503b503066868c690bc605546824067813601d4590807301ce001c05c928b16de196c0158b570be20b140338b42813701cc00380b900ea4a2c073815f005607bc04d8b6d16ae2dbc2ef864b0cb617c41988b4f0686259a04dc02b017201cc003928b01ce026c65b8cdd03ca0e441a28ca2813700ac05c815f00e6001c0f780e70a46026c0d28d5305aa0cc469e40b180e6039c34381a68137177c092807301ce1a1c8a98bc280eb01cc073802b16e6355c66f8f511a3501ce0158073161207945f6407398522eac0f6806100e601d40cb815f0172148c0158bed1612026c60d830f2bee41d40588a21092e1e9c3d8863505c20b8c37d87730f6a1c4c0b481b3028e064c38187070e0a0a5c3b783cb073e0e24a7f845f0a1203041a3836e83db057c09d8bab032e38541f58a4b2025076e1c88cdc817702ec0a640b9986e2f0c584802b017232dc5f4812d20fa353205ccb09178602e45d581e903b61d34339864f0332361a0edc7730fa20dbc19e8345188214a473d40b9961200ac05c8cb71aae41645f440b983b62f0c61f86d1186e0d1434381e90172414a0edcc41018a30fa0d3c02b17d204b41664197824a04ac5af409b804e30a45d581a7183500ae04d8c3f175600ac62082f10ca61a1c33885d7032d026e10b802303b6131404d81ed0d0e34346be8aef2406175c6c842178046076c262809b03da085c5af8d0515ce0b74af9874b0eae0c1c1978d34842f076c04d8497004613140f68687066a0cbc0d38a9b1a862b220f6c68716662a9c6658cd702aa178c19a8c5e83b70c24003836905160c0411c81db1996335c0f68cdb143233741618bb283db29f40f641db98520a2c180832f0472076c10b824f14322db424e8d3c849f093c1848007058630f210bc3011b0635f450c8d85042e328462041db8c9e08e40ed8c41062209646be431183b631043438309061b156c0034239975a2dac68b8c1d0472363a145c28b0613008c260812307d6039c5848027185230dc1848c1a817b1d2c3a692c70ee602f434c430b88f2523a184c12711d10c1e32e834926590c166498613218905363fa8691106e0532081c199176502ee32586910eaa1fd441b87590cb614ec05d8f7d2be20d149ad8e0f27e635b408185fd0bf6058425a829e85d31fec8ee8ad085ab4ad43ff883e8007193c21480028597418c4fe905484ef19f481e4217865e2cdc10b8ba684770cdc58242178cce048c16585a9183a193c11d83351715061e1748551030e18a416a8217188d061e16a82e904ee2ecc0918ad51796061c83e8b68830f19cc3a987af095a061c24b8af0830f061c61842e984ee2ecc5b182e915d636040c38d0885d303146c68c1d016e048c165832f0b522cdc32585df0ba109de611827705ab031462b427796220ba45d98551025a09dc2da862884ef0ba42d48847176602dc13b84c70ea6181c09d82d50f5e36ec8a9855509610ba62ef864b05d21d443aa87e10d2218b4346855d189a0cc45f042e9976609dc16fc12d162109de5d995f11795097e29d83048377178c2eb8c7083131c8c00a41418742232403d8a96820f0f4c31c40b7816e03160158106816f)) (q (ReplayFast.packedGroup 6 0x5c33e800d098a0014114813b2352044481e404b802e131409d803b0a26003426080070096014c51c806a80a704ec07080ce80970024a4b808708a2007c21f403d807a014c00b803b1472131409d800d0982001c025806b81c20b2a029c017098a04ec00684c10ac203c41608192807b005c01d800d0982001c002845907a21aeca4f808a807714d4006c03b001a005c2628333027500ee004800d002e13147c992f10982524c297907308de199c01d8643007a0d3415e8992807b04ec237852f0d5200f4085839b066e06fc9768457091900f609d81f129c60e6c19b8457119d00ee0868647027a0074175400d8076005c297907308de50d433386a90982001c2628005001200ac01e8485001a025498c955d11361fc437f833303b221e40138e610cfa20cc0e7805307e6059c0c8403d8cce005c297803b066e049401e405380d601dc26b805280ef0b24774406b9db60fb4771400d8382003404b87f0807b0ccc444403b802e1314004803b01c200f4015868b0bc60b348a98bbe807b00ac3458ba9174e178c24d84468077005c26280050012231c03b821900762a9c757887c8077199c002803b002e14bc354907300d61314463803d00ee0864004802b18fa507c3458833040a185c693844718b501de0028017098a14bc839846f013201dc42a89928133005c262803d0cce14bc354803b283e130400380270b6a20ca03bcacb1906307c630812f18d500f601d92b310b2005a01dc0170a5e41cc26084c50cfa347c01d803c80d711bc07c83530e8900f6003885701c22bda01dc667002e14bc33e907308de1aa426084c525b600ec01e83c11432264a01ec017098a19f429786670d52006c01389d500f500ee96d8667071e1e7c0d34017802e14dc10492dd0076199c43a803111ca05740bf8333115d00ee29b803d002e211c33385330a2a00ec0ae8f8b022629fc2b08646807714cc00b8847000a4c6410492dd007a001c01182d3073a01ac2d4866702fe047403b849f281606ac24281b3007501de24f856106662cb201ec847002e0824205823280773dbc0598b8d257a2e5200bd2e90172211c01e8017080208ca00bc03d0456001401188470b7e005c2d48009005605b424080770bd64ca419e868b192a02643bb8b7f17022e4c5ca8b89171a14ec01d890681331f045dd8bf1174247dc5f940778bca211c2d4802b192a086a01ec01700d6211c0118005000e08cc01e8e7b265213bc28a85eb0e8a347c48c8cff00ee170c662860301320014004802b01ea1fc45cb80a9171101de004802b007a008c002884704664ca400b8745000e347c48c8cff093617ac2d4868b0356050c07a8b7f17022e5c5ca864f05ba041a01ec233007a11ac33389bf063a21e201ec23325d25354003801700460014004802b0d16246407a85330a2a144c01e876b090a33fc5c4818d10f500f6003823325d253540358017013203d448c8023000a002427785150d4609d401e87f119fe00ac00388470b521a2c5bf80eb18f62e245c983a5017e3134176403d800e005c3518275046613bc42392e929aa01ac07a891902be16a40118005001200ac1ac82b514c62e0c5bf8b81171a0b94327849b0cca00f40758b9300ee3b6474f81d70af2203a075c1ab172a17b45cb4077800e0e9c43d403d8cca03ac0b483ef007a33ec8da84bb00ee1ed4363842f2796172cabb416999f646bc10886c727964e0c4fc40f5802e2464035866701ea03cc29981b302d233ec13391ae82d305a41f78cfb04ce46d20b4ce7d04ce3a9a07ac91901ea39f41388e0a81eb3ecc1f78ae12369005e9748847001214dc20c8fc302ea03dc703801b01ea05040e088e5000a008c03580090cce14cc529801715f20b4c7b741418012199c0ec8e2503e103d60d4831303b20682035c537108e1c94002802304520b4c0c580070ac64ccc0d594d312324dc487380090cce14cc28a815d00d64bc4367406b82fe390465e400580d60a3403580f5108e05a46e7800520e64ca40f080090cce0504277882b02ba4bdc0c08dcf105616a401584a7067206840d1418181ea0014839806b108e05a4415818126524d7c7f884570b8655f42a785a682d30014839851301ea211c03580090cce158c1988169000a065c8398331031603d4289932900464bb42464005832e01ac07a8847001200140d5818b0ac60cc423786670c1203240b4848c8347373c195817f034500160358dcf10560024333800525e20caa002c06b01ea4ba442381a50a2a373c0ae8141004600120d2c0f50a65065e0cb80f500d6211c0d2882b03020c2c83940e181c222720d2c1ab0316291a0cbc0f5028205b4035805d01ea211c2b1822d0012199c105416d8d5e107c003414180d603d442387250a6d03d603584c50982083c0b640f1898a267a035c00900d6065c06580f901e207540d284c1098a01ac0cb80f101f203d416780cb018e0714a4092e1260e52a40188f930672131400481a124fe19f40a041c5834a1304003806b032e131407c80f5018e022c9888d2902ba09ea0d2c06b032e03e429b419780d6093419a82d882d3098422b406b8cce01ac14781a5036641cc0b4846f0a6905a6468806b0cce0a3c0d281b30a66131483986a9057e00240cb884127ee0d6c7b28339091a115c43081688367002428a8278834f398401341a58192) (ReplayFast.packedGroup 6 0x14bc82083f92076118c39990090396215c70d85230fe2056c08c829100f60e8401e40c580da297419a891f06f1000600085ad0322384a04fc08f0cce066c90640739706087c5ee406d866a023c04f806d256616a419780c5146601ca062c09f065e06ea04fc08f00da4acc2d4868d00e602562f185d7066a2e5a039c08f0cce003432785d080db023c002832f17b6003419b8c1d161604b4a0b87530f5e12b424b8c2a80330eec1a59250801b023c036800d0032048c5538017175a330c5d48073198e13dc24b91e1193901ce047800d00da00643338017175a048c64e8ba91986125c553802323c213bc100911f067a32ac2a287590f52114c19b8b2e80db2e9c5d985db0d1201b40398337011e2ea400c8123014a0332039c08f0032005c5d686671752125c3268bb30d12048c553802323c213bc100911f067a0cdc0cc81550eb21514594406d811e2e9c5d985db0d122ea400c8123154e005c5d681cd02aa0cdc59c401980da023c00c81c9060200341dd809500e501b6047801900da2e9c5d483011432047c5d84095801a08541ba4019811e003401184cb011a00145d28ba700321eac19a80c480db3e64006c337001a023c036809f066a2ebc42a80951a71079e278866102d22072036c335174e079c0368b7e842f4f1c309835080db19340478023000a132c180832f175a085c27785250faa01b45cf4217811e4acc2d4832f0cce1a942f585e3196237220f3c64d176e2ec45d48b7f0bc61a1c24b8c05088e02345d640c58c9a2edc0628b7e813f027c006cba7011e048c5538017175a2ea457d8b9d03ce003204fc08f0c96027c553830103922eb408885df01ae332410b92b3117a33546508cce842f023c66480230cee305c66a832f195a1a342e840d78bbe026c06b80a8813f044404f809b174d027e047802302be132c0478005174e049c5db406f80de027a105c111175d082603a8bb0805300a45d64205892e2c1a0ffd12b091107f60c0818b1dc907c694e81911de907be50c808e83cb009414d8c5481cf211454a40cf90ca206205fc615152502ce16380e728ce537204ccb0d17e2310c5e38c4f21362eba04bc0d92695023e0f7808f066e026404b80ce813302cc04c81ef017304b4166812d015718bc31895e68153026c0f24097866602ac059864f03de02fc346875d277a025c19c80a91fe602e20eac12d03a907be2eb8096823f4c4c08f81ed82d201d400341e5822218ca073d4dd04de146202cd2e101ce1142028c0d114fe0ce419a8a51115e079402b80510cd21a0c0f6828f04c64d940a780d9140605741df805883db4fac0ae81ed2826051a0f6c17d09950796334806a81cf039c244418da4ce063476141e3839e40e20f0c1110449076e9208191248507667109063031a41520d7cfa3222e06bc81e4095a66602520ebc0b704dd027e04f926083ab125c25741d1816e1a9a00fc3e928ea00c400f81e28033006425841cf9c36064481d41c585321b4a046c337038a072404680ce8393131401141c5866e03820dfd17b230a06347354161a16e05848b1409fa4ca135c88b4093813e063404941b39c2606342d641ab83ce091a08bc4f7068a045a0d4d2930f9212420d3cbc90b562f1a0d2c075179102f6af883450179068e2678d310d01001e1fa800683430f34003419d8796001a0cbc3cf000d064e1e4800683230fbc003418d87e2001a0c5c3ed000d06061f9800682ff0e7c00341758752001a0b4c3d3000d00ae273802a82c713ac0154141886e00aa09ec511005504de28b802a826316f412a406182ce0182061c67d0185049e2ef8c8080c7018c158406180c204c2092c13b065903060969016812703040498f8704ce3e52049c09315d104462da8006821b2efc5e780e51789041e1a28bc081f3458433e917c81eb073c00340f18f162e32075c1b50775037e4198e7110223d8a06ac423009503068c98f6b04d24672047c0c1011d0236060808c819f030458940bf81822f8a05cc0c1173102ce0608bb4815703045fb40a981822f3204cc0c11849025e0608c56812b0ecc09b408ba55a00aa03bd06d263e0672029d06d263e3192025c5a5000d00f603082ae80772a8c514403381d20a9200cc3a3000d005e2608022801b049c37e84528013160c2c68646800b005c2608007001a012c004808b0012012c01e80170076144c28a800d09821314002949f293252a4019801f1f26089c06a8027069629240b140098076144c28a80170982131400c8009049a25ea004c01709821314aae8005001219f498780530112021c04880c9003a0972029c017001219f400b84c1098a55740068005010e28c481e801b00a6231a004c01709821314aae804b007a00ec289800d000e0014004820f012a01dc0438a310036007c0a08439038225dc46388bb1635025600b84c1098a054a03bc077012a0fb491591ad04e23ec204ad239237209c47e340779f6e48c413891b280a705040e0404b802e131401d84c1007a4c449ff9433001a525c13d403d801a001401e80c90096014c0fe845500a600ec00481d08097012c029c017001a130400384c508a21164970955d0115012e19b804b037e014a035c8750781014e01e80c9002e1314430899f0606069a025c03b001a002421a403d801a221c01d85130a2a002406f803d015610d201ec03d0096))) (q (q (ReplayFast.packedGroup 6 0x1bc83e8bc4817f003434980bd0cba418c6df84ef012e274416c90350c2e02fa05ec08f001a418c04a81b5009201bc0068beb1782197c05e4095811e02540219062812b00640628095206a032c82681811c42136482f40cb818a025481a800d19ee5202062c5a9003241540ec818b20be297c82640958032025482681811c42417c0bd8152812b272430a906480c702540318c1c814f08cc0474095801a01bc5f4864f012a305c0018d02812b175c611408d803e2c12045c01f167d01be028806f0bfe2ea2038c00d17d501be5d68063801a023c057801880a32e741a2804d801a2e82023c00d252a32a2020c00d06660d7a01fc01f166100a604d85df18ed00660148027011e006426392628033023c006803f0032495c23b847920e61f240454019803200fc06586e31d8608641e3818d032209041428a50807f006402381ef07ce495c01f82410ac6063201fc04d24c601bc02381ef07ce495c0098065005205c40bb8e0700a242dc81e8fa31186458c90e80ff007e071c14a804100c6064c0ce829e8083498c0268171216e458c0e38177207a381c7d1803f03620064027806f03de004c01481f5044e0994a818e55046a010461740638542065c031404780de004c0328019009a498c528882b04524944983826524ae09041be817102ee381c02790b7207a3e8c8b1822d01fe011c70f81f5038901be0478019009a498c10384c5270e4e2406c80dd056e4ca428f808a80a3003416982651c0e01bc7d14019811e006450c8de51bce01446178075021e30c2028c08f003228640269263098a010460e8c4502d2047c92b839d02c90106006805100822ec45f98c2110960ce45874051811e00340269263098a0b4c90e8cff22d601045ca82c517e5010604781691942495c52380488033023c8d4804d24c6131400c898b00822ea4616821f171901066f28de7008213bc39f93c68083023c6f28de724ca13dc024866725661a942d485eb0e7e372200cd1a9009a498c6f3802904ca01c490e80511f460a3c02080191d8605c40bb90b7207a458c07f81b12a06080c36b88510dda1bcc39093c5002604cca2d81f714820bd417c849711f6088a028c0291c0e3b0c10886c7270602342b7809500a229040094051811e163c120833100a10256047804d24c6131495981e124cd02362e1823d24cd01c60388fa3001a023c0269263098a512c126809705560ab4045ca67009101c6132806f1d860066014801908822042037c00d24c601340b88177122a212485b903d22c60aac17b9502809b009c014c02900e23b0a014d263011e023404a815f292e106c959802902c240f402688431f2604ec9c0810b0196120c4e8806f011500a6006809502be4e7c8b1816b271e40f40e081af005207ac01b408d82be023204ac08f02be498c260808d9462021c044903d0036031c0ab816080e3458c038815f02ce27149ee903c80b7023c07a85a90cfa03e44d3819122bd01266138c35176e0124096907d179d012661a8b15176e125c0468c4f0bbe0124013892f011e313c2ef90790136131c19c800d0452046c02d82d3234102360478497162a2edc32783391736178c046907910160e743f783d118aa0ccc13e8be4811b0ccc6a4406d9fe2023a01ec08f148e05a407c917e8043023c16e81e920da1af43a9833d0faa06f200fc00d002e30745f481e90a5a20b43e881991845005e0478005184e2e9c5df8017011e00345f48c1f05de308433182d510f60cc45ea4017801a2fa40538bbe801b023c00b801f001a2efc0108c1d0602009c51d81ab04750086047808d000a007c0068335065e27cc01081b88047009c5e2812f1855007e006801f007a04ac011403d8c6218bcaf3800c8047023c00b8301004d007e04780170602003400f812b004d007e04a801e8043178c04780170602003407882dd1701007e166800c802f0cdc06680e1011e01b40668337027600f400680270246005c06280130046008419a9043024a15d42b9903b208a226423c803103e6056480f801f02723f72092cb0f188a124c5e44023811e033409183370276008c20a903c8247023c03680cd066e04ec01e800d0046035c08c903b039e05a410640c5807a031208cc40f207901b60368c1881af215c81e406d866e0334070806d024a003419a8b8d0bc60b32066c08f007a01b4006864f024603346178c3500ea17342f183351719033601e806d019a035c066803d00da0cdc00681191dee2c546508b0e8233023c06681430cca048c01e806d066e00343d387b10f661d543398b15161e13dc0b494fe819b023c0a181c9001a04640664143811e07245e2808f1782048c01e806d066e00345df8bcf17922bf40a184f702d2260477b40d79842328461340cda0fa307201ec08f0b3601b4006864f028e177c01e80d7184e305c60c403d811e051c2ef806d02320cbc6a480cd011e0cdc197859b007a046409d903c819b072461580cd1839051e0478a19001a307c0a38c43039230b401391f5065e2f720a3c08f143201b429182248233023419b89db0019031613682488143238c4be403d811e008c06281c910ae0cdc09d808d007a078c207846b0cd221e201ec06d007a236c4428367066a227a01ec08f018a072419b802310ae0cd401e941506f207740a3403d811e072419b813b011a0cd405084490046) (ReplayFast.packedGroup 6 0x1c40e280490b2a13dc12592210c2a49c2047d2dd153d01ee04081af004d00b60af803d0076020400c88571cc2057c0f78339028a0844016403d803a020401e81af00f60294047807102e201340589323004d02c609780b10255023e00e803d00f6029404081af004e07ac29387d10f52023c5ce8bc12bee2efa047c081035e009c0f585270f9e4b1c707808e8047008c60e407b803a00f403d80a5810230745d681af004501ee040803d035e01ec047c049036a105400c407b89ee002e0388027178230640058ba8807b007401d803d0032095407c89b501c60924668801306660ce413182ff03e6485a01ec03b06660ce401e8063003a006404f849104d20494138885f178100f60928063003a00f411d807b02d207cc85284b900324884973826910be2f2203dc013038a00748598ebf2436006404f8491011e09a4067403d810200f400e81af00f603dc00c4091908a006203dc2d71c0e01ec06e8a9f019501ee2488018807b020442b801880770074040807b011a007401d807118562ea45838bc10ce6586413f403b811a007424b803b175a2f140c18b0a8077007401f801904aa211401d80490b2a13dc1258c170c26488201dc03b011a07bc01e811b1762212c587403d807607bc031801300ca007411d81c50b52006412a808d007e05a408f803d243642cc6f1817f02ea084c0e3829501da085c0a5823509ea0a82044c1e90181021e52a8b9c80770074040803b00f706bc09d80e1042a402201dc08d00f601040968b0700762c3203dc08d006a01065d48baf0077125c0144035806a2f1c83e8c2c806b026c2ef86f4803b02040ce80270102067400e813b006a01047ee81ab03de001401d807b0116021c81c809b178d021e04081ab000a294480f81210662098a03dc14900e20d14024403b808202040ce80350356068c00e813b000a40dc01d82012bad0106040819d003a038201dc01d00f500d6040819d003a0384040819d003a04ec06b8081033a007409d803b206e001480481ab048e0f9c81d8fdd03c6386c730801901d22a9c572852f0e6641044d084b900e230bc56e8035034208da01dc081003a067409d8005006e04640028081033a007401b813b03563f7401d8e1b2076078c00c852f0e664104730900914e612e42318aa715ca01c456e829d006900ee06b8080806f21c40528345047200dc1498170803b02040ce81ab000a010442b8e0704a60224a4b820f010e28c429a81c108b203241008339003a0ccc484825b1192024401d8d2d1589025e0ed8eba80830104040819d000a0ccc05d4085820e01c2020c0050081020604080850336042c00c8c9502ae12042f285a904f61a1c6e4813f012e055c13d86870be207cc6ed95550bc6281a040c081010904fe0ab81248103066c0cc813f10da21fc040419982ae049404b8199243e077c0b481f3972a0b1408d41df82ae09c20ccc019012e26d4798925a82af080c1988165033104a601282632499032e2448018810b021404bc19101950216101827924d609dc93792630406274404b8157114616544dc81df2592092409481f3010909e61018279185e012427b8c4484f3080c140827884f7080c0244279a4de080c14d4277812e556a11ec22101b609820fec00517b62e44091868d04e906162eb80b3800a02dc3fa90791006125c0598c2b0c3a01c20a9c171177e2f5413784de808f011c4298152807f1934327803e807700ec11e8d0081030614040419984c6491a00fc01f16c1012e23a804b032206620f8c0251b9107b60fe81f0835330540f68c10816730ac0389053160d003600680b28133003404c40f9801a06a201bc00d006d023e07c808e81d70034075808e821300340844005800a023a126c24d011d00ee006803a8177003405d427585d2023a0dac08f001a06d2138c00d19fd09be006887a826304c40474251801a0942109c00d042509b633d808e835b06b404740ef81de023a09fc13f011d015600680548187030c047407d80fa023a135c00d1a8e023a134c00d25d9099e0068d0a84c7003450142619326023a12ec00d27d509660068a7484af00341c6808e84ab00344a8424f801a20c2123c00d0f9108fe006823e847b0034551423b948e023a11cc00d07b908ce4cf808e8463263c047422d801a4b7a115c00d0849088600682c6843f00343ef421b801a236210ac00d10d5084600687c0841b21540474203a5d2023a100c00d252507d600688ec83e700342fb41e1a516023a0ecd073011d073e73d808e839b00346b041c9801a0a0a0e2d2b3011d06f6423808e8377557c04741b9aa9e023a0d8c00d067506be263808e83571304047419d898a023a0cdc685011d066633f808e832f19e404741938cee023a0c8c669011d06360068bba831700346ae4181801a33f20bbc00d17e105c60068be882d700345804165801a0d7a0b0c00d1ab1055e00682d882ab00341ae4153801a32e20a3c00d1ab5050e0068bf4827316e404741338b7a023a097c00d15b104ae0068c9a824b00341694123801a2fba08dc00d17e5042e2df808e81e319f404740cd8d02023a065c683011d03160068b84817f003467140bd801a2f42057c00d1c390256006830280df0c1449d40638c16023a021c08f008600340478063012a06d40244063811e003400c80af017a02fc83084f700c6)) (q (ReplayFast.packedGroup 6 0x2ac1664001836a00140048c9500021a2c0068c2d188613c448193c6801b1a2c2ef830d183a48d460c400980120004002800d00e2048c0f3802d0235003600e800500121934000868b037a00e4019802f001e0034016801b0026027400c401b975a2c2c0fd8bc4803308ec220864d0d1606f400981e90db6016c0df89ab089e037a009cb0703ce2c3a007c01d000a0004004864d037a00e4244802d047607b440d87ad0f561e5c4d681a8801b000400280b7066600b402f800d01b21824135400980021a2c0028c1d105a023460c84f1278e0ce44dd4001804e0234013800f037a007401c8033000a02dc004839d002615b437b81ad0432016400d80f5108a038c00c825911c24b9c198833d064203cc000821315f22bec295816a8027002404d8027161a2ebc09680348013009c0048029005600a40048027007e003c0de801d007200cc00280b70662016402f801b092207fc42280f302820884277824300c2004c5858e5d278d00ae015820b022202d401a402b845200148bb8109236100a60048027001e06f400e8039000a02dc37b81ad00b2006c42280e300520962004c027001200a6198803f193202cc31786890f962f2c3d18b108013009c01f81bd003a00e400280b700be21e40148009047a04dc12c80e3037e094451a8184805302dc00e805f10f2009c01f81bd007200cc53f80d114a201ac0a7802900ae00ac21381b1051e099c12e824d03a21aa40cf82590bd613bc00985a300c2397403a853914d500ae05b806b00ae034453f82eb14a2009c0078005016e06c418a8255051d009e0158043073a009a021c333067226ec4168152804f0ccc19c8026805702dc0de801d00660ccc02f8879001e00e4002801b108a124411080f3005603ec22b402980c6095c4278592804f28d464c9079092e01c40138c3104e22f5c3078bc0801f06f400e8039000a02dc244802900360e74075913f00860ccc19c805f10ea288c0a781252956015c007800917162e3408f8b94808706f400e8039000a122400d839d037e00cc034808d00f601f431b8043025a22fc83c407d800a12240de801d007206fc00d839d00d201ec51388bf227a2ea203dc005091206f400e8039037e006c1ce8069164a081483c4075a27a2da2034c0050d120942014c0b7047600a443c8393064608ec0149307072a4b840b14061800a1a245d9818703162de40348d9a80bf037406d815503ad0106002809f092100f62f78bca8013030c004403b815e002201cc17b001100de0cb8008806705e4004403181e20022017c1730011006e210801a801f024c007402d80fa1bdc0d6402b81e60702014c60108ee0762013c339171900960ce80d480470b145c0401d812a002200dc00902da03c4143401983b211bc1304017802e2d92009c1b30141002e57e834502d5002600c8081001206bc01180130036170c0c985a90016009c0ce816f2ae6007442280e31f16057401781130c8e1584416802504b20ccc04680290bd6076497380f3000216ba014c6191b92200c34487cb0f5230c477b8b10804b55cc0e480490c8231cc01282630941006e0e28081001206bc009801d0092006c03a81a50412000c08d401b838a004c0248687105a00740f8401383220334040800b001206740d7801301220572009c0230036020400481af03de06740059573005e044c08a8a7f0b02161400981d101c6190413180968037020400481af03de06440ce802300161e7c4ea8a7f0036037407183930025006e0c8802300161e7c4ea81150c8e020400481af03de29fc01881dd033a05bcab9801d039205540e281310b5215fc0ec801325ce0ccc0798331011a000457c8041161a017c0b54013810206bc12040098016478c0ad815901b200bc089801b0026002412240138016478c119815b02b2507c00d93dd10fe55cc015800b23c6036406d8113005200bc43f8023002619041318049249a492475d9113206e4574279850105460182014c5850c19006e00581590062006c017815b0386036c06380d9283e4f741198023019a0644122860d07d200b41988333015a00a2016c013026a086c9268ebb206e490c8ae8465054600e40b380328053002c0ad80db02b200c4066819107d208cc06c860d005e09149ee9573074204d45874023801607e4040401d8102002c0fc8c99003a0014011401d8052007464c800b010200b40ce93dd283e056c0ac80db006229fc983833903c600dc04b402d805a00a401d8019001602040b794930062039a01dc00b010200b40b78029003a326400c80e701f229fc19885df043e025a016c081099600a6040800b035e08cc0d5801d0bbe0892013c3e507ce00c406d815c803b3264040801d033a008e2eb8c47184630c40a18bb30672212c588401d80163264a0f800b10fe07bc0e78331050204a4024400b803a02040058bad004e06bc0114027801600f401d801d183a2eb45e281ef1886044404d80fd06722e42005c03d0322033401d803d003a002c06583330272009c416801901c60ce439f8153008200d408e817d1c0e023a013c01d00160064071884504aa00a401d8081004e215c0f59151058a0ccc19c815515a626345c0400b805200f404081af0266071401380490016045c5ce8d3b177d00a60b8803d003a00b403d8071092e029409c802902ed029600c884504aa) (q (ReplayFast.packedGroup 6 0xdc2d481d10d5217ac277821c800720b4005800100921a1c0018171031a0b7432f80070422031409c85e3023617240b58825066608b2003c049031a0b740b886870002001c0bb85df0b920062003c18d0272046c00383310459001e2f8865f02e21a6441b874d0ce60062001c0010016007400180490d0e20b42d480150002002c00e800300921a1c41685a9027200f45e385df1b91000e024868702be20b42d482dd0cbe0d14001836f045e0e4421d87730eea1dc4032874d0eb61e5496395f126b63df402281d301fe17d40068011096a12e435c853f0702001c099810b1891000e1a282dd0d0e057c2d487fb0006177c0078013002e17a498a86132979005e2ef834503ee005c30995d306da1c9c3b9871f0e9a088c02295f0802f072c1a2865f0d3243dc41b8839054e29043a6875b0a061cacaf880d326b5004e1a285f104e63b4403281f7106e20e43a6875b0fd657c49ad804501fe088c0c4871d0146234a007c5df068a0b74b1787fd05f613ec3098837107201940fb81c70e9a1facaf8804501fe088c0c4871d0dde4e0c0a880a31479002e009800f0092002c0378013001e012400583450d0e00042d48ba700362ebc3508016803720b4009800f0092002c1a2800102722ec47688103106d002e0268171001e0124343801305ba002c00f85c88017003c02486870016004a007c013001e006c0b58027009a1074014c3330179009e026868f00170064005401b801e006c00fc5d70285006e0b880b90099003e002801b003e2eb419c800f004b175c623400f801e008e3448c46803f006c19c801f15f609fc41681030fa1007e00d801300020b7483687510ea61afc3ea801f0043455c19c8005000216a40ec85eb0c32175c128401f806e235435e401b8002004c4168125003600145c88b7f00422be41998b831932107200dc0310b5245c413a40138b76004a00cc33902d5004e0098b9c802f4bf45d881330135004e41680010b52004c09c80159792043c5e5401396a62f1a005c64f018a01fc836400180020cc4005400f811a193c34880131a4d002e000800f0c9e005400582190d0e326419986911a4e0234009c75520da021a000c01306720002009c017001e005400582190d0e08a49b890e70032178c029874b00264b1c0c88547031e089c103854d0bd648bc34c40198c9e1a4420e875520da014c3fd80be802f08b400a4001802a08b40058219001e01dc00a86870002193c3aa86910bae1d343b9874b258e005c34c861306da050a00bc62b0cbe060410986bc80271d2c96380151da2004c637869880270054343800f0c9e1d5434885d70e9a1dcc309836d03990006009801d001e0054005821900020ce419880ef0ca2067400b80770e964b1c798874e802f03bc31d868703ea08fc19c807704561d4c3aa87af036e07547af821e8027000400e801302ca002c07781912666005c9fc90e7024a36cc0ce80a70376294c00c813d05020aec3f889b1077a012a00cc00b003a4dc40dd87f9001e004c0778191266608a431d8219002a006408e803b05e600943a9801f073a1ebc8ca81f48033067400c401380360ccc005801d01de0cf400782190026007c836808705e5007e3288191002a00043a592c703ca1a6200dc00b003a03bc0c89333002e4fe487382290c76067417383332ae6507400cc50b0ac9004e00e80ef032200041378012802f013c02e8024801f20b400a87e5002e2ecc5bb801e80170054343800b0032006c32581110b56177c0078023173a197c47740238032006c00580150c9604442d585df001e1a1c5ae8003106e00f40418698801f063408d865f03c2048c00793a08037006c01180150032002c000882d03ca009c32f90f70c2e259a013c00103ca20b400a801917962f242eb80668047006c2b79659192a00543438bc7175e240c0a6401b8046006c00e8023032203bc00a801902c217fc0384023849e005400c8001031a050c0f2865f003f175c4b34019802a1a1c00b801902e208b40c6814305ba175c2e4833302d5006e00e819101de00540b89655073a048c8cd80708033002c00a801d00020d1400c8551034e064407785df021a2f0200cc015068a002c00b8687003a08b400f80231796175c00c81a50a8e0ccc04381048033008c1168345035e08c41ce819506662bf200bc0510029002e005801d002e03bc31d8191002a2e9c5ce804d17623dcc41b85670fba2ebc455844d013601b45d2400b802a1a1c00d8019045a021400f85df0046125c19989e10015008e0b88345177d007e0bb8345178d006600e8017033a000400f83310031007e00e80170036193c0778651033a005439f88f68037007400b819d0371005e00d8339002a005c32f801b0002007c1998bb3117e059402385ef1bd6259a00fcc990c9e005c00d801500060ccc0628143114e02f200bc01b06720ccc0c6800102ca049408080150046005c67892288037006c0008015178a2c2c60e8bad025a1a1c33991530e96177c2eb92c7013208340a38f731b39006e046801b002a007c013801500522d0448080e48053005400185d71621009e00a801b02d6007e096801f00e241f40c6401f825a022484d8bc0803700fc00a868711722eca00cc1652509005e34385ef00f100560008048802705c404580170cc6007a007c4f700e100360fb80148013) (ReplayFast.packedGroup 4 0x216a4001800716fe00240248005175e04e45d8882d0f96043c5d94005973a00145d6804d105a177c19c8afb109a0cc45cf40098002000c5d385a900122ebc00581330136049a005cbb100a217c432d85df105a259a004c003000204e45d885f1009a2e747be8837105a040a003c003009a20b400082650bc601540928007009235b45ce400780aa013441680310b52377413a4003800e240c000882d0006001400680071932004c2eb833905be00945e595f10ea61f5483e827f160d001e0068003105a002c00085a900220054003813302160484004868d00e60ccc05c82da801309d43ae9153172a2e4c4d284a90b65001e4168015006216a4004833303fa001c1348041001d0026002882d0b5200245c8802304e900262d4800700120cf4096877715f10056046833302a5003e6f6800e802300441988a3480230ce400080050022004c3fa86910fa2200c3aa8015004209b200acbc50ce62c2a009c1390b52004c610810f1845004600883390119004e3448c22802302e4008868906722c42008c00101720cc419c875d15fe2c340548133161e097c583400d800605c4006801f01720062006c005024605c441680010b5203142f18009025a05ac006800f9b924f1c2f584ef03b100363468028800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33281 : (runProg 6 (evenMask 217) (s33281,get4 s33281 0) p33281).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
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
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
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
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 43] [57] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h44 h46 h56 h64 h80 h84 h90 h91 h94 h106 h107 h117 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s33281 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3826,Z7066,(R u1 Z4 1)⟩,⟨(R u1 Z825 1),(R Z4455 u117 117),Z7641,(R u1 Z825 1)⟩,⟨Z1850,(R (R Z5130 u20 20) u84 84),Z1850,Z1850⟩,⟨Z2868,(R Z6721 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R Z188 u84 84),Z4024,(R (R Z7192 u28 28) u80 80),(R Z188 u84 84)⟩,⟨Z1105,Z4708,(R Z7789 u40 40),Z1105⟩,⟨Z2067,(R (R Z5273 u106 106) u117 117),Z2067,Z2067⟩,⟨(R (R Z3119 u122 122) u128 128),Z6806,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4172 u20 20) u84 84),(R Z7327 u40 40),(R u1 Z392 1)⟩,⟨Z1439,(R (R Z4908 u20 20) u84 84),Z1439,Z1439⟩,⟨Z2415,(R Z5463 u91 91),Z2415,Z2415⟩,⟨Z3443,Z6884,Z3443,Z3443⟩⟩,⟨⟨(R Z595 u80 80),(R Z4314 u91 91),(R (R Z7474 u40 40) u80 80),(R Z595 u80 80)⟩,⟨(R u1 Z1669 1),(R (R (R Z5058 u20 20) u84 84) u91 91),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2642,(R (R (R Z5757 u106 106) u107 107) u117 117),Z2642,Z2642⟩,⟨Z3633,Z6968,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3866,(R Z7090 u40 40),(R u65 Z24 65)⟩,⟨(R Z885 u20 20),(R Z4520 u107 107),(R Z7694 u28 28),(R Z885 u20 20)⟩,⟨Z1867,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1867,Z1867⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),(R Z6743 u40 40),(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩⟩,⟨⟨Z267,Z4071,(R Z7233 u40 40),Z267⟩,⟨(R u7 Z1146 7),(R Z4747 u117 117),(R Z7828 u44 44),(R u7 Z1146 7)⟩,⟨(R u57 Z2100 57),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3256,Z6822,Z3256,Z3256⟩⟩,⟨⟨Z446,Z4199,(R Z7373 u44 44),Z446⟩,⟨(R u94 Z1476 94),Z4929,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R Z2453 u107 107),(R Z5502 u91 91),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3491,Z6900,Z3491,Z3491⟩⟩,⟨⟨Z647,(R Z4342 u91 91),(R Z7518 u44 44),Z647⟩,⟨Z1718,(R (R (R Z5075 u20 20) u84 84) u90 90),Z1718,Z1718⟩,⟨Z2662,Z5856,Z2662,Z2662⟩,⟨Z3670,(R Z6994 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3895,(R Z7134 u28 28),(R u1 Z41 1)⟩,⟨Z956,(R Z4586 u106 106),(R Z7733 u28 28),Z956⟩,⟨Z1924,(R (R Z5171 u20 20) u84 84),Z1924,Z1924⟩,⟨(R u121 Z2961 121),(R Z6760 u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4120,Z7258,(R u7 Z317 7)⟩,⟨(R u56 Z1191 56),(R (R Z4767 u20 20) u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2285,(R Z5361 u90 90),Z2285,Z2285⟩,⟨Z3337,(R Z6842 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z4238 u117 117),(R (R Z7413 u28 28) u80 80),(R (R Z492 u90 90) u106 106)⟩,⟨Z1555,(R (R Z4957 u91 91) u107 107),Z1555,Z1555⟩,⟨(R u57 Z2518 57),(R Z5573 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3545,Z6925,Z3545,Z3545⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z4383 u106 106),(R Z7578 u28 28),(R (R Z700 u80 80) u110 110)⟩,⟨(R Z1762 u106 106),(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2713 u120 120),Z6183,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3738,(R Z7023 u44 44),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3986 u90 90),(R Z7164 u40 40),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1074 u117 117),Z4648,(R (R Z7754 u28 28) u40 40),(R Z1074 u117 117)⟩,⟨(R u7 Z1993 7),(R Z5202 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3032 57),(R (R Z6783 u28 28) u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z334,(R (R Z4142 u20 20) u84 84),(R Z7288 u44 44),Z334⟩,⟨(R u57 Z1244 57),(R Z4828 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2336,(R Z5411 u90 90),Z2336,Z2336⟩,⟨Z3385,Z6860,Z3385,Z3385⟩⟩,⟨⟨Z547,(R Z4272 u90 90),(R (R Z7446 u28 28) u80 80),Z547⟩,⟨(R Z1602 u91 91),(R Z5016 u106 106),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2589,(R Z5643 u117 117),Z2589,Z2589⟩,⟨Z3591,(R Z6943 u80 80),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z751 71),Z4418,Z7609,(R u71 Z751 71)⟩,⟨(R Z1813 u107 107),(R (R (R Z5111 u20 20) u84 84) u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6539 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3780,Z7046,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3831,(R (R Z7072 u28 28) u80 80),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),Z4467,Z7654,(R u65 Z843 65)⟩,⟨Z1855,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1855,Z1855⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6726 u40 40),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R Z192 u84 84),Z4042,(R (R Z7197 u40 40) u80 80),(R Z192 u84 84)⟩,⟨Z1114,Z4730,(R Z7798 u40 40),Z1114⟩,⟨(R Z2077 u120 120),Z5285,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6810,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4182 u20 20) u84 84),Z7336,(R u65 Z415 65)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z4913 u20 20) u84 84),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2425,(R (R (R Z5469 u91 91) u106 106) u117 117),Z2425,Z2425⟩,⟨Z3451,Z6888,Z3451,Z3451⟩⟩,⟨⟨Z599,(R Z4319 u91 91),(R (R Z7484 u44 44) u80 80),Z599⟩,⟨Z1680,(R (R Z5062 u20 20) u84 84),Z1680,Z1680⟩,⟨Z2646,(R Z5767 u106 106),Z2646,Z2646⟩,⟨Z3645,Z6976,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,Z7099,(R u65 Z28 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4554 u106 106) u107 107),Z7703,(R (R Z912 u84 84) u90 90)⟩,⟨Z1879,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1879,Z1879⟩,⟨(R u57 Z2940 57),Z6748,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z271,(R Z4082 u106 106),Z7241,Z271⟩,⟨(R u71 Z1161 71),(R (R (R Z4753 u20 20) u84 84) u91 91),Z7832,(R u71 Z1161 71)⟩,⟨Z2145,(R Z5327 u90 90),Z2145,Z2145⟩,⟨(R (R Z3260 u125 125) u128 128),Z6827,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z455,(R Z4214 u106 106),Z7380,Z455⟩,⟨Z1485,(R Z4938 u90 90),Z1485,Z1485⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z5511 u106 106),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3501,Z6906,Z3501,Z3501⟩⟩,⟨⟨Z652,(R (R Z4354 u91 91) u117 117),(R (R Z7526 u28 28) u40 40),Z652⟩,⟨Z1727,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z1727,Z1727⟩,⟨Z2666,(R Z5991 u28 28),Z2666,Z2666⟩,⟨Z3708,Z7003,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3911 u90 90),(R Z7141 u44 44),(R u1 Z45 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4594 u107 107),(R Z7738 u28 28),(R (R Z968 u84 84) u91 91)⟩,⟨Z1951,(R (R Z5178 u20 20) u84 84),Z1951,Z1951⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6766,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4126 u20 20) u84 84) u90 90),(R Z7267 u40 40),(R u71 Z321 71)⟩,⟨(R u56 Z1202 56),Z4776,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R Z2289 u106 106) u107 107),(R (R (R Z5373 u90 90) u106 106) u107 107),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3352,(R Z6847 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z503,Z4251,(R (R Z7419 u44 44) u80 80),Z503⟩,⟨Z1566,(R (R Z4962 u91 91) u117 117),Z1566,Z1566⟩,⟨(R u121 Z2541 121),(R Z5583 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3550,Z6930,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z713 7),(R Z4388 u107 107),(R Z7589 u28 28),(R u7 Z713 7)⟩,⟨Z1766,(R (R (R Z5097 u20 20) u84 84) u91 91),Z1766,Z1766⟩,⟨Z2729,Z6245,Z2729,Z2729⟩,⟨Z3753,(R Z7030 u40 40),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3995,(R Z7168 u44 44),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,Z4671,(R (R Z7762 u28 28) u40 40),Z1079⟩,⟨(R u71 Z2007 71),(R Z5214 u91 91),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3046 121),(R Z6787 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4150 u20 20) u84 84) u106 106),(R Z7295 u80 80),(R u7 Z339 7)⟩,⟨(R u121 Z1280 121),(R Z4863 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z5422 u91 91) u107 107),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3412,Z6866,Z3412,Z3412⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4280 u90 90) u107 107),(R Z7454 u80 80),(R (R Z569 u28 28) u44 44)⟩,⟨Z1606,(R (R Z5025 u107 107) u117 117),Z1606,Z1606⟩,⟨(R Z2610 u122 122),Z5693,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3596,(R Z6949 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z774,(R Z4430 u106 106),Z7615,Z774⟩,⟨(R Z1817 u107 107),(R (R (R Z5117 u20 20) u84 84) u106 106),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 Z2792 62),(R Z6559 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3786,Z7051,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R Z7076 u80 80),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),Z4486,(R Z7668 u40 40),(R u65 Z851 65)⟩,⟨Z1859,(R (R (R Z5139 u20 20) u84 84) u107 107),Z1859,Z1859⟩,⟨(R u56 Z2879 56),Z6731,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4052 u20 20) u84 84),(R Z7205 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R Z4736 u91 91),(R Z7810 u40 40),Z1129⟩,⟨(R Z2081 u120 120),Z5298,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z6814 u44 44),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4187 u20 20) u84 84),(R Z7349 u44 44),(R u65 Z424 65)⟩,⟨Z1461,(R (R (R Z4917 u20 20) u84 84) u117 117),Z1461,Z1461⟩,⟨Z2431,(R (R Z5476 u91 91) u107 107),Z2431,Z2431⟩,⟨Z3456,Z6892,Z3456,Z3456⟩⟩,⟨⟨Z621,(R (R Z4331 u91 91) u106 106),(R Z7502 u28 28),Z621⟩,⟨(R u65 Z1695 65),(R (R Z5066 u20 20) u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2651,(R (R Z5792 u107 107) u117 117),Z2651,Z2651⟩,⟨Z3652,(R Z6982 u28 28),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,Z7120,(R u65 Z32 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4560 u106 106),(R Z7713 u40 40),(R (R Z916 u84 84) u90 90)⟩,⟨Z1895,(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),Z1895,Z1895⟩,⟨(R u57 Z2944 57),Z6752,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z296,Z4091,(R Z7249 u28 28),Z296⟩,⟨(R u71 Z1169 71),(R (R (R Z4758 u20 20) u84 84) u106 106),(R (R Z7844 u40 40) u44 44),(R u71 Z1169 71)⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z5336 u90 90) u117 117),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3319,Z6832,Z3319,Z3319⟩⟩,⟨⟨Z461,(R Z4219 u107 107),(R Z7399 u80 80),Z461⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R Z4942 u90 90) u106 106),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R Z2501 u110 110) u128 128),Z5530,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3517,(R Z6913 u44 44),Z3517,Z3517⟩⟩,⟨⟨Z663,(R Z4366 u91 91),Z7544,Z663⟩,⟨Z1741,(R (R (R Z5083 u20 20) u84 84) u90 90),Z1741,Z1741⟩,⟨(R u56 Z2672 56),Z6031,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3715,(R Z7011 u40 40),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3939 u107 107),Z7150,(R u65 Z65 65)⟩,⟨Z1038,(R (R Z4608 u107 107) u117 117),(R (R Z7743 u28 28) u40 40),Z1038⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R (R Z5183 u20 20) u84 84) u117 117),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z3018,Z6772,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4131 u20 20) u84 84) u91 91),(R Z7273 u40 40),(R u71 Z326 71)⟩,⟨(R Z1229 u84 84),(R Z4787 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2293 u107 107),(R (R (R Z5378 u90 90) u106 106) u117 117),(R Z2293 u107 107),(R Z2293 u107 107)⟩,⟨Z3359,(R Z6851 u40 40),Z3359,Z3359⟩⟩,⟨⟨Z515,(R (R Z4256 u90 90) u91 91),(R (R Z7434 u28 28) u80 80),Z515⟩,⟨Z1578,(R Z4975 u117 117),Z1578,Z1578⟩,⟨Z2560,Z5625,Z2560,Z2560⟩,⟨Z3568,(R Z6935 u80 80),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z722 7),Z4396,(R (R Z7593 u28 28) u44 44),(R u7 Z722 7)⟩,⟨Z1771,(R (R Z5102 u20 20) u84 84),Z1771,Z1771⟩,⟨Z2741,(R Z6363 u28 28),Z2741,Z2741⟩,⟨Z3759,Z7037,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z141,Z4000,Z7180,Z141⟩,⟨Z1088,Z4686,(R Z7766 u28 28),Z1088⟩,⟨(R u71 Z2016 71),(R Z5231 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6791 u80 80),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4156 u20 20) u84 84) u107 107),(R Z7300 u80 80),(R u71 Z363 71)⟩,⟨(R Z1312 u28 28),(R (R Z4872 u107 107) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2402,(R (R Z5427 u91 91) u117 117),Z2402,Z2402⟩,⟨Z3424,(R (R Z6874 u40 40) u44 44),Z3424,Z3424⟩⟩,⟨⟨Z581,(R Z4288 u90 90),(R (R Z7463 u40 40) u80 80),Z581⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5032 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2619,Z5701,Z2619,Z2619⟩,⟨Z3614,Z6957,Z3614,Z3614⟩⟩,⟨⟨Z780,(R Z4435 u107 107),(R Z7625 u40 40),Z780⟩,⟨Z1828,(R (R Z5121 u20 20) u84 84),Z1828,Z1828⟩,⟨(R u56 Z2830 56),Z6713,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3803,(R Z7058 u28 28),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R Z7080 u80 80),(R u65 Z20 65)⟩,⟨Z864,Z4506,(R Z7689 u28 28),Z864⟩,⟨Z1863,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),Z1863,Z1863⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),Z6737,(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4060 u90 90),Z7219,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),(R Z4741 u106 106),(R Z7819 u44 44),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),(R (R Z5313 u90 90) u91 91),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3233 u64 64),Z6818,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4192 u90 90),(R Z7359 u28 28),(R u65 Z431 65)⟩,⟨(R Z1471 u30 30),Z4923,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2448 u107 107),(R Z5483 u91 91),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3471,(R Z6896 u40 40),Z3471,Z3471⟩⟩,⟨⟨Z635,(R (R Z4336 u91 91) u107 107),(R Z7512 u28 28),Z635⟩,⟨(R u65 Z1703 65),(R (R Z5071 u20 20) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2658,(R Z5824 u117 117),Z2658,Z2658⟩,⟨Z3661,(R Z6988 u44 44),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3883,(R Z7129 u28 28),(R u1 Z37 1)⟩,⟨(R Z938 u20 20),(R (R Z4575 u106 106) u117 117),(R Z7725 u40 40),(R Z938 u20 20)⟩,⟨Z1919,(R (R Z5166 u20 20) u84 84),Z1919,Z1919⟩,⟨(R u57 Z2948 57),Z6756,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4108 u117 117),(R (R Z7253 u28 28) u44 44),(R u7 Z312 7)⟩,⟨(R u71 Z1175 71),(R (R Z4762 u20 20) u84 84),(R Z7851 u44 44),(R u71 Z1175 71)⟩,⟨Z2207,(R Z5351 u90 90),Z2207,Z2207⟩,⟨Z3325,Z6837,Z3325,Z3325⟩⟩,⟨⟨(R Z488 u106 106),Z4227,(R Z7404 u80 80),(R Z488 u106 106)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z4951 u90 90),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2507,(R Z5550 u106 106),Z2507,Z2507⟩,⟨Z3527,Z6920,Z3527,Z3527⟩⟩,⟨⟨Z683,Z4372,(R Z7559 u40 40),Z683⟩,⟨Z1757,(R (R (R Z5088 u20 20) u84 84) u91 91),Z1757,Z1757⟩,⟨Z2694,Z6107,Z2694,Z2694⟩,⟨Z3722,(R Z7018 u44 44),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3976,Z7155,(R u65 Z69 65)⟩,⟨Z1049,Z4624,(R (R Z7750 u28 28) u44 44),Z1049⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R (R Z5189 u20 20) u84 84) u117 117),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u57 Z3022 57),(R Z6779 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4136 u20 20) u84 84),(R (R Z7283 u40 40) u44 44),(R u71 Z330 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z4800 u91 91),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2316 u46 46),(R (R Z5385 u90 90) u107 107),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3376,Z6856,Z3376,Z3376⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z4262 u90 90),(R (R Z7440 u44 44) u80 80),(R (R Z543 u91 91) u107 107)⟩,⟨Z1594,(R Z4987 u117 117),Z1594,Z1594⟩,⟨Z2579,Z5632,Z2579,Z2579⟩,⟨Z3574,(R Z6939 u80 80),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z745 71),(R Z4407 u117 117),(R Z7601 u44 44),(R u71 Z745 71)⟩,⟨Z1787,(R (R Z5107 u20 20) u84 84),Z1787,Z1787⟩,⟨(R u62 Z2777 62),(R Z6435 u44 44),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3764,Z7041,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z163,(R Z4014 u107 107),Z7185,Z163⟩,⟨(R Z1101 u30 30),(R Z4696 u117 117),(R Z7777 u40 40),(R Z1101 u30 30)⟩,⟨(R u71 Z2022 71),Z5262,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3106,Z6799,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4166 u20 20) u84 84),(R Z7305 u80 80),(R u71 Z370 71)⟩,⟨Z1361,(R (R Z4904 u20 20) u84 84),Z1361,Z1361⟩,⟨Z2408,(R Z5437 u91 91),Z2408,Z2408⟩,⟨Z3430,(R Z6878 u44 44),Z3430,Z3430⟩⟩,⟨⟨Z588,(R Z4306 u90 90),(R Z7468 u80 80),Z588⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5043 u117 117),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2632,(R Z5739 u117 117),Z2632,Z2632⟩,⟨Z3618,Z6963,Z3618,Z3618⟩⟩,⟨⟨(R u1 Z817 1),Z4446,Z7631,(R u1 Z817 1)⟩,⟨Z1845,(R (R Z5126 u20 20) u84 84),Z1845,Z1845⟩,⟨Z2838,Z6717,Z2838,Z2838⟩,⟨Z3818,Z7062,Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3827,Z7067,(R u1 Z5 1)⟩,⟨(R u1 Z827 1),Z4462,(R Z7643 u28 28),(R u1 Z827 1)⟩,⟨Z1851,(R (R Z5131 u20 20) u84 84),Z1851,Z1851⟩,⟨Z2869,Z6722,Z2869,Z2869⟩⟩,⟨⟨Z189,Z4026,(R Z7193 u80 80),Z189⟩,⟨Z1108,(R Z4716 u117 117),(R Z7791 u44 44),Z1108⟩,⟨Z2069,(R Z5279 u107 107),Z2069,Z2069⟩,⟨(R (R Z3120 u122 122) u128 128),Z6807,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4174 u20 20) u84 84) u117 117),(R Z7328 u44 44),(R u1 Z396 1)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R Z4909 u20 20) u84 84),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2418,(R (R (R Z5464 u91 91) u106 106) u107 107),Z2418,Z2418⟩,⟨Z3445,Z6885,Z3445,Z3445⟩⟩,⟨⟨Z596,(R Z4315 u91 91),(R (R (R Z7479 u40 40) u44 44) u80 80),Z596⟩,⟨(R u1 Z1672 1),(R (R Z5059 u20 20) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2643,(R Z5762 u106 106),Z2643,Z2643⟩,⟨Z3635,Z6969,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3868,(R Z7091 u44 44),(R u65 Z25 65)⟩,⟨(R Z887 u20 20),Z4528,Z7698,(R Z887 u20 20)⟩,⟨Z1868,(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),Z1868,Z1868⟩,⟨(R u57 Z2935 57),(R Z6744 u44 44),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z268,Z4076,Z7235,Z268⟩,⟨(R u7 Z1148 7),Z4750,(R Z7829 u44 44),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),(R (R Z5319 u90 90) u91 91),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3257,Z6823,Z3257,Z3257⟩⟩,⟨⟨Z450,Z4203,Z7377,Z450⟩,⟨(R u94 Z1479 94),Z4932,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2454,(R (R Z5504 u91 91) u117 117),Z2454,Z2454⟩,⟨Z3495,Z6901,Z3495,Z3495⟩⟩,⟨⟨Z649,(R Z4343 u91 91),Z7520,Z649⟩,⟨Z1723,(R (R (R Z5076 u20 20) u84 84) u90 90),Z1723,Z1723⟩,⟨Z2663,(R Z5858 u117 117),Z2663,Z2663⟩,⟨Z3675,(R (R Z6996 u28 28) u40 40),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3899,(R Z7135 u28 28),(R u1 Z42 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4587 u106 106),(R Z7734 u28 28),(R (R Z964 u84 84) u91 91)⟩,⟨Z1931,(R (R Z5172 u20 20) u84 84),Z1931,Z1931⟩,⟨(R u121 Z2962 121),Z6761,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4122 u20 20) u84 84),(R Z7261 u44 44),(R u71 Z318 71)⟩,⟨Z1196,(R Z4768 u90 90),Z1196,Z1196⟩,⟨Z2286,(R (R Z5363 u90 90) u106 106),Z2286,Z2286⟩,⟨Z3339,(R (R Z6843 u28 28) u40 40),Z3339,Z3339⟩⟩,⟨⟨Z493,(R Z4240 u117 117),(R Z7415 u80 80),Z493⟩,⟨Z1557,(R Z4958 u91 91),Z1557,Z1557⟩,⟨(R u57 Z2521 57),Z5576,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3546,Z6926,Z3546,Z3546⟩⟩,⟨⟨Z705,(R Z4384 u106 106),(R Z7583 u40 40),Z705⟩,⟨(R Z1763 u106 106),(R (R (R Z5094 u20 20) u84 84) u91 91),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6199,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3739,Z7025,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3988 u90 90),(R Z7165 u40 40),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1075 u117 117),Z4654,(R (R (R Z7759 u28 28) u40 40) u44 44),(R Z1075 u117 117)⟩,⟨(R u7 Z1995 7),(R Z5203 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3033 57),(R Z6784 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4144 u20 20) u84 84),(R Z7289 u44 44),(R u7 Z335 7)⟩,⟨(R u57 Z1245 57),(R Z4834 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2339,(R Z5418 u91 91),Z2339,Z2339⟩,⟨Z3386,Z6863,Z3386,Z3386⟩⟩,⟨⟨Z548,(R (R Z4274 u90 90) u106 106),(R (R (R Z7448 u28 28) u40 40) u80 80),Z548⟩,⟨Z1603,(R (R Z5017 u106 106) u117 117),Z1603,Z1603⟩,⟨Z2602,Z5646,Z2602,Z2602⟩,⟨Z3593,(R Z6944 u80 80),Z3593,Z3593⟩⟩,⟨⟨(R Z754 u80 80),Z4419,Z7610,(R Z754 u80 80)⟩,⟨Z1814,(R (R Z5113 u20 20) u84 84),Z1814,Z1814⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6543 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3782,(R Z7048 u40 40),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3833,(R Z7073 u80 80),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),Z4470,Z7657,(R u65 Z845 65)⟩,⟨Z1856,(R (R Z5136 u20 20) u84 84),Z1856,Z1856⟩,⟨(R (R Z2875 u117 117) u120 120),(R Z6727 u44 44),(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩⟩,⟨⟨Z194,Z4046,(R (R Z7198 u44 44) u80 80),Z194⟩,⟨(R u94 Z1116 94),Z4732,(R Z7799 u44 44),(R u94 Z1116 94)⟩,⟨Z2078,Z5286,Z2078,Z2078⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6811,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4183 u20 20) u84 84),Z7337,(R u65 Z418 65)⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R Z4914 u20 20) u84 84),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2426,(R (R Z5472 u91 91) u106 106),Z2426,Z2426⟩,⟨Z3452,Z6889,Z3452,Z3452⟩⟩,⟨⟨Z609,(R Z4320 u91 91),(R Z7488 u80 80),Z609⟩,⟨(R u65 Z1689 65),(R (R (R Z5063 u20 20) u84 84) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2647,(R Z5782 u106 106),Z2647,Z2647⟩,⟨Z3647,(R Z6977 u40 40),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3876,Z7100,(R u65 Z29 65)⟩,⟨(R Z913 u84 84),(R (R Z4555 u106 106) u107 107),(R Z7707 u40 40),(R Z913 u84 84)⟩,⟨Z1885,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1885,Z1885⟩,⟨(R u57 Z2941 57),(R Z6749 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z288,(R Z4084 u106 106),(R Z7243 u40 40),Z288⟩,⟨(R u71 Z1163 71),(R (R Z4754 u20 20) u84 84),(R Z7834 u40 40),(R u71 Z1163 71)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5329 u90 90),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6829 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z456,(R Z4215 u106 106),(R Z7390 u40 40),Z456⟩,⟨Z1487,(R Z4939 u90 90),Z1487,Z1487⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),(R Z5512 u107 107),(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,⟨Z3503,Z6909,Z3503,Z3503⟩⟩,⟨⟨Z653,(R (R Z4356 u91 91) u117 117),(R Z7534 u40 40),Z653⟩,⟨Z1729,(R (R (R Z5080 u20 20) u84 84) u90 90),Z1729,Z1729⟩,⟨(R u56 Z2667 56),Z6001,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3710,(R Z7004 u40 40),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3915 u91 91),Z7145,(R u65 Z62 65)⟩,⟨Z1024,(R Z4596 u107 107),(R Z7739 u28 28),Z1024⟩,⟨Z1954,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1954,Z1954⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6769 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z7268 u44 44),(R u71 Z322 71)⟩,⟨(R Z1203 u20 20),Z4778,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2290 u106 106) u107 107),(R (R Z5374 u90 90) u106 106),(R (R Z2290 u106 106) u107 107),(R (R Z2290 u106 106) u107 107)⟩,⟨Z3353,Z6848,Z3353,Z3353⟩⟩,⟨⟨Z509,Z4252,(R Z7421 u80 80),Z509⟩,⟨Z1574,(R Z4965 u91 91),Z1574,Z1574⟩,⟨(R u121 Z2542 121),Z5607,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3563,Z6931,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z714 7),Z4390,(R Z7590 u28 28),(R u7 Z714 7)⟩,⟨Z1767,(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),Z1767,Z1767⟩,⟨Z2732,(R Z6299 u80 80),Z2732,Z2732⟩,⟨Z3756,(R Z7031 u44 44),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3996,Z7170,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1080,Z4672,(R (R Z7763 u28 28) u44 44),Z1080⟩,⟨(R u71 Z2010 71),(R Z5216 u91 91),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3055 121),(R (R Z6788 u40 40) u80 80),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4151 u20 20) u84 84) u106 106),(R (R Z7297 u28 28) u80 80),(R u7 Z340 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z4864 u106 106) u117 117),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5423 u91 91),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3413,Z6867,Z3413,Z3413⟩⟩,⟨⟨Z574,(R Z4282 u90 90),(R (R Z7456 u40 40) u80 80),Z574⟩,⟨Z1614,Z5029,Z1614,Z1614⟩,⟨(R (R Z2611 u118 118) u122 122),Z5696,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3609,Z6952,Z3609,Z3609⟩⟩,⟨⟨Z777,(R Z4431 u106 106),(R Z7618 u40 40),Z777⟩,⟨Z1818,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1818,Z1818⟩,⟨Z2825,Z6593,Z2825,Z2825⟩,⟨Z3787,(R Z7053 u80 80),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3858,(R (R Z7077 u40 40) u80 80),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),Z4488,(R Z7669 u44 44),(R u65 Z853 65)⟩,⟨Z1860,(R (R Z5142 u20 20) u84 84),Z1860,Z1860⟩,⟨(R u56 Z2882 56),Z6732,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4056,(R Z7210 u40 40),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),Z4738,(R Z7812 u44 44),(R u7 Z1132 7)⟩,⟨(R Z2082 u120 120),(R Z5299 u117 117),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3211,Z6815,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4188 u20 20) u84 84),(R Z7353 u28 28),(R u65 Z427 65)⟩,⟨Z1464,(R (R Z4919 u20 20) u84 84),Z1464,Z1464⟩,⟨Z2435,(R (R Z5479 u91 91) u107 107),Z2435,Z2435⟩,⟨Z3458,Z6893,Z3458,Z3458⟩⟩,⟨⟨Z625,(R (R Z4332 u91 91) u106 106),Z7505,Z625⟩,⟨(R u65 Z1698 65),(R (R Z5067 u20 20) u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2652,(R Z5810 u107 107),Z2652,Z2652⟩,⟨Z3653,Z6984,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3880,Z7121,(R u65 Z33 65)⟩,⟨Z928,(R Z4564 u106 106),(R Z7714 u44 44),Z928⟩,⟨Z1897,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1897,Z1897⟩,⟨(R u57 Z2945 57),Z6753,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4092,(R Z7250 u28 28),(R u7 Z304 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z4759 u20 20) u84 84) u107 107),(R (R Z7845 u40 40) u44 44),(R u71 Z1171 71)⟩,⟨Z2200,(R Z5339 u90 90),Z2200,Z2200⟩,⟨Z3321,Z6833,Z3321,Z3321⟩⟩,⟨⟨Z462,(R Z4220 u107 107),(R Z7400 u80 80),Z462⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z4944 u90 90),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z5541,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3519,Z6914,Z3519,Z3519⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4367 u91 91),(R Z7547 u40 40),(R (R Z675 u30 30) u46 46)⟩,⟨Z1744,(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),Z1744,Z1744⟩,⟨(R u56 Z2677 56),Z6049,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3716,(R Z7012 u44 44),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3966,Z7152,(R u65 Z66 65)⟩,⟨Z1041,(R Z4614 u107 107),(R (R Z7744 u28 28) u44 44),Z1041⟩,⟨(R Z1972 u110 110),(R (R Z5185 u20 20) u84 84),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z3019 57),Z6773,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4132 u20 20) u84 84) u91 91),(R Z7274 u44 44),(R u71 Z327 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z4794 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2295,(R (R Z5380 u90 90) u106 106),Z2295,Z2295⟩,⟨Z3372,(R Z6852 u44 44),Z3372,Z3372⟩⟩,⟨⟨Z518,(R Z4258 u90 90),(R Z7436 u80 80),Z518⟩,⟨Z1583,Z4978,Z1583,Z1583⟩,⟨Z2570,Z5626,Z2570,Z2570⟩,⟨Z3569,(R (R Z6936 u28 28) u80 80),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z723 7),Z4399,(R Z7594 u28 28),(R u7 Z723 7)⟩,⟨Z1773,(R (R Z5103 u20 20) u84 84),Z1773,Z1773⟩,⟨Z2743,(R Z6409 u28 28),Z2743,Z2743⟩,⟨Z3760,(R Z7038 u80 80),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z156,Z4002,Z7181,Z156⟩,⟨Z1089,Z4688,(R Z7768 u28 28),Z1089⟩,⟨(R u71 Z2018 71),Z5236,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6794,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4158 u20 20) u84 84),(R Z7301 u80 80),(R u71 Z364 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z4875 u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2404,(R Z5432 u91 91),Z2404,Z2404⟩,⟨Z3425,(R Z6875 u40 40),Z3425,Z3425⟩⟩,⟨⟨Z582,(R Z4292 u90 90),(R (R Z7464 u44 44) u80 80),Z582⟩,⟨(R u94 Z1633 94),Z5034,(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨Z2620,(R Z5703 u117 117),Z2620,Z2620⟩,⟨Z3615,Z6959,Z3615,Z3615⟩⟩,⟨⟨Z783,(R Z4436 u107 107),(R Z7627 u44 44),Z783⟩,⟨Z1834,(R (R Z5122 u20 20) u84 84),Z1834,Z1834⟩,⟨(R u56 Z2832 56),Z6714,(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3805,Z7059,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,(R Z7081 u80 80),(R u65 Z21 65)⟩,⟨Z869,Z4510,(R Z7690 u28 28),Z869⟩,⟨Z1864,(R (R (R Z5149 u20 20) u84 84) u106 106),Z1864,Z1864⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6738 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4062 u91 91),(R Z7222 u40 40),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),Z4743,(R (R Z7823 u40 40) u44 44),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),(R (R Z5314 u90 90) u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3234 u64 64),(R Z6819 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z436,(R Z4195 u91 91),Z7363,Z436⟩,⟨(R Z1472 u30 30),Z4926,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2449 u107 107),(R Z5486 u91 91),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3472,(R Z6897 u44 44),Z3472,Z3472⟩⟩,⟨⟨Z641,(R Z4338 u91 91),Z7514,Z641⟩,⟨(R u65 Z1704 65),(R (R Z5072 u20 20) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2659,(R Z5839 u117 117),Z2659,Z2659⟩,⟨Z3663,Z6989,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3884,(R Z7130 u28 28),(R u1 Z38 1)⟩,⟨(R Z940 u20 20),(R (R Z4576 u106 106) u117 117),(R Z7727 u44 44),(R Z940 u20 20)⟩,⟨(R Z1920 u117 117),(R (R Z5167 u20 20) u84 84),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2955 121),Z6757,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4114,(R Z7254 u28 28),(R u7 Z314 7)⟩,⟨Z1177,(R (R Z4763 u20 20) u84 84),Z7852,Z1177⟩,⟨(R Z2210 u44 44),(R Z5352 u90 90),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3326,(R Z6839 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4228,(R (R Z7406 u40 40) u80 80),(R (R Z489 u90 90) u106 106)⟩,⟨(R u94 (R Z1547 u90 90) 94),(R Z4952 u91 91),(R u94 (R Z1547 u90 90) 94),(R u94 (R Z1547 u90 90) 94)⟩,⟨(R u57 Z2509 57),(R Z5558 u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3530,(R Z6922 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u94 Z684 94),Z4374,(R Z7561 u44 44),(R u94 Z684 94)⟩,⟨(R Z1759 u106 106),(R (R (R Z5089 u20 20) u84 84) u91 91),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2695,(R Z6111 u80 80),Z2695,Z2695⟩,⟨Z3733,Z7019,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3978 u20 20) u84 84),(R Z7158 u40 40),(R u65 Z70 65)⟩,⟨Z1070,(R Z4636 u117 117),(R Z7751 u28 28),Z1070⟩,⟨Z1977,(R (R Z5198 u90 90) u106 106),Z1977,Z1977⟩,⟨(R u57 Z3029 57),(R Z6780 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4138 u20 20) u84 84),(R Z7284 u40 40),(R u71 Z331 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z4803 u91 91) u106 106),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2318 u46 46),(R Z5391 u90 90),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3380,Z6857,Z3380,Z3380⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z4263 u90 90),(R Z7442 u80 80),(R (R Z544 u91 91) u107 107)⟩,⟨Z1595,Z4990,Z1595,Z1595⟩,⟨Z2581,(R Z5634 u117 117),Z2581,Z2581⟩,⟨Z3575,(R Z6940 u80 80),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z746 71),(R Z4408 u117 117),Z7602,(R u71 Z746 71)⟩,⟨Z1788,(R (R Z5108 u20 20) u84 84),Z1788,Z1788⟩,⟨(R u62 Z2780 62),(R Z6493 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3775,Z7042,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4018,(R Z7188 u80 80),(R Z164 u20 20)⟩,⟨(R Z1102 u30 30),Z4702,(R Z7778 u44 44),(R Z1102 u30 30)⟩,⟨(R u71 Z2023 71),(R Z5264 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3107,Z6800,Z3107,Z3107⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4168 u20 20) u84 84),Z7313,(R Z386 u80 80)⟩,⟨(R Z1363 u28 28),(R (R (R Z4905 u20 20) u84 84) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2409,(R Z5438 u91 91),Z2409,Z2409⟩,⟨Z3433,(R Z6879 u44 44),Z3433,Z3433⟩⟩,⟨⟨Z592,(R Z4308 u90 90),(R (R Z7469 u40 40) u80 80),Z592⟩,⟨Z1659,(R Z5047 u117 117),Z1659,Z1659⟩,⟨Z2634,(R Z5743 u117 117),Z2634,Z2634⟩,⟨Z3619,Z6965,Z3619,Z3619⟩⟩,⟨⟨(R u1 Z819 1),Z4447,(R Z7633 u28 28),(R u1 Z819 1)⟩,⟨Z1846,(R (R Z5127 u20 20) u84 84),Z1846,Z1846⟩,⟨Z2842,Z6718,Z2842,Z2842⟩,⟨Z3821,(R Z7063 u40 40),Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3829,(R Z7070 u80 80),(R u1 Z6 1)⟩,⟨(R u1 Z830 1),Z4464,(R (R Z7647 u28 28) u40 40),(R u1 Z830 1)⟩,⟨Z1852,(R (R Z5132 u20 20) u84 84),Z1852,Z1852⟩,⟨(R (R Z2872 u117 117) u120 120),Z6724,(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩⟩,⟨⟨(R Z190 u84 84),Z4030,(R Z7194 u80 80),(R Z190 u84 84)⟩,⟨(R u94 Z1110 94),(R Z4719 u117 117),(R Z7792 u44 44),(R u94 Z1110 94)⟩,⟨Z2071,(R Z5280 u107 107),Z2071,Z2071⟩,⟨(R (R Z3123 u122 122) u128 128),(R Z6808 u28 28),(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4175 u20 20) u84 84) u117 117),Z7329,(R u1 Z398 1)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z4911 u20 20) u84 84) u106 106),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2423,(R (R Z5465 u91 91) u106 106),Z2423,Z2423⟩,⟨Z3446,(R Z6886 u80 80),Z3446,Z3446⟩⟩,⟨⟨(R Z597 u80 80),(R Z4316 u91 91),(R (R Z7481 u40 40) u80 80),(R Z597 u80 80)⟩,⟨(R u1 Z1674 1),(R (R Z5060 u20 20) u84 84),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2644,(R Z5763 u106 106),Z2644,Z2644⟩,⟨Z3642,(R Z6972 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3873,Z7092,(R u65 Z26 65)⟩,⟨(R Z888 u20 20),Z4530,Z7699,(R Z888 u20 20)⟩,⟨Z1870,(R (R (R Z5155 u20 20) u84 84) u106 106),Z1870,Z1870⟩,⟨(R u57 Z2938 57),Z6745,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z269,Z4078,(R Z7238 u28 28),Z269⟩,⟨(R u7 Z1149 7),(R (R Z4751 u20 20) u84 84),Z7830,(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),(R (R Z5322 u90 90) u91 91),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6824 u40 40),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z452,Z4204,(R Z7378 u40 40),Z452⟩,⟨(R u94 Z1481 94),(R Z4933 u117 117),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R Z5505 u91 91) u117 117),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3498,(R Z6902 u80 80),Z3498,Z3498⟩⟩,⟨⟨Z650,(R Z4350 u91 91),(R Z7523 u28 28),Z650⟩,⟨Z1724,(R (R (R Z5077 u20 20) u84 84) u90 90),Z1724,Z1724⟩,⟨Z2664,Z5963,Z2664,Z2664⟩,⟨Z3677,(R Z6998 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3903 u20 20) u84 84),(R Z7136 u28 28),(R u1 Z43 1)⟩,⟨(R Z966 u84 84),(R Z4590 u107 107),(R (R Z7736 u28 28) u40 40),(R Z966 u84 84)⟩,⟨Z1934,(R (R Z5173 u20 20) u84 84),Z1934,Z1934⟩,⟨(R u121 Z2963 121),Z6762,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4123 u20 20) u84 84),Z7262,(R u71 Z319 71)⟩,⟨(R u56 Z1197 56),Z4773,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2287,(R Z5367 u90 90),Z2287,Z2287⟩,⟨Z3341,(R (R Z6844 u28 28) u44 44),Z3341,Z3341⟩⟩,⟨⟨Z499,Z4246,(R Z7416 u80 80),Z499⟩,⟨Z1560,(R Z4959 u91 91),Z1560,Z1560⟩,⟨(R u57 Z2522 57),Z5580,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3547,(R Z6927 u40 40),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z707 7),(R Z4386 u107 107),(R Z7584 u44 44),(R u7 Z707 7)⟩,⟨(R Z1764 u106 106),(R (R (R Z5095 u20 20) u84 84) u91 91),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6219 u44 44),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3741,(R Z7028 u40 40),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3990 u91 91),(R Z7166 u40 40),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,(R Z4659 u117 117),(R (R Z7760 u28 28) u40 40),Z1076⟩,⟨(R u7 Z1996 7),(R Z5208 u91 91),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3034 57),(R Z6785 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4146 u20 20) u84 84),(R Z7293 u80 80),(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),Z4848,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5420 u91 91),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3388,(R Z6864 u40 40),Z3388,Z3388⟩⟩,⟨⟨Z551,(R (R Z4276 u90 90) u106 106),(R (R (R Z7449 u28 28) u44 44) u80 80),Z551⟩,⟨(R Z1604 u91 91),(R Z5020 u106 106),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z5648 u117 117),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3594,Z6946,Z3594,Z3594⟩⟩,⟨⟨Z770,Z4422,(R Z7613 u40 40),Z770⟩,⟨(R Z1815 u107 107),(R (R Z5114 u20 20) u84 84),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 Z2789 62),(R (R Z6549 u28 28) u40 40),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3783,(R Z7049 u44 44),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3835,(R Z7074 u80 80),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),(R Z4478 u107 107),Z7659,(R u65 Z847 65)⟩,⟨Z1857,(R (R Z5137 u20 20) u84 84),Z1857,Z1857⟩,⟨(R Z2876 u120 120),Z6728,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4050 u20 20) u84 84),(R Z7199 u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u94 Z1119 94),(R (R Z4733 u20 20) u84 84),(R (R Z7808 u40 40) u44 44),(R u94 Z1119 94)⟩,⟨(R Z2079 u120 120),Z5287,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6812,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4184 u20 20) u84 84),(R Z7338 u40 40),(R u65 Z421 65)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z4915 u20 20) u84 84),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2427,(R (R Z5473 u91 91) u107 107),Z2427,Z2427⟩,⟨Z3454,Z6890,Z3454,Z3454⟩⟩,⟨⟨Z615,(R Z4322 u91 91),(R Z7491 u28 28),Z615⟩,⟨(R u65 Z1692 65),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2648,(R (R Z5784 u106 106) u117 117),Z2648,Z2648⟩,⟨Z3649,(R Z6978 u44 44),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3877,(R Z7102 u40 40),(R u65 Z30 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4556 u106 106) u107 107),(R Z7708 u44 44),(R (R Z914 u84 84) u90 90)⟩,⟨Z1893,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1893,Z1893⟩,⟨(R u57 Z2942 57),Z6750,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z294,(R Z4086 u107 107),(R Z7244 u44 44),Z294⟩,⟨(R u71 Z1165 71),(R (R Z4755 u20 20) u84 84),(R Z7838 u44 44),(R u71 Z1165 71)⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z5330 u90 90) u106 106),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3317,Z6830,Z3317,Z3317⟩⟩,⟨⟨Z459,(R Z4216 u106 106),Z7396,Z459⟩,⟨(R Z1499 u125 125),(R Z4940 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),Z5515,(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3505,Z6911,Z3505,Z3505⟩⟩,⟨⟨Z654,(R Z4362 u91 91),(R Z7541 u40 40),Z654⟩,⟨Z1734,(R (R (R Z5081 u20 20) u84 84) u90 90),Z1734,Z1734⟩,⟨Z2669,(R Z6011 u40 40),Z2669,Z2669⟩,⟨Z3712,Z7006,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3919,(R Z7147 u40 40),(R u65 Z63 65)⟩,⟨Z1025,(R Z4598 u107 107),(R Z7740 u28 28),Z1025⟩,⟨Z1957,(R (R Z5181 u20 20) u84 84),Z1957,Z1957⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6770,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4128 u20 20) u84 84) u90 90),Z7269,(R u71 Z324 71)⟩,⟨Z1210,Z4779,Z1210,Z1210⟩,⟨(R (R Z2291 u106 106) u107 107),(R (R Z5376 u90 90) u106 106),(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,⟨Z3355,Z6849,Z3355,Z3355⟩⟩,⟨⟨Z512,(R (R Z4254 u90 90) u91 91),(R Z7427 u80 80),Z512⟩,⟨Z1576,Z4966,Z1576,Z1576⟩,⟨(R u121 Z2547 121),(R Z5617 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3564,(R Z6933 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z716 7),Z4391,(R Z7591 u28 28),(R u7 Z716 7)⟩,⟨Z1768,(R (R (R Z5100 u20 20) u84 84) u91 91),Z1768,Z1768⟩,⟨Z2735,(R Z6321 u80 80),Z2735,Z2735⟩,⟨Z3757,Z7035,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3998,(R Z7173 u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,Z4676,(R (R Z7764 u28 28) u44 44),Z1082⟩,⟨(R u71 Z2012 71),(R Z5217 u91 91),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3071,(R (R Z6789 u44 44) u80 80),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4152 u20 20) u84 84) u106 106),(R Z7298 u80 80),(R u7 Z342 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z4867 u106 106),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2347 u125 125),(R Z5425 u91 91),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3415,Z6868,Z3415,Z3415⟩⟩,⟨⟨Z575,(R Z4283 u90 90),(R Z7459 u80 80),Z575⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5030,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z5698 u117 117),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3611,(R Z6954 u40 40),Z3611,Z3611⟩⟩,⟨⟨Z778,(R Z4432 u106 106),(R (R Z7623 u40 40) u44 44),Z778⟩,⟨Z1821,(R (R Z5119 u20 20) u84 84),Z1821,Z1821⟩,⟨(R u56 Z2826 56),(R (R Z6675 u40 40) u44 44),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3789,Z7055,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R (R Z7078 u44 44) u80 80),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),Z4490,(R Z7683 u44 44),(R u65 Z854 65)⟩,⟨Z1861,(R (R Z5143 u20 20) u84 84),Z1861,Z1861⟩,⟨(R u56 Z2885 56),(R Z6733 u80 80),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4058 u90 90),(R Z7211 u44 44),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),Z4739,(R Z7813 u44 44),(R u7 Z1135 7)⟩,⟨Z2083,(R Z5303 u117 117),Z2083,Z2083⟩,⟨Z3231,Z6816,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z428 65),(R Z4190 u90 90),(R Z7355 u28 28),(R u65 Z428 65)⟩,⟨(R Z1469 u30 30),(R (R Z4920 u20 20) u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2437,(R (R Z5480 u91 91) u107 107),Z2437,Z2437⟩,⟨Z3469,Z6894,Z3469,Z3469⟩⟩,⟨⟨Z629,(R (R Z4334 u91 91) u107 107),(R Z7508 u44 44),Z629⟩,⟨(R u65 Z1700 65),(R (R Z5068 u20 20) u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2656,Z5817,Z2656,Z2656⟩,⟨Z3654,Z6985,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R Z7123 u40 40),(R u65 Z34 65)⟩,⟨Z932,(R Z4566 u106 106),(R Z7718 u40 40),Z932⟩,⟨Z1898,(R (R (R Z5164 u20 20) u84 84) u107 107),Z1898,Z1898⟩,⟨(R u57 Z2946 57),(R Z6754 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4104,(R Z7251 u28 28),(R u7 Z305 7)⟩,⟨(R u71 Z1172 71),(R (R Z4760 u20 20) u84 84),(R Z7846 u40 40),(R u71 Z1172 71)⟩,⟨Z2202,(R (R Z5342 u90 90) u106 106),Z2202,Z2202⟩,⟨Z3322,(R Z6834 u40 40),Z3322,Z3322⟩⟩,⟨⟨Z467,Z4223,(R (R Z7401 u28 28) u80 80),Z467⟩,⟨(R u126 (R u94 Z1541 94) 126),(R Z4947 u90 90),(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),(R Z5543 u106 106),(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,⟨Z3521,Z6916,Z3521,Z3521⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4370,(R Z7548 u44 44),(R (R Z676 u30 30) u46 46)⟩,⟨Z1750,(R (R (R Z5086 u20 20) u84 84) u90 90),Z1750,Z1750⟩,⟨(R u56 Z2678 56),Z6051,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3718,Z7016,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3967,(R Z7153 u40 40),(R u65 Z67 65)⟩,⟨Z1044,(R Z4618 u107 107),(R Z7745 u28 28),Z1044⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5186 u20 20) u84 84),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z3020 57),(R Z6774 u40 40),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4134 u20 20) u84 84),Z7275,(R u71 Z328 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z4795 u90 90) u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2306,(R (R Z5381 u90 90) u106 106),Z2306,Z2306⟩,⟨Z3373,Z6853,Z3373,Z3373⟩⟩,⟨⟨Z519,(R Z4259 u90 90),(R Z7437 u80 80),Z519⟩,⟨Z1588,(R Z4981 u106 106),Z1588,Z1588⟩,⟨Z2572,Z5627,Z2572,Z2572⟩,⟨Z3570,(R Z6937 u80 80),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z725 7),Z4402,(R Z7595 u28 28),(R u7 Z725 7)⟩,⟨Z1779,(R (R (R Z5105 u20 20) u84 84) u106 106),Z1779,Z1779⟩,⟨Z2744,(R Z6411 u28 28),Z2744,Z2744⟩,⟨Z3762,Z7039,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z159,(R Z4010 u106 106),(R Z7183 u40 40),Z159⟩,⟨(R Z1098 u30 30),Z4690,(R Z7772 u44 44),(R Z1098 u30 30)⟩,⟨(R u71 Z2019 71),Z5239,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6795,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4160 u20 20) u84 84),(R (R Z7302 u40 40) u80 80),(R u71 Z366 71)⟩,⟨Z1355,(R Z4885 u117 117),Z1355,Z1355⟩,⟨Z2406,(R (R Z5433 u91 91) u106 106),Z2406,Z2406⟩,⟨Z3427,(R Z6876 u40 40),Z3427,Z3427⟩⟩,⟨⟨Z586,(R Z4294 u90 90),(R Z7465 u80 80),Z586⟩,⟨Z1637,Z5037,Z1637,Z1637⟩,⟨Z2623,(R Z5704 u117 117),Z2623,Z2623⟩,⟨Z3616,(R Z6961 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z811,Z4438,(R Z7628 u44 44),Z811⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R (R Z5123 u20 20) u84 84) u117 117),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u56 Z2834 56),Z6715,(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z3806,Z7060,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,Z7084,(R u65 Z22 65)⟩,⟨Z873,(R Z4514 u106 106),(R (R Z7692 u28 28) u40 40),Z873⟩,⟨Z1865,(R (R (R Z5150 u20 20) u84 84) u106 106),Z1865,Z1865⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),Z6740,(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩⟩,⟨⟨Z247,Z4068,(R Z7223 u44 44),Z247⟩,⟨(R u7 Z1143 7),Z4745,(R Z7825 u40 40),(R u7 Z1143 7)⟩,⟨(R u57 Z2097 57),(R (R Z5316 u90 90) u91 91),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3254,Z6820,Z3254,Z3254⟩⟩,⟨⟨Z440,(R Z4196 u91 91),Z7369,Z440⟩,⟨(R u94 Z1474 94),(R Z4927 u106 106),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R Z2450 u107 107),(R (R Z5490 u91 91) u117 117),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3488,Z6898,Z3488,Z3488⟩⟩,⟨⟨Z644,(R Z4339 u91 91),Z7515,Z644⟩,⟨Z1712,(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),Z1712,Z1712⟩,⟨Z2660,(R Z5843 u117 117),Z2660,Z2660⟩,⟨Z3665,Z6990,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R (R Z7132 u28 28) u40 40),(R u1 Z39 1)⟩,⟨(R Z942 u20 20),(R Z4582 u106 106),(R Z7728 u44 44),(R Z942 u20 20)⟩,⟨(R Z1921 u117 117),(R (R (R Z5168 u20 20) u84 84) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2956 121),Z6758,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4116,(R Z7255 u28 28),(R u7 Z315 7)⟩,⟨Z1182,(R (R (R Z4764 u20 20) u84 84) u117 117),Z1182,Z1182⟩,⟨(R Z2212 u44 44),(R (R Z5353 u90 90) u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3333,(R Z6840 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4231,(R (R Z7407 u44 44) u80 80),(R (R Z490 u90 90) u106 106)⟩,⟨Z1553,(R Z4953 u91 91),Z1553,Z1553⟩,⟨(R u57 Z2512 57),Z5560,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3531,Z6923,Z3531,Z3531⟩⟩,⟨⟨(R u94 Z686 94),Z4375,(R Z7562 u44 44),(R u94 Z686 94)⟩,⟨(R Z1760 u106 106),(R (R (R Z5090 u20 20) u84 84) u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2700,(R Z6131 u28 28),Z2700,Z2700⟩,⟨Z3735,Z7020,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3983,Z7160,(R u65 Z71 65)⟩,⟨(R Z1072 u117 117),Z4644,(R Z7752 u28 28),(R Z1072 u117 117)⟩,⟨(R u7 Z1990 7),(R (R Z5199 u90 90) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3030 57),(R Z6781 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4139 u20 20) u84 84),(R Z7285 u40 40),(R u71 Z332 71)⟩,⟨(R u57 Z1239 57),(R (R Z4804 u91 91) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2320 u46 46),(R Z5392 u90 90),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3382,(R Z6858 u40 40),Z3382,Z3382⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4264 u90 90),(R (R Z7444 u28 28) u80 80),(R (R Z545 u91 91) u107 107)⟩,⟨(R Z1600 u91 91),(R Z5008 u117 117),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2582,(R Z5639 u117 117),Z2582,Z2582⟩,⟨Z3579,(R (R Z6941 u40 40) u80 80),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z748 71),Z4414,(R Z7607 u40 40),(R u71 Z748 71)⟩,⟨Z1790,(R (R Z5109 u20 20) u84 84),Z1790,Z1790⟩,⟨(R u62 Z2781 62),(R Z6519 u44 44),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3776,(R Z7043 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4020,(R Z7189 u80 80),(R Z165 u20 20)⟩,⟨Z1103,Z4704,Z7779,Z1103⟩,⟨Z2058,(R (R Z5268 u106 106) u107 107),Z2058,Z2058⟩,⟨Z3117,(R Z6802 u44 44),Z3117,Z3117⟩⟩,⟨⟨Z387,(R (R Z4170 u20 20) u84 84),(R Z7322 u28 28),Z387⟩,⟨(R Z1364 u28 28),(R (R (R Z4906 u20 20) u84 84) u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2411,(R (R Z5439 u91 91) u117 117),Z2411,Z2411⟩,⟨Z3439,(R Z6880 u44 44),Z3439,Z3439⟩⟩,⟨⟨(R Z593 u80 80),(R Z4310 u90 90),(R (R Z7470 u44 44) u80 80),(R Z593 u80 80)⟩,⟨(R u1 Z1663 1),Z5050,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,(R (R Z5753 u106 106) u107 107),Z2635,Z2635⟩,⟨Z3620,(R Z6966 u40 40),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z821 1),Z4450,Z7636,(R u1 Z821 1)⟩,⟨Z1847,(R (R (R Z5128 u20 20) u84 84) u106 106),Z1847,Z1847⟩,⟨Z2843,Z6719,Z2843,Z2843⟩,⟨Z3823,(R Z7064 u44 44),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R Z7071 u80 80),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),Z4466,(R Z7649 u28 28),(R u65 Z840 65)⟩,⟨Z1853,(R (R Z5133 u20 20) u84 84),Z1853,Z1853⟩,⟨(R (R Z2873 u117 117) u120 120),Z6725,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4036 u117 117),(R Z7195 u80 80),(R Z191 u84 84)⟩,⟨(R u94 Z1113 94),(R Z4720 u117 117),Z7795,(R u94 Z1113 94)⟩,⟨Z2074,(R (R Z5281 u107 107) u117 117),Z2074,Z2074⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6809,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4176 u20 20) u84 84) u117 117),(R Z7333 u28 28),(R u1 Z402 1)⟩,⟨(R (R Z1443 u90 90) u91 91),(R (R (R Z4912 u20 20) u84 84) u107 107),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2424,(R (R Z5468 u91 91) u106 106),Z2424,Z2424⟩,⟨Z3449,Z6887,Z3449,Z3449⟩⟩,⟨⟨(R Z598 u80 80),(R Z4318 u91 91),(R (R Z7483 u44 44) u80 80),(R Z598 u80 80)⟩,⟨(R u1 Z1675 1),(R (R Z5061 u20 20) u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2645,(R (R Z5764 u106 106) u117 117),Z2645,Z2645⟩,⟨Z3644,Z6975,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3874,(R Z7097 u28 28),(R u65 Z27 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4540 u117 117),(R Z7701 u44 44),(R (R Z911 u84 84) u90 90)⟩,⟨Z1871,(R (R (R Z5156 u20 20) u84 84) u106 106),Z1871,Z1871⟩,⟨(R u57 Z2939 57),Z6746,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z270,Z4080,Z7240,Z270⟩,⟨(R u71 Z1158 71),(R (R (R Z4752 u20 20) u84 84) u90 90),Z7831,(R u71 Z1158 71)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z5326 u90 90) u91 91),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6825 u44 44),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z453,Z4212,(R Z7379 u44 44),Z453⟩,⟨Z1484,(R (R Z4937 u90 90) u91 91),Z1484,Z1484⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5510,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3500,Z6904,Z3500,Z3500⟩⟩,⟨⟨Z651,(R Z4352 u91 91),(R Z7524 u28 28),Z651⟩,⟨Z1726,(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),Z1726,Z1726⟩,⟨Z2665,Z5977,Z2665,Z2665⟩,⟨Z3707,Z7002,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3907,Z7138,(R u1 Z44 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4592 u107 107),(R (R Z7737 u28 28) u44 44),(R (R Z967 u84 84) u91 91)⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R (R Z5174 u20 20) u84 84) u117 117),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6764 u80 80),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4124 u20 20) u84 84),Z7265,(R u71 Z320 71)⟩,⟨(R u56 Z1198 56),(R Z4774 u106 106),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2288,(R Z5372 u90 90),Z2288,Z2288⟩,⟨Z3351,(R Z6845 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z500,Z4248,(R (R Z7418 u40 40) u80 80),Z500⟩,⟨Z1562,(R Z4961 u91 91),Z1562,Z1562⟩,⟨(R u121 Z2535 121),(R Z5582 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3548,(R Z6928 u44 44),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z710 7),(R Z4387 u107 107),(R Z7588 u28 28),(R u7 Z710 7)⟩,⟨Z1765,(R (R (R Z5096 u20 20) u84 84) u91 91),Z1765,Z1765⟩,⟨(R (R Z2718 u84 84) u120 120),Z6231,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3752,(R Z7029 u40 40),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3994,(R Z7167 u44 44),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,Z4670,(R (R Z7761 u28 28) u40 40),Z1077⟩,⟨(R u7 Z1997 7),(R (R Z5213 u91 91) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3045 121),(R Z6786 u80 80),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4148 u20 20) u84 84),(R Z7294 u80 80),(R u7 Z337 7)⟩,⟨(R u121 Z1279 121),(R Z4860 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z5421 u91 91) u106 106),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3390,(R Z6865 u44 44),Z3390,Z3390⟩⟩,⟨⟨Z557,(R (R Z4278 u90 90) u107 107),(R (R Z7450 u28 28) u80 80),Z557⟩,⟨(R Z1605 u91 91),(R Z5024 u107 107),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z5670 u106 106),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3595,Z6948,Z3595,Z3595⟩⟩,⟨⟨Z771,Z4423,(R Z7614 u44 44),Z771⟩,⟨(R Z1816 u107 107),(R (R Z5115 u20 20) u84 84),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 Z2790 62),(R (R Z6551 u28 28) u40 40),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3784,Z7050,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3839,(R Z7075 u80 80),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R Z4480 u107 107),(R Z7663 u44 44),(R u65 Z849 65)⟩,⟨Z1858,(R (R (R Z5138 u20 20) u84 84) u106 106),Z1858,Z1858⟩,⟨(R Z2877 u117 117),Z6729,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4051 u20 20) u84 84),(R Z7200 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1125 u118 118),Z4734,(R Z7809 u40 40),(R Z1125 u118 118)⟩,⟨(R Z2080 u120 120),Z5290,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 Z3181 62),(R Z6813 u40 40),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4186 u20 20) u84 84),(R Z7343 u28 28),(R u65 Z422 65)⟩,⟨Z1447,(R (R Z4916 u20 20) u84 84),Z1447,Z1447⟩,⟨Z2430,(R (R Z5475 u91 91) u107 107),Z2430,Z2430⟩,⟨Z3455,(R Z6891 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z620,(R (R Z4330 u91 91) u106 106),(R Z7497 u44 44),Z620⟩,⟨(R u65 Z1694 65),(R (R Z5065 u20 20) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2649,(R Z5789 u107 107),Z2649,Z2649⟩,⟨Z3651,Z6980,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,(R Z7113 u40 40),(R u65 Z31 65)⟩,⟨(R Z915 u90 90),(R Z4559 u106 106),Z7709,(R Z915 u90 90)⟩,⟨Z1894,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1894,Z1894⟩,⟨(R u57 Z2943 57),Z6751,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z295,(R Z4088 u107 107),(R Z7248 u28 28),Z295⟩,⟨(R u71 Z1167 71),(R (R Z4757 u20 20) u84 84),(R (R Z7843 u40 40) u44 44),(R u71 Z1167 71)⟩,⟨(R Z2161 u46 46),(R Z5335 u90 90),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3318,Z6831,Z3318,Z3318⟩⟩,⟨⟨Z460,(R Z4218 u107 107),(R Z7398 u80 80),Z460⟩,⟨(R u126 (R u94 Z1530 94) 126),(R Z4941 u90 90),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨Z2485,Z5516,Z2485,Z2485⟩,⟨Z3506,(R Z6912 u40 40),Z3506,Z3506⟩⟩,⟨⟨Z657,(R Z4364 u91 91),(R Z7542 u44 44),Z657⟩,⟨Z1735,(R (R (R Z5082 u20 20) u84 84) u90 90),Z1735,Z1735⟩,⟨(R u56 Z2671 56),Z6029,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3713,Z7008,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3931,Z7149,(R u65 Z64 65)⟩,⟨Z1032,(R Z4602 u107 107),(R Z7741 u28 28),Z1032⟩,⟨Z1963,(R (R Z5182 u20 20) u84 84),Z1963,Z1963⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6771,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4130 u20 20) u84 84) u91 91),Z7270,(R u71 Z325 71)⟩,⟨Z1222,(R (R Z4784 u90 90) u91 91),Z1222,Z1222⟩,⟨(R (R Z2292 u106 106) u107 107),(R (R Z5377 u90 90) u106 106),(R (R Z2292 u106 106) u107 107),(R (R Z2292 u106 106) u107 107)⟩,⟨Z3357,Z6850,Z3357,Z3357⟩⟩,⟨⟨Z514,(R (R Z4255 u90 90) u91 91),(R Z7432 u80 80),Z514⟩,⟨Z1577,Z4971,Z1577,Z1577⟩,⟨(R u121 Z2548 121),(R Z5624 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3566,(R Z6934 u80 80),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z720 7),Z4394,(R (R Z7592 u28 28) u40 40),(R u7 Z720 7)⟩,⟨Z1770,(R (R (R Z5101 u20 20) u84 84) u91 91),Z1770,Z1770⟩,⟨Z2740,(R Z6323 u80 80),Z2740,Z2740⟩,⟨Z3758,Z7036,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3999,(R Z7178 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1083,(R Z4679 u117 117),(R (R Z7765 u28 28) u44 44),Z1083⟩,⟨(R u71 Z2013 71),(R (R Z5218 u91 91) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6790 u80 80),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z7299 u80 80),(R u71 Z361 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z4868 u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2401,(R Z5426 u91 91),Z2401,Z2401⟩,⟨Z3422,(R Z6869 u40 40),Z3422,Z3422⟩⟩,⟨⟨Z576,(R Z4284 u90 90),(R Z7461 u80 80),Z576⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5031,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2613,Z5700,Z2613,Z2613⟩,⟨Z3613,(R Z6955 u44 44),Z3613,Z3613⟩⟩,⟨⟨Z779,(R Z4434 u107 107),(R Z7624 u40 40),Z779⟩,⟨Z1822,(R (R Z5120 u20 20) u84 84),Z1822,Z1822⟩,⟨(R u56 Z2827 56),(R Z6695 u44 44),(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨Z3801,Z7056,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R Z7079 u80 80),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),Z4494,(R Z7688 u28 28),(R u65 Z856 65)⟩,⟨Z1862,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1862,Z1862⟩,⟨(R u56 Z2891 56),Z6735,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4059 u90 90),(R Z7217 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),Z4740,(R Z7814 u44 44),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),(R Z5308 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3232 u64 64),Z6817,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4191 u90 90),(R (R Z7357 u28 28) u40 40),(R u65 Z430 65)⟩,⟨(R Z1470 u30 30),(R Z4921 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2443,(R Z5481 u91 91),Z2443,Z2443⟩,⟨Z3470,Z6895,Z3470,Z3470⟩⟩,⟨⟨Z632,(R (R Z4335 u91 91) u107 107),Z7510,Z632⟩,⟨(R u65 Z1701 65),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2657,Z5823,Z2657,Z2657⟩,⟨Z3656,(R Z6987 u40 40),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,(R Z7128 u28 28),(R u1 Z36 1)⟩,⟨Z935,(R Z4570 u106 106),(R (R Z7723 u40 40) u44 44),Z935⟩,⟨Z1902,(R (R Z5165 u20 20) u84 84),Z1902,Z1902⟩,⟨(R u57 Z2947 57),Z6755,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4107 u117 117),(R (R Z7252 u28 28) u40 40),(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),(R (R Z4761 u20 20) u84 84),(R Z7847 u40 40),(R u71 Z1174 71)⟩,⟨Z2204,(R Z5344 u90 90),Z2204,Z2204⟩,⟨Z3323,(R Z6835 u44 44),Z3323,Z3323⟩⟩,⟨⟨(R Z487 u90 90),Z4224,(R Z7402 u80 80),(R Z487 u90 90)⟩,⟨(R u126 (R u94 Z1542 94) 126),(R (R Z4948 u90 90) u117 117),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R Z5547 u106 106) u117 117),(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,⟨Z3524,Z6919,Z3524,Z3524⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4371,(R Z7558 u40 40),(R (R Z677 u30 30) u46 46)⟩,⟨Z1754,(R (R (R Z5087 u20 20) u84 84) u90 90),Z1754,Z1754⟩,⟨(R u56 Z2683 56),Z6103,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3719,(R Z7017 u40 40),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3974,(R Z7154 u44 44),(R u65 Z68 65)⟩,⟨Z1046,(R Z4619 u107 107),(R (R Z7749 u28 28) u40 40),Z1046⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R (R Z5188 u20 20) u84 84) u117 117),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z3021 57),(R Z6775 u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4135 u20 20) u84 84),Z7276,(R u71 Z329 71)⟩,⟨(R Z1232 u120 120),(R Z4798 u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2310,(R (R Z5382 u90 90) u107 107),Z2310,Z2310⟩,⟨Z3375,Z6855,Z3375,Z3375⟩⟩,⟨⟨(R Z541 u107 107),(R Z4260 u90 90),(R (R Z7439 u40 40) u80 80),(R Z541 u107 107)⟩,⟨Z1589,Z4983,Z1589,Z1589⟩,⟨Z2576,Z5630,Z2576,Z2576⟩,⟨Z3572,(R Z6938 u80 80),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z742 71),Z4404,(R Z7596 u28 28),(R u71 Z742 71)⟩,⟨Z1782,(R (R (R Z5106 u20 20) u84 84) u107 107),Z1782,Z1782⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6433 u44 44),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3763,Z7040,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4012 u106 106),(R Z7184 u44 44),(R Z162 u20 20)⟩,⟨(R Z1100 u30 30),Z4691,Z7773,(R Z1100 u30 30)⟩,⟨(R u71 Z2021 71),(R Z5254 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3105,(R Z6796 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4162 u20 20) u84 84),(R (R Z7303 u44 44) u80 80),(R u71 Z367 71)⟩,⟨Z1358,Z4897,Z1358,Z1358⟩,⟨Z2407,(R (R Z5434 u91 91) u107 107),Z2407,Z2407⟩,⟨Z3428,(R Z6877 u40 40),Z3428,Z3428⟩⟩,⟨⟨Z587,(R (R Z4300 u90 90) u117 117),(R Z7466 u80 80),Z587⟩,⟨(R u94 Z1643 94),(R Z5038 u117 117),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2629,(R (R Z5713 u106 106) u117 117),Z2629,Z2629⟩,⟨Z3617,Z6962,Z3617,Z3617⟩⟩,⟨⟨(R u1 Z814 1),Z4443,Z7630,(R u1 Z814 1)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5125 u20 20) u84 84),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2836,(R Z6716 u80 80),Z2836,Z2836⟩,⟨Z3809,Z7061,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3864,(R Z7085 u28 28),(R u65 Z23 65)⟩,⟨Z882,(R Z4516 u106 106),(R (R Z7693 u28 28) u44 44),Z882⟩,⟨Z1866,(R (R (R Z5151 u20 20) u84 84) u106 106),Z1866,Z1866⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),Z6741,(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩⟩,⟨⟨Z265,Z4070,(R Z7228 u28 28),Z265⟩,⟨(R u7 Z1145 7),Z4746,(R Z7827 u44 44),(R u7 Z1145 7)⟩,⟨(R u57 Z2099 57),(R (R (R Z5317 u90 90) u91 91) u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3255,Z6821,Z3255,Z3255⟩⟩,⟨⟨Z444,Z4198,Z7370,Z444⟩,⟨(R u94 Z1475 94),(R Z4928 u107 107),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R Z2452 u107 107),(R Z5498 u91 91),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3489,Z6899,Z3489,Z3489⟩⟩,⟨⟨Z646,(R Z4340 u91 91),(R Z7517 u40 40),Z646⟩,⟨Z1714,(R (R (R Z5074 u20 20) u84 84) u90 90),Z1714,Z1714⟩,⟨Z2661,Z5855,Z2661,Z2661⟩,⟨Z3666,(R Z6993 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,(R (R Z7133 u28 28) u44 44),(R u1 Z40 1)⟩,⟨Z943,(R Z4584 u106 106),(R Z7729 u44 44),Z943⟩,⟨(R Z1923 u117 117),(R (R Z5170 u20 20) u84 84),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2957 121),(R Z6759 u40 40),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4118,(R Z7256 u28 28),(R u7 Z316 7)⟩,⟨Z1184,(R (R Z4766 u20 20) u84 84),Z1184,Z1184⟩,⟨(R Z2213 u44 44),(R Z5357 u90 90),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3335,(R Z6841 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4236,(R Z7412 u80 80),(R (R Z491 u90 90) u106 106)⟩,⟨Z1554,(R (R Z4956 u91 91) u106 106),Z1554,Z1554⟩,⟨(R u57 Z2515 57),(R Z5562 u117 117),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3534,Z6924,Z3534,Z3534⟩⟩,⟨⟨(R u94 Z695 94),(R Z4382 u106 106),(R Z7568 u28 28),(R u94 Z695 94)⟩,⟨Z1761,(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),Z1761,Z1761⟩,⟨Z2706,(R Z6149 u40 40),Z2706,Z2706⟩,⟨Z3737,Z7021,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z88,Z3984,(R (R Z7163 u40 40) u44 44),Z88⟩,⟨(R Z1073 u117 117),Z4646,(R Z7753 u28 28),(R Z1073 u117 117)⟩,⟨(R u7 Z1992 7),(R Z5200 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3031 57),(R Z6782 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4140 u20 20) u84 84),(R Z7287 u44 44),(R u71 Z333 71)⟩,⟨(R u57 Z1242 57),(R (R Z4809 u91 91) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2332,(R Z5395 u90 90),Z2332,Z2332⟩,⟨Z3384,(R Z6859 u44 44),Z3384,Z3384⟩⟩,⟨⟨Z546,(R Z4268 u90 90),(R (R Z7445 u28 28) u80 80),Z546⟩,⟨(R Z1601 u91 91),(R Z5013 u106 106),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2586,Z5642,Z2586,Z2586⟩,⟨Z3589,(R (R Z6942 u44 44) u80 80),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z749 71),Z4416,(R Z7608 u44 44),(R u71 Z749 71)⟩,⟨Z1791,(R (R Z5110 u20 20) u84 84),Z1791,Z1791⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6537 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3778,Z7045,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4022,(R Z7191 u80 80),(R Z166 u20 20)⟩,⟨(R u94 Z1104 94),Z4706,(R (R Z7787 u40 40) u44 44),(R u94 Z1104 94)⟩,⟨Z2061,(R Z5272 u106 106),Z2061,Z2061⟩,⟨(R (R Z3118 u122 122) u128 128),Z6804,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4171 u20 20) u84 84),Z7325,(R u1 Z389 1)⟩,⟨(R Z1365 u28 28),(R (R Z4907 u20 20) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2413,(R (R Z5460 u91 91) u117 117),Z2413,Z2413⟩,⟨Z3441,Z6881,Z3441,Z3441⟩⟩,⟨⟨(R Z594 u80 80),(R Z4311 u90 90),(R Z7472 u80 80),(R Z594 u80 80)⟩,⟨(R u1 Z1666 1),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2640,(R (R Z5756 u106 106) u107 107),Z2640,Z2640⟩,⟨Z3621,(R Z6967 u44 44),Z3621,Z3621⟩⟩,⟨⟨(R u1 Z823 1),Z4452,(R Z7639 u44 44),(R u1 Z823 1)⟩,⟨Z1849,(R (R (R Z5129 u20 20) u84 84) u107 107),Z1849,Z1849⟩,⟨Z2851,Z6720,Z2851,Z2851⟩,⟨Z3824,Z7065,Z3824,Z3824⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33281 ok33281)
