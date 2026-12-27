import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s31124 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457383) (lf 57349) (lf 57349)) (node (lf 11544076450) (lf 105557411659816) (lf 11544076450) (lf 11544076450)) (node (lf 15638012103) (lf 1103496267042521096) (lf 15638012103) (lf 15638012103)) (node (lf 136355080093896) (lf 765693303332274196) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 109960827576454) (lf 1035913683047514123) (lf 109960827576454) (lf 109960827576454)) (node (lf 8707655931444491223180) (lf 8264961094718503436332) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449862223) (lf 1103509463195516966) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 8781695096670051434518) (lf 1859795) (lf 1859795))) (node (node (lf 11879456905) (lf 954863185621057590) (lf 11879456905) (lf 11879456905)) (node (lf 101717107859607) (lf 1035944469373550644) (lf 101717107859607) (lf 101717107859607)) (node (lf 14966907031) (lf 828744803935240200) (lf 14966907031) (lf 14966907031)) (node (lf 3514795) (lf 8781695104366632828964) (lf 3514795) (lf 3514795))) (node (node (lf 1279039888305635348) (lf 774704900767809564) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1153027620231151792) (lf 9150539933640156676168) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6778806339) (lf 8191291192222633558024) (lf 6778806339) (lf 6778806339)) (node (lf 3359031) (lf 8781650092559614853200) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597573) (lf 3424627) (lf 1597573) (lf 1597573)) (node (lf 819750800901554310) (lf 981890277923356712) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99739700883462732043010058) (lf 1103472078591655956) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315693645) (lf 7674593213570546450452) (lf 7315693645) (lf 7315693645))) (node (node (lf 81000834017453136398098442) (lf 116557561364520) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11879702695) (lf 918828889097732140) (lf 11879702695) (lf 11879702695)) (node (lf 6510223433) (lf 134704134553680) (lf 6510223433) (lf 6510223433)) (node (lf 974903) (lf 747687700647411744) (lf 974903) (lf 974903))) (node (node (lf 1220629) (lf 981894675969933323) (lf 1220629) (lf 1220629)) (node (lf 136352328261814) (lf 900819987743703094) (lf 136352328261814) (lf 136352328261814)) (node (lf 1558297154224275530) (lf 891787497707929608) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293455) (lf 8560226090190170095654) (lf 3293455) (lf 3293455))) (node (node (lf 1302559) (lf 819740897712701468) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 981896876067078220) (lf 14161633475) (lf 14161633475)) (node (lf 57731273252903) (lf 7674512144379207122956) (lf 57731273252903) (lf 57731273252903)) (lf 3162439))) (node (node (node (lf 4630585349) (lf 3473789) (lf 4630585349) (lf 4630585349)) (node (lf 10994466657705893576714) (lf 112156897542184) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535388872717) (lf 1103509462121775126) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407076245678) (lf 8560172037099036901396) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 647199) (lf 1035922479140667403) (lf 647199) (lf 647199)) (node (lf 4362477609) (lf 1116987273641803820) (lf 4362477609) (lf 4362477609)) (node (lf 5704933395) (lf 1103509466014089296) (lf 5704933395) (lf 5704933395)) (node (lf 25502318700) (lf 1044939574134423584) (lf 25502318700) (lf 25502318700))) (node (node (lf 3691175955) (lf 1035944471588290644) (lf 3691175955) (lf 3691175955)) (node (lf 1548461) (lf 1008906378800791606) (lf 1548461) (lf 1548461)) (node (lf 15101305045) (lf 7453232278088559411208) (lf 15101305045) (lf 15101305045)) (node (lf 3375389) (lf 891817192172601406) (lf 3375389) (lf 3375389))) (node (node (lf 14966841503) (lf 864776897073512476) (lf 14966841503) (lf 14966841503)) (node (lf 954875284611965122) (lf 1117009263874310228) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 135805726941383) (lf 6493992581253686394892) (lf 135805726941383) (lf 135805726941383)) (lf 3178833))) (node (node (node (lf 73735) (lf 774704900767711243) (lf 73735) (lf 73735)) (node (lf 11068532859376786292748) (lf 126450683117608) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8707854109071898132676) (lf 1103478676735262756) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958563) (lf 828753600967917590) (lf 958563) (lf 958563))) (node (node (lf 1695919) (lf 123154362794036) (lf 1695919) (lf 1695919)) (node (lf 1466531) (lf 918844280247222324) (lf 1466531) (lf 1466531)) (node (lf 117112149942421) (lf 6051198663690790535176) (lf 117112149942421) (lf 117112149942421)) (node (lf 210014640521278) (lf 7010555471708161441828) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10404368998033136959498) (lf 123152416636939) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1581121) (lf 9150539929242110165056) (lf 1581121) (lf 1581121)) (node (lf 14967070927) (lf 936849886690279432) (lf 14967070927) (lf 14967070927)) (node (lf 3244331) (lf 1044949475108126800) (lf 3244331) (lf 3244331))) (node (node (lf 12013838499) (lf 8486511165991677591580) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 136347495776356) (lf 1646665) (lf 1646665)) (node (lf 7047274537) (lf 8781559983183671934988) (lf 7047274537) (lf 7047274537)) (lf 3539291)))) (node (node (node (node (lf 548869) (lf 3457387) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 123151745187880) (lf 1368103) (lf 1368103)) (node (lf 128107132035269) (lf 666609718516678668) (lf 128107132035269) (lf 128107132035269)) (node (lf 13355938164705535475786) (lf 882786895388737556) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 221195) (lf 94567328481320) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 7822284272944942678060) (lf 1433647) (lf 1433647)) (node (lf 16040730831) (lf 134702523875376) (lf 16040730831) (lf 16040730831)) (node (lf 2007157) (lf 6493992588950267789338) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 1035927978913873974) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 119853479051316) (lf 100617327796375) (lf 100617327796375)) (node (lf 2040021) (lf 7674521149379438624776) (lf 2040021) (lf 2040021)) (node (lf 3227913) (lf 8560081975002093977638) (lf 3227913) (lf 3227913))) (node (node (lf 86322065875085) (lf 954848888546983964) (lf 86322065875085) (lf 86322065875085)) (node (lf 4765294659) (lf 1008916274405441608) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 5534689831825006821388) (lf 15504007331) (lf 15504007331)) (lf 3350935))) (node (node (node (lf 1597575) (lf 3408249) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 1116998268757737512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410282221763) (lf 1103489670777962516) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906472108) (lf 7674638249566820237332) (lf 15906472108) (lf 15906472108))) (node (node (lf 95118293049477) (lf 6711214091) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226795) (lf 954857685714108460) (lf 12819226795) (lf 12819226795)) (node (lf 123709085556937) (lf 1103496270666399806) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023655) (lf 792724797103849504) (lf 2023655) (lf 2023655))) (node (node (lf 5704491029) (lf 1035937874786959432) (lf 5704491029) (lf 5704491029)) (node (lf 12819341483) (lf 918834386253217846) (lf 12819341483) (lf 12819341483)) (node (lf 122610245066955) (lf 6272631650169745866760) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277079) (lf 8191291210914331230250) (lf 3277079) (lf 3277079))) (node (node (lf 6375612447) (lf 954848888547082268) (lf 6375612447) (lf 6375612447)) (node (lf 55530505150531) (lf 9150593979034708475980) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407277777123) (lf 6051207673089068548108) (lf 131407277777123) (lf 131407277777123)) (lf 3293511))) (node (node (node (lf 4630814725) (lf 3383707) (lf 4630814725) (lf 4630814725)) (node (lf 11745468587) (lf 1008922871206674472) (lf 11745468587) (lf 11745468587)) (node (lf 12249124497688531386380) (lf 134701314785312) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449944145) (lf 7674755343157132083220) (lf 7449944145) (lf 7449944145))) (node (node (lf 1187975) (lf 1116987274648551468) (lf 1187975) (lf 1187975)) (node (lf 106114751766673) (lf 1008906378532012084) (lf 106114751766673) (lf 106114751766673)) (node (lf 1794259) (lf 5460866824533992112136) (lf 1794259) (lf 1794259)) (node (lf 2105533) (lf 936857579513495584) (lf 2105533) (lf 2105533))) (node (node (lf 12282159251) (lf 1117009264881107028) (lf 12282159251) (lf 12282159251)) (node (lf 12684992669) (lf 1116992771199893558) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 8781397851398063046664) (lf 14832803997) (lf 14832803997)) (node (lf 3490077) (lf 909834889216999492) (lf 3490077) (lf 3490077))) (node (node (lf 6509830173) (lf 8265042150715703230492) (lf 6509830173) (lf 6509830173)) (node (lf 954875284410613892) (lf 1008926170412744794) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076870068535266394310) (lf 7453250294686092181516) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3342673))) (node (node (node (lf 1122439) (lf 85771235524636) (lf 1122439) (lf 1122439)) (node (lf 97318390292621) (lf 136347495776296) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 1103490771363348516) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974899) (lf 882806692101259286) (lf 974899) (lf 974899))) (node (node (lf 2214731789) (lf 126452897726516) (lf 2214731789) (lf 2214731789)) (node (lf 11363716796102272647188) (lf 109957874253876) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9003002017000365523092) (lf 7010429355525432049672) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248821441) (lf 8560081973902582349860) (lf 17248821441) (lf 17248821441))) (node (node (lf 120407060603027) (lf 126450683117579) (lf 120407060603027) (lf 120407060603027)) (node (lf 1441187619047604256) (lf 9150566950839874437184) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332689952801) (lf 8560145008904202862600) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457325) (lf 7674737355146901635140) (lf 3457325) (lf 3457325))) (node (node (lf 15235080355) (lf 1116978477548781596) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874311) (lf 1103463281693196296) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500738633) (lf 6124994653782087483412) (lf 66527500738633) (lf 66527500738633)) (lf 3318163)))) (node (node (node (node (lf 286739) (lf 3375473) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 900819985864507432) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128106595131529) (lf 1103473177566429196) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 1071938082556870676) (lf 1941613) (lf 1941613))) (node (node (lf 1269899) (lf 100064618266664) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 864785693569187884) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 1103492971191943216) (lf 14966972615) (lf 14966972615)) (node (lf 958517) (lf 891813891624452122) (lf 958517) (lf 958517))) (node (node (lf 10403094675) (lf 900825487650652224) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 123152416636980) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101239497) (lf 7231817306008113594376) (lf 15101239497) (lf 15101239497)) (node (lf 3195149) (lf 909828290939273254) (lf 3195149) (lf 3195149))) (node (node (lf 103914386137229) (lf 85769020833820) (lf 103914386137229) (lf 103914386137229)) (node (lf 6644359235) (lf 1035937872572366920) (lf 6644359235) (lf 6644359235)) (node (lf 107598678076773038304280644) (lf 6124985642184786214924) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3473729))) (node (node (node (lf 1335443) (lf 3506553) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 1008916274136809512) (lf 26940786663433) (lf 26940786663433)) (node (lf 981897982156300426) (lf 1103512760522489876) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 909391) (lf 909828289731313684) (lf 909391) (lf 909391))) (node (node (lf 6346382602072256233604) (lf 126453166161960) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040583343) (lf 981879283478380588) (lf 16040583343) (lf 16040583343)) (node (lf 8265082710607389065360) (lf 1103509465208782916) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1693419988264583272) (lf 104465953177632) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 117108525670533) (lf 1117002668079775816) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819194011) (lf 8265096208204882935862) (lf 12819194011) (lf 12819194011)) (node (lf 999920078253867162) (lf 7674584199774221926408) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3424537) (lf 936849889374634032) (lf 3424537) (lf 3424537))) (node (node (lf 4228112407) (lf 1035913683047710748) (lf 4228112407) (lf 4228112407)) (node (lf 55531042086981) (lf 1117004865827848268) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777095) (lf 6272586616372495335436) (lf 131407277777095) (lf 131407277777095)) (lf 3195211))) (node (node (node (lf 13221568645) (lf 3506559) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 1008926169741606952) (lf 1417261) (lf 1417261)) (node (lf 130306155323595) (lf 134703328296992) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315726385) (lf 101165136347158) (lf 7315726385) (lf 7315726385))) (node (node (lf 1302667) (lf 109960223064116) (lf 1302667) (lf 1302667)) (node (lf 105564995960976) (lf 900825483422728244) (lf 105564995960976) (lf 105564995960976)) (node (lf 14698569875) (lf 6272523563778688778248) (lf 14698569875) (lf 14698569875)) (node (lf 1941725) (lf 1071984262045827104) (lf 1941725) (lf 1941725))) (node (node (lf 1543675913) (lf 1035947767908483083) (lf 1543675913) (lf 1543675913)) (node (lf 12953575607) (lf 9150485886046581620800) (lf 12953575607) (lf 12953575607)) (node (lf 6510338127) (lf 828759097586614280) (lf 6510338127) (lf 6510338127)) (node (lf 3195173) (lf 1071964475802632260) (lf 3195173) (lf 3195173))) (node (node (lf 53330676293649) (lf 8043735265026314502172) (lf 53330676293649) (lf 53330676293649)) (node (lf 98531217785703672605851654) (lf 9150621008329054142554) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266164902) (lf 891813890684928012) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473749))) (node (node (node (lf 1122313) (lf 918820090991050763) (lf 1122313) (lf 1122313)) (node (lf 130303739125901) (lf 954857684640104492) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465223) (lf 1103512761596231716) (lf 5436465223) (lf 5436465223)) (node (lf 13651122103079349665842) (lf 1071957876451164182) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 3288473609) (lf 7113965579) (lf 3288473609) (lf 3288473609)) (node (lf 34638307581975) (lf 981896874993221684) (lf 34638307581975) (lf 34638307581975)) (node (lf 1827015) (lf 8191020976244990836744) (lf 1827015) (lf 1827015)) (node (lf 3195139) (lf 936849888569327652) (lf 3195139) (lf 3195139))) (node (node (lf 8043492070650799079562) (lf 136348770959460) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691389105) (lf 9150593972437638709312) (lf 106115691389105) (lf 106115691389105)) (node (lf 193520556703776) (lf 8191237149027105013768) (lf 193520556703776) (lf 193520556703776)) (node (lf 3244337) (lf 8191291225207982391364) (lf 3244337) (lf 3244337))) (node (node (lf 1351717) (lf 900814488306286632) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 1103473177297993736) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121032745) (lf 7674521155976508391444) (lf 8121032745) (lf 8121032745)) (lf 3490145)))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 100062672109608) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15638012041) (lf 1103496267310956556) (lf 15638012041) (lf 15638012041)) (node (lf 7315742765) (lf 7674584206371291693076) (lf 7315742765) (lf 7315742765))) (node (node (lf 42334217805837) (lf 109955994943499) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243495) (lf 900814490588217388) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 134702926594110) (lf 1712209) (lf 1712209)) (node (lf 991351) (lf 8560172040397571784730) (lf 991351) (lf 991351))) (node (node (lf 14161207443) (lf 1035933474257109003) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 1117019159478976564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136354475966664) (lf 738665108095631368) (lf 136354475966664) (lf 136354475966664)) (node (lf 3162383) (lf 1071957877524906022) (lf 3162383) (lf 3162383))) (node (node (lf 990895282651873428) (lf 7822194192156302082076) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 15235326147) (lf 954875277900152908) (lf 15235326147) (lf 15235326147)) (node (lf 107598678076773038304034852) (lf 7010429357724455305228) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3178821))) (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (node (lf 57727649128485) (lf 1117002666804314152) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388921925) (lf 134702523662358) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449960527) (lf 8560145015501272629268) (lf 7449960527) (lf 7449960527))) (node (node (lf 253969) (lf 94561490010123) (lf 253969) (lf 253969)) (node (lf 4362477615) (lf 1008900881645305900) (lf 4362477615) (lf 4362477615)) (node (lf 1008921229187940496) (lf 1103512763877933126) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17249018089) (lf 114361557975072) (lf 17249018089) (lf 17249018089))) (node (node (lf 116558232961156) (lf 1035940071326973963) (lf 116558232961156) (lf 116558232961156)) (node (lf 104466222497946) (lf 8265123229802647207990) (lf 104466222497946) (lf 104466222497946)) (node (lf 15101305051) (lf 6272640657369000624136) (lf 15101305051) (lf 15101305051)) (node (lf 3195163) (lf 8781560002974881234992) (lf 3195163) (lf 3195163))) (node (node (lf 12819095707) (lf 8043600157037493141532) (lf 12819095707) (lf 12819095707)) (node (lf 97926681115941660810297348) (lf 9150566961834990714964) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108608413863) (lf 765688905285763084) (lf 128108608413863) (lf 128108608413863)) (lf 3391821))) (node (node (node (lf 11074183301) (lf 109960223064075) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 1117012562409111592) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301381) (lf 134705073340448) (lf 121510062301381) (lf 121510062301381)) (node (lf 1657385143260479536) (lf 1044917583901622294) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1433735) (lf 116553870114827) (lf 1433735) (lf 1433735)) (node (lf 3557187603) (lf 1008911876090232884) (lf 3557187603) (lf 3557187603)) (node (lf 1531287650685304852) (lf 7674476113383164837896) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 7986733119) (lf 8191102056431446442020) (lf 7986733119) (lf 7986733119))) (node (node (lf 153933775536136) (lf 1117012563684425818) (lf 153933775536136) (lf 153933775536136)) (node (lf 106115691372703) (lf 9150503900445091135552) (lf 106115691372703) (lf 106115691372703)) (node (lf 12913153249393756454942) (lf 855785093397463048) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260711) (lf 1044943977549987910) (lf 3260711) (lf 3260711))) (node (node (lf 2885984291) (lf 8265123215508996046876) (lf 2885984291) (lf 2885984291)) (node (lf 15503794375) (lf 9150621011627589025888) (lf 15503794375) (lf 15503794375)) (node (lf 66527500755045) (lf 7453340366678639755276) (lf 66527500755045) (lf 66527500755045)) (lf 3391835))) (node (node (node (lf 79174032212100) (lf 981870486713761803) (lf 79174032212100) (lf 79174032212100)) (node (lf 103915460010125) (lf 94565113954348) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989323) (lf 1103489671985922086) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 8560172038198548529174) (lf 2007219) (lf 2007219))) (node (node (lf 5436219409) (lf 136348770959412) (lf 5436219409) (lf 5436219409)) (node (lf 101717107957927) (lf 1117004865827602484) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023575) (lf 675614713043927048) (lf 2023575) (lf 2023575)) (node (lf 3318163) (lf 7674728330355460833316) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 1117019159478976523) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197695665) (lf 8265060189303468556360) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214564942032) (lf 8560181037701221892104) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3424565) (lf 8560226107782356140102) (lf 3424565) (lf 3424565))) (node (node (lf 55528894341157) (lf 94564711235624) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490512069) (lf 1103486371437723656) (lf 13490512069) (lf 13490512069)) (node (lf 136355080093896) (lf 7674539170375017906196) (lf 136355080093896) (lf 136355080093896)) (lf 3391845))))) (node (node (node (node (node (lf 90117) (lf 3359083) (lf 90117) (lf 90117)) (node (lf 11074289796) (lf 109955995041832) (lf 11074289796) (lf 11074289796)) (node (lf 13490512009) (lf 1103503963624030216) (lf 13490512009) (lf 13490512009)) (node (lf 16644907208) (lf 792714901499150356) (lf 16644907208) (lf 16644907208))) (node (node (lf 109960827576452) (lf 85769020735499) (lf 109960827576452) (lf 109960827576452)) (node (lf 8707709976289488486540) (lf 819749696892747820) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027448523) (lf 1103512761730449446) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 765696601867157530) (lf 1859763) (lf 1859763))) (node (node (lf 14026940553) (lf 954863182198259723) (lf 14026940553) (lf 14026940553)) (node (lf 135802102669479) (lf 116555346772020) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568218308758) (lf 7231799291609604079624) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3383707) (lf 828755801064947750) (lf 3383707) (lf 3383707))) (node (node (lf 1279039888305635340) (lf 85765396955164) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1153027620231119024) (lf 8265123239698251857992) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6778806307) (lf 8560226073697495678984) (lf 6778806307) (lf 6778806307)) (node (lf 3424567) (lf 8781695128555888640080) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1138823) (lf 3506547) (lf 1138823) (lf 1138823)) (node (lf 1035923583015338118) (lf 1008911876090232872) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291179273090748661770) (lf 1103473178103300116) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315693613) (lf 8191102047635353419796) (lf 7315693613) (lf 7315693613))) (node (node (lf 95118293082253) (lf 119856096297000) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819243183) (lf 9150503889449974857772) (lf 12819243183) (lf 12819243183)) (node (lf 101553310987325458780586000) (lf 134705074077790) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130791) (lf 792723697592205344) (lf 16712130791) (lf 16712130791))) (node (node (lf 29139004465171) (lf 1008916276754251848) (lf 29139004465171) (lf 29139004465171)) (node (lf 16644513974) (lf 900819988146356278) (lf 16644513974) (lf 16644513974)) (node (lf 1558297154224275482) (lf 936823494652723208) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326223) (lf 8560289140584953397286) (lf 3326223) (lf 3326223))) (node (node (lf 2214846491) (lf 864776894657495068) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 9150566957436944203852) (lf 15235375299) (lf 15235375299)) (node (lf 56631493189671) (lf 8191020978444014092300) (lf 56631493189671) (lf 56631493189671)) (lf 3211591))) (node (node (node (lf 1409392645) (lf 3506557) (lf 1409392645) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 112157300195368) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249124497688531386436) (lf 1103512760656707606) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 131407076245678) (lf 7674737328758622568468) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 647215) (lf 1035922481624170540) (lf 647215) (lf 647215)) (node (lf 4362477585) (lf 900819985864507444) (lf 4362477585) (lf 4362477585)) (node (lf 1745107) (lf 1103512764549021776) (lf 1745107) (lf 1745107)) (node (lf 2105589) (lf 891820483057057824) (lf 2105589) (lf 2105589))) (node (node (lf 3691241495) (lf 1035944469373550603) (lf 3691241495) (lf 3691241495)) (node (lf 1548445) (lf 1008906379203444790) (lf 1548445) (lf 1548445)) (node (lf 15101305037) (lf 7674593206973476683784) (lf 15101305037) (lf 15101305037)) (node (lf 3391773) (lf 1044939579503476798) (lf 3391773) (lf 3391773))) (node (node (lf 35736342749213) (lf 8486367050803601473564) (lf 35736342749213) (lf 35736342749213)) (node (lf 7822338331541218279556) (lf 9150621005030519259220) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135805726941351) (lf 828753600296828940) (lf 135805726941351) (lf 135805726941351)) (lf 3211601))) (node (node (node (lf 188423) (lf 774704907143184412) (lf 188423) (lf 188423)) (node (lf 11068532857727317475340) (lf 7114358824) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8117504253868195217548) (lf 134702523777060) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958547) (lf 6494019608349008805910) (lf 958547) (lf 958547))) (node (node (lf 7600842271574581133446) (lf 123151745187851) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466515) (lf 954873077803057204) (lf 1466515) (lf 1466515)) (node (lf 14832804037) (lf 6124985639985762959368) (lf 14832804037) (lf 14832804037)) (node (lf 210014103650366) (lf 7305703376888051138596) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 10671595675) (lf 1117015861950873696) (lf 10671595675) (lf 10671595675)) (node (lf 35738356162593) (lf 8265123235300205346880) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967070879) (lf 999900281473581064) (lf 14967070879) (lf 14967070879)) (node (lf 3260715) (lf 1044957171689521246) (lf 3260715) (lf 3260715))) (node (node (lf 15235063971) (lf 9150593952646429409308) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453701) (lf 1117019159479009382) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121032805) (lf 8560226075896518934540) (lf 8121032805) (lf 8121032805)) (lf 3162463)))) (node (node (node (node (lf 155659) (lf 3506539) (lf 155659) (lf 155659)) (node (lf 56628540153895) (lf 6711312424) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912455598217) (lf 1103463281961631756) (lf 114912455598217) (lf 114912455598217)) (node (lf 13355938164705535475754) (lf 891794094777696276) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 352267) (lf 9060122664) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 8043645201829859950636) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 1103486374122078256) (lf 13893198023) (lf 13893198023)) (node (lf 991349) (lf 828753601236353050) (lf 991349) (lf 991349))) (node (node (lf 1812111379) (lf 100062672109579) (lf 1812111379) (lf 1812111379)) (node (lf 105015642742935) (lf 119853881704500) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843401) (lf 8191029983444245594120) (lf 1843401) (lf 1843401)) (node (lf 3293449) (lf 855785095410728998) (lf 3293449) (lf 3293449))) (node (node (lf 103914386186389) (lf 981870486713860124) (lf 103914386186389) (lf 103914386186389)) (node (lf 5033730115) (lf 9150593976835685220424) (lf 5033730115) (lf 5033730115)) (node (lf 126459072495778) (lf 5682263784414951669772) (lf 126459072495778) (lf 126459072495778)) (lf 3375425))) (node (node (node (lf 1204363) (lf 3424633) (lf 1204363) (lf 1204363)) (node (lf 26940786663461) (lf 918844280247222312) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410416439491) (lf 1103490770289606676) (lf 120410416439491) (lf 120410416439491)) (node (lf 1957999) (lf 855785094202769428) (lf 1957999) (lf 1957999))) (node (node (lf 112710479093893) (lf 9328951336) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452267) (lf 954857686116761644) (lf 16040452267) (lf 16040452267)) (node (lf 114912724066449) (lf 1103509464806129726) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577781943) (lf 101166210138144) (lf 16577781943) (lf 16577781943))) (node (node (lf 5704687637) (lf 109960223342664) (lf 5704687637) (lf 5704687637)) (node (lf 12819341467) (lf 918834386655871030) (lf 12819341467) (lf 12819341467)) (node (lf 122610245001371) (lf 6493992579054663139336) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293463) (lf 855785096081817648) (lf 3293463) (lf 3293463))) (node (node (lf 2080595991) (lf 981870486713958428) (lf 2080595991) (lf 2080595991)) (node (lf 46734412161093) (lf 112157300392012) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608643271) (lf 6272568601973985820684) (lf 128108608643271) (lf 128108608643271)) (lf 3342663))) (node (node (node (lf 9463472261) (lf 3408255) (lf 9463472261) (lf 9463472261)) (node (lf 11611234467) (lf 116554944118824) (lf 11611234467) (lf 11611234467)) (node (lf 12249124496039062568972) (lf 96764875374624) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449944113) (lf 8191291198819703324692) (lf 7449944113) (lf 7449944113))) (node (node (lf 1302673) (lf 1116987274916986924) (lf 1302673) (lf 1302673)) (node (lf 864788446912544912) (lf 100062269456436) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728707) (lf 5534653800828964536328) (lf 1728707) (lf 1728707)) (node (lf 2007277) (lf 1044943972181000224) (lf 2007277) (lf 2007277))) (node (node (lf 12282224791) (lf 1008926169741606919) (lf 12282224791) (lf 12282224791)) (node (lf 1564735) (lf 1116992771199942710) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 6494019600652427411464) (lf 14832738461) (lf 14832738461)) (node (lf 3522845) (lf 936856486981271620) (lf 3522845) (lf 3522845))) (node (node (lf 35736342732817) (lf 900805694092541980) (lf 35736342732817) (lf 35736342732817)) (node (lf 954875284611965060) (lf 9150593986731289870426) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 9076870068535266394278) (lf 828759097855049740) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375445))) (node (node (node (lf 1237127) (lf 864776894657298443) (lf 1237127) (lf 1237127)) (node (lf 130304007577771) (lf 819749693805723692) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898083468) (lf 1103496268921569316) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811091) (lf 891813891356016662) (lf 811091) (lf 811091))) (node (node (lf 3288473613) (lf 126450682724363) (lf 3288473613) (lf 3288473613)) (node (lf 1387172460461588500) (lf 109958276907060) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1827027) (lf 7231790284410349322248) (lf 1827027) (lf 1827027)) (node (lf 141303889002688) (lf 8781442902787499622436) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 14698127515) (lf 126453166162020) (lf 14698127515) (lf 14698127515)) (node (lf 175926222913568) (lf 1008911876358930496) (lf 175926222913568) (lf 175926222913568)) (node (lf 193520556818512) (lf 7305793433487435923464) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522861) (lf 8560181070686570725444) (lf 3522861) (lf 3522861))) (node (node (lf 12013887651) (lf 94561490010152) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453641) (lf 1103464381204840456) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500738601) (lf 828744804740546580) (lf 66527500738601) (lf 66527500738601)) (lf 3375457)))) (node (node (node (node (lf 548883) (lf 3408241) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 981884780365135912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638077641) (lf 1103478675124649996) (lf 15638077641) (lf 15638077641)) (node (lf 893035) (lf 6272631656766815633428) (lf 893035) (lf 893035))) (node (node (lf 1400971) (lf 105562176487464) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 9150449846254446313516) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 1103496269726875696) (lf 16040714439) (lf 16040714439)) (node (lf 2040053) (lf 936849887898239002) (lf 2040053) (lf 2040053))) (node (node (lf 12013707411) (lf 918839882200645643) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 1117015860944044084) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711950549) (lf 7453178234893030866952) (lf 16711950549) (lf 16711950549)) (node (lf 3244301) (lf 936849888703545382) (lf 3244301) (lf 3244301))) (node (node (lf 121506572181645) (lf 1116978477548240924) (lf 121506572181645) (lf 121506572181645)) (node (lf 13356277955) (lf 9150620998433449492552) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280612) (lf 6272559594774731063308) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3506497))) (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (node (lf 57727649128487) (lf 109957874253864) (lf 57727649128487) (lf 57727649128487)) (node (lf 981896882577490058) (lf 134700240994326) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 909359) (lf 936849887495585812) (lf 909359) (lf 909359))) (node (node (lf 7526974222789667537028) (lf 9329000488) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450033) (lf 981879283881033772) (lf 1450033) (lf 1450033)) (node (lf 941365585509941392) (lf 1103512763743715396) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1693419988264583272) (lf 107764488110112) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 85771907383428) (lf 954875276826345483) (lf 85771907383428) (lf 85771907383428)) (node (lf 12013887643) (lf 954863183272247350) (lf 12013887643) (lf 12013887643)) (node (lf 999920078253801626) (lf 8191093033839028895752) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3490073) (lf 1044936280431722544) (lf 3490073) (lf 3490073))) (node (node (lf 6375596055) (lf 85769020932124) (lf 6375596055) (lf 6375596055)) (node (lf 55531042021381) (lf 8265123246295321624660) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407277777063) (lf 828747003226963980) (lf 131407277777063) (lf 131407277777063)) (lf 3260747))) (node (node (node (lf 10000375941) (lf 3539327) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 119853479051304) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 134703462531104) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315529777) (lf 882787994900365334) (lf 7315529777) (lf 7315529777))) (node (node (lf 1433739) (lf 109955995041803) (lf 1433739) (lf 1433739)) (node (lf 105564995944592) (lf 918839882200645684) (lf 105564995944592) (lf 105564995944592)) (node (lf 1744981) (lf 6493884492663606050824) (lf 1744981) (lf 1744981)) (node (lf 1941693) (lf 6494001601647080685604) (lf 1941693) (lf 1941693))) (node (node (lf 2214780937) (lf 119853881704459) (lf 2214780937) (lf 2214780937)) (node (lf 12953575599) (lf 8265060184905422045248) (lf 12953575599) (lf 12953575599)) (node (lf 6510338079) (lf 7305703361494888349704) (lf 6510338079) (lf 6510338079)) (node (lf 3162407) (lf 909835988728627270) (lf 3162407) (lf 3162407))) (node (node (lf 87046201075363972919820304) (lf 954848889621086236) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12027736542807803314182) (lf 1117012562409242714) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9076870067985174806694) (lf 909828289194442764) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490133))) (node (node (node (lf 2751602697) (lf 954848891969896476) (lf 2751602697) (lf 2751602697)) (node (lf 97318390243469) (lf 981879282806980652) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 1103475378334548006) (lf 6376005711) (lf 6376005711)) (node (lf 2023669) (lf 8560145016600784257046) (lf 2023669) (lf 2023669))) (node (node (lf 5435957257) (lf 9329000500) (lf 5435957257) (lf 5435957257)) (node (lf 65424633159703) (lf 1008918473160097844) (lf 65424633159703) (lf 65424633159703)) (node (lf 2023647) (lf 8559955857719852957704) (lf 2023647) (lf 2023647)) (node (lf 3227907) (lf 999900283352629284) (lf 3227907) (lf 3227907))) (node (node (lf 1286173) (lf 126450951569419) (lf 1286173) (lf 1286173)) (node (lf 141300197744825) (lf 105560230625344) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321425) (lf 8560172030501967134728) (lf 15101321425) (lf 15101321425)) (node (lf 3309873) (lf 8560226106682844512324) (lf 3309873) (lf 3309873))) (node (node (lf 29140078370853) (lf 954857684640038952) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259970569) (lf 1103475376321282056) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047028777) (lf 8559964871516177481748) (lf 7047028777) (lf 7047028777)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3506545) (lf 1138821) (lf 1138821)) (node (lf 127005338427555) (lf 1116992771199516712) (lf 127005338427555) (lf 127005338427555)) (node (lf 8560226109437932765320) (lf 1103509461450686476) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 893029) (lf 8560027921910960783380) (lf 893029) (lf 893029))) (node (node (lf 80999653353768227677749252) (lf 109960491499560) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468967) (lf 9150485875051465343020) (lf 7449468967) (lf 7449468967)) (node (lf 53331750395977) (lf 134703329247300) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147495) (lf 8781559990880253329434) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013756563) (lf 105560230330379) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184567) (lf 136347495776308) (lf 136902151184567) (lf 136902151184567)) (node (lf 1794139) (lf 747672307484590088) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 8560181054193896308774) (lf 3211535) (lf 3211535))) (node (node (lf 990895282651873420) (lf 8264916049926136627228) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 13624729795) (lf 9150539935839179931724) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 7231790286609372577804) (lf 1892455) (lf 1892455)) (lf 3195205))) (node (node (node (lf 872488965) (lf 3391869) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 954875276826345512) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388921869) (lf 1103486372377247766) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040902862) (lf 7305793440084505690132) (lf 16040902862) (lf 16040902862))) (node (node (lf 647185) (lf 864785690750451723) (lf 647185) (lf 647185)) (node (lf 35737416605737) (lf 9150593961442522431532) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728595) (lf 1103496271471706186) (lf 1728595) (lf 1728595)) (node (lf 17249018041) (lf 122058139484192) (lf 17249018041) (lf 17249018041))) (node (node (lf 954848892909928580) (lf 112157300195339) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103366039781530) (lf 981884781036519478) (lf 103366039781530) (lf 103366039781530)) (node (lf 14832853205) (lf 6494001586253917896712) (lf 14832853205) (lf 14832853205)) (node (lf 3244315) (lf 8191291214212866113584) (lf 3244315) (lf 3244315))) (node (node (lf 14966579355) (lf 9150404801462079504412) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289283) (lf 1008922871475208276) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526599) (lf 101164465258508) (lf 131407143526599) (lf 131407143526599)) (lf 3440973))) (node (node (node (lf 13221666949) (lf 123154362793995) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416781) (lf 123152013983784) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306155323589) (lf 134705744511008) (lf 130306155323589) (lf 130306155323589)) (node (lf 1657385143260282928) (lf 6272631657866327261206) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1695879) (lf 116557561364532) (lf 1695879) (lf 1695879)) (node (lf 1499315) (lf 105559827677236) (lf 1499315) (lf 1499315)) (node (lf 12544308434414017740820) (lf 5534689829625983565832) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7449862207) (lf 8560036937906308562980) (lf 7449862207) (lf 7449862207))) (node (node (lf 1269787) (lf 123154362826848) (lf 1269787) (lf 1269787)) (node (lf 12819292335) (lf 8043735284817523802176) (lf 12819292335) (lf 12819292335)) (node (lf 15101321435) (lf 882806691161735176) (lf 15101321435) (lf 15101321435)) (node (lf 3309863) (lf 936859785516154954) (lf 3309863) (lf 3309863))) (node (node (lf 2886000675) (lf 981870487385358364) (lf 2886000675) (lf 2886000675)) (node (lf 15503777987) (lf 1117015860944126048) (lf 15503777987) (lf 15503777987)) (node (lf 57731273498665) (lf 7453376395475658784780) (lf 57731273498665) (lf 57731273498665)) (lf 3440987))) (node (node (node (lf 900799099506311300) (lf 1008892084880637963) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739076749) (lf 1116987273641361452) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731147) (lf 1103490771497566246) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 7674737329858134196246) (lf 2023651) (lf 2023651))) (node (node (lf 9731940489) (lf 864791193073483830) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957911) (lf 981901273039798324) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967005383) (lf 6051207670890045292552) (lf 14967005383) (lf 14967005383)) (node (lf 3350935) (lf 8560226089090658467876) (lf 3350935) (lf 3350935))) (node (node (lf 18143888187405) (lf 1117019160754192486) (lf 18143888187405) (lf 18143888187405)) (node (lf 869299194305118384) (lf 918844281857867848) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1859683) (lf 8781541966586139164680) (lf 1859683) (lf 1859683)) (node (lf 3473717) (lf 8781695123058330501190) (lf 3473717) (lf 3473717))) (node (node (lf 88253503491431971867082756) (lf 1035922479140667432) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128106595147973) (lf 1103489669972656136) (lf 128106595147973) (lf 128106595147973)) (node (lf 16644907238) (lf 8781343814799604269076) (lf 16644907238) (lf 16644907238)) (lf 3424613))))) (node (node (node (node (node (lf 155653) (lf 3391851) (lf 155653) (lf 155653)) (node (lf 94569074278532) (lf 116553870114856) (lf 94569074278532) (lf 94569074278532)) (node (lf 128106595147913) (lf 1103509461182251016) (lf 128106595147913) (lf 128106595147913)) (node (lf 61030076801099) (lf 101165002129428) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1138699) (lf 1116978478555529244) (lf 1138699) (lf 1138699)) (node (lf 8707709974640019669132) (lf 819749697295401004) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448519) (lf 1103478677137915946) (lf 14027448519) (lf 14027448519)) (node (lf 1728691) (lf 101165404782618) (lf 1728691) (lf 1728691))) (node (node (lf 14027202705) (lf 981884780365135883) (lf 14027202705) (lf 14027202705)) (node (lf 105015642841255) (lf 1117009263874179124) (lf 105015642841255) (lf 105015642841255)) (node (lf 1843413) (lf 7305586267904576503816) (lf 1843413) (lf 1843413)) (node (lf 3178761) (lf 828759099599880230) (lf 3178761) (lf 3178761))) (node (node (lf 1279038238836817932) (lf 864776894657396764) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1153027620096901296) (lf 981894676641169480) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7181492323) (lf 8560289124092278980616) (lf 7181492323) (lf 7181492323)) (node (lf 3244351) (lf 8781695136252470034526) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 1035927981061849222) (lf 105559827677224) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385788735498) (lf 1103478675661520916) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315497005) (lf 6494019607249497178132) (lf 7315497005) (lf 7315497005))) (node (node (lf 112710479126669) (lf 123154362794024) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040468655) (lf 8043735273822407524396) (lf 16040468655) (lf 16040468655)) (node (lf 114912858317001) (lf 127555697811560) (lf 114912858317001) (lf 114912858317001)) (node (lf 2040055) (lf 101166075904032) (lf 2040055) (lf 2040055))) (node (node (lf 46732801122323) (lf 109960223293512) (lf 46732801122323) (lf 46732801122323)) (node (lf 136352328261814) (lf 9150485880549023481910) (lf 136352328261814) (lf 136352328261814)) (node (lf 1558297154224209946) (lf 1044909887320227848) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211543) (lf 891813892698193962) (lf 3211543) (lf 3211543))) (node (node (lf 2214846487) (lf 900805692213329948) (lf 2214846487) (lf 2214846487)) (node (lf 8338874188302428700867) (lf 1008918473428697164) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808136231) (lf 8559955859918876213260) (lf 61029808136231) (lf 61029808136231)) (lf 3227975))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (node (lf 10994736874783114616842) (lf 1117004865827602472) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 12248998395249496195084) (lf 1071941381562155034) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7449976937) (lf 8191246162823429537812) (lf 7449976937) (lf 7449976937))) (node (node (lf 81605370723245044590002182) (lf 94565113888775) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91880723694654925561987088) (lf 954863182198259764) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698586323) (lf 1103509466953613406) (lf 14698586323) (lf 14698586323)) (node (lf 2105581) (lf 936856480001851424) (lf 2105581) (lf 2105581))) (node (node (lf 10256632915856606773254) (lf 116555346771979) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953559213) (lf 9150593966940080570422) (lf 12953559213) (lf 12953559213)) (node (lf 15101304989) (lf 8191102041038283653128) (lf 15101304989) (lf 15101304989)) (node (lf 3440925) (lf 1071961177267748926) (lf 3440925) (lf 3440925))) (node (node (lf 6509830175) (lf 9150449837458353291292) (lf 6509830175) (lf 6509830175)) (node (lf 918844288368394372) (lf 1117009263874359380) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407143297191) (lf 7453232280287582666764) (lf 131407143297191) (lf 131407143297191)) (lf 3244369))) (node (node (node (lf 319495) (lf 85770967089180) (lf 319495) (lf 319495)) (node (lf 11068532859376786243596) (lf 136347495727144) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8707800064226900869260) (lf 1103486373316771876) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974947) (lf 828759098526138390) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 6711312395) (lf 1187857) (lf 1187857)) (node (lf 1387172460461703204) (lf 981894675969933364) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14832803989) (lf 6493920521460625080328) (lf 14832803989) (lf 14832803989)) (node (lf 17249018081) (lf 7453277329477995986980) (lf 17249018081) (lf 17249018081))) (node (node (lf 120407194837147) (lf 1117015860944044043) (lf 120407194837147) (lf 120407194837147)) (node (lf 175926223028272) (lf 981890278594658368) (lf 175926223028272) (lf 175926223028272)) (node (lf 1008928926708908190) (lf 1044936277747367944) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309867) (lf 1071984267011932264) (lf 3309867) (lf 3309867))) (node (node (lf 11476983971) (lf 85769021325340) (lf 11476983971) (lf 11476983971)) (node (lf 57729259987013) (lf 1103458883646619656) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258185) (lf 8781695091172493295628) (lf 7047258185) (lf 7047258185)) (lf 3244383)))) (node (node (node (node (lf 286731) (lf 3539307) (lf 286731) (lf 286731)) (node (lf 56628540137507) (lf 7113965608) (lf 56628540137507) (lf 56628540137507)) (node (lf 15638012101) (lf 693631316280950796) (lf 15638012101) (lf 15638012101)) (node (lf 13355938164705535279146) (lf 936830091722489876) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 614411) (lf 3489988619) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 8265006130714777223212) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 1103489672657010736) (lf 14966972619) (lf 14966972619)) (node (lf 958565) (lf 7453250302382673575962) (lf 958565) (lf 958565))) (node (node (lf 1812127763) (lf 1116992772206690358) (lf 1812127763) (lf 1812127763)) (node (lf 135802505322647) (lf 1117012562409111604) (lf 135802505322647) (lf 135802505322647)) (node (lf 2040033) (lf 8559964864919107715080) (lf 2040033) (lf 2040033)) (node (lf 3326217) (lf 882806693175001126) (lf 3326217) (lf 3326217))) (node (node (lf 121506572230805) (lf 1008892084880736284) (lf 121506572230805) (lf 121506572230805)) (node (lf 5033746499) (lf 109958277136456) (lf 5033746499) (lf 5033746499)) (node (lf 57731139018789) (lf 666609712812425228) (lf 57731139018789) (lf 57731139018789)) (lf 3408193))) (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 22542605918217) (lf 954873077803057192) (lf 22542605918217) (lf 22542605918217)) (node (lf 8043708269824413548682) (lf 1103496267847827476) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 909419) (lf 882806691967041556) (lf 909419) (lf 909419))) (node (node (lf 112711552835717) (lf 126452897726504) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226791) (lf 9150539918246993887276) (lf 12819226791) (lf 12819226791)) (node (lf 123709085556881) (lf 1103490773510832196) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023607) (lf 1044926379994693664) (lf 2023607) (lf 2023607))) (node (node (lf 46732801187861) (lf 109958276907019) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684976283) (lf 9150503894947532996662) (lf 12684976283) (lf 12684976283)) (node (lf 120410684874907) (lf 828752500516749320) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326231) (lf 882806693846089776) (lf 3326231) (lf 3326231))) (node (node (lf 4228112411) (lf 1008892084880834588) (lf 4228112411) (lf 4228112411)) (node (lf 55530505183301) (lf 1117004865827799116) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608643239) (lf 6493929530858903093260) (lf 128108608643239) (lf 128108608643239)) (lf 3408201))) (node (node (node (lf 10000343173) (lf 3441023) (lf 10000343173) (lf 10000343173)) (node (lf 11745452195) (lf 116555346772008) (lf 11745452195) (lf 11745452195)) (node (lf 12249124497688531337228) (lf 16443179040) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7449747505) (lf 8560226080294565445652) (lf 7449747505) (lf 7449747505))) (node (node (lf 1433745) (lf 100064618266676) (lf 1433745) (lf 1433745)) (node (lf 105564995961004) (lf 100062672109620) (lf 105564995961004) (lf 105564995961004)) (node (lf 1728659) (lf 5682227753418909384712) (lf 1728659) (lf 1728659)) (node (lf 2007261) (lf 999913472794427424) (lf 2007261) (lf 2007261))) (node (node (lf 819742003734659206) (lf 1008926169741606923) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362592311) (lf 8043681241621995257920) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 828755799051681800) (lf 1826911) (lf 1826911)) (node (lf 3178785) (lf 999906881764573252) (lf 3178785) (lf 3178785))) (node (node (lf 53330676293661) (lf 8265060165114212745244) (lf 53330676293661) (lf 53330676293661)) (node (lf 1630279) (lf 119853881786458) (lf 1630279) (lf 1630279)) (node (lf 8781695141208057757862) (lf 7674638245168773726220) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3391829))) (node (node (node (lf 1368199) (lf 864776899690758172) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 864785690750517292) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 1103503965503078436) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 936849887629803542) (lf 811059) (lf 811059))) (node (node (lf 5435957261) (lf 126453166161972) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 1117002666804314164) (lf 1499191) (lf 1499191)) (node (lf 1728711) (lf 7305577260705321746440) (lf 1728711) (lf 1728711)) (node (lf 3162371) (lf 882806693040783396) (lf 3162371) (lf 3162371))) (node (node (lf 14698143899) (lf 7114358795) (lf 14698143899) (lf 14698143899)) (node (lf 106115691421881) (lf 8486511185782886891584) (lf 106115691421881) (lf 106115691421881)) (node (lf 193520556818464) (lf 7453367386077380771848) (lf 193520556818464) (lf 193520556818464)) (node (lf 3178801) (lf 7674755369545411149892) (lf 3178801) (lf 3178801))) (node (node (lf 15235113123) (lf 819749693805658152) (lf 15235113123) (lf 15235113123)) (node (lf 57729259986953) (lf 134699301470216) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731139051561) (lf 7231799298206673846292) (lf 57731139051561) (lf 57731139051561)) (lf 3408225)))) (node (node (node (node (lf 548899) (lf 3441009) (lf 548899) (lf 548899)) (node (lf 88859811120682653817520134) (lf 1008906378532012072) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027399305) (lf 134702523580428) (lf 14027399305) (lf 14027399305)) (node (lf 7315742821) (lf 6493992585651732906004) (lf 7315742821) (lf 7315742821))) (node (node (lf 1663115) (lf 105562444922920) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 8265042159511796252716) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 1103509463866605616) (lf 16040845519) (lf 16040845519)) (node (lf 2007253) (lf 1044936278955327514) (lf 2007253) (lf 2007253))) (node (node (lf 10403111059) (lf 981890277923356683) (lf 10403111059) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 7114358836) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711852233) (lf 7674539163777948139528) (lf 16711852233) (lf 16711852233)) (node (lf 3260685) (lf 999900283486847014) (lf 3260685) (lf 3260685))) (node (node (lf 846763051944411276) (lf 774704901304713244) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13624713411) (lf 1117002666804592712) (lf 13624713411) (lf 13624713411)) (node (lf 107598678058756990325784612) (lf 6493920523659648335884) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3522881))) (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 57727112241161) (lf 1035937872303685672) (lf 57727112241161) (lf 57727112241161)) (node (lf 981897982089117834) (lf 1103472078725873686) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449960551) (lf 999900282278887444) (lf 7449960551) (lf 7449960551))) (node (node (lf 7527046280383705464964) (lf 136348502523944) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737416622125) (lf 9150566939844758159404) (lf 35737416622125) (lf 35737416622125)) (node (lf 1008921229322190992) (lf 1103496271203270726) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 206716307161204) (lf 108863999754272) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 954848892909928580) (lf 981896874993221643) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 104466222563498) (lf 954863183674900534) (lf 104466222563498) (lf 104466222563498)) (node (lf 990912328639266970) (lf 8560027915313891016712) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3522841) (lf 1071957878195994672) (lf 3522841) (lf 3522841))) (node (node (lf 6375858207) (lf 1116978477548339228) (lf 6375858207) (lf 6375858207)) (node (lf 97926090784102505085681668) (lf 981901273710936148) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805324288199) (lf 7453178237092054122508) (lf 135805324288199) (lf 135805324288199)) (lf 3342667))) (node (node (node (lf 11074117765) (lf 9060024331) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 1035947767908483112) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 114357061681184) (lf 112713566560397) (lf 112713566560397)) (node (lf 7047094321) (lf 891795194289324054) (lf 7047094321) (lf 7047094321))) (node (node (lf 1695883) (lf 112155286732811) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 954868679756480564) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 828739306377019400) (lf 46734814781461) (lf 46734814781461)) (node (lf 1810621) (lf 828753601907441700) (lf 1810621) (lf 1810621))) (node (node (lf 2214764553) (lf 1117012563415990362) (lf 2214764553) (lf 2214764553)) (node (lf 12953575583) (lf 918839883811356736) (lf 12953575583) (lf 12953575583)) (node (lf 6376087631) (lf 8560081958509419560968) (lf 6376087631) (lf 6376087631)) (node (lf 3211559) (lf 936857586492899398) (lf 3211559) (lf 3211559))) (node (node (lf 1335331) (lf 8486457122796149047324) (lf 1335331) (lf 1335331)) (node (lf 12027736546106405347334) (lf 123152416669792) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1908841) (lf 936849886958714892) (lf 1908841) (lf 1908841)) (lf 3539285))) (node (node (node (lf 4899282953) (lf 954848888546885643) (lf 4899282953) (lf 4899282953)) (node (lf 130304007577765) (lf 1008900880973856812) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449747535) (lf 1103478676869480486) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 7305793441184017317910) (lf 2007267) (lf 2007267))) (node (node (lf 3288604689) (lf 136348502523956) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503578662) (lf 112156897542196) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826967) (lf 8781316786604770230280) (lf 1826967) (lf 1826967)) (node (lf 3252619) (lf 1044936279626416164) (lf 3252619) (lf 3252619))) (node (node (lf 18143888236565) (lf 126453166194790) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197744817) (lf 1116998268758032448) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101305041) (lf 7453376393276635529224) (lf 15101305041) (lf 15101305041)) (node (lf 3375413) (lf 8560289157077627813956) (lf 3375413) (lf 3375413))) (node (node (lf 55528357437477) (lf 981879282806915112) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729796874249) (lf 1103478674856214536) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500509225) (lf 6272586620770541846548) (lf 66527500509225) (lf 66527500509225)) (lf 3539297)))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (node (lf 127005875298467) (lf 900825483422728232) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 1103512759985618956) (lf 1663051) (lf 1663051)) (node (lf 893005) (lf 828753600833699860) (lf 893005) (lf 893005))) (node (node (lf 81000833945388945089052676) (lf 112155286634507) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449600047) (lf 8265060173910305767468) (lf 7449600047) (lf 7449600047)) (node (lf 5436448841) (lf 134703463465030) (lf 5436448841) (lf 5436448841)) (node (lf 8121147447) (lf 8191291202118238208026) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 918844284206678088) (lf 14161240211) (lf 14161240211)) (node (lf 12886417590) (lf 8043645207327418089526) (lf 12886417590) (lf 12886417590)) (node (lf 52232909905995) (lf 101164196823048) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244303) (lf 8781559997477323096102) (lf 3244303) (lf 3244303))) (node (node (lf 8117414155484147122316) (lf 774704904525938716) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14161600707) (lf 8265123241897275113548) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616135) (lf 7305577262904345001996) (lf 61029942616135) (lf 61029942616135)) (lf 3227973))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128457) (lf 981896874993221672) (lf 57727649128457) (lf 57727649128457)) (node (lf 42336231399437) (lf 1103490770423824406) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040902830) (lf 7674728321559367811092) (lf 16040902830) (lf 16040902830))) (node (node (lf 385035) (lf 900814492802809900) (lf 385035) (lf 385035)) (node (lf 3288703017) (lf 94565114347564) (lf 3288703017) (lf 3288703017)) (node (lf 6107603027) (lf 1103509465611436106) (lf 6107603027) (lf 6107603027)) (node (lf 16712016057) (lf 127555697704992) (lf 16712016057) (lf 16712016057))) (node (node (lf 116558702747780) (lf 981901276059746388) (lf 116558702747780) (lf 116558702747780)) (node (lf 104465551409306) (lf 981884781439172662) (lf 104465551409306) (lf 104465551409306)) (node (lf 14832853197) (lf 828753600028393480) (lf 14832853197) (lf 14832853197)) (node (lf 3277083) (lf 8560226095687728234544) (lf 3277083) (lf 3277083))) (node (node (lf 12819095703) (lf 7822284264148849655836) (lf 12819095703) (lf 12819095703)) (node (lf 112713432342661) (lf 9150593983432754987092) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407143526567) (lf 909804095509102604) (lf 131407143526567) (lf 131407143526567)) (lf 3457357))) (node (node (node (lf 13221798021) (lf 85764591550475) (lf 13221798021) (lf 13221798021)) (node (lf 59926403915789) (lf 123152416636968) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 134706147213344) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657384043480219696) (lf 6493992586751244533782) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1433759) (lf 119855827861556) (lf 1433759) (lf 1433759)) (node (lf 12282388643) (lf 105560230330420) (lf 12282388643) (lf 12282388643)) (node (lf 1531287650685190164) (lf 5682263782215928414216) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 210014640652382) (lf 6494019616045590200356) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10404098780955983101962) (lf 1035951068658057312) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12819292319) (lf 954868680830386240) (lf 12819292319) (lf 12819292319)) (node (lf 123710025195727) (lf 891813890416492552) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326247) (lf 1044946176573243466) (lf 3326247) (lf 3326247))) (node (node (lf 11208532131) (lf 9150566931048665137180) (lf 11208532131) (lf 11208532131)) (node (lf 15503843527) (lf 126450951569508) (lf 15503843527) (lf 15503843527)) (node (lf 8121032807) (lf 7674755338759085572108) (lf 8121032807) (lf 8121032807)) (lf 3473755))) (node (node (node (lf 900799099506311300) (lf 1008892087766876188) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 6936768500368374268044) (lf 7084369473998944649260) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6375989319) (lf 1103492970520854566) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 8560181045397803286550) (lf 2023635) (lf 2023635))) (node (node (lf 11879456909) (lf 900819990092513334) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091751) (lf 1008922871206674484) (lf 105015777091751) (lf 105015777091751)) (node (lf 14161600663) (lf 6124994647185017716744) (lf 14161600663) (lf 14161600663)) (node (lf 3449251) (lf 8560289139485441769508) (lf 3449251) (lf 3449251))) (node (node (lf 10477894764999764770828) (lf 136347495776267) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9445602264933595545776) (lf 9150503904843137646664) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6913040483) (lf 7674755336560062316552) (lf 6913040483) (lf 6913040483)) (node (lf 3506485) (lf 8560226109981379395658) (lf 3506485) (lf 3506485))) (node (node (lf 88255274378863047984037892) (lf 1116987273641295912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027399367) (lf 1103490769484300296) (lf 14027399367) (lf 14027399367)) (node (lf 15638249672) (lf 738671705165398036) (lf 15638249672) (lf 15638249672)) (lf 3457381))))) (node (node (node (node (node (lf 286725) (lf 3441003) (lf 286725) (lf 286725)) (node (lf 11544076420) (lf 119852807651368) (lf 11544076420) (lf 11544076420)) (node (lf 14027399365) (lf 1103512759717183496) (lf 14027399365) (lf 14027399365)) (node (lf 61030076604459) (lf 855765297221861396) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 106507) (lf 94560953106443) (lf 106507) (lf 106507)) (node (lf 8707709976289488437388) (lf 9150404810258172526636) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966989007) (lf 1103509463463952426) (lf 14966989007) (lf 14966989007)) (node (lf 1108019663920054450) (lf 936833390257373210) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 936845489248239752) (lf 1008906378532012043) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 105015642841239) (lf 1008926169741606964) (lf 105015642841239) (lf 105015642841239)) (node (lf 1745097) (lf 7453160220494521352200) (lf 1745097) (lf 1745097)) (node (lf 3211529) (lf 7674638259462424887334) (lf 3211529) (lf 3211529))) (node (node (lf 1279039888305586188) (lf 900805692213231644) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1597507) (lf 9150566955237920948296) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 8781695088973470040072) (lf 15504007363) (lf 15504007363)) (lf 3277119))) (node (node (node (lf 1335431) (lf 3375481) (lf 1335431) (lf 1335431)) (node (lf 1035927981531652230) (lf 105560230330408) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410416455883) (lf 134702523645972) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906480301) (lf 828759098391920660) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552868493) (lf 9060515880) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745452199) (lf 8265096202707324796972) (lf 11745452199) (lf 11745452199)) (node (lf 123709085573325) (lf 134705745166440) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130743) (lf 1044925280483049504) (lf 16712130743) (lf 16712130743))) (node (node (lf 3557007381) (lf 1035937874518523976) (lf 3557007381) (lf 3557007381)) (node (lf 16644571321) (lf 8265060179407863906358) (lf 16644571321) (lf 16644571321)) (node (lf 1558295504352788506) (lf 6125057697579801018376) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227927) (lf 8781559999676346351658) (lf 3227927) (lf 3227927))) (node (node (lf 4228128799) (lf 918820090991247388) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 8486511192379956658252) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 8781316788803793485836) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260743))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 10994736874783047434250) (lf 981901273039798312) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 100344827885064449117683724) (lf 134701180551200) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449976913) (lf 8560181044298291658772) (lf 7449976913) (lf 7449976913))) (node (node (lf 1187979) (lf 94565113888779) (lf 1187979) (lf 1187979)) (node (lf 106114751783085) (lf 981884780365135924) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916739) (lf 1103512766159634536) (lf 14295916739) (lf 14295916739)) (node (lf 2105565) (lf 1044942872669356064) (lf 2105565) (lf 2105565))) (node (node (lf 10671546515) (lf 1117009263874179079) (lf 10671546515) (lf 10671546515)) (node (lf 12953559197) (lf 100062672486454) (lf 12953559197) (lf 12953559197)) (node (lf 14832804045) (lf 8560036922513145774088) (lf 14832804045) (lf 14832804045)) (node (lf 3473693) (lf 891820490707484740) (lf 3473693) (lf 3473693))) (node (node (lf 4362346525) (lf 7822320292945868685340) (lf 4362346525) (lf 4362346525)) (node (lf 954873085387358340) (lf 1008926170010091610) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 135805189808295) (lf 828755799320117260) (lf 135805189808295) (lf 135805189808295)) (lf 3260753))) (node (node (node (lf 581639) (lf 85765396856843) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 1117019159478976552) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132620) (lf 1103489671851704356) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974931) (lf 855785094336987158) (lf 974931) (lf 974931))) (node (node (lf 1140957193) (lf 9328951348) (lf 1140957193) (lf 1140957193)) (node (lf 1387172460461703188) (lf 1008916274136809524) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14295802005) (lf 828743704423596040) (lf 14295802005) (lf 14295802005)) (node (lf 17249018049) (lf 7674638258362913259556) (lf 17249018049) (lf 17249018049))) (node (node (lf 10537361555) (lf 1117015862219309152) (lf 10537361555) (lf 10537361555)) (node (lf 175926223028256) (lf 981890278997311552) (lf 175926223028256) (lf 175926223028256)) (node (lf 1843297) (lf 1071957875511640072) (lf 1843297) (lf 1843297)) (node (lf 3440941) (lf 8560172060188781084734) (lf 3440941) (lf 3440941))) (node (node (lf 12013854883) (lf 1116978477548732444) (lf 12013854883) (lf 12013854883)) (node (lf 40136939708425) (lf 666607519493423112) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258153) (lf 675621310113693716) (lf 7047258153) (lf 7047258153)) (lf 3277151)))) (node (node (node (node (lf 548875) (lf 3285391) (lf 548875) (lf 548875)) (node (lf 56628540203047) (lf 136347495333928) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490495625) (lf 1103472078054785036) (lf 13490495625) (lf 13490495625)) (node (lf 13355929156955920744490) (lf 1044916484389994516) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1155211) (lf 9328558120) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 864785693166534700) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 1103490772168654896) (lf 16040714443) (lf 16040714443)) (node (lf 958549) (lf 882806692369694746) (lf 958549) (lf 958549))) (node (node (lf 10134659219) (lf 1116992772475125814) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 123152013983796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2040009) (lf 828747002958528520) (lf 2040009) (lf 2040009)) (node (lf 3178765) (lf 891813892429758502) (lf 3178765) (lf 3178765))) (node (node (lf 103914386186381) (lf 85768618180636) (lf 103914386186381) (lf 103914386186381)) (node (lf 5570617411) (lf 1117002666804543560) (lf 5570617411) (lf 5570617411)) (node (lf 59930162274341) (lf 6051198665889813790732) (lf 59930162274341) (lf 59930162274341)) (lf 3440961))) (node (node (node (lf 1597579) (lf 3473785) (lf 1597579) (lf 1597579)) (node (lf 57727112241189) (lf 981894675969933352) (lf 57727112241189) (lf 57727112241189)) (node (lf 927853687049044106) (lf 1103509461987557396) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 909415) (lf 891813891221798932) (lf 909415) (lf 909415))) (node (node (lf 112711552966797) (lf 126450682626059) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452263) (lf 8265123224305089069100) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322191048) (lf 1103496271069052996) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2039929) (lf 1044931877552914464) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670547) (lf 1117002667811340360) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819259547) (lf 8043735279319965663286) (lf 12819259547) (lf 12819259547)) (node (lf 999920078253867210) (lf 7305649318299359805448) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3408153) (lf 891813893100847152) (lf 3408153) (lf 3408153))) (node (node (lf 6375596059) (lf 85768618278940) (lf 6375596059) (lf 6375596059)) (node (lf 55531042054213) (lf 9150621000632472748108) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805726957799) (lf 7453160222693544607756) (lf 135805726957799) (lf 135805726957799)) (lf 3162443))) (node (node (node (lf 11074084997) (lf 3473791) (lf 11074084997) (lf 11074084997)) (node (lf 783720904639398026) (lf 1117009263874179112) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912724082885) (lf 134702925594656) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315726417) (lf 8781587009179482718228) (lf 7315726417) (lf 7315726417))) (node (node (lf 1695889) (lf 105557411659787) (lf 1695889) (lf 1695889)) (node (lf 97318457409680) (lf 1116992771199516724) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698569923) (lf 6051162634893771505672) (lf 14698569923) (lf 14698569923)) (node (lf 2007229) (lf 1044949469739221024) (lf 2007229) (lf 2007229))) (node (node (lf 2214780949) (lf 119853479051275) (lf 2214780949) (lf 2214780949)) (node (lf 11732417495893667069982) (lf 900825485301841984) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6510338139) (lf 7305676339897124077576) (lf 6510338139) (lf 6510338139)) (node (lf 3277089) (lf 1044942878038360132) (lf 3277089) (lf 3277089))) (node (node (lf 6510092321) (lf 9150503880653881835548) (lf 6510092321) (lf 6510092321)) (node (lf 12027628456416746422278) (lf 1117012562409193562) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 9076843046387410583718) (lf 882806691430170636) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424597))) (node (node (node (lf 1630343) (lf 900805692213133323) (lf 1630343) (lf 1630343)) (node (lf 103915460059277) (lf 900814488306352172) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465227) (lf 1103509463061299236) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 1044936278686892054) (lf 679987) (lf 679987))) (node (node (lf 2214731785) (lf 7113965575) (lf 2214731785) (lf 2214731785)) (node (lf 30239992635415) (lf 954875276826345524) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728663) (lf 7674512142180183867400) (lf 1728663) (lf 1728663)) (node (lf 3187075) (lf 891813892295540772) (lf 3187075) (lf 3187075))) (node (node (lf 14698111123) (lf 136348502524004) (lf 14698111123) (lf 14698111123)) (node (lf 106115691421873) (lf 1008911876761583680) (lf 106115691421873) (lf 106115691421873)) (node (lf 1585320401457250336) (lf 7674728314962298044424) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211569) (lf 8560199085085080240196) (lf 3211569) (lf 3211569))) (node (node (lf 8338730055520019054755) (lf 864785690750451752) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874309) (lf 1103472077786349576) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121032777) (lf 7305586274501646270484) (lf 8121032777) (lf 8121032777)) (lf 3440993)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553286) (lf 100062269456424) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 128107132035209) (lf 1103490769752735756) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742797) (lf 828752501322055700) (lf 7315742797) (lf 7315742797))) (node (node (lf 1155085) (lf 109960223064104) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 900814490185564204) (lf 7449468971) (lf 7449468971)) (node (lf 8781650092566125297862) (lf 1103512762401538096) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023543) (lf 7674728324857902694426) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 1008911876090232843) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 136347495727156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711950537) (lf 8559982879317617229832) (lf 16711950537) (lf 16711950537)) (node (lf 3326221) (lf 1044936279760633894) (lf 3326221) (lf 3326221))) (node (node (lf 990878240020267148) (lf 7084324429206577840156) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14161584323) (lf 8265096220299510841420) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076771388835266596) (lf 828743704692031500) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3547567))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 109958276907048) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679437) (lf 1103478675795738646) (lf 1679437) (lf 1679437)) (node (lf 61030076833839) (lf 1044936278552674324) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7527046286980976582794) (lf 136348770959400) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288719401) (lf 1008900881242652716) (lf 3288719401) (lf 3288719401)) (node (lf 1008921229322158224) (lf 1103509465343000646) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712130793) (lf 111063023042592) (lf 16712130793) (lf 16712130793))) (node (node (lf 116558702747794) (lf 1008918473160097803) (lf 116558702747794) (lf 116558702747794)) (node (lf 104466222563482) (lf 9150539923744552026166) (lf 104466222563482) (lf 104466222563482)) (node (lf 999919527894007962) (lf 8781388844198808289288) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162395) (lf 8781541988576371720240) (lf 3162395) (lf 3162395))) (node (node (lf 10671579287) (lf 7822239228152575868956) (lf 10671579287) (lf 10671579287)) (node (lf 97926681079912863791333380) (lf 981901274113589332) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805324288167) (lf 7674539165976971395084) (lf 135805324288167) (lf 135805324288167)) (lf 3375437))) (node (node (node (lf 13221601413) (lf 9060122635) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 119853881704488) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871693) (lf 134704133701664) (lf 130305886871693) (lf 130305886871693)) (node (lf 1657385143260479568) (lf 936831191234117654) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1302663) (lf 116557292929076) (lf 1302663) (lf 1302663)) (node (lf 3691421747) (lf 981890277923356724) (lf 3691421747) (lf 3691421747)) (node (lf 1531287650685304900) (lf 7305541231908302716936) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1153055660864929980) (lf 7674593222366639472676) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 153933775552532) (lf 1117012562409111563) (lf 153933775552532) (lf 153933775552532)) (node (lf 106115691372719) (lf 918839884214009920) (lf 106115691372719) (lf 106115691372719)) (node (lf 6376087583) (lf 8781442887394336833544) (lf 6376087583) (lf 6376087583)) (node (lf 3227943) (lf 999907981276201030) (lf 3227943) (lf 3227943))) (node (node (lf 2617548835) (lf 9150539909450900865052) (lf 2617548835) (lf 2617548835)) (node (lf 12027736546106338197510) (lf 1117015860944076896) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047274597) (lf 1044936278015803404) (lf 7047274597) (lf 7047274597)) (lf 3359067))) (node (node (node (lf 79791760605864921497911300) (lf 954848892238331932) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130304007577741) (lf 94564711301164) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 134702523793446) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 7674728322658879438870) (lf 2007251) (lf 2007251))) (node (node (lf 5436088337) (lf 136347495333899) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091763) (lf 112157300195380) (lf 105015777091763) (lf 105015777091763)) (node (lf 1630359) (lf 5682272789415183171592) (lf 1630359) (lf 1630359)) (node (lf 3260675) (lf 1071957877390688292) (lf 3260675) (lf 3260675))) (node (node (lf 18143888236557) (lf 1117019160485757030) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115557171377) (lf 7822338331533634011208) (lf 106115557171377) (lf 106115557171377)) (node (lf 17248821457) (lf 7674737322161552801800) (lf 17248821457) (lf 17248821457)) (node (lf 3391797) (lf 8781695121958818873412) (lf 3391797) (lf 3391797))) (node (node (lf 55528894308389) (lf 1008900880973791272) (lf 55528894308389) (lf 55528894308389)) (node (lf 12101532530700077006856) (lf 134702523547656) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 136904835915977) (lf 828747003763834900) (lf 136904835915977) (lf 136904835915977)) (lf 3375461)))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 954868679756480552) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979623499) (lf 1103464382010146836) (lf 58829979623499) (lf 58829979623499)) (node (lf 892973) (lf 7305658332095684329492) (lf 892973) (lf 892973))) (node (node (lf 81000834017446539126980612) (lf 116557292929064) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702699) (lf 918828888695078956) (lf 11879702699) (lf 11879702699)) (node (lf 6510223437) (lf 134703731900490) (lf 6510223437) (lf 6510223437)) (node (lf 974951) (lf 8560226083593100328986) (lf 974951) (lf 974951))) (node (node (lf 7748434236364146507923) (lf 954873081225707592) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261814) (lf 8265042165009354391606) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909840411) (lf 882780298318970888) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 8191291208715307974694) (lf 3260687) (lf 3260687))) (node (node (lf 990895282651824268) (lf 9150359765465805717532) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 15235342531) (lf 981896875664425036) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616103) (lf 7453151215494289850380) (lf 61029942616103) (lf 61029942616103)) (lf 3342661))) (node (node (node (lf 2483101701) (lf 3441021) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 1008918473160097832) (lf 1400875) (lf 1400875)) (node (lf 59928820162629) (lf 1103496267982045206) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040706222) (lf 8191237155624174780436) (lf 16040706222) (lf 16040706222))) (node (node (lf 385031) (lf 94567328940076) (lf 385031) (lf 385031)) (node (lf 4362477613) (lf 1116987273641754668) (lf 4362477613) (lf 4362477613)) (node (lf 5704933443) (lf 1103512764146368586) (lf 5704933443) (lf 5704933443)) (node (lf 9445854497302812360888) (lf 130854232637472) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1237015) (lf 981901273039798283) (lf 1237015) (lf 1237015)) (node (lf 1581245) (lf 9150566945342316298294) (lf 1581245) (lf 1581245)) (node (lf 14832853149) (lf 7305658325498614562824) (lf 14832853149) (lf 14832853149)) (node (lf 3326235) (lf 8781695110963702595632) (lf 3326235) (lf 3326235))) (node (node (lf 14966579351) (lf 8043645193033766928412) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289221) (lf 116555346903124) (lf 117111747289221) (lf 117111747289221)) (node (lf 127008828350631) (lf 936825693675978764) (lf 127008828350631) (lf 127008828350631)) (lf 3490125))) (node (node (node (lf 1105927) (lf 85771235426332) (lf 1105927) (lf 1105927)) (node (lf 11068532859376786292772) (lf 1117015860944044072) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130306155323533) (lf 1103473179177041956) (lf 130306155323533) (lf 130306155323533)) (node (lf 974965) (lf 828752501456273430) (lf 974965) (lf 974965))) (node (node (lf 1695903) (lf 119852807651339) (lf 1695903) (lf 1695903)) (node (lf 12282388627) (lf 1116998268757737524) (lf 12282388627) (lf 12282388627)) (node (lf 14295916693) (lf 666607513789169672) (lf 14295916693) (lf 14295916693)) (node (lf 210014640652350) (lf 828759099465662500) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 85232590831888008332066826) (lf 1035951066443415563) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864796144030826654) (lf 954868681233039424) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025195679) (lf 909828288926007304) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195179) (lf 999913478834339920) (lf 3195179) (lf 3195179))) (node (node (lf 11476967587) (lf 1008892085149630492) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 1117019159478976612) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274569) (lf 8191264172823892541452) (lf 7047274569) (lf 7047274569)) (lf 3490139))) (node (node (node (lf 109960357789828) (lf 85768618082315) (lf 109960357789828) (lf 109960357789828)) (node (lf 8707709976289488486564) (lf 8043600165833586163756) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449731143) (lf 1103496269055787046) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 8560226081394077073430) (lf 2023603) (lf 2023603))) (node (node (lf 14026940557) (lf 918834384642424843) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091735) (lf 116554944118836) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577716423) (lf 6493929528659879837704) (lf 16577716423) (lf 16577716423)) (node (lf 3482023) (lf 8781650068370359042084) (lf 3482023) (lf 3482023))) (node (node (lf 10477894764999764770828) (lf 136348770959466) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1153027620231151800) (lf 954873078876897352) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7181475939) (lf 8560199052099731406856) (lf 7181475939) (lf 7181475939)) (node (lf 3522869) (lf 8560289163674697580624) (lf 3522869) (lf 3522869))) (node (node (lf 94569074278532) (lf 100059182432296) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912455614601) (lf 1103492968507588616) (lf 114912455614601) (lf 114912455614601)) (node (lf 136355080093896) (lf 747678904554356756) (lf 136355080093896) (lf 136355080093896)) (lf 3506533))))))
set_option maxRecDepth 524288 in
private def p31124 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43ae22e84b28ed31bac36b419790321da20cac1970daa06523b7c28f01ea0d8c162475f8ede1d7a3c2c7270f091d8e2b2873d899214d21c1c7630e790dee1c186c906f51ed63c487b48e6f20d439b50e9810e03ac12c80450135439e14290e581fa0b42871c033079143860fb8f9c8e3f0a8416740c5818a1c7c40787e70ab1437e0278fe0a1bb1a847d050db8556190a86cc069009e01f286bc4910ba5435638f80c4a05f012c034902ea1a7101403e50d1820a121407150cf820a121c0714079804e007c03c50cd8df6027a041c0510105432e15282d0a19315a42ac47a58116410a38ec0c50e3a20943d290a4a18f1e8438250c580c2023437c90a6a1871e5c3ca836aa1831ce43d1509b871a426a820d04101894076149901ca17f041485d50bd8f461ec641b87b0a177024c14f80e288630254218471980c2031438c88350e0a01dc0038206a173169484c4435812a10d285bc06d0542038a85ac3f1094542ce06790b181c20b3a402c805107a212c36e50af85e2410a302c6051f4142b601d809ea157033c16850a788de01841c690a6a1530184853c3eb07a1428685080c4a14b01841f583d4a1470aac31f50a18e3a1c2403b47238e46031284fc4e70a31427606580dd059d426e30384248deb018437a50998df20f5284bc7190189081e1038212903f20f440f8670a083410410b4787901e1e1a84ac0cb01ba0b42849c251059540c6393873a8fd3005c06290310de11d963f48764a123038425b479d904a1e72847c1df050542360879020a1170e041935089881a0f0a3d5c7890f55421e1b882d08df71bec062508580aa420e13681df03fd1c6e38d80c4a0670314819815ca10341d41b5503f83ba40fa83fc7090e25406603690188483022c120506b8d1641aa3b1c80f0ec541f602c8202a073016481c506380d2418a838c0fd20e141ee35e8326a0f31f243c48716a0ef0a84168507590561e3a839c2fd070141c613982cea0df0a8411046b38d6641b63608829107a20ea80cc2a1203141ae34c86b2a0d300c400e82028fb320f43ec50678c56172a832c2c106c920ae416882a8e431c8406247cd907a1f32831c10120914186244863ea0bf125431f505d8912038a82dc2b10c7d408603581bd20413f7e0278fdea0b3076c2d282188eaf20943ab4709904a1c22821c06320851c4641b87109f4319c43608fa11039415e38186e0a0ab3e3c3fb50298ce240a43fb504d8eaa411641b875ea08341143ab475b80ca41323a9c1a302ee031404e86fb8e3220d438746f98f56031437d87228ddf1d4c3ad86ef0df21c143d49040a0a71c7406246f5818a1c6438e86ef0dea1c143d29041a08201da828c0c507a21c74827c8250f4941360ed8212a0970e341eb4fbd809e3ef23b7c8370edd41260268078a08f025424180e28e4f20943935045904a1c72821c0c50e3a1bd439381448ee71be43b9504180120f4281fc2ad00da0bf4110503d901e1cf2815d02b0ea540ee02a903983ba080a81bc8350ea51ce641b87388f4320d43d05035818a1c7437a87a5079d40ce39c9031906e1c6a3d9c73d101e1eca817c0fb00f140b6087814c8e531ca44078758a05720d4382502990922072431c17710c5409e37c875aa04b212c811c83d1009408617f814c840f1d6c06286f90e410806100801f040d407e207807ea03b076c108501b858a03143b688350e3140660ee822080ff01a403f481789ce04e237fc6ff102d405e7c886b080f7014403d48478dbe1c0e4238703107320e4360501582020b3a7cac6991f293f9e25085ef1fcd404e0f381e90d0d3fbe1a38feea02307242b6500f8d321b82806c8290eef20f43bb46fd90561bf43c783649fff1b042b78fff10751c063f8870120171e4c1b3500983c200da803c6a10dc140160e783668f0321243c050038ad640063e68fff907a1fb23bcc77906ce1bf43c74ffd85ce3f263608fc90ef11ad634586b49043208433847cf905a1f3a399c7010e653fee3e587d790921f5a7fcc33706720b841274ff78e8a3fd641687789fe700c4019858a9fdf152c7f74ff183da0aac1274fef814a066a7f6c3470dad3fae153824e9fd31b7432b8847109220427f3c6b1097315ac415882d0fdd12be25780cf09713f96350834d05e93f8e19b833b0126077c154824e89f7140427d811e9fc301a408080789fbf01a420c807e9f630e6c7d84fdd812a122c1cd84349fb7043c0994fd9826600c41014fd786820cea7eac3450dad3f4e3d38fd1901e1ca22dac3df0b5616d43434fcf81aa036c01b4fcd8d1a16647e5c6c10ff63f26416883e83c307840f186869f8f1af428c4fc5892a038a7e1c54308cd3f062a7856e9f7f01a403c47e3906a1f8a7dec069082e01f27ddc487096d3ee6034810100f93ede034841100f93ed625187a1106a1f027d9c2a50c813ec604a848b08593ebe24384b7019615927d5c095072a3eaa7d6c069090a0ffc1ef407b80d2040c205807a9f57113c241842c9f531b041b2883b107a1e327d3c54b06921b5a7d2c54b0dad3e8e36087d71f43212441c4f9f8c2e107c3064f9d8d161acc2c988290ff320f43fc4f9b8c4a097c7ccc6c10ed220644204f97883e149a7cac6b31f271b7c7c8c8271f1f21244234f8d8d161a7435a4f8b8c3a110a7c4c2bf0c3e097a358c68b0d613e1e24e84a11751) (ReplayFast.packedGroup 6 0x3a34213863b188a208a746ce8d1d360aac31e51f781fe12d28fac39b07bd111e1d68446a3e716448f8c7fb100d47be40191e2a3db0ba43368596888f12748cc91c9088d0f2e348882287830f0401083caa3d7208c37f865ca3d303fc05a51e785ae1dfc17251e58fa620fa8cdc6112346466a8f1d1cf12e5477e2a7856c915f477c41488aea3c319b42c851df92d2186c8eec68b0fe5476e3e687f90b2219ac26b51cf8c26473a8ecc4c509d1475e30e9194a3ab1ee43f6460d8c3220e43e4860ca3a71ab418948af8d3222bc35851d19046200c30751cf8c5a18328e6c34b066d471629f91c4a3971d2441f51c98f921eda8e3c7ed0ad547160b58530a387153c29251c1811202348c584bd237f1f6c8dec7cf09b146ee34c86b4a37320a435a51b7839e15c28dac49f0c3a11228d9c13109d146c624c856aa35f131429751ad82d646ae2648530a3530d0436b5075a0ea0d9a8d3c2bf04c146960968184915f17c445751a39006208a8d0c61b12d1467e34888eaa33b077c127519b92e646644b45195811a021c8ca5199811a022c8c65197a0da1ad28cac49f0891464e0448087232307340c1518f825a23aa8c6c57f0c1d462e25e8526a3131ef43a3518780ca1ea4827902720a600341095185811e066a8c1c6d30daa11828c0c53d0a6945fe38887a29b9b03cc07380f11b9945f61c683ed22f70f447e9d0c700ed20ee031883b1fa605128bcc17b01350d3e1478363069d45de02080f1047a0fcc03b51758a8a067a6edcde10b4a376a8b9c561099214ba8b8c62708d145be06780cd0c7d45b615182cea2d704047dbc0511f6d45a6277852ea2cf06dc0a65165899214e42ad852ea2c703b40238441013d458616780e10965457e3828076a2bb00fc03b45c18b761704343515b8b161a1a8acc5490dad455e0809155882a02028a9d02f03290e761cf839d0d0d45463d583cea067022c14a9032a29f40ac109514d85460dc48a3514b890e105425b5149827215240cd5147820a0b428a2c3fb07bd450e23987aea28301ac0de80e2a27f00c4099513d86ee1b5a89dd021227300747df512d86be0d0c8965137854a0b3a89ac0e1096144ce28d8160a263151c36b512f86be44b616d833aa2570dc415182d0a2530a8c0e090ce9f8b07047e2512787120f3a877c1bd00d643ba892c49522150c3618683070d0d3f161588fc4a247110404e50ff86c243fa890c41100fd447e27383c6a23b00d4101511b85ca1ddc3c68364a2330784101427b8d7a180a13cc27b04f21b5a88bc373064d44562cd8600a2270dcc36b5111806a0f12887c7af0e461c143d5807700120f3a886c75d0f560f4a885c2b10c810c5e0d5810d062d442601381fea20f139c1e5438382ba0e0c123510580ee40ac80e51038e1201da880c49307260f7a87fc2ed063943f62d090fb87120f4287cc1bd20590a0624980e284fb0a04369827ca1ef186c3f950f58f82128a879cfcb0b2d43c62b38518a1a703fc22e80b4a1a30e4c1e350cd806208121ccc6c10f2a0d9a1cbc399072e1a1a862c2b106bd42d638186dca15b094410050a9809a3efa84dc83f212f1fc42b550598f7e20fa825c7591fa20512824c6bd0c0141063568310862f1c9c0a2430f861e19fc18b4fd9821a05127c5c0872199081e032820690930194820475381d21d4a2dac06f0b69211623b90c48ddf019c377484381e642d2420c08d213520f60339058907711e4825483780b23f6241ac06f21a520b603790d0904b11c48544821810e42b203bc06100ed165634685948b2f1a342cb415d81120572108c0650421027e043809e8487022c121415f8112057a0b0c08902c10f4e03383d287a3019c1e8409b810e026a211c08d08450f3e03383ce87af019c1eb43d580ce0f5210ac06504290866032821884270194109421780ca085a0a2c063028910860468420813b021c04e40a1810e028240cc49f1f150ba634882e885cf1a4417342eb8d220baa26ec68f09b9136e34784da89b31a3c26c42e58d220b92123c08b048d1096046842489af1a3c26b4245811609122ccc68d0b31164634685908b271a342c9480f80d64122404c82d10411e0e41687828e6320b439847fb905a1fea3f9c83d10751ee641e87b88e8720f43a146f3904a1bca3d7c835212d1bb641a86ec8f2f20d43d747958f2e1e523bfc7970efd1dae3cb876a8e971e5c3a547358f2e1cd23f8c7f30fe11f7e3f987de8fa71fcc3e947bf8fe61efa3a4c7f30e91200e40c88089003206440047bd90321ef23fec8190ff91bde42486f68f93212440147898f121f223cfc7890f3d1f9e40787e68e9f203c3a746f1906e1bc23cdc8370f351d4641b87508d832114360483f90861b0241dc83b0d81208e42086c0903b20fc3604671904619c237bc81d0ce1005e37b80168de71bcc00b46f18de2005a376c6ed002d4076032901ca1db068c876506f80da41ba7f8c0931fe13fae0498fea885b025421640b5811e02d2110c06d044110be04a842e88670254219422980da08a2112c06d0449088e0368222844f01b4113424f8126093a1efc06f07bd0536035814c810301a404040b3811e02ca058c08f016102de04780b689d31a54274407d80d201f235fc6930d7d05c604881709f73013c7dc4fbd82063ef2877c2b120b940b6035902ca1db0224085817502b9)) (q (ReplayFast.packedGroup 6 0x340297dc06b1bd64be60348d1c9bd74be40a981551bd54be670281511ca14b6e28792daa097412c10c52eb9a12053c67752e9804a006409c52db8a12009400c92cf25b64ba409c8e32a5d301ac0348d6102a239b296dc6bd25b64ba4975889691d723ac3f552f5a5ea1b8297bc62f0db94bd684b8850a5e70d94429c79510a54bc61158d5492a30d244a852ef8eee0b9a491c923039e24426f8c15302aa37c2976cff50fdd4bae445806f004a006444f81390256390c1f68e4ca5d3225c0378069005200646bb8d8307ca35bc28483c6a5cf1af4012801902a6054428481391c1d4b6e00c802704064b6a972c2331a554b8e06c80c905a14b8619f8380a5bf14fc36b52dd80da01a47078dff046a337a96dc06d00d24b6c96e8ed79dae08d469852dd80da01a4117823b1a854b6e03680691b063c841168efaa5b308c41168edea5af00541eb52d5845a360a969c019004e080a968d289238d4b3e06d80c9096d4b3620c8080a5973efc00f8220869f069c1a752c9851a081a963c6ef04254b1612792c385b64b061a08336a57f075c953c29b0425440e25191030f89012e02592a6a03f014480f52bd9f9e0f7a95dc49307bd4ae6153826b059d4ade1ca842ca56b404c1104fa586863e92959c51f02c13f660d58fd8a563018c0d98720a55f132c1d18686a55b0a4c10c52ab80b6139c1e452a983620512213c53d084e45ca953c0fb00f94a9683a906aa547123c950c3a3085d4a7e41188030c114a7640187dc92bf0cfc4af529ba536049c09589d2a53726bc0948afe90e74a6c432812b10e54a6e094812711ad4a6641487f90b214a5e19f86d6a52b130c35686869fab1ba47ea5293809a01fa8f6c3af23da136c335866f0b2e496c17351ed8fa21f543fe877f23d94a461d7928f8afe1642927c6670cd2493a946c5450af14a2e309854f251619ac33388050c114a2e2a78613188a4162944c61b0bca0ebc8ed44d58cd613542cb528790261972226c6250132208c3de844ca3c33fd43fd91e105cd47ce30d862d0afe47cc30450598a9e148240cd05910314a161a48627015e0a0a871c01d21c54a0e1a68366a50334f478683e71e1d20563fd8814a4ff0f642e7527d8bc617c445548b7916e179c4b8527b8d4649e637386bea4ef207493acff505c9453e8a78076a4e70254048853f0a6549c6069926f805a0882936d1fb0ad949ae8f29250a4d33e3c36f52678fa6135a932c139033919c63e98670a4c7152c23352619c0a37dc0bb8d96a4bf0b9c3bf88330d69490e0478093248609f292ec59324b71ff43bd525985ae049c173525785ae0b9a92ac1210339239e47381f303f222aa473c8e7111d36e62bf85929b63024c6d88db902ee05e47004db99b62023c0498d9302ea36e2929c5f10d61239e0fa88e6a493179c2c94e0782560b9c46dd24b24a121de04a80910a764922434c8690252049c46d486990d204ac43b4e039bfe337c6f382f10462381c1b88e02a4a312f426c524f89b24936173924b8efe1f528a4c08f0056006c0489149032949262628534a48f0b4413e45a98b521a1a741c8230dfe195a6fac8230ffa16426d8c08f012602446d88e8302f637d2922c8030c1545f623b917ca487006c0168202a483468c305523f90461bfc32d523d896e119a91dc54f0a451cf604a80910e7936de0bd81751b6d48e6404884ca46f1bfc41151bda37a207291ad1e509ad1ace34586b2a4670a9c0f28222a44b0a849125231949628ec1d68a2ca45f1a443bb87f304ba0baa916c1eb03da1a1a915c68703da0cea914c7d90fda15b2913c08b05161c82912c1dd044547a68f483490165109623b838d07ae42f421246ed80ca075c376514587264512911c47b071a16941eb52218b4a0f5290fc42f086a46ae29e91aaa43b023423c87aea4370a640da9052a433014c07e82690169485e34f86dea42b0a7c1675213897a148a27fc4cb09fe0e7c34352118afe165a907d1f901c6024419d520d887610e46cd520b857e3ea2904c659240f1bfc417520588e20fac7e9cfd307a9480e28f8420a403016409c51ff835604340ae51fda0fe026a8fdc7f1107d47e604982a901c547d61568220a3df0a8c1af51e380ba080a8d0c05d006d467e0ec82570481466e2c386ab0d0d1d7e14582c50ebe09028c7c47f0b3a0f427d9c48b23e93a6e3058e8d869608fc19a4c458fbe21443ee88030c5a1824606c6650db925e6197912c8787141428583c292e709dc169c0fd01690b3616980cd059925a67fa878e92bf0d4416d833492a3152c057819e9287250c50785e7162d250e2f885e3141524e624a8fb291d73e3c36e48af8ada1fc4428413d8dce1b5a09bc13d003a04da440c62d0dbd09864758749010e098444080890306061445781c912bd22be1308881115e25e4289918f128523ae8d089690d1a20fa460c61b107109861308951115e25e446091c1025623aa460c5091285098645789790a7e0d0c34988c10dae1b944af826112e60224043816b181a023404591a123de208a48cc2a906bd098629f88af12f21a4c46086d704c2067a460c9690d1a466a130c8af12f2023404586e512be098446080af127218748ca87b70f92478a130c8af12f21b9c48c80870116187c15f82610ed6467c360497381120234045818912e6184c8e7862d1016200c3df91951272) (ReplayFast.packedGroup 6 0xbbc2a683e10ba23c94275930d19ea01ac03781531cd533d62bb857500de009400c8cf5196e391c36b92e9026637be289930e99eb15dc2ba806f00d633d40a98dee99eb1af4012801919ea4c52986c06f1c163ad473e8eca9e4b37b41f983f110b60bbc2a683e100de3d547218f791cfb1af4037806b004a006409c84df0c02374635485028ba339f46f6804107e2216c17982ef07c2036c06c80c900de01ac02f8027261a39ac2e881b309663d4c75a84370c4e117c23c80ef049e374479282931f1609541678f2e9cfb37b41f9885b00de01ac9958e7c9ceb096404f4ded80de0bcc73a885b87ce0bcc035885b1bda054c704485b92ba0fac1f382f307c201ac98d9316902f153440b806f00d61aa428184df25d1205e35e885a8723140c356832285e7009400c881705e50e3e0358069035206cc67c42f385e64cb41c8932507c20e3c1f6932b262544f61bc913ca627036c0649312871f01a406d80c9071d4cb61c883eb264a0fa40348cf326571af45f34cdb83ae08421c8ccdb07214ca61a18170a64f1dfc1755325a5f64c949744df78a3e37da992d32507c2036c0648505096d4c960378069264a139c6738e2f07d638ca992d32519b638ca992d32700d20fac992532780de336c7175325a5d2339a991c6b1201b4034173532183b6081a8bdc025003245ea8cfc293233d4c7e31181f905d6496c2cc475b85261d6a71fc0db019238fa73acec300de01ac0a98e74a5e3009400c8132a59310f42104191819200640c8517b869204ca88ac377228d427e11592c89c7f116c2594cf5804a006434a813899e305ac16d83368ba3036c064845109650bbe177895d0ba1336e27392e892bb1414974485b87c218022e8c02905de174466d8be710b600a44b183e101b60324034895d0bde35cc1f184b71b0533a61168ef099b713ac2e8802912c617bc03780691af22f9e1f0860292bb0f8484f44eb8ba2216a177c2ef072301a40378ced00d637bc0a98e0a85df0bbc2e883e107224b3c1f584ea90b701d445244eb89d64b4c70c44eb80da388411688a487230f8417783e707d614141c88e1b1c7d0e4628285731c3638f2177c2ef0a1a00a2177c06919e21744177438f896e33ba179c3e10a0a386a177c06907c213ac27982ef0a0a15cc6778e1b1c750bbe03483e112c64b74677917b08e20fa4179838f222a216c177895c871f01a407b8cde85e701ac0348cdb034a337a177c06919ce0e3c0368ce300d6336c5f38be900be0bbc1798cf505aa16a21c7c06900da338c06c80c905320a34674908719c90bce829904f07ae004c1c8838f20860bcc97842ef8b4a0a6c829904f07ae004c1c8838f20860bcc17792f18d621bdc41345d180d2159c25085d125e24b7467752f18ace174425083e101b60324037806925e212dc6bb531d87ca35ba98ad3150dad4c662bf86150b254bc62e883e101b6032425b93189a8f4bc46a3531980d212841f08029213e35bc1f286031b0539ee29585648ba312841f0802900d6174484f8e7b07ce4c6498dd2cf02a639da3a9c0890ea54c66014909f262f036c06484b71d8939ee06d80c900de39ec25b8ec8a62b04cc987c347064d39ee06d80c900de01ac25b81531cf5174625083e101b6032498785d107da4c4e25b8e4ca6231ddc175491f923e0f5a2e8c4a107c2036c064806f262117362e8867b0b994c4625b8e42a61f0f8401486029cd339a40a98eb2a61b3d54984c3e71e954b761f092ce832306440584e5580de01ac72a81511c154b6e34c86dca173189c057846a923f42f42104859871a10823f4c82902871ddc1724029a5b6247c35e81430a120f840378069005200643f48d5d078e4c123f4c3e100d200a400c83eb07c60f1c6ad46b7a60a35720a1c91f0d6e1af4036806b02860b6c18a41438a1e035c3f4891f0d7a4b6c037806d00d601a402f8859124623f475a8eab1a3a394423882f101e6050c75890c51d7e0a6c85c491f8fd24b6c2878509123d45ee037806922f5247e0378069004a006409c891f26124c1c985814f22f733cc1f48cec923f009400c81391246247c46892dd112d001e00a800722f54b7609592dca61701bc03580691a1a0fa4682530980de01ac1fa83eb1cfb39f40a98ecaa60f01bc0348d2507d23482445c3b70f361c1a3f4d2db00de01ac03480250032222c35e85090272143c3f48e1b1c764c1c98483e31ab94c260348d5aa60f0fc40a88e689c7701bc98383eb07e238ea983c06f00d233b41f18ceaa5f701ac03492fa8fd3009400c813900d601a448f88d1025637ac6734141828605043f4530587d60fc47a352e78e0a1e841e7517fa2fe027270dc02900320f1a445cde90a1e222a6f4c6a7063649e2445c6e725b637a4701806b11160fac03483e91a1a0f8c6b9802900320f1c2738cf3113f053c692488b80de01a470d8d790be601a403780250032222c2848139113e04ac6764e1b80de01ac1fa92e71cf9380e35286be9bd323f4701806d00d6009400c8509123e234409c812b1c3637a2701c06d00d601a401280190d4a142493c891f112e234409c812b1c36338c0a98e029c37234444b80690032009c492820303ee338411a8e1aa60704ac26e530185e2224288dc2d72235425e160836a91f70b0447d481ba12e206a97fc63f0ba14bee6f592fb19ce01ac03492fd829e))) (q (q (ReplayFast.packedGroup 6 0x401a862c1c1218946b629f91aca2cf04548b3513b820244ea41ac10110692086073882090b716b442d5313886210bc262839509d14c0e2d29206a33319ac293519582d614c4342833a913b0334067824f006a10ba224cff705cd111e223930323322274308919508914c360e38182889325848cc889d0c2214142248944a6071ef4348861110451eee0fc826288931124285892c88930234043849d075611243dd87cf260549260b58f1aa333023404591cf0c22238e34891a2913b2274348861112da468c046808b239d2276308924911c6189c49d91990afe201c3fd860d11394926308808b010e07e413188e58ed61a4436048e38c22231c8cc857f100e1fec3068886911b0b6c188460d83ee4922223d30d111a18344698611011a021c31388e511e2111c46a460da61a183446a86271119183630688e50c22023404384490f6e1f24989460d91ca183446a849f0a16238a306d30d0c9a1a34046808b0c4e22e430688f0911b22e415e888ca6274664478530d91e22234316930ca61f023404591cf11e14c3630888e511e246642f3902310261962985c2a1044d4c1e3d792f9801e0f3a978c61b0b214ba60038214a5bb1a0c2e752cf81e2481a963c68506294ab61c483d2816f03fc05b52a784a61dba94cc48f21b5481e00392c6a3f712540e08564a3d3076c956517b87624842884c6130c3a186c5d54f918bca3e42875c5e50bbe17bc5ef509f87d617425c8c62f0c5a2e425c9cb930bba17c451a4b93947217845c9501782020b427f5c33b04ce3f8a686cd251a1a053c6794fc79f222e3c2f88a329f2317cc2f78a649ed70ec41d78a2a8b33186c2cc8f25902a196278dc4c50a6139ee34383971c7f162401b4e1b8d32405c36e4cff871610e42104cfd86be0cfc19d4cfb8b624aea67cc1e51fd533b62d9822699d7123473d4be7822a40824cecbe719d626540fb899c99d707cc0fa89ae97cf26044c781f91305257635485c88c7b06f41af463b8c76038431e485b8cf619d434090130542088a3d9c38908e2458c3898575a09e0f3a26fc101259911463108590865b1a6c2be92990d61063e2d292a680bf017c0358e1b19da063c1f0832d07d60fb4967827b1cfd0e3e2a5819e865b01a470d806b00be33b41f092dd1e363422058c17b10b5017e70d8ced031e017c05883ed00d60f840aa827b1cb102c65f3857300d601a470d8ced031e017c1f08beb19f2342c1c7895d0aee02c41968451199502c623e806b00d2032400c8ceb23d202c4681843708a633dc1c48d07021605d428f84210f66057a228c06b00d2386c5f38beb031e33b44ae85770ae6342c1c78cf90aea0f84074827b1a1a0d040348e1b00d601b467e818f0b4211f45f58ced01b2032426f8cfb1caa114467f495d87c238fc4ae4be780d6386c0348be71a120f846768f1b84f64c2a5f3c18f1c3601ac67683eb07da39fc35e8e1b031e0fb403583eb17ce39fa73ec54709d1386e02f81511c36017c676818f07c201a40a78e7d1a3e0f943018f1a9cfb01a435e8f1b07ca347a723c4bd09ad386e723805f1cfa0f840a88e1b01b603240348505096e348a78dc0691a4939f60a7805e9cd71b747c886b49c8f017c0a78e469cab075c84f4e47831e33b41f593070d7a0fac5f393069c7744f41934d13a3f615c2666c6770ce6140a2bbc5750aee1b5a196c089010e022c0348d13199a0cb46684d13811202340648069003202c48f484531a25387e1208765244d37b6043808d1b8935361b5857119eb1fc43c94ced80be048497d4ceb81b60324875485b84b2026a40bc2bf06d517462e883f107e63de22e8cf6907ea3daa1c8c3f31959063e02f8391031e048472a44eb8c361b020c7c05f02aa0e42058c0c90032063c1a080b089bf00648844451a27a0b2a1c8c06f00d2017c0358d05029e34820c8c17b03210bce04581db0de10646074809c80bf0f8406d80c900be12dc0c842ef8a8e130c274419189d60bcc0378069032235746ad83e31ac1064617984eb032201bc03482ef1ad635dc1f78d7885df37bc6b983e31b050646177854d00d613ac1798ded00be0f8403786bd1f8e137c1c8405f89d60bcc177806f00d2017c0c88d2100d2347c0348cdf07ca205c692419180be13ac97c405f8ba213ac17982ef07c201bc03481a908a22fdc6738d5d1ab611f41f183891ac215d4675805f19aa064442d405f8e2e036c064806900be021c07480470e460a6414984b31ab2353421b809d02ee0cc46874ceb80d201bc6ae847d01b603643d583d70b3616943208d6688a3174427582f305de0f84037806919ea387c6758d6b19da11446bc854d1cf9216e2bb8e3b0dad1146037806907c20fbc6bb857708a2335c71d86d7032345ec0c8445180d201bc1f78d770aee06a41f080e9008e114442d86d688a3036c06c80c900de01a402f8027096610dc3138451049e35d46a7847905263e2c12a82cf1aa533ae2828cea9c77036c064845f096533ae17984eb07c201a49748ceb07ca33cc28686029c3f009400c85750a82151409a8dec9bdf0fa498e4ded80d238ec6774cf580d2009400c869502722fa2671d2070cad25761f0806b00d2340c1f2827b1a19216e9788def25d11746275806d00d2257467144eb85de15341f0806f00da216c6f683f309d63c3c70f8e7d1e3513ae6f683f310b6) (ReplayFast.packedGroup 6 0x140a9cbd39708d1516614f824ea8af08fc19c4ff1866a3fc4343545590721f5c7cb5453883e41628eac41f2515338e671906a8b0b161431a8e9b242d110e22191d50ad550de3099436a8a3199c1a5860b0a464f7e11f93dea89f184c9dc544d8d5a2232a20c4bb0cde5102a25c2d505c951260f982e49f3f18b420f8f9f287e182411f834b0cd60ce40ad8f96a88f107c8d18823107208fc4018f8f066a0d2ca1f5445a41241aa99fc121267d510e06e81c11ff14bce9bc834d25e550361298658a0b320e43eb88231006153c8e1905902b619ac333860f20ae08fca065441a70613a2293c15b0a4d50fe31686090cca1b7a92ac6912875098e348881d10463fd40cb82e904c6025c92a4a578bce295aa1ec1f327854e9634e93a4a8771fcca1cc78d06d550de30f8ac0a86b09641755433a2362ae45ea81f90bc650c634c8142a85f056c9dd511b8c3e186c55e4f9d857e07e488d4143a0d63e74414866d028550b63ef8621107d4c46988906aa857153c82b51e783f2479aa14c1c90301509e34891caa84b07e4a04542383f207dc4fb4779824e071c3bc5421956a4f1459f541f967e0d345b4541d83f24fdaa0ac6a12829506e35585890d0d50660fc81f713f9505e03a8158a82b0d3482b5413877e11aaa08c33b066e0aa412753458d164d12a07c68b232d4ffe33793fea5df0484977540d86960ce2a05c2db2529502640e93ff9fea1fec17493ff0b2d112616b812708920612870d0e113d9501e02d83c4a80b1a2c9965345a74a20743349344a80707cc52d53d1a7a24842a00c1f514114ffe1d3812109d1497692e82eaa0171d2480553fd85b60d6c19a53fb8a7613149fcc05d00b213a28e6d00f02b647329fbc69123cd4fd61a68fa8a7e70aec7d453bf8c6a4efc8129216a7e31a4c16d86a70d0d4fbe7fa93c28dfb1bf435853ed85b60cf29f5c34d22354fa631187f2a4cf07dc88d47ffa51e499c3ff49ef83f207dc4f753e79f964a3a9f2d32f15f14f8e25e9234a3730b5c40f91b8a7c307d47ce44d589aa3e829b8c12b26e14f7e0ad8338a7bb07e49ce53db8ce619d42e4512f82e244bc19c53d983e6292a98dc1012635463611f918ca49b493426e53d785b6257c1a886a7063633e418853d58d4e0c6c18853d38932344a9e8d25b05d54f3e34c93a4a79b4bcc9bc53cb839e344a932c2db0d560c52296c52d0d0d48d634792348fd31fa47c640a5814a49929e4c63516314f1e2878aea8bb31a6c2ec53c583f24f0e16b82e4a65f0ec430b868f107e207499787bf0ff6112c12b917aa32b14fc1a19194a64f4c9c36053c1867e04f254fc615153d4efe2c286350c11479e8f386c0a77b123c07153bb867e0b6c1a88336a7734ee4311862115414ee655e862517554ede0fc917a953f186430b8a9ea76b3e6413153b3825a4dc29d8c05f11f94ebe0e68398a75b0d341cc5371a49e4dc23bcc34d0ef14eae30b8615175938461d1858a9bf737ec70881771b4d4ea6268816f0a614e9e241842e8bb317643585331a662136a9d2c691232d47968f284dca7470b6c8cd53a1962a17ac506539f8736122c217512f82e244ba9cec57f0c2a3f2c2c947e985ae1fa294fc57f0c2a4a7a9cdc6a90d0d4e6624184b6a72f10d4241846aa72b07246895393839227029c8c0df06bd0cb630d832ca367151c1df91b2a71f0d1409e538d900e1fec947538b8d161a3458b492f80be24ba488c05f122141d61a69074a7131a2c34888f4a70f037c0a6534b8c364d2a9c2c033004204e29c1c12105cd4e0625085f30cad12ae25580e2a6ff04ac173537d8d261b9436b5081a1021ad28c6c61523194dee3e48810a6f31a841a686dea6ef058c0cd51d18d52174a8ccc7d30ffd198e8cc86610cc6183c94e8526a33320e48e887d723314dd61899373836e04540b853718d6a4dbe41493338eee1f34999536d8cde13629b5c7e920d51de63bc9256a6d3479426d53678c2647429b2d02326c7204c32b53618d7a34729afc4a10cad4bde34f92f6a6bb15fc306535b9fea0baa9acc3a100661a4c3528503255e0b6c0a65311a62220a29abc4bd20b14d5626686869ff712f48c58ffb09ad4d4e3408502823f133408f53519f1e4c529a7ce271c3a08ac70b50e18bd643829a6c021040504f6349813ca697178c836534980ba11aa1dec3bd08d5403616b812d201a3e329a3d1cf0c5a200c42786dea0eb41d47c653459fea0b9a9a1c68b0d1e2c129a0c62f242d4cfe0f882ea91a3017c46851a3a39e184c8d1533d8d323e7299dc6a50d0d4ce67198e050ad238d2925c4dd24960baa99bc68d265d4a462f29290a66b07340c0532f8c2a4cba999c4d9266319bc173532f8afe4742996c699232d4cae30d8be0a0db41b483553258c36184c58a510381e6440a819c1ad20654c76247921e865b176419640b181ea02c290dc065243548160799204907706cc41d484581e62112306c61b0c1945ee30a917aa13f126484f4e75808a39d2179c06505e54c6e15092ca9bdf0fb46f7528b8c5a4a2a959c1af25654a4630a9290a52b1a5494a4c458c263112910c47f2441448e0769122a2f3010c8bc5317852a0902420c477108120f614b883c9f2b1a2c7ca52498a76492267fc46f19fd33b61508cec99d706ec67541918086064285cc54b2171484630a92108e3f040438f5315869a)) (q (ReplayFast.packedGroup 6 0x2b3616b937e95433fd4a4a48f3954a3e6c5974597a19a1a3451e93d70dce1a4c1a18597161651ac4798acd1ffe1a8482b834b154248fe2848b02954320e43eb923b02b60ce4a418ff88b2f1854866868d0686142441187fd29d2165a539c7f310961a848038fa106962a822cbca7315f6165c0fa8a068b2f15fc30a8597075e143c57250cd947a1a943738693068605ac29f91ad09924a5c2b0853524560b8c5a6845703352a7e3088fa5153d3ffe3088fa527712cf659e93c515653e6e0fc93ee981b2c54565862d2926213c37f8a0b2702143c5744bab8ff61fba5aacb151596473c8129492969b535421748af915e1b8255ec059219929f6a6b90250dc528f61a194d114fa513c51e8b4d16aa153c5d591d5162a2af434887f31072212c3eb9315168e0b6c5ab823f14c607cc15d8f9a9757153c5d58af50d221fcc41c884b0fae1f2498a8b2905b62e865ab823f0c5a30343054b55a89e2ac45e68b9f16121a44a474b4d86862dcc5aa8b6528a61a4456d4aa185aa0cda52bc41f265d28f63468a7d289e53441a18b4d147a153ca748a571542127c0e78ffe94af1a3436088390ed61dfc3eb8a5703f23e2411f944b16af153c19a833b0696056c82b86670a45295e3f987ed15ee127c0e78fc0947b534453e8b4d289e1a34a70868d057e28f45d0849f14ae47aa51ec68d0fe6204c15f862d247e196424f85e714792d36a278b4d0a9e1a341a194e916ae426a5a6cb6715ae4a742f2850f16994f2e24f8d1296bf18b45484a7d94fa446ca688b5f27962c5455e869129c94f2ea688343223629f45af93df0c5a539c53b869115224f2c2838aa8a9cf0d0c88d93df0c5a0afc548850924aa2bfa9efcab116120afc92ac1cf24a92d7e1a18b7316ca18b4548850916b92a462a7868f0fe64f7c4258c0c94fb1a342a5911b14fa2a442a794e729d61fcc41c884b0fae4c5454282db0a122d7c55554eb95220d0c88d94e98d1a1fcc41c884b0fae1f24a2854e794fa1a34a72c2bf2236533aa28c54f0afe18b437194510db92a46346911b29a22a44a70ca73156615fc41187fd0c1a27d2a62c12b103a3ff43e7936c952329f434683430a96446ca6886c115221dac58581f927ee3e2459e94a5847e0b6c19a8b5b8696482a548c68d0fe6204c15f862d253e1964a6585e703f2281a544c2c129c129f6346854b29a22d6c5458a9114da15fc2848a89025653149288a7d0f960b6c3eb8b5fa94a12aa5adc68d223653445ad8b5f29ca2b74935c12b24d55396a68834322362d6c5af868d0afe18b49efc54f0fe620e442587d70f921b8c91d860b06964f7aa62c4bd09a6153c350949310961f6440f923b05aa056c2554b5fa98a14245af54c58a1253142f38a1e96b71a3456b81f90a122d6ca71c12b264d4d7e2f2935ea9c3179c32c54cb883a0afc34686c10ed6099404b8f8910461ff49088607074e532c91f54df857e533aa6ec7f329b71e3440b511b8c26446aa6cc3a70b2d16662f2859891d723ac2b6426383f2098aa3bd47729af15fc3055477900e200c7fa884f28ee0b9a92dc1f724b55346349834302d614fca6886a5235a13242b08535245610bc17194d580420664a69c5090271534629f816b0d260d0c352873d0992460401484292456516c055819aa45748aca0853cba7962a5aa67c1cf2875496e9e1925b1b711cd639a87f4a99b52c41b252d189424b42a65c49908c54f2e25093caa8bf0ebc2f284bd0ffd4916411857f24894a763488a8b27ba2d924b4d00512d20b9a7cfc05728bd12ae1a18f9f2821129625284aaa3cf462c94e8608850301bc1404b2383f249da54ccb231532479c57554c9875e4f8aa63c12b03f247b28c6c12b29153fee8ed87ad07ed1f4620f83b11c8e3fec3e8815b1006463419d54c596ba2b54544868d27b9530e3eb87f6a9831a349ce54bf8d1e3f2c8bd54bd87621ffaa5dc199033652e60298138a96f04ac92554b585ae381aa59c12b24992d5e24f8b569f273e4c35a54b18dfe1e42a57c0df0961528e32c881329462042a56c48d086152ae15e8658a953132c34354a78c5a5112a52c15b2475528e8118f8f0b0948fe15f923ea943073c936549f803e00c409c549d8756126c8018e46a9371f6c3e78e4696ef12845bb549980ae0672a4bccf905fa0cd248cc33b12320cdaa3cc2bf0cb13e7e00f803128f12a7654e8f9f155d525609582ea972f2ecc7cf8b969d37204c40890231f1e1b7437186651d35524e31686a10db942d6350862d216952461af8ff8a91f0afc24f862d247d2006246842e8b4f20bc40085a6a91b04ac928527f8d5249faa45c2d71ff9522656082db066e0d2c370866905ca07cc534548787b22572a42c1cf06d5520e14f838082bb1ef43e8401782ba40f400b44b989721ad27d1cfa3242551364af8cf906a25132a40c4bd1f2d51fe3168656a47712f491d425f857a097aa3ec2d70d3a0bd2a3dc3dd23a151e609c9464a8ef19a436f547585760d92a39cbcb097a2ef2a21c0d1288548f60478095018e035491e54718122008ca30424da8b60cd20f7c02703de0934071546f812200b4a08546d893e1284570546b8a9e2c2aa34c49f2795519e24f8656a8cb0d0c0cc54638d1641b2a30c3370672024ca2d545f8686516c01b945d82ce5042a2dc2e105c600da7fec6911ff94e1e7ee8431270e) (q (ReplayFast.packedGroup 6 0x2aec58981f917b615fc5ce8a9f0d1a0d0c2559473273a1fcc41c8823103a175442587c90ffa20242c29211168a2f641d7895f171608fc67c860b07b218ac2e644ab88ae259c53942e988ae098c55d8b1303f22f6c5ce8a9f0d1a0d0c5b884ab17962a7436088390a961dac3eb8f89047e3c9419d426388ae2e7454f868d0686098c1748a7b158215fc3dd868505b62a1c26a8ab5097a202470f44d588ae2b042bf8b9d068605ac29f91c50a6a1534a218561083a135446588c906860d2c1a9900701c6212c7f787b91546066c1d8809708951eee22b83431f362ad425e854f1f42056c91d87bb0fb5202616b86a110113e869dd8337150e0d2c16b86a12472401a7cdc457119629ce1a181ef82d60cec7f1941119f20d0c0b5833b03da00d419b83550a7e46b426485610a6a07bc7f7842e85d3098c54f82e905b60b543428457173a1a345918457173a1a341a18b1b159e15fc3508a73161a12f44048e1f8fb6201c426945094e7115c58d857f173a0d0c0b5853f238a14d42a694430ac210749f288f991ea23e41a18fef01c60d4c26ad457172d0ba61318a9f08ae2e74346834309560ba45e9854f0fe620e442587d72476056c9dd833716960d2c80342e988ae2e74174895f047e387a174c57f08ae2e74346834314e607e4360883910461dfc3eb87fd1c3e08fc5ab8b3f05ae1a8426a82e89c3f1a345d7c8390f9215fc5aac62d0c1529ce22b8b9d06862b3c586854f14e6056c91d87df10a2524a539c54f0afe0cec11f8b9684c72a7c22b8b9d0d1a387c1318a7b24d62ad23ddc7cf2919098e70f8457153e2e7434686c10efe1eec16a82db16aa2d3434688390fae48ec0ad84bd0d821dfc1a1857f14e63e842a5905915221a843038263159d1eee22b8b9d0d1a2a7c41c87d70d821dfc3f9884b1c3e0d0c3dd8b1b17a64f142a7923b1696056ca4447bb8d1a115c5ce8a9f10721f243eb86c10efe1fcc4258e1f068616147cd87bb14e62e8c57c8baf152248ec5ab93dd0d5618ac0ad8cf90baa172c0f694108f770d0c22b8a9f173a387c34688390fe61f5c360876b0f1a1eec0ad923b161a2da47c4823f066a0d2c8024f8983f23e223ddc457153e387c51e834328de2e7419d8fe3282233e43dd4f9b8d1a514c5a1d4bf03f22c32539cb4d14ae2d0a3ddc57f0d1a20e43e48343067608fc305862b0fe6212c19b834b03da007c2c2854b014a1eec1ae81ef1f36153c82b86970cd2098c53993c89f3751ec5e84a7387ba174a3ddc343067608fc34686c10ed62d3425e854f033629cc04b87bb159d3c960ad94cb2315387e2558c0d8a7e05ac1a182e3297512ae0b5853f09552f0e2649180976718b42f38b1e973b188c30a8ac0972f18b4a4990250c152a7e22b8bc5153e2ef41a18b9729d22ee25cbc457160a0d0c0b58aad03f22f1454f868d0fe620e49ee93f710961f242ea8b3705b60ceca088585047e33e40f68bc329ae1aac8334b83a0f2128a5b7c68312b92d6e30689fc96ab2c6c9e28b4a969b188c3468b0d1f9250825a1caf9278a2cb23cbc7970e1d2c7e311868d0fe620e49ce88130f92196412994d6960f4e34a6b4aa783b60a2c70f4aa18d3a46e254fc6230c2a2aaa54ecbdb17962aec52b8ba89503530c9084597a332484222bc4570b2e2f5455b861915024f5c5a08b0f0d220b5c40e8ff52892296a540c4570b2e2dac5408b41153a14245dd4811a4d2204254ec4570b2e2f5455b861906861a3c4118197161e2d6c16d8ab7066a08fc52d81f31f112a062cb845716d62adc15f8bd513ef0d3431693cc8b2f115c2cb8b1113ee4f5c5a18ab903f2188c16b868d24ed27de22b859716de2ae4588834303f2188c346882327ee065c5a194a51f11165e4fb94d108ae0d0c28486150d1a20e47c787d70f922a74346861510461ff441c87c90fae3e3c2cb82db153e2a0458393b717392a7e30a8b968b2f18543468823103a1ff47fa8597153e45ec52b81f9160d2a7e57993c5164d165e2cb8afc950318543468a8103ea511c51f4a818d1a185441187fd22f64e742f38a3e93ef53442bf868d08ae2a849eb8509153e29d45578a81154e1a8416b84bd0dee1fdc4fb4a9f8c2a2d3454f81f90c2a1a3440e93dd24ea179416b850f163d2a7e57e84bd153e143c5734b4d8a1e2c1c5c194c717652cf609591ec9543115c59e8a750afe18543468aa0967b152c22b8b3d169a07e4a004b4d8c5a2cc259ec68d15b24f742f38a229663185434694cb253d2a8641187fd13ed2a7e30a87ff8bca0ebc3ff4a7f8c2a179c1608f251b7127de30689f6947b0d0c018945c91e70d3459c473d81560e3a2cbcaa7278a2cc222bca3d27ae165c39e8b15168e0b5c22b8509179a381c5df4457a7ae2d1c58a82d70d261b9c7ff86a5068605ac29f91ad099248ac94b85610a6a0b8c5a68457033a04847fe473d8b2e28f49eb86e70d262a7c39e850911e61a443f9884b068629fc2a78b5f29262cca53fcb3b231a2ed2479cb090a9e303239ec693147a1b9c54f85970d4a4f5c1a1816b0a7e1cf48d684c924564a5c2a685610ac614d416a82e3005210745a68fef08ae038c0ce835302420ce411f8ffd16a9165e51e93d70dce1a4c866859711e63ffc34693d7103a3fd43e78b3d291a142459a93c5155523ce30a868d0686142440e94e91fea23cc55081f914fe) (ReplayFast.packedGroup 6 0x18b41d945838886029458681f9057e18b42c28583170d16161d785988b07142c00b44ad8a1612ae5b4945f16a1110e5b08aad178a18b42218a4e894f143400b44578d1a48d41d78a98888707d453f43b3966248d42c68b1e85d30d34381934084c70ebc5be4125895a129c0714017802e04945ea8ab70c32115ca028bd6824b005c092845717c2050e345911b2659049688d9405002e115c55f8b170d221864092868505aa0b6c5a48143179e153c85a4143802e115c1318549068605ac8e284ab0a6a158442592ef05d10496092801708ae2afc58b86910c320d0c0f78bcf0a9e1fcc41188391096200c3eb8ba0824b005c22b8abf162e1a4430c8b75024a0b6c5a486a1069a182ca158bce824b005c22b8b75157e2c5c348861904c61a544b78971068628f43028bcf0a9e514c3f98823175a212c4018585262a130c5ef8a9f1691005e00b81251622115c54a412582861ee409241438286005c09282db15921a745af412588ae005c0a18b130d0a04942a4861515760b542bf8bca824b232c13140178286110c092801705b60b5488d868d0d821dfc17281f91539005e09280170a92110c0a1868508ae2e743dd8ac0824b110c34684571636259c53c401782860b6c13184430d321a340b9881f16461df455988c7118a2aac54284bd0a9e2a8435a85810b0620a441387cd0fb23e3c72384d92476403c1d98125002d207e0a1826308861a6416a868d02e623c44778a791606188c5918b0b28d612f49d0906b1052209c3e687d9103e476c7c784d9247616042c183b3201e042c00bc1ad002d1ee60a182db05aa1ee446488f88f7318543dc4bd1a95a4e1a591cc0d028523e62bf86150d324382221ca730885232630a93a48c17182c60647b98d1a2c8a221c7b90886098c0a182db05aa1a1422b88c9150e2ad42a786a10c2a141c54d862d094217947f448c98a922f423dcc45708862c341a1861529d1110e3dc82630a92050c16d82e305c20b543428457068649240b585350a9a158c2b082e9026223e420e854d10ee152430a8bd1119200dc28384291536110c5514bd18afe18545e5c68d284923e620e857f0c2a2b3c47c850715f22bb4221c3ad0936110a3dcc2630a9218540a182d50d0a1a3422b87b9179607e454981cf103a1b047fe87fb0f2a04841b584e9074e344c32a928e979715242bf86150d1a50223dcc6150d1a115c3dc460b868645242a482db05c60b84342924902d614d42b19465292204c406c80cd006e10a405a819a85d31524274819d08aa4c4a0a1c4570c160ba40a18a95a8662f6a0a1cbd10afe050c88d82e90c16508c5e5933d0bd2141c54a4bd18c16115c55d8bcb8286446c174854909861eea5abc6a90d0e2ae62c38e3e82870ba43058b57157207e431182630d32050c2f58a5c96bf1854346919696af0ba41318615279d2a7e8d993a3283600da302c695068613140b5922b0d5a1812174c60b1622182c53a8a9f0d320ba450440a5814a18125a6c3bb09d12a7e305845716252a769d28a84952312f441488270fb23e3c8e6852285d315fc30a82e88c17182c539c68d2695259e311932c91971a3430a932c8efb188c346932c814b28f41a1816b099246b429f8337282214d42b1856106b6007c0138035085e0294907476b8c461eea302c34302d618148d6460b88ae0d0c5ce82630d2a1524305851b0986232c3b5835112be4eec356820102c648b47f8824f01c215942a7877d0f762b044fe81f70c5a3bfa3ddc68d0f751df658d8a7b1766283a3b5c3430d2a130c2a48b9d0d1a153c3be896702b629cc0fc881d107e1f7c3b5852294e7153c5ce834315822a1c2bf86a114e608fc19a834b0dc2212c42787d90dfe470c303850726be2a6a539c54f172d259e5ce868d066e48ac1a5869720ad1df61a186950986153c5ce8b1b159e1a844b3815b0efa08fc19a834b0dc2212c42787d90dfe470c303850726be2bb23bec54f0ef9259e58d8b9d066e0cec915834b047e1aa49e48a7c8f7707e43dd881c9197098c261860b0a921a5422b8b9d068651bc34688cb0d5a48ac0ad854f12ce207441f8ff50fbe2d5c2918cf9245a0cc4337831900d65104173839702423e7c0cf49678a9e528456f48cb84c6130c305854908ae2e74346854f119620743f987bb109607e45499315150d232e56f9415159d1eee3fd8ff505d60b94090866d29b213a23dcca7b29be2b7a3becb1b159e15fc5cb476b8cd64ffa305c26308ae1a3430581ef161a2ad45e981f914b2141c5c385ed2739182e13185490d2a115c5ce83430d1a182c26186ad245605ac5868ab517a62da40fc81cf0ed6048427483a71f9648423b5d3d105d61dec3be87fd0e66141c6dc815907e62e1a305c4570c1605ac5a68ab48c17098c26185490d2a115c5ce8343066e0cec48c946524560d2c11f944302421aa49248bd1161a2f4c31a94768c0b158c48c44d599f20c620f7c34328de07ba174c5eb27c1098e22b834304c62f5c55f8bc117c2186434782e90d0a0b5416d8b490d421fcc42584ab179e12f482c8605152112ae5a48be1238a1534a4942e984c6115c5eb8bc117c22afc30c834305d22d7c5e742e9947a25bc1a1816b0a7e0cdc19d9411003e00d48d684c92886158429a91f9014a10ba131c457173a098c55d8b1305d207e416d93f716890ba6174845704c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1a40e7900506d60c8468e8eab1ca208c498044bf81f20daa196c343066d083e1f38f728283050410786a50a0e24ba107c1410d52017c1078507124d083e3568141041e017c34b850711fa0b5c19684bf05de048492f44bf8282017c283891d0c3a0504356820f0a0e017c9d288fc865b141c1d3805f065a2492107c50711a1050635486ad0d4a1a5c279814112ee083647a890d05ae22944a4938900de01b40358025003204e4095820d12aa46b4442925703921dd46f38e0b1bfe3e3c2d282f1242d0836095854f291a12f47118e450a3a1f2a0a0c4f30d521ab434b867f114a240446688d711d21ad441488310f9a1ccc3f88141068e46b446e854f1521050601280190272229446b885700da21cc43284d909ba40440e484bf0aa215c40ab81591bfe0104079820f041a0502480c6ad127a4dc4480493d8d2e1aa449e86b510521ddc5668940927b0b5c34b88a50d6a209c7c788290eee13cc80392f70a9e24f48d6887324ad401e34b86b510521ddc9bf489f82a2227a7ffc06d00d62386341867b06291bb601f86ed22bd229647088a492c73fc40f8823f04fd256e037806d00d61aac606868306312386470895b03ee186c01489630be250c2058c04301611df6057877c876718541d94ff18c2a535a7f7c615251d39d60758e7481d303a48bc41698a7e05a2232c69127150506031814088c71194368846284b73fbc12d922f28713fbe3f9881d0f1a3fd4a1a836a9fd31a349f44fe38d1e47927e7c68d0fe53f2e16482c701c53e86026807c9f3f092419c4f9d824e497a7cdc6130c3a2ec27cbc95f06a2099c1c04f9380a201fa7c4c09123093c96047809508d13bfe0a483149d3711e428f885885bb0b7447c4e6b8d0a474a18bc3170e7538fe1a1809101260344069912d28e11bde29f86f69c3f1a0c33d83129bd7170c3434db9868e45d226dc4bd09b51bde37b853522e606ec0714c0d8d56173a54cc549153200da5ecc19f033604449004bcb806e059ca304bb38d5a52a25d1d49b26ad2e866f58d1d25fa339a5cec6a926a92d86048809306752d7e1a5947496b71b240cf48bd911201d445e4ab3812a2aca5a1c1c1066d2cf606380d305951616193831082d305a42c24b318ec614ca591c0cb295d2c7e1a58f949627011c8914ab3872a00da121c60704850e861d0842c95431a449a14a9f855a088a54ec49107bd2a6e29f84d102d22a6c4008534953714fc37b8531085e05a47e7416582ca14c254cc12f02ce519254ac05f0fb6225a542c03f24092a0635582dd0d0d1f6e3ed8d2d25b23b5253fc3e907ea357247cc6ad26a90b7616e88f894af015c8694a3d85f61a1a4b7c4f912cf13bc34348c989921bda3edc8c90fb523e616f803691e30abc11148ef8d323e4a465c6991cd5232611b822b1a79231e6b28f3304623c5a462c6ad099a0b7c343484d9d7a35940a98e6e903f02bc93147ff858228223edcf0525b235423e9c05b02711f463c1884c8f7715149be47b98ab63c1411a8d508efb152c8b846f78a7e14ba314c4cb0749182e088819a8c0b1af47a545a38146066a2ccc2c1112d161626885308ab708cc11e8d3c8a3b168c37b44ad8c5a3fa2255c1f924b9129e381888088c31aa42e540a5814a117e282801688af2a047cb4443819a032c1af43b38afe1822131c01f027245d2052ca73014907be1d88262814b02942538b9d05b619e416a868d002e15141a181ef0c521b5c37484430766115c2c284bd27c60ec45d88b2d0afe437222bcaf9163629ec52b8b0c8887005c37482db0d0a15141a1816b238a14d42af855d012a10bc0cd94910042033405a41ef973a0b6c16a801709aa07bc1d9850b08ae110c5e94457973a005c26a850b0c0a12b21d9cb9d0d1a2f1459b8bb90afe4374316868d0fe64a7c425851d292507be00b84d5173a0b6c33c868d0a8a0d0c0f7855b0b0a12f49f1883f074e0ebc3e987df09b204840cc838f02b6148c8c5854d083a117c362846109522a6c22b83b30955117e2a286d708be4a322c2cb69156a2cfca0f8f9c8ab72e7456f8b1b14f6161458641ef973a2ab4582941d166d02963468017014a07bc26a855b0b322ec45e983b11c8e1f3ca27881c8b3302940f7855b002e142c00b84d5289e0d0c2cc87d129922df22cccab516862e8a2adc0a503de005ca278bc5173613545dc868d0686511a26ac55b235907be00b8545068618a49be40a5894e02945e281ef1635110ea648b9483df2b040fc8017173a142c59e8b94814b02940f78b9d002e15fc22184d509521664302c4bd0ffe2a6c5d98a388b3312b45c3895f075e18b42f2823f160d135600b86e903de2e7451e854506864a342a684f30a1613d4a5d84d502b6166455a8b0d298e2e1a2ccc68d097a148c3ed87cf1c8e0ebc592880915d9110e3468017155a2c1422184a9170217949ee4443802e1ba45ce928d09e613d422184d592be0d4426a44ad967e18b4256849909522e1c94885e50b2f1fe49b144ad8dd24a342a6850b29262e1c42587f92521110e5568b370c5a110c2548b810bca2c7a221c62d0afe1ba41a1928d0a9a142c5cb94931d362e0442585e50ff250346dc40a5973a005c0528443095a2f4c9f183af0a162e522c1c5971c8d12b62bf8b9d0d1a12b453d88230ffa2d6a256c0a508862e7400b8545095a160c2c2c4bd0767) (ReplayFast.packedGroup 6 0xb6c7eb4877811e024c6688877199e094c669487784aa095c69547638cfe4b722edc08f0126364c6c782531b2912d66c7858d1b35081610280c700363efa102c763096a22ac069801b012600b404882db1fae081443b85a10bb622fc47382231a4d176e45585a1003600b410284b50bb6034c0168223111e22240fc8d2690ef006c016809301220b6c7eb820512be034c063896b11da230c0fc822311620b2c9728d268ec712d445587630b4221dc4bd476381a6035432080d3005a08a404a8d4101261d8c6a4859d12e921de2d0896b0a1e24a42f688b08ec734e43038d48896b034c06880930122413425a867f0d5633f225ac4b512b2247c09f85d519ae4d4c2e444b5812a0244941904d1786175443b88ab01aa034c06880c7012a02443b186c70a7a1aa469784b50c7e37bc2e685c912621a0c69f86be9787025404885d50a7214d433e868119ae172243bc877012a00bc00d809117860f2248fc59b1156247c27a895910ee146c04a8d07071a11dc0478ccb005e006c04884c907ae46043d183c90f624b24681495991560354068802f0036159486085050a1615cc1e38def1261247e48f85d5209a0344015814d01aa034c355830b25fd247e2cd88ab012a02442ea8cf71a16341c28f847d071a247c68580951a0e024467b851f011e332c017801b086e10ec21e8d091a06491c1e28d2912b1491e04a8d07011e332c06a80c7005e006c21b843d1a060f1428b84b4a09b413445b519f8f564092860c0d501a214342b2504d8baa35ec35180d501a649c497f4d7b8122024c9f64d75812602446a74d53812602441a083389a9f0cfc19c4d4ba1824aca694c095012234bc2994cd199a234a412c8d4a9a5f0354063802f003614e443b853d096a2cf61e4841a915722ac59e8d2f12fd34fe06980d10126024417e8cfc9a5f024c6a780951aea181c6bd8cd781aa034c31f4b3d811e034c063801b012600b42ea8d3f1bd2080c6979247011e335c0498d4f04ae2cf444482391aa534fe2cd80d3005a088469f801b24ea024c6a7822f233e41343ad519f8126353c047919f19ad22ae93b85d70bc222aa941c4c90a6d49de45880d3003600b41118d3f045e49d61018d2e8bd717ac0fb9310a4b7185492d526f814e0d043138285050e092c0829413006d3b6e2f58edaa3ef0d248fb51f388d6119c1d3841d23e509361a0926f04960932937c03702de5182935c16b1c4549a614280fd0165497e309940e92031794480525d980a497466051e587d60fc48f28cb6a4bb0fac65b52498cf21b3c5b0524581e603c4649421583ae08b410a52398d26180c653522fa18e0f52915ca09161e07d453a511d80ba44741e34ab7a846500c55b52278cda0b9290bc6930bf5483e3498602a3ef3f2c1c051eda18e1a5a229c45301fe120c2595029a05216428f2ccb100ba45e28e8c29b051a325a8e6c1d723730a341095199802a084a8cbc7a10f31461622a83c8a2f718549f350d180a243428bcc69521a145d64eb812b136945c6096898ca2bf04ac507515987b2455634985dca25b1aac18c446188c247441ec8602a247220482a9318a22f3c5c73782f11e85444615988f4a1c31a541a49158a1bb07d498c50d384963f5a784c01f22213b6e0fb943085bb0b7401b4b4383762d0a6a3cedb1a8e34d276dcedb046208b47744edb9db608dc7844d0580c23412866c6bb222d42d616089f29a0b018c0338d049e6f11c423a8f36a14315a40e9507d89de4ad2833c035005a009c00f834304993c6e2a792da8a5b14b419d4db3892a416a2c0d0671e3636ca1d4c259002a00243aa87110ea239d40fe861b0b020ea46fa50798a9213a2833c17b1b65416623f9302911701041c5843d1116415e0738076a04b069c07b87228e07184c81288030c1250fc3308702a04b213c411865f0dbd407680e8ef51e6608ac78b501da03a08e41178f04a03b3b7c1198ed488a30eb4228485390a64a0a807c68f0fe5401e6ca8d911b1636346ce8d9f00ca40740d180f508ee409c9134ff9804201f26d9cdbb02ea36ca78dc1791d0917762ee8f1b14ca175c5334fdb94ca283c0fc89fc959707cc0fa8b168bbb17c42f185dd14c129ae5358acb03e62a0a535c1f703ea29aa78dc5e70bc22f7a728d26f01c50c0e11382230606404a722c1e120f9388e1a3819a9c1707942d982229bff146c0b84de78b5a1a1a5d8c38d08ee0f4254bc61f0c362a5a58fc0cb01be12ca3afc1d904a61d7a3cfc14f1b2d1c5e3cf87169523040c8aa49e1809e080a4e1c9e1039e270a521c1e5054e08824bbc10120ed258e0268fda92ab013409c4949a30e0f44318c00f002a081a2a8c6310aa21b724a0c2af044d24f609484dc923b161c1ed85ce921b1a04298853507462002370d2390dc1240624e83ad0cae205422848f58afe1ff440189630b2523a63168b1f07020acca2248dda6ca182246bc05d1565233622991f6914b1a349224885851a4b3a439c6130c3a290a432c6211761135e80084d690af0d0c19b86790672024c7d286271ff11f2e0c481708ddb0184850469788ee0e341e7451d83660512279c53b1e350c860788076841b08b43764141828200a427986970d5a1aa449789770a0e08320a0c141004a0064357851d12221ab4283832102724bea28ec6ad0d2e229435a88330f2a1abc0a0806d00d6)) (q (ReplayFast.packedGroup 6 0x3c6c983d70b3648ca803c267059d3f6617682209f8b03cc3764d0380463f146cc8fd91a06364a7e2c28f053a3f127ecc28b052e3f166ca8da7020a122485b4fbd87da08d42d092e89ccf166c85244b5891a368a03cc1011f7e36347338da5004200e40278051096a2a446cd8da51b420fbc6c681010102100c6ce8471071201e43d187a70f361f9c1db8437144620042198da30a3643227d6c2a1244a089c6978d8e9f4f346411d8d8f1b2e0c0480c4f8988de0e2c2114ee587fe3fe47d64ee38c923682770c75d0f564ab276ec3ff1b413b4e32a8da084330f841f983df0726366a006c1b100c60bc4005905320861d5c00882188017002c006904a9d13166c1f083d91b3a019c84c4e67834a069c72ecd890616366268dcd1b1b41335e0828da108e211cc66b8d9c9c9340ac03b4e0b82a63322703ccc91c03054c6c64dfb82a637060a68d889b6306a46c648f9855a302c018811b1b621a1c47c86a9045136c601882ad0b7a33f41144dad87fa36826d4c405010135ee00d8095018e008c6cf8da500fa105c6d08405118636726a4c0690202038a6a3c3eb0ae636826a0c1a7051e1eba69fc08b052a414a69dd02b042d34e614682931b2a42fc6c94d2f845a34ae6cb83011b2134a61cb91a080f30f448c7859b0b42369c6c8807911e133b632a8da49187090407b806708de023403484df1b2a14b44619053034e06a40d18d991b46362c048864d1b4e45bc7e2452d85120a2c14682911b2636447058da684830f8c6cd805107c201fa10dc3d10b4236920f3c64d1b2907960f281dd06820a1431386d103ce3f5c13e821b043a00d4018806d033e05c41208da1020a4e9c8b98e508483079c0f28fd700620d040ee82850da2067c0b88d8d0c4e09446c9859b03aa11c407b852d1b4e0a5c12083e107c63c246cd452d868207940ee827d1816363c10e859b03ce07a467685c31b4a25dc2968cc91b3e08ec01f917c92ef07940ee827d12ee0d14694876186e2365a120c24119a21d82694c1e503ce0cd24bbc1e503ba25dc13e4d278c9a368268dc6551b29346607980769a17069c6c64d098602365a683c47f07a9340e5218cfd85fa365a67bc08b26413396119822b046236946c78cc90c9a3ef46d04ce181f20a6c1188cdd87d64162669c44f1b3525ae2cf8cd312d5335e2808da299a7000c006914e99a3413c1ea4ccf9b1a068c8b38d8a9997332c6d2822f21be363a665c877080a36748b58d9b0202022c14d80650b4a11fc1c48d8d1b2e44ec6cc808107c2105c1e8919f1b41303e2d2838908fe0f5a5ffcfd9206247fa2d4c5af0b510fee1fd8cfa978716049304b6198d6319c2208c0e84af2d8412b82531b592d866d482551cb926665b08999025626525b0c127025229c20b2c53f02c92cc67348d5a9447288c724843d1b41288e22084391b3d275636686c30d261a544d8c5790a3126165fd897517fd25ee3498327182904ee029813a92eb015c34a8395230925ae14d82350e3125663498327184d08361c6820c926324c42cf85a1197124c6641859d18f524a6349832717ed247e02b917891db004c1e748e7918e3bd478b822d1ac9231e4638235045e34b2463ced5047634f245ec9d5025626c23dcc7b9118d22de75082351a3122ae11d822f1a35148625e91bf0a41225644a81cf0392261244aca23038e2632016c565005a038a447cd47112a239c4478d47112a239c69548a382063e82450ca0113de289244acd47047208ec1178d3a911f08cc693488987d60f8c6b9487d8202020a43bc101010121b600f8035078d21a625e88638c2e5152429c4c327351d8e3458fa88bb704b47fe4205838e20fc3a4818083ff049c9a24023a4fa008a09ac699108d034642993148047008c45b402d81aa034404a80911661008e102802f0056006c01680230a1e4af2011c0230036023c04881950056534a069c6c70d923e22011c5090046031c06982d100461d8c00d802b026a21a44318889005a080c00d80c700fa023c049827d03fe22f442f85da90c7024c6d88e0110da073c43e41ff8126023c13e809119ba337c43b88631991008e01782051112034c01180c7012a00ac00d8093005a02442ea8de924f60cfc03e82210676518427684f10a120b541b8853702724524921886903fe223c4738ce104723392447c88f1142381c451488987b2081242fc25704aa38523b1c50d116d1be6346929e8c87189c7d3463583e209f22e8c61f24150bde75881531ccd0b2e2ea83ed0ba1081610280d3018e22dc31a82cb05a2490a165c2f70c8618d406380d3059608ec11e8061012a023c042801b012600b404881ff0ec63b7c7728e891dc6370476e822306020bf423b838d07da039c2cd8e5d1dc20f440d582950df10bde32182ed0c6a034c0638095011e00ac00d80910baa2254476891f05fa0bdc447869116c20d0c455885f02660b2c44481c7024e36c412d9006923f1a9c35f86c9117d23b66bd86438c6a0c74321476381a6031c00d802d059607fc473464381a2034c31a85d506be380c011802f0036024436494608c6b008c06880d5018e034c2ea8de91ca2023c015801b012600b40488d75067e33f433f876324f20dc432191490266490c0ff88e7116622c4447885f0c6a049c6fd48e7846a08f411d8ed29187413c34b48bf85b62d82455c0930122) (ReplayFast.packedGroup 6 0x37ae012802b0176369c6f580e50eda038c6d084871a71380639d8d929bd7369c08a8d8b035a086c6c88065011202f467f9053209e37ac6ce85a5181e48841eb8d9b07c200541038f9300ea33226f5c5011a731b6c6d14cff822e0454240847f1b4613ec6ce473ba582093a10dcd090435171e2df85c70d0d1bce60580c31b4e11fc2cd80890d521a1c2d68da507da333c37a44cd8062088a10dc031044102f605e82890062088405e821b1b4e0a7467e424187d6090466443299076362210dc02b0512009405e8033003a00c4605945b099a088c061c5bd1bd502fe9608cf9067902f61448d910536369c31f8d910536369c2478d9f092636741c684951b46009469c8da10526364c1468d950532366406180bf017a0424019801d0056516c19883291b16147c959873b0e7e413c3da8cff1b363fac6c781d70de600fc664916b0482086a69cc29b1b4e02ec2448d389a9715345f390211b16042427b8d9d07d638046cf8d4b0d2d3806810803305fe2f9c1448e011b2a0dc431e4e0185224c746d34d2f836a333c17f8d989a1711d414e90529813342c6cc4a2384620c824b5c6490832369249cc76d0932367c511846f094520d624980bb054a352400d8023106a3692476c51b0ab11dbe2cd85a11b4a1064824473785620404843471d882e04140404719854a41721e1cdb107d61db423f8067052e022c86a87af0e463f4438287ab07861c642d28d91244a4c2c6c782ed007e01dc7d68d8911da147238cc08b052e11fc033876d0e390f0e033876d0e461eac733424585420b3c12882d1091a0f0c6cf90a70f46411438c8d93052e181c1224719891a367c85387ab0e1a0fac3b682671486363c01f835100ee3664697829d1b1206c44224243852e090a1e1c59b07863644150930b05a217ec18d8d968787166c2d289391b4d085e08180808343409c8f440bb817633240d083e10e6d02ee0d080bb1b42085c6ce80df07e20fd46cd8da5228a16c48258da6834302ec6d081a108e6368c10b84f11b39068605d8da10eda0f0c38c8cc90ede02ec6d0876d042e367483e8d910342032c20190d910ee363c72a8d948edf02ec6d0876d20fa364404480bd1b1606dc0dc8d89001a366238ccd8d0e3202246c581b7217d1c6605d8da10eda0f0c83e8d9103421dbc6d2823512d61c623b7c2171b3a412c6d385b11b2e1004824476d81ee36321e1c59b042e36741e18cc90806085c6ce80df01963fe41ef43c38b36085c6ce907d1b22068406f876d07860f7c7d983931b3e366c04680410dda08d46cb827b1b491db683e896b1b210f0e2cd82171b3a41f46c881a108020fe46d28d9b046a0f0c0208da70dda022c0468d932532367a10bd07d1b22085c6c481bd1b320a640d081b71b16022405d8da11b1a03dc032876f19920fac2389053209e037c06e876c8edf1dbc39b494987c6449a3b7c0bb1b4211c410b8d89036e362c04481a120fa36440328d8d01ee06f46cc829920a6413c06f80dd07c21db61ea92210b3619046d343ff87c210642078da521fa366a10bc0bb1b42363407b847120fa364403281a10196054c66483ff1b3206e46c58089042e1db4829904f07aa0f84040476da0fa364406f829b0526369c205d0a31b25085e6c68153199241f46c880cb042d0ffe05d8da11b1a11c407b8153199241f46c880cb0532003410bc5a1259a369205dc2171b2a02ec8ab8cc8842f1db46d280bb1992363483e8d91034208cc14680f50ede0f841ff840b1b3a366c2d083891292443410b476f81761cdc664476d8176332420b87378196020205dc7371c0236246c680ef036e362c04481bf1b4641f46c882990176369424c806503423024605904b1b4e365c27b8d9d08fa1ebc3b68fdd1b2a08c43b7861f1d053f762098b1f01be032c25b80dd222a44dc3138576817702ec0b6c0ef1b1902ee05d907d1b2208d40d0816d1b3a16841f6894912d70a6439bd14f1b3105b683e8d91046a45cc6d180bb034205b46cf808d229e366490d87570e6e13dc6c4473785320bc4108801120850f0e11a829b12d505b61cd917301be3f740b6921e817741f46c8823501be032c8b98da308f2367c05d83e107e6366c22784b2817702ec8b98da308fa367439b870508f2367c1cd8077007201041fe8d9b089e0f0c5914217818641f46c885a108fa085c6d181bf038236241788d988e6f40dc39b80c320fa3644860859b0426004486481a101be06dc0df8d8b1b4611e46cf839b226744cc21a50c1a182368c8b9c1bf2191453e0de90c9a17e3632860c4791b3e0ff47d950a581ea363283ed0c120fa332468490a4a0fb430406e8c0b2096369c6cb8301044e170c83e50c1a182032c96690c9214933f667e8d98a27716e411150c1a182369c8258cc8a183362406e90c1044608842d98e072193369403c8d9515223b4a860c0cb003e3efc6c68cc9217f054c6c450a5819603749655099859e3652825cd8d2096369406e8c0b02a636246cb90991b220c0411382210b6e13bc8095099a09a054c6c484f71b3a03bc0d08061037a366414e81b71b1602248298757209e426491083d700ea466284cc5a52061412e6cb904d0baa18ac06e904b1b2238046c483010442089c0f484f712b9413623f84811b3a13c46d1504b846a0a6c0d08e011b123634077896b07da40c627b8d9ca057))) (q (q (ReplayFast.packedGroup 6 0x36843ae87ab2446303c6cf8fab1b3502e607080791b22002c6d185c11b3a01cc6c4810901721db48528da11b2a16dc152829f028a369c6c9872b0b4a06820d6c0791b2201cc6c480bd02120ac41558d991b2606c417887a4823b01e46c8800b1b46047c6c580731b1202f4084852b1b3e023408e81ad1b4e0ac46cc81b1215d06b608e811f1b16002c6d1852b1b3e146c03c8d910b8236740398d89017a169400684251b32181c1548d92823b03840058da300e6362408480b90eda42946d08d950b6e0a9414f81451b4e364c39287b1035901e66c68079023a0a9c6c9808b017a0a846ca90a500e636241568d99036200740a98cc91d1201fa0d6c11f1b1617046ce851b0a5621046cf411d80f20a846ca90a500e636241568d9903620a9c6c9808b035901e60058da3023e362c08e811b00e6362405e81090062302c10d80791b4e030c0b7822905da410c0d888f91b3101e627d85c11b3a01cc6c48109006201e466483eb099a166c1ea87a71fa2088417692a919f901e608f8d8b023a00cc00e8025005600c4605822104462a042d6807903cd13ee0058da300e63624012802b017636842438d8d01c6040c705421b804a00ac05d80e50eda038c2438da0801700c40058d9104360ab47ec800b1b22086c15680731b1206cc08f8d8b017a042427d904301160cc46c944fb8062147210dc00b1b2200c410d84fb214a3654150851d8de6166c11144fb9b3213ec2e08d9d021201cc6c4821b0a3a1cb43d58727001636440d9811f1b16046c03180bd0062410c69f800f1b260f5c153859b23a608a227dc5c11b3a04240398d890436147439687ab0e4e002c6c881b300c602f427d90431a7e40aa27dc11f1b16047460590a51b2a0a84181859b0de5086e0058d9105da01cc2e0854d023e362c08e80311ba20892005c0731b12002c178863f1b31002e27d8d950b82367438e8da70b4a086c0398d89036602f408486f30016410a31fc4fb1b2a17046ce871d1b4e169410d80bb05da18fc6cb421b80e63624084829f0546364c6cc82f10436147238ec16f0e3a36320b7c11f1b1600cc046816f1b3d1c7627d8d95054a399c0398d89036602f4084904302a61e7c1788cc90e6e366227dc0731b1206cc2e08d9d00c602f400e90a509f633246c6871d0e461eac1ffc3ff00fd1c760458d93023e362c0398d8902120cc46cc82f10a3a1e141a7416f891e05bc21a4631a30e18c41eb411f80560094039815b00660074a2d811e8e37429c6cf46f38b8236740398d890212009401580bb01ca1db40718da1090e120c6d1883b1b3d18fe1b8835e8b83007427d8cc9080601fa2dbc0731b12009401580bb225204146cc90b705e2364227dc073219111ee0d28d8c84371ca48f441ad817a0424018904305da0892039c1ad00e6369c15581150562045c19e40738b6e1d540d6847b1b2a0a846c88065022a362c14f8d9303b6086c04480bd19fe1c6c27d8d9d031e332c0398cc889f706b423d8d95022a0a8c6cc811709f634e22dbc1151b1606b423d8d95053e364c1508d9103b6086c07080bd021200cc8228739048e05843038fac88f7046408b8031181611ec6c885b71b3a171c0a482248b6f11ec6c890a50b8233240188117023216dc6cb81151b16045c08c80bd00620c0437982248b6f302c11e8da51b2e0c0411285b71bcd17060d680cd227111ee67290a509ea368c240821b00ca04546c58089017a414c8278721204e13dc6ce85a525ae063a10dc1150e3a362a0d6cd8d0c7e369c67f81151b16068c10d8d9100ca04546c58089017a00ac01280bb035a038c07290d5207a11ec6cf8109006644ca280c51b086911ee31f8da708f600ac01280bb035a038c072821b1b22019408a8d8b0112045c05e81090b82367427d85011b4518fe0d6863e8b8300ac01280bb035a038c072821b1b2204546c580bd021211dc2e08a5589ea368a38ec1a31b19170603280890a0306bc86a903d256506b628081ad1b32086c6c8811502321db47338da11b4e121c24185370b821c743acc16d19911c766c5876d1b42120c6cf84871b46147c2428da71b1a03d46ca87590e3a17323accd910eda36842428d9d0b4a29522e0cce51b2a45346cb4501835a36642808d9705fe333a280c46d019e06b46cc821b1b22019408a8d8b011202f400e90d50e42414c81e9027209e14046d387590916120c6ce8da10b4a170400a818f19ca36543b082d08b8311b406783d1104a17023acc1151b16022405e846d0436364403290d5207a14046d39053209e033c084801d1b3e4acc6d18491090e36746d085a5071a429c1e885c199920f8403e4501821217020d6c1151b1604246f58501207a06b42e0c495091e368c9598d9e835b140481e8deb1cce04546c5834b0436364408c8117005600c460587590b3617042d48d9d1b4a36b470081ad017a04240198cf702c211dc7d6c51b086a367a6d6c0bb046608d46ca8d4919911d663208dea8a0337ac73381151b1606b410d8d9100ca022408c8117017a00cc86a8dad1b461d6423885011b391d660198117023237ac08a8d8b035a022405e821b1b22019473390d50056009405d846d01c636b46d18759069600c46d090cf0206365466482310c82166c3ad8e009b5b302c239847d1b3a17046d692ba9ccf009401580bb01ca1db407184891b41) (ReplayFast.packedGroup 6 0x1846cb83711b3230241788d3f0eae47a20c7c47102de33243b68061001602ec14d8281045a363c6cb83711b1a36640d3829f1b2634fc3ab883d05da37ea003cd9d01c2001c16890b108da047c002816f1992063c6c88d8d01de02e46d082671b4e125424782451b46367c827808d24360aa63b08d9884cf05bc664829b050208b46c78d9704ce0dc46c98c0907862114154428182de33243b68cdc848b05bc66480b9091e1c6c6d0418fa1621b5436881e5031e36320f2ca4320320a120c7c16f023a3322003cd9d01c2001c167816f199202ec0c782751b1e08b46c88d8d023a4c2c0f2906e831f03841688c0b0501001e08f8d9d02de332460582191b42001c89b90cb091e367c85387ab0e1a079c01f8d8f04ea0a02003c46d1b3a05bc664811f043236843b683eb0dde001c0708c0b1b4e063c6c882451b3e12346d183c31b264ae41688281a27a365a122c46d1b3a047c0b78cc9043236841f5876d000e1bbc6d3818f1b2200146d2841d048a125a10cc0050171079e1f58d18823f00146d281e7023e10046ce411f823e36442cd85a50c76369a10ad1ed00ed079e002859b0bfa369208fc59b03cd00160b78cc9000a166c08f840483cf05bc0a28cc8823f001401180bb0b3e16846d38d9d054a0a02002c16f199200140368d91046a047c45641a1842a05b601f8e48823f365c002811f01b2421a08fc16f1992175400580bb12b6079a002c16f1992001411a823b1b22363c08f9018800b00146d380230baa05bc05d821902da36442e683292176038c6c987590546022c3ad8d990eae13c4826921b1b4505b610c8005004617540b78cc9017642dc23683dd1b3a2dbc20b8da10906121c6818d9f1b46068480c8d8f02da0fe20d0c16f199202341f681a102da1bd220bc16f19920fb4011800b18161db41fc8d8f203207743558d291b36086c02087ab0e1a346210cc16f19920864202c1451b210ffe809822287f305bc66483ed007e11b47e94219800a369c0b78cc901760a6c19490bb1b261d643ad90370e0a08646ce847f07f508660b78cc9043205bc66480770082366c1c983f907bd0ca614d802302de332405d80e108da0ca41fd8d9d105a3b8a1fdc3ed240d0ca60b78758800b008c0b78cc9017600341528da101c61db42368493091e36746cf90a70f52409c002832922fa00fc6c7922507f63642194c16f199208d411d8d91244a363a002c0bb004600346d0816f1992123c6cf84931b3a429c3d5870d0f52409c24a8da308da0fd43b683fb1b22170c0028fa7219100160b78cc90016302c0028041007e366c6c7901903ba34a4176830906510fee0b78cc9001602ec7de82ed03cf37ec6c6416f87fe166c202816f084a36520b7c40507fe166c1fd8d9d02de369c0f38da5004601a405d84171b42122403d80e31b360abc15583e5071236446c98233221a1d6a20bc1e719d90ffe0f38da507fe0fec6ce81e71b4a105c6c885a102de369c0118069017610946ca865504663684244807b01c6366c15583e51b263b843ad442587f636740b78da703ce36940118d8d00d202ec00682a504f636840718d9f0eda11c41f48495071a368c1e88569209e1f14251920d00a23efa20bc16f1b4e079c6d2802300d202ec15788f1080a038c2448da112ee195484c440583ce36941ffc1010206346a1fdc1e71b4a05bc6d388351b2a0fec0818ed287f705bc6d388351b2a124c0f38da50046363403480bb01c60a2415782ab056236446c98d990466076c1fd859b04261d5c3b892a71b1e195476e90d887f705bc6d388351b2a079c6d28ed302063b920b7c16f152236821a7cd951b1e0a7e14f900685f70b3c1288242855312d46cf416f83ce05ba114c1dd13c1079e17d8da703ce36742028cfb004201fa0f3c2fb1b4e0aa46ca852d048236843b68d8d045236240d2806308e210643cf8f931fbe366c6c783e3069e414c82781e704361dbc6c8434f811622646c9822b1b2216cc91942fb855236541208d26855336346bd82fb0552369a17dc2411b42363405d883504f636744618d9e855321dc120896b1b4108a61148da10483105c10b4229845236346cf88c304823672114c2291b2a36346bd80bb04f6369c1148d95020225ac040427b891e0a946a44241845236540808da88453002c05d8c0b045236746cb84050102053403f80cf09fa0bec01085b4845308a46cd8051224108a623883e30712365c6c6800b0176053481082ed1b320f3c3d38787069d086e23883e321f5079e2388081203e01fc0668d9b003e0f8c1c482230b360f420d6cd9d1b220a34033876d08da19346d3848f092a367c6d1808d071a09046d89034834306cc0da8e5c82df19246d24145a616047e6c6811d9b2e0c0485f40bd829a13bc27c8a3c817336946cb841304f501e61c983fa80e706a490e400d820a1c62005c03300e636242e08d9d023e362c005846d08fa11dc2388da31b3e3684295842d19d6363425482171c15002e6c6800d0172369c0b7800b1b46086c03c8d910b8236740398d8900c602f400e81a502a6414c664904f07fd02e60398d89003a02e46ca8d8d02a63f8466440b98b82367403c8d910b4a002c6d1800d043601cc6c480bd19ca11ec318400d80f236442e08d9d00e6362405e811d017206b46d385a5001a366415182a91b2a364c672864d0eb6)) (q (ReplayFast.packedGroup 6 0x18c691385928c0f1a44a7145c38d2253122e0c11d0b9516de31688048b6b15241a1819e8b3f104c257452d824e04ac4de44cd8b66250225ac4b5099a2902292c05b270a0f1a291c09704ae396c12c8e628a3b2ba427dcae107622b8a266d231096a0eac51944b59ed648c2258c8bd0252049c58044a9a92641547f744978dd24a5a249c62d1fe11246241842c891711e4901447b8336014c0cc446da1b6442c19a4171822205c2059c053016510962a788ea8843153c9148522882f105c2eb85df1465105e51a85e514c1102e8758b92880b013c03f43fb8c2a22921fcc6911f510f761ee83f9116e0fec2b48ed687f73b6411a8d3287f322ac11d822f1a8a15a46a143dd87ba3a9c77e85691df50f761ee83f9045a3ab42b48f2287f334942b48d8487bb4b5479043d3877e39f21e1c34903310df603a8d64869f533432c432999f244b2188d32906690bee09491bc85e300cc010813285530aa44e8812715f50aa6094812b13550a7e04a806d055e4ef2149c33f06fd0a06374834706fd099e34986a70dce37a49ea831306fa216c4b34247883e311429242458c36175c2be8657102a164210cc1051f75084616b8f9c840f189404c93b4835b3f24a1e418f874e10743be416f8c4e005a0afc68f1f450516313881e823b1a0c33d8310820f04dc5d040c182221f2a05ec3470701002623980ed0876147c0af873f207a1ed438a84210012027205dc6c716b502e607b9142802b015c559400f81fa09a490a400b819a0882001c16f1992000c86440058a1e0c9a001c00501ca05bc6648061001602ec00781051b42363400187a1002a37ec08e8d971b220bfc27b8d991b3a069c14c83eb260d00560028cd7001d000e007816f1992302c0018d91028a1aa4277901320de34ac001c7c10e0a05bc6648003045a363c6cb8005001e36340828da101ca033c0b78cc9001602ec60584f709de13e427a80bd1b3a07846d183eb08e2478c2b484a31b3610dc9508938800700140078d8d020a36840b78cc909ee13d46ce8da308e206a400182991b2e352c6cc400fa062365405c8d91051a05bc664823101821c143d09037001e041c1088213002a0f4a083c16f020e0012007c0c10e0a365405c8d91051a05bc66483eb1b42084427a800f1b4503066ca80b91b222954146816f199208c423e8db100070014072816f1992018431882111b420fac00140b9801602ec684814c8007443c00181e6801f11f43d0800501ca05bc664806107ae003c6d887ae800f01041f88d18800b06b481880050182081a002c18f1b4205bc6648005214a001c6c8828d046208441fd80b8840f06b4035821908ee11f46cf82071b4508660c78da1000a001c6c8828d02de332411890a50c6208462d080b8840f063c6d0848702de332405d9047040e0f841f38d4719a612c2103c18f1b4200140038d91051a05bc6648231214a41646d380b9055616846c9875b0eba40dc3d5870507a6002451141ad9b1205bc703418f879a00140038d91051a05bc6648231214a02ec67081ad07d611c46d392070b36063c6c980930556038c0358d89042221541034211836208446cc418f800e36440b78cc9000a08c41468471214a0fac903859b19c2369c1e681ad031e442c6cc4211836644946d1420780c2443a0c7c0071b22076c045847102de33241f58005051a08c48528061221e11c40b78cc907d600140038d91051a08c40c782110eba40dc3828a23001245420c7c1b10785047e0ee91e2800f05bc664800b0176363408e8dfa800b05bc6648d95000a3694003811f1b2216e40a2411f831e36846ca800700de02ec10c811f08ea11bc6d38d9f054a0254071411f8432365c6ca800700de02ec08f8da7054a432c07183711ae9047e6ca811f040e364c149818f1b421db40b78cc900c2091404590530eae47a41768219000e01bc00580bb048e367c04a80e3054636641788dc0848f081c6c98293031e36843b6816f19920184122808b0e421d940ed8607048d09166cb8d952256302210cc2071b26076c149816f1992365c0c78da10eda3654003806101c211b4248848b0926368c6cf8da7043234bc0d98d888433022c390876505f5081e0b78cc9040e08b41a74207831e36843b68d95000e01bc08f80bb1b2e091485d821908da124424584931b1e368c6cf8da703ae023495f829b204e0a0410342459b2e063c6d0876d1b2a001c037811f000a36940b78cc900c202ec6c9808b05261d6c3ab902704ce0914071846d09221c846d182819a5e4ac46c442459b26025445882451b3d099e6c9808b0eda05bc6648061054a0a8c6d38d991812342a122c5b11b4e181c4594219853e36520c7c2191b29001e00280b9000e367408f80bb1b42063c6cf82451b26024c85d90b71b22099c0358d8902de332423d884505320aa2122cd9d023e05bc6648da1031e367c85387a9204e0a041948d91052647a4122884507870bb46678d8886530a0411f8007017601b4150895f1ca10a060c78d9f1b3a368414090771b210a0608f816f1992429c3d1904503b60a4c42290cb1b4e302412182a32125063e6ce8da108e205bc66483eb0eda001c08f8061031e099c6c982d1054636646048cd11a7d099e05d92e32175063e00380bb012a42dc6c88d9d023e063c6d382a501c601ac6c4840b048b11c40b78cc90eda) (q (ReplayFast.packedGroup 6 0xda2002c0050033141c0358069004a006409c8ba0800b4bec0128019027200144688027125e017c282892300de036c47e406f80da01ac1878fff0696017c037806d06ce4a943c785d51056303435a869b124d036e7c688330f2a1fa41b581f10566036a06bc4e70fa5009e036806b004e19f47ff93f0804f169c06b80270baa001402f89250c36175c9bc884f0dfe166432c45d78c5a24aa2d3c0d72761036e03680691529035e01385f701b2036c32080c905a2035c48488910c5e23ec79a40d7800a009c2fb80d901ae0d7c06d864101920b441f0834d00de01b40348f2b1e8a3d046ac8f0b05820ae41619058804f143c06c80d706be017c492802700be23f449385d71221009e06d80d900de01b435192fe800b03640648019004e224c1688203000a01b403487da8afb15f42d3491180da01ac88b4005800a2442444c05b2931083e4448d83041e3de2444d09f111235e266bc6bd1dbd202640482e70cde4da232bc43f0cad0ece7f791f107650e3e1c7854b0da611aa57acab7245505e657a817902ee383257ac00302ea36fa28ec51d15fe0eac57a4cd3941a329a668cdd702f63af2506ca0d1f223f1c2f38a38999f2f3c2a78bd699970d041434cc98882011c1f183890436465c1db4529810e02346da43a18a5212341d0431185b60c42039c56900e51c0e3168702981f0d0419a4c0b948a179c5d64bb38712302a16ecbb305b9302e033847f20a130263438be389a2133c01b4a2993fa0afc5144bcba28e038458a4b9780aa080a5c9c573095d22ce03b88b3007a000a19ec691025a4c9a188c31106792216247842e80e711bc07b807321e918261f58884896f032c06f84b6887f10fc21c860896df1a548984b5b867e0cd242fc85f00052d36a2d89189637022c1459052962b041425b485990b242f434b4b11a3964cd2585c0af0c4e4e5a312cb0b175a189455f4b0b8c46188455146f38bce1bca583c68d21ed2c0e346917a960340048ef4af78c362072575c2c124cd2b7e34e93228c6b025c31a4add8fe2477a54dc507026d29f60e69096936703b44d94a798c26518a530c1c7030129561119233054209f2520cf8f0dc628f6316813c946b18b43098e82941b178c7e349e195be27842f18ada93c3518c30d8ada937b186c37949b3887611bc7c5497782b201d452c46f1a84e1bc24b5d1750252049c58247a78fda1e9a4b3c12705f619bc7fe489f9c1e227c72c495b8d1e1a4450249499d7a05546b2494180963e4c548846a927317f435f491d8a0e23e62848602852b0a6414a8f0291d7187ca3c43a387464c72444c3e91111214e34a8852919b184c5aa48058062201242cc47710b1232621c8f888d6f0fd435b48c3820a07ea45ec471129109ee04a827a916f151c5a648b38076415a458c6a9123922b624188cc9157123c8514785805e1e12452c53b235d226620a88a28f670f8c3d9485b86862f2a37bc4c90ded215630a8a7c907b1854a5e481f8c262e5a40cc613287d0e6e1cd935890131a3c7e44805803a2a6a3d2c3451f2d1e7e34888088f0b006c71f47598c2a2c1a39cc33f28c11cde345869116191cb602c90088d6f00fc11d8d1886df0dbc1ba86d685570aac8ce467d8cfa4b1a323c6b71ea9089e1568226827b04f43c28b1a827b4c943cf8b11027a2b7458a868d0a1e2bac25085e50e6e47aa228c643002d04f609e8b1b274204f458d879f162241ac4138f8f10621fc440f8759136646b4585854f1e3615ac32387a4827b143c39c8759136611445758509160604f441e8b14827b1e7c58884a10a960d1c39687ad0fda0fdc2b88155027a18447f1472da5122c52228caf7100a2c6c39c879f1622127c40c854d0e5a15ac33287ed0ff2143c57584511629206657b880516361e7c58888191616153c2878aeb293a48fa40ccaf7100a2c6c3cf8b110c3a1d644d988c9083a143c2848aeb16061a3c1d58818900b1874a0247a58d164e8483647598eb21e943f647398e724f1a3acc79f162207242b685710a9a153c24c84a1093e2c2c5758af70a7a141c581850f16361a64402882910561d0c3e687589083100467d483d875e48fa41dc54f25e920d60cb8264903f153434c872c902b19341b548118bee49ea402d3a10d611f2e76786bd1d711cb63968b148f6b1874a3347a7839e15b2396c72d0bce2832396c72d1606141c3d38aea838b07147c547a78c361a343f9879f162212848e3472d8f3e2c4430d92d115d6143c39647a5962a4c947e7479f8f0a143458d4787a4121ac23c2d3a10d164c94836476f869202bc3b6cbd9050d0bee34782fa8ec3189c8d447598d1e04a439f84d924a2137453c84bb16160e9c313853108d6056c04b817e8e7f187c40e47398be6283239bc2c114191cb63598b1a84bf187c12f46f1825a06021d4c62d0c5e2f8a17bc2f71ab10b6675f8e7102a6359a0fdc489096d048e11581d700ca096402280870eaa0ea438887510de243a473a81fb05b218740918ffc8e5741040a641658ac605922cbc61b0c5a165c7f747299022195a393c4e70a49148e02d911e84af148c12b8daa8e4b016c883471d86260c5415683fe8e373aac73081531a791c6616090c28e2f18749e547158d1e46f237ac54f20211bce0fb86308ddf011c1da8717013918c634888230d821ff43bf86308c7f188c0fc87f90eee) (ReplayFast.packedGroup 6 0x35cc0a98e789b532e4416c4da796fa127c5c54b23964620b251cd463147110ae21580e2966b2cd469e4da580ba0f126d1cf611e9e11046eb4b359e1e0fac7894b2b895e083a566d06f23ea0e02555c05b078d29fe07380ef1b75229e4538eb8859707ec2e6420f8596083a513c10522c128661f58f828d471a8c50c83f507de356a50ccd6507e23d3a40dca7f14311ca631687288c8f191c40d93091ac128666b28f6107d63d624c8ca45083e296240dd30507c6356a32ec81b0cb9229e1f88eb28d473d846b083f31e950bee30d868f03ea1cfc35182fa8f0312840e4807502521cd62b8873502b11bf69b08d248c43466c55c8a808127009c94290b9028a077c049805d072a216a0dfd2511c8e04840df42858126023c142444b883e112a2cac57f2051117e53c845f027a16549b88b348b2b29e422f82d3143241ac41487f9168e3b6c0fb862126d64c44595866d024216541d382ee88bf117c53c8a2705a61a7435888270f0220a43bb813d24b21bf44c8445f914e0b4c34e86b110521ddc53c813d159a117c555943d1499117e22f88a794f2229c09e46fd869a1bf2453c2d30d3a1ac44148777114e36868849462944f29e451382d30d3a1ac4414877716e604f40fb93c29b3f184c3f94a8d83922a3237ec69d27861bf4115947c9b3b104c3014d9b900a05aca5d4d99a536381253cc2d314f1365e0259293033d365685c8927028927be4f788a103ea29b2555cacd1555364e08794b89b2312845d24d8d91460f9c6b24b6b825204ac4d249ad838e26b24e0c9c1038e4e4c5b5436585420d9205fc35d017d232e33d88ca80d749cc03548938a96224a2d1c3450b45354e1f08d8c916f03dc6a9480580662012294c0890a51131e26388b684b71a4412d42678636099a6c7c68d103935062a3926a937b031c4de48dd8c2623720d7c0f51a8102e60d480b8834308b40d04009835e00226c6c3f523c9240631089009b170a6c82c4d5383524282126cd53049927064e081cf13bd26b60e789ac9b133d3c7ac83e31ec135ee01080ad00b64e5a6bac05b0791298e1ed85d29213242419a41bf874e06fa3e8c7d111010b4e16985f10bc607fc50b42d38bc61abc4a18a63274909ce13982d293e727cc15f8a1e84231a741084d4d899235326b5c1c90ae135361ec86a92506459c2814d4b977e4ecc4f24d49a18e2ec26a3c34902ce06626a2c12d249933d63578cf496df189c5b74d3986460a02165c2cb1bde35ac1f78d7694ff29fc6b083ed1ea934ce09b80028ba317444f54d2ba46634aa697c5450dd23fb2695c223054209fa1b6c36d222507ee8b781fa9a53052418c4d27838e270a181c2a1060523167f988c49a37130c28140b588f602d471141658992059268cd17114910ca616d83512776257c9b983289a171a5426286869a134aac20d4d0386b60d740714cfd86820a125cbce6d02a63582477c27f172e0a0a465c6810b7e140a25cc6990a9e12e20ffc5e303fd170616d835126ea4eea0ffc6af141a142c0ff429386a20a4a1b2c6ab05460a942e041ff99fa17c40ff836506a210b452986990a9e232c32484b886cb07fc2f88a25039e17c434c91bb06ca4204413834b0c963e3c2168f1b14a50d968dd88330f2a23bc325836483ff17c40ff898e99ff193c3288d4c83ff1abc4a181ff14c717c43098a6299fb17c452d4cfb89962aca3dac62d0f6933d65068cf499ef49644e54cf599ba518a676cced17091916328864525e523d630a88f499e30d24057854b033533b62a78b8899d71ba405e45278c36518a0dfc54b0a4d02fe16d81bf037602fc18c4ce5a6e60c62670c68d1be91fde3fb87c91fe1337630d8c0d8c262e32604c61d0c362dea5f1c51f10b12e065c0843b0872373a5c0cf490882374a33ec3490cf92d5e873827e969b06e40cc4005800a302216ec00505b91cb6002872c8e73001439c4adf800a2d3255cc00515712ace0028b56953300148234015800a005246bc00511ad0036002800c952b00148fb424d800a0932540c005150100b6002802c937b0014937492f800a3f2a42dc00510b51bde00286f69257001454c4927800a2aca092c0050249129600284a4924b0014a2d4923800a5182488c0051cf5242600290ba91fb00148fc48fb800a433a071c00501c500de0028036912f188c44b46f38c362b9c3798a3091d7071c1b548d1883e1be245ac81d1fea229e92b812112a1225e0fc833c91271d840524891a73e14da415c5e713791fa620e91648f1f189c9c74527869202bc3be819d083a149a380cb7f15c6186c3798a2c8d471fec33585928cfb189c05782848baf1bfc30d91110cb1169e1a283848b333dd47b7851f1d3107be5c081ef171d0ed617181328283205ca5888ea80db1c042b8406b800a46548e2824b17c500a617e8a42800b00a42868004805300a4002406987120ed2002c069000a29cc4534069800a22d200cc6e9068e0e12002c005003201b4034832325a6180c47340058d5a001200cc50b028200641918005800a01b403582db06a20c6206cc22b17e1017e68e8d630ad23582002c00520f6017a064c53b23b1017e02f806d00d2036406482d125a6223a216c34319e10da628d842c80bf017c44b83690a1e22d21b4c0050d5e0c9a06dc7f90eee489c306406f85ae2b7a013c349015e189c143402599ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3aac69e871b02aa40b470e48c18d1a2302617cc2f0dad063e2bf80af23e612640c74d91857e4faa5b5c201059a3ba24e3cb6b138e049c5714bdf9312049c5024b198c2649023b1cbdf0ec62c626c7c41f0e05202634883f90d820acc3bf8951267e009a252c68f10110ef631384a5077a3652691c4a5028934860e48d9097a318546c74a67824e49640e48fba8ef7187c15e943d03e61dea3b1c82b14cd191634892410cda3ff209ac1ff142e0d3432287630c9604d2493d29b14e625aa3cbc34d14211a6e5688a1d10562d3a245c9bb025a2cda1c5c38b087a122c3cb809c8bb31a34493457d8d3615f42ec485f90be2f4233dc01f227d18de33d863707da0fa469146379d920fd469044238c6e108a2d2d12707aa3d442d28f0c9fb7003424a85789c3f08046378acb95963f6a61ac15318692b2e70f8acb283229ea70fca6515962afa4c8cda1132136fe2a28bd891af070447e47d18c3e52aa3b3c2d7069a25a22c7c7cd0eee163c807425f83ee097c3b38ff50ff65124336860c85eb1a843e882f48a07140c46b4a8f8d1a1a4457448d7944a0af4547467b9b7e3492181c67b0d060c0c70f411b8d0e078408d88d699b70a341158cda9fdb1c4c827821b0b3617ea693cb89039e2d3a5b6c8950bce2702091c1d7024608ac8dc460b8c16067a4f7caf5039e22864f788a115b607cc54749c39386349c0e48b6c9f0f143c040807f019600740a64d5f95524f6457f48bf917e3e1a687cd5f1ac6147c6874ec39d860f941f98d208b2f0ec42f385969fd71a440f993269fc71a449934fb588823ed410d484381d62c6a237c46f0872210a7f0c21b0f461c448b181f519913b0e76183ed1a3d3f7607090aa9b6300746d84fd9a05e20d40404fd3819a44d272bce0d1a46054472b49558096182e30589548c831224320482d905a174a7e8c49521ad37e6787847d1e2924e631784b089af199c26b46298a1e24e2281c2c1057e27e2265c4cb0c52140c6dbc48d0ac91db61a4876c953f05e474381791b6e37e24e6d233153e0cd24e4c9cd13913f3e2a7900324a11e3e29e878e9b23477c8009250977b1ab45de4b7b9b22127c5bd4fcb8c3e17843178fca972b0e9c5ca4fcba46e52aa7e3c1cf15b52e162a78b84924f1a3c3488afe88cf249c2334fc38bfe01f44734fbd8bce264a7ddcff7030d3eb60968a4e955b2ab4096899e884312f42104b01960252327d5d0b9028a0e9c20e8ba287f718b41fd4fa783ee07d45374fa38afe18b4480418f8b2e063c46e4e25a46a19ac6704e019c0212ba42fc00310be09647124f9d89de0c3277fc127133d2ef616f8efe93af2ef40e489d684cf0b6c1a8833f04cd3e5e17884c69f1b4abc2194f898d8a1b4c1c248898a9204c4444907886b30d1c1ac837e95df0ebc577492ba36624aa6f7d22d1bdd3e1e16d86209eeb465c0344f258496419a76bc0a91dad006e00d802f078e3c927b7d4c102790b7634282dc8157152c0559348877b152c05583bc9ed7059c19d473d82621cf27a2cf2b0e593d062b48af49e6b0c8c6534f2b806a4d325f3d08d17ce066257bc68d15ed3c8e2f88a528b1f04b4175858f26613c6e28d8fb09e13124c9bd87b49dfb2c3c4ef9259168110ae017842a9beb1a4c6fa460984621822474c61311d126f62a389bc9a4f0d84693460988e21822154c17305510c0e18183189b430b4c6d04d9b8a7e366a772d371177d09ae1a8826b12bd3b8e19180188caf18b432b4a9385a62a4a770c5e30be227e276ec34725bd3b6630994a69daf1524098819e9da715241a38371033e04bc18840b58a8a0d1c05a4cfb99f600dc34283db0a0504d634581349a8f152401b84e71a8d3a6615f90b48973128425c46b1825a493c9b786b0906b0404143477b906a1dea573c49d28da2b9a744c6d5050d39f60dd80e299cb33949604e7ba8b20dc419a4a938d32513c3594a29952628a273cd02f21be0a0a135c26b19d52a4e1608a929ce72eb45e7841f17c11fde3fb93189ce307848ad4e67949e179c5e0427380aa09ca549c2bd1525398e30f861b13f139765eb89e7039a2dd272dc2c121012c2e2a58b0a9cb30ebc7fd4125824a3f0a6f5c613265511a695784689b1b3d647a78d8d1b11364624e8d9083df37ac0f74e518d1a43ca4e6c4a1093a27326f8cdf125d5115e1d884569c93053444f4e139e120e5c2c541e7807e079a5e8c85f1c25266e0e7899a972b12648c1499b838e266a5c3c1cf00d923ce4798b62953b2f445c381cf13c521969d5886489ff3ecc45284ff15392e1e5e889c496fb2e545be841f170d391e8b38919037a0cda0dcc33503720cea71fc1531ce534361d68daa913f227c6864e0b9ad23b040aa8e389c0f11ac700d39908d1229e68e88a71d6537ee07093909beb132c99d4df3819a033c3204005804200d404a8005086137be934827e9bd737ac5e083ab075e2eb26f5c3ad075e2e6a448c4f11121369e7c38da697a307240e38b70914f0f9c75a43a597a20e9237bc8a71a3910ae0b2842b0ded379e20085029ba73cf4790822b1df514862a785209ba342cc58a4a199ef628646c34dcf89e24e7c4524bd197a200cc2194009821600224c8c99114d1370628f8d7e9b7f3b3c1f58eca9b6b1d3445b489f913e05540a98df299f72e7467d80369b6300cc1e34dad8942127451f4dab9d8e) (ReplayFast.packedGroup 6 0x14c02181bd036e3a2c27b83b51bf23c3c0448f0b01ba014c0478173000a07ac01b838700220f3c8279053051e3c14134824e80230f8459a928108ba2c7a002cf0f01123c0c14a90331a7e1c840098011209e1d9498b83cf04a22cd452b9280800300140008dc301f6032c021c2db1d9100060538f151d56031c789856908e601e407280870236128c3e187c10f8e1c443a78043116e02740008045007602e476a8d3d21be3c1415a80a08087010c70e8eab009a032c0b9817700e5046e0638f130882046c7864043818e3c4c0538f151d5615a4239807901ca010c0bd84111e1a046c5c1809c823701340638f13019e10dc21d92b71e21044e83f9162809b146c0b8804d1d16044c6e181771d55044e05380050a3601342798e8b02e205cc75581751c3a044c09d404d800a032c16d804d1b8603ec764404d800a0cbc7858333052a3c0c0538f15036a031c789847301ca013478281011d5634f42b48061032234fc1558f0e809b00140b8817306663c0c045832f1e160a540538f15036a0acc12a811b1a7a3aac0bd8e1d009a0ed208dc0c71e26029c78a8473000a1a0c33f868500f2039463b807100c200ec7e289b31f161f6c788844102363c320b8ceab035e370c0638f13014e3c54239800500f203940658569071a3c2c1838e6108223c340a78e1d02e21c6a208c44117062c4a1c6c0a71e2a1b6c8b78f18835f031c78980a71e2a11cc00280cb01fa3c147558569035206bc1838f0b06c622dc3a687e30ab10c1e08b8307029906be07d871a82e3103c94940a79ea205c40538f0d01f606bc6e1417189e23c3a053d01f1ea101ce0b88e8a800b00140398f0f014e370c20884231e1a06be0638f1302023c144218067018e3c4c2388441035e3c2c03c80e5085e47ec2b3838d094506be75581011e0a021c0638f13035e1c3c32a87091e2d10be0638f13088211c403380790a3610bc745852b10b23c42217c047018e3c4c2208eab02023c143a9828f1b663c2a211d01f08233d44002438d8f8a413c45e40a7800a03ec7a8407389e200160638f131e2a00142b48eaa800b3c545c08f0f014e370c755808700ce031c789847300f203940d480050172414c3e082ab094634f421b843b088204047888f0d1e0a014432a8f1708221cb2002c073018e3c4c2398079071a34f40808f05051e0a2c7858f03000a1f143e1904f0e22108c34b8f108847031c78980e5019a108c73a8ed5233a09441988df30141108e21b8441110a0e54786400580f2031c78980e5019e31dc2518655086e10ec78b80051e210e360d480c71e2611cc03c80e5019e0aac3e287e5094610dc21d84411e223c3447692b6855701c40638f13209e1c6c0aa8e1d021e22f40f3c0d71e1901ce03380c71e2611cc03c80e51e323aac0f38f11071a10ec25180730f8a1f0c15587b10845079e78c86fb1e0a0404033863303cd0aae03c826fa09e341a0f3cd3d1d5606a478c8087018e3c4c239807901ca02e482986490f82413c78b84a302aa10dc70e85a500b6139c1ca9088814f2e047878f15018e3c4c07e8f05014e210c788838d1d5603f478280fb1a7a019c0638f131e2a01e4315826f03ce3c32137c473008211bc21c91030f8a1f0c039855b046e1e743d8828b076e1fdc46441e79e220e3475581a901fa3c1403380c71e2611cc03c80e503ce3c0c2ba8b1a83cf015c78880fd01f6031c789826f210634f43ed81e71da909be1c680c71e2611cc03c92e6814f03f478280c71e2611cc03c80e5014e1c1438687a10f1209bc251864d070e10dc4428f18814f3aac0d480fd1e0a019c0638f1308e601e407280cf18ee029c25186550c9a10dc78b8f19000a3c0c58d82ab209e09ba002d2a3110a4a642d7800485570e247868057081a1cb2137c079018e3c4c23983ce814f3aac03380c71e2611cc03c87c50f82413c05392f90171029e07e8f0501f634f40638f13019e0a441458f191e06029c217889d070e09bc412859b08d9029e07e8f0505163c0c1488f1901f634f40638f13014e11541558f0d0fb6001a5c0cb811bd937ce0bb8e8a9bdb3c1408084f70e352e060638f130c9a195478c8f170b6237ca0c8c0c71e263c54239807901ca021c27b8e6100c606cc3d780c50f82146c251843708760642421c64d1e3101e60638f1300f23c5c1fa8d3d0202195478241919f623c4203cc84307c2031c78980cf032201e42d884f709e23ba47d98e611e2a040407d8b811bda018c7828dc31d561c2438780b90516436c781419190860f8478c8f9d1e2a3fdc78684f71cc2018c0d981910e351bee063864d1e2506460638f1308ea039408080fb1e0a370c7558291010e1bec0c84ff7818e3c4c1f88d3d020219347824f9d89e2210e1f080c71e262cd478783e31f263c32396c39507890646028870908763c441ca81908e1339d47ef8ed483db0e4c55540c7820634f403080ff1b8600ec0438eab020a3c1406580c718ee1c6c0aa8ec91c3a043c27b84f509de13e47878df91e2a06a47fb872d0e0a1c243d081af1086449c1e78f0b1e063c341c38f9d03da016c01b4ff7820634f4755871b02aa387427b810f1f77035c940472d80c2040c08280e5018e01dc3ed872d070e0adc81a4f5189ea1c6a2d2c71b09ee16947874191878a148c21b81911c393ba669e8f13166a0fc48a28f0c9d93)) (q (ReplayFast.packedGroup 6 0x46b42b08a948a5712f433884da8a4f12fc25386930c8513e630f8a03094e463427c45038f2e13ce25384f909e6280c2818a31094e04ac2958a2f0a4e15341338a1d039e493c457452b9406129ca4687d504ce1e548028a1c8a4f46b425f44f98a1228b2279ca11094e142451685031462280c16b812b12d2287425f84a70dce0d1c349948b296a184496f8a2e897f337425f8a11140613cc50e89870a0628c409382db0d222c440ad84f3143a261c09381c70d220e64a13834b09f2061a281c50d094d13e612d92c113e113ce253850d130e280c2798a2d025a129c5188d21145e259c27c878f0c3a28aa27cc61f13e113ce28484a6897f280c4c3812705ae33747fe44a78276283430d8a3889471a4439f81f326b512060ff906a827712045a7813b1642128c1338b8e89471a6492f8b8c827733d45c7850916fe12fc57482d70276176c4e584a3094e2e2209dc481169e0cfc25f8cf5171e2a5c604813b0f1e33b225fc4bf09e61dd47c79493171913ce67b8ae8897f33d45c784bf1712144c25f8b8909022d3c1a38cf5171e2ba45bf813b2319129e67a84a6897f159c2408b4f19ea2e3c373869308a230245bd8a8f2135128e2a691ad170904ee308813b181112062408b2114660b044fb8b8c8903128c60683611a4e2a3c3f9878d212e28ca0d4c2d726f24c549fb8fe5090206a472a44a38946129e2868b8e89471a640ff8c0d0d65122e30a85ed1cb10d3e09e84a3069e0d143098b0f0afe122c31684a70ffa200c37f85d71fde189c32b8af2894f2c3c346861310450d3e1a78a0882ef1f343ec8176869f12fc5878ad9069e2b241a686a10d1a186c253813c869f04f4316861309462b642798659069e204c1a5902306820b6c19a823f1fe22c3a279c7ff15b1128e50484a3097f179c58744a3947a29d450482bd027a186432c88130ff2437458744918df23a0c21c8ce08917179c504446f8d2222d2175c6910c3e20fa132c46f0c4607e415f82650d223f24175817b29b911be31188e488db0d441834455913e0bfc705443d9a06242221dc6bd1c6510be6a886bd1aa9108e6028411996e0f9c65840ed81da1042073c0e723fa22ca1e7c52d13450ef67658ec707ce34921dcc82b14b10ed609389e2871b150c3b043878c6a4642183c2db19c90b3e2458ace856b0d5497042ab94d627fc4f681f9142d0a5e5658c62852b13d48b4427b95963bd212ac6d70cf20cd2121c2490779063e316854b0c4e063a0f5c96b1a65079e094812715890766025860a83a3074425f8570837f0cfc1248353067106de0ad81af86964b0a0d6c6130c5a338a0c8c053022206240994177897a06fa0b8d3250c26186c772413b8a864df209acafd02372eec4158a48818f10147ec40c19ad238fc76040b38d2206b2050c4711f69027604e80a10166149a04ec50301660b3404e85fb064e3cca04ec503014202cc83588330f2a0274450836b059a166c1938f330c061034200841308320f847968f2f1e6235440248cc90712086c6e587a30f3605540a983b91c4e39942698d92813b140c100809c816702842f885e3144a178c2f88134814f3ef44f3409d859a0272050c2cd040228a4565809d864e3b7a047c6311edd01e672f8d2d02a63a92039c07300f2361c11b8f0080f308f411c8d3680e73cfc6ab823b1dd5013636986c51f1245b41bf404783b2090a021c58d111500ee45e804708823dd2000c0011d55004e21d8be28023043c06b40058e5e0562000c001000a34f40088e61029e42a470e4011800a34f40088f1700263c4c0008fb71e1a13dc20c8fdf09be3c3c0258ed51e0a370c12c87b28027004478b8005048234f2008c011000a34f40098a911e25004e07b81b709ee407c27a8f0f1e1a3c546fc83e5117a15a482787c50caa128c782864908723c6413d8f108023001469e8011203e3c347458e1d02ea13d478a801307c210542018f131bf203dc2b48411205e370a009c001010100460028d3d0002203a002c0710e3613dc00880711ea23c540aa8e1d0e36043c0778f0f00e63a2c01d8005026e134c27384f31e1a4a04020838902660bc40298dc302ee0e2c37784411e2210dc2488f12800b06f40b980dd1e2a06a408780ef01ae01c49408f0d1e163a2c6fc8f0f00c231dc27784f90026370c002922d0e7500ee03980711ea237e4787801102aa387438d810f01de000463b8ec90d5a13bc01d8dc3011e014c55994b901ae141c2848f0d2502010489387ab0e1a01dc7a28fc280773a2c6fc8f0f1e2a06a407781770076043c04480610002035c0218f0d224e0e2c3d1904f009a3c42039c0711ea237e40088f150352055470e871b021e03bc0308001012206dc8b3872b00f2370c043807302e607249b983310a36340c78180c50ab20a5c3f38f190f8e43bc2478f13166a3c4421d84a280f302440c480c11a06109c05940739e1e043c01d80731e22035c0218f0d0d2e10f48bf4073810e06dc08780610002035c0218f0d224e1e8c827804d8e22414c589828915323c4a008c2db0021010e08780d700e213dc94040118022370c0388f511e2a06a40aa8e1d0e36043c0778ec921f2459c27b80dd1d163c3c6fc81771f76079c009cf0b0076021c0308001224e1e8c827871120a6026c1478251059e3c12008c0711ea23c540d481551c3a1c6c08780ef00c2) (ReplayFast.packedGroup 6 0x15c2578a0d1b4e1f147908efb1e7a048c6f1407391f2010c28482db00761414261869500e618443688627252a466c27487090af60f141d38051064e283471b8f611aca369c0a8906b1cde20a427b87f91036164409d407391f2142401d84650a0a130c039907905de36847cd8a9d0fce0c9c7598ebd0b1a3a92039c4e30682141428486950ed1010e28485ff0076141428482db0d5a0d0426186950086151c31382ef07a6131c3ea9295118a2dbc2c5922d03d233f413f867d08ba01cc05f913d06ea047205fc32711ce18da039d29509861a5427f83df09ee038406f8303225d010e2828509081612bc0218b910c763e0c6d08da6808700ec16d86ad0682130c34a92951c2641e427480430da20e74412404385b64a5401d86ad0682130c34a907909d2083c36887d50042209201dc50905b61ab426186950086189c94a80bf0076404c10a85f90b1600841cb8505095e189c9498a5511e2083c4b98b9100e6059210ac03b017e0b6c02192950c4e14242618695233616b4a03850525262834257820f027605946d08da715da07dc77d403b817e010c313850905b6130c34a803b2336501c28284af11f217348b78fa1041e059444782a520be36841ee87e48077010c2848627017e17e401d9293111e05942828727165500ee02185090c4e09dc31d840b0bf21c9c6d083a9007502fe34a84c30d5a0b6c0219295026602fc13881911fad04ce1ce90130b8e162a05fc4c30d5a0b6c28480430c22189c94a85050d2a0e7427b8dcf017e0d04470831902661624916867b07be09f407080cf01be3b4c168403b9da200ec6f2413388ca0d443e0812f1b42369c40787e4817f1a541ce801f0262162c2328da10b8e369c3f2831906a2203a021c50905b61ab42618695008604cc00f80212816162c05f85c711c20c641a88326817f04cc1a08053050e0acc67e824900b6141402182850a121ab468d84e50a9a02fc47d846b1b42369c7cd87e5141a1972099c04306820a1428482db0d5a130c34a87d5252a04cc10a9013006e162c088821f0b5a1394506826923a64b1471d827e84d30bf4426421580861ab416d8319252a23841a0869509ca433436b413385b64a5402183410d2a00d42c384e50dae04cc47086ad05b60d0441a413386820b6c94a8587006a34aa021c4e705b6085447c850502920d0414285090d5a1a54134896305e204cc0298287052a1b1c2a3853b052636847c68a9d1d6634747528ebd1b763adc37b823b00850a562828509052a3684183c4af0f8d0a561a08053050e052c0a4828505b635ec21389bd087909a616d929502921ab42618695060240841838c0f0a760a5491684f71c2222ac2e6421591f214140a48341050a142416d86ad09861a542a4813109ee13d44218885252a1884870821519fa0a1c91689cd1c7609a4198811c842b0d043ea877d03221f0c2058f590a5a3a547a78d651eba3d8c75e8c09027601040778b7d0a3e085476d8ae48f871f5420584af041e18ec3758b91227a1f0a442c2db0d5a1a5444280af1f1922160a4834109861a5467e940b117e092c7084843826201aa41acd2b219a0c62412c58b1ce2007c6f747ff8ffe360a37bc6f7114e3f4c591480f953a344a3ffc1531cfd1f9e5ba8bd728d22eb23f2cbdb17522e2c7d18bd68fc7180c35147c7941a1f1a1bdc37b0dd509a61a0826903351f56025883500f91f1e6d38f608f8b368443b8da7095e360c72681551d9d1f0601b91490265148e1a789ad0392268a181c36f0605029e053801d029201fc29185090f811f0e0398a1902c91f06506889e814f141c0a4840d081e143c291889f03fe250c7338deb12ce029a291ca9b0066148a3cec96f23a51e6679280168f2f4a6c4cc81f506cd1e2683983848f07309c36b477f9fda458a3bac72b026d1d9606690908ea712846b5474f934a2b8c2ba8ae48e7f07241a741e783ce26dc09589a08e770724a0b472da13a0ad2395d02f0c151ca6309918c8e43365c36880c68e3741a4900470988b612ba37dc0011de608b46b146ef85b60ddca2646b381aa2ae47e846979dce3c1c1178dd28c6f18dc0b2467199d23582105c20b164d195e32b86711d5208e47564671845e08ac75746579d463a841198ea68c6f225431b463593362a344cb46199ca6347c0a88e088bdb0ebca5b45e38d8239443bf92268b5f2a0c5398a86888320ac0b240699b9a03e40758cd88077134c282803b095e3ddc7c183f10b5d00ee7bb80691f0600ec2208f7b16f215a42788f848b5f4a4c6c340699eee146426984af05de228c6c385af00d23dea2d7c51905de228c6c384f70b5d01a6020843700d21e643d0912708fa3e1427a85af9d02054c76845a58c3e02ca1b3cbdf025204ac4c141a98fe6212c3c6881d0f060d349fa8367058606a21decec30779165646d92568a571a34295403b87c600ea2bac1291a41156e1a48ed689ff1a5427f45598d5233ea296c3e11b190dde1bb8e7a8a5718542ca45278c3e469a281c4ed112113e6309872889e7049ca1444bf912604ea0b2c4a70a1a13e450e816509e60d2c25384bf1462073c2168a2f0a1228c45018b01145913e60b28267094d0596508816509f227c20b2c503143a284427984a70dce149c50182d706961a4425f889b0d4204ec28484b5145a04ac0b28a2f0a5615fc51b416582ca))) (q (q (ReplayFast.packedGroup 6 0x1a3c0b7c6c10c3625b2056c42903c214f41a0862726fa02340458613239e4d1c3e4834b049a02b42ec8838815b02b4313853d0a2a4fec1df89bd1c0d04c60448087261902160b58cf080b707840ae850d00b6005a035c60f0cc21b0202dc20f00d604c4042816f1b6e016a0b7c349010a152c0b780cb01be058c0ce8435270a0e5428a80fa80b704c467881310d26114403580870116016c19886bb1b8d016e792816700d6083c098869308a2088c85c8d9500b602ea111c085089e0e6c585408582de021404680870116498c6e485290492058c19890611a4637646f08faf0445087e09a812b069d04c6107821f00d6021c0988003041e02340458dc90a520cc46ec82611b7a08a41348dde84530224046808701161b6c6f084891bba15a449b894d04522582130c06b010e0234294808b1b920cc46ec8163041e0982134c08d010e053c27a8dae8263083c035808d010e022c1348dc90a520cc40b18dd902620986043808d0116372485185651bc2088e36d8dde826301ac294818d011a021c0458dc90662059c124824b06660214111885b0262111c7ee876c8447021c0468085004237d455c839f04c218ec6ed82231b8909a6107821f8862037c246821e841f01ac1a4853f02d6066a035c06b015e0224046808b050a02341348935251624ea035c20f052602a4057853f010a01ac402890d0a9a00dc26793f1052a244c0f4891a852b02340458295127623fc350834d268d0a568eb81e90f6e4d4448542938a7e083c05480af011a022c48b829300d624344b083a10c5a473c9f88803120e213c9bc4293810a14d426884cf006d083e0b58089011a022c107828592c225348e7880b0fbe462c10a420f815e083c134c26903d2254a134c089011a470c3ee87bd23ad08a630b8662843f0e6c219420f811a24ec945816b126905fe043808b0a4e187c7cc415d82ba14340f0415d82fe08a40ae8957011202348e1854f12fa0234622415d82ba087c107808d0112470c37386930112023404387dd0fc21ef43a584f30a1221d422891b51265087e044808d23161f74401821f261d05763738693010e237c284850f127e2484223812b04ce24140ae8a67126a3e9443c415d811a021c0ae422982fe25944a68509069e046c10fc12b238105fe0f082670dce1a4c0448087043e111c9e08edd0a7a08a42878269039204a40bf87451fea1f3c49e84d90cde0b9c46983ab11a909a6046808710ce21bc438812b02bb126c1d584dd02ba1112114c089010e0d3c483844910f5087e10a82670dce1a4c284808711b2240c2238a671dba21d210ac5090269083e28488d883d30234043808b236a47248e741e191ee1a44046808b234625f20ddcc2d184a1934618418986a64b82099c6950a3103863489394814f273c5ac81cd175101f62838505095d00265e18e051d723aec6dd8e8500123ada017c02f0a920d040538198805f029c6788505025e14242618341014e2224283803b0266369c0178923006e0d2c011897f0312243a017c5090a0e14140998da7095e139c1a08549014e130c444807d025e048401d80e1005e18ec30083a908163e0a017c02f0d522ae41ed83a481c3140c0dd83250c8e03820ddc5a3037e10aa099c5070a0a12bc01d85070a120d042a480a70986222403e84e714e604cc09d41898d4213e2099c3230fc503ee0578e01217103865a88b8b164a1d9c576407d80fa03ec0cd40a78a12038404880a7026204bc55c803b10a60244098812f15721aa48b3816b02c624941ed850509ce132a070c0a70a0e4a4c099818901c200ec8b3850703d207820c4c50501c2029c0c485490a0e0d0425781bb250a2dbc198837a83d3141c099860101c21a8a0f0c63b1b5106ee08284af0c4e3802099c4e7014d038601d8322814f130c83c80a70726008401985050076459c34a81330d52346c0dd816b0aca038495a86b28267141c05383410a92008409985090076459c2fc840b113d04ce03e80fb033d02fe6f88e56814f254426190790a0e156c1e24073953a29cc4e0405586463d82021d08f050d00de01b892521a500ee283869509861ab416d803b00863cac73840438076142416d86ad09861a5494a804300e600e402e805927f6013c02a83d320f23e34236832711c213d49b98bc30c06283405f8f4e80e7130c34a86ad223200ea021c4c305b61a548cd803b0086151c6d284c30d5a00ec16d8695252a16b402185470a9214ec41b8541026608a42bd81f10a1201cc2579109141a083c09d933d014e1702039c5490a120c9c29d803b04521ab40398d1b06164dcc96140bf9aca375c7b18f5d1d2a29fc1c5407389ea2e82021c6950d5a00ec26181e127f2080a01dc5070a120b6c26186950076141402188f900e60bbc27480c90da24a546d083070d5a3e346d08341018e029c2578a0d1b4e1f147be888f1321029e1808a0d1b4e029a039c8f9008600ec282850905b63e4c05f80731b424a545068da7014e12bc1808f60814f232c5c98e4d1b06054473f4073808602fc10e88f900e60d0401d84c30d2a151c31383d3098e0a1401b8149042a07a405780a6842b0b6c1a891d2817f010c47c80730b3614241a082db0076119428286ad09861a5445880bf0a8e189c1e98285042a2ef448842158682189c14286ad06da34a448841e9a27a0a1a05fcda1078a) (ReplayFast.packedGroup 6 0xd0c216816b06760d2c11f835514de04f40c78f0915c10ba61e082e886db04ec22082b50a120db41bd834e85d307142cf82e90c0905f609b817c86f72b8c15a86e702821a4c9e0837b1dba12fc5728ae1038a2e8c20f813c86f726944e381370e9e072429e83c1038a38221b6c36d0d350dd684b879501590db61b68165069a41943c68b0702750db60b2813b10562b0a1aac68d0c464fca183c15b09e50bc634f8846830b061400b405b8d1a016a0a0c35505e20d4c56886c5056a1a4c31384bf027a04ec53789a50c5a0c1c0e3814086ab0d4c5708611027a04ec547862d060e0c0a1a9c44102750c1e2f38164860715fc24842f182ca04ec415813d02ca0bc42f3813a85e304ec178861102ca0c0c561935d0ffa0f2a181c1650afe18b4350830706060d2c36f912309f2212c0fb87f920462b8421f8fee860f18b43138fa726321fe440987d124b629ba181c165056a0c0c33782d505ae2b845ad883d047e2b8c7848513069d0c0e35086d10c220ad492d8ae1060e0c0c2a684ad087212a2183c57f0c5a0ecc46e81c50a262b9a181cae1083a107c572852f114a12ec0e2852a85e3099c15a42eb8e4e2542174d46d069d0ad667a8aed056a04ea168c69100b70ba402d42b792be00ec11f896b0c890ad641584a681d703ac12c82c4854b49649768752852b352c09e42939b5a0592142c3b5069d09ee100827a84d3446c3f94261872e11a2126c84f0dfe2a22114d2ed24b1088e5ae8a1f10562b5210acffd0cde1c520d4c62d176d016e02d81a8841f016c5d940b980b602e2062c05b0189083602d8fc483c3016c812414780b61bb208cc05b1ca9045602d8722821f016c86a40c380b61eba018c05b20a500ae02d88488027016c821400b80b6406a004c4f50a0e045c08a810f0a1e00241d18b9d0d9e1b346138199124d002600483e109ee052408a8033003a002c7b08e951eb23d747b180130a3e375c42c902f086e2cf2005c05b07c2046408b8109003a00c420c84cd0b52000464e8ca117ee327c1018c6301e60832004c4f70292051c015803101860a9400480e3091e141c837850f05a637ac0a3802b01c6175400e8fbf2166399c20d90e320d2250c0a288c712ce264a004c0c30baa143c27b8149028e1aa408a810f005600c4067810101fa002c20d850b178606542e784f50a0e0e9c1d18d4d00120b4c4f489dd153a275c4f38583125e2b2a061c149021e00c4061800b05a6078471986551c4d07862ea850f03c21ee4283915f149d07862ea8115021e0074018902f0b0206544c982032039030e08b811909ee07840618c8903d3195465041e18baa143c169862b02920454087801d1f7e1ee420d850b09ea141c50d90e314be1a848d5805f267229640aa8424838b13ec1d68aee832f07240e38b62830b0d0c3dd412382564cca076c61f039a5372072cabd2401019e03380811d7a040479980cf019a012c6eb8ca7194a01fc2029293003e008477a8e3707be166c0918001029e0884737830909fa171a033c0811d7a040479981031ec203940258dd71eb2019c238807f080a4a4c7c980391dea38dc7a78da31b120964668816501da0adc0e2417fa05e0d1443b84051f120a1a0bec1c91c0905de7d68a0e82df073c09a415d948e20ac5da4131890e39f204cc34701ba0d540b182b50332066c42b92191a9d023631689e881171784a51408982ee3eac3f691b0810f2be44da809914f501ae08880d680b7016c34c805b14e601ac92988a880d720a4035805b14e625b2035c61323ba016e0ae805b011601ac09388ce80d7016c0448087030a057404588cf0e920574035808b05d622ea045c06b011622e4045805b00d6022404381c7024e05f43a48793212e221a045c05b010e022c15f8527032e1e44475405b80b6219c02d815d10d61a44035817f10c101ae098806b03c205bc0f48215129a0224046808723161f843a591a5069d07a60358089011a022c0f4880b0fbe083c11186130cc5088e035808d01164cdc4a741e980d6023404581e9239e083e044808d12a6462c282894483d3023404587d7239e23044b6416f80b60234045816f0fba200c8e7888282df0784035805b10f20224046918b0a1221d2098c05b02de220c02d806b026221e20b7c089011a05bc8c987410fae470c3a5806b015a253a0b7c06b02ba022404688cf122a470c3f0874b09e504c6046928a815b1a34275406b83c2016c1a080ad02de01ac09889610a72111c9be413180b602340458613239e18b440690230e96204c098887f15122172035c20f0c2607a40358870841f220c49d91932312475a035c08d0116464c3a3874b100601aa0b7c0ad02ba246c489815d03c207a42868916815b0574046808b015a246c30991cf10060f2c46740ad89920d0405686650cbe078429e862726fa0234045936702dd02b6056854d03c214f41a0862726fa016c046808b045216dc8e740ad83c214f402d83410c4e4df49d4852f041e088c0568229910625840e691930e821d2c3a48f8f0fea1e4c36e88150add088e29e834103c2189c9be808b0cbe19940b7862d163105be02d888312c2464c3a5816e841f14f402d834103c2189c9be808d041e1b64381888312c207348059192841f14f429793a903c2016c1a0862726fa02b4441896123261d2c3fa820f0ea624b2107c507128a)) (q (ReplayFast.packedGroup 6 0xae004823504662fd2005c02b0baa074c33a8673013602f400580e50b9e40e40d98c1e81cb4554015400b83a600ac04d80bd001617541f086750ce6039409f8be8817b175400486750ce61b0c34986950bba249c2e7903f017a0c9a072c0e504da0544614426d8baa19d4339813fa07203be2e7915481cb1a4c191813f02a203940048693185630948bb87050f424ab42cd85dc81cb07fc2ea86750ce619e434990390b9e0c643b189310912442a04dc02b22b2002a015c00b07fa002c1f081d300121b3436786c30d9600ac0778c95196232dc0208389013630bc0a88c41036632040728707144506ce00486cf0d9607741808a43021323bc10040e5801232540788cb70d9a19d433986cf0d261a542e78c810462362c66380e5190e441417982ed0212459ca5d892681cb122486d409b8012325407886952072039409b8c81240209440b98a2302121c1c1798711190e026c1368c1a81df104c005402b8016104c602400b8276483c07781d3241e002436786cb090a0a5c6028c9500c203c41008f2b04a20f7c2cd84f109ee331462081b3053217146408231001611e465e845311560a0a005c28d005643fc00542998d9a19d433986cf0d861b2c2e5903902a230ba14bc6931419074e0e98c9b04ab017400486cf0d2a1b2c1008f2b04060f2422e804283a707c4349820117ee074c6ce8ca683c308c41468d3b1445074e0048c8904a21a4c34a823d22ee250c38386510e22074c0ff8a65149e0ec419e8a451042264c0578c1483a7002464486510d26250c34982d327ee286a074c07101d2104208ac041007e319a077c42301d303a41c88bfc81d30f941f68bfa80a304ec36686950d96330460283e319620f046d8886d00a2119a050c6cd0d9e1b0c3658c0518b605540a98c2f0022310200dc1ff064500363498c0a80130ad42cd86930d2a03a4176800d03a6052400d81e104aa13dc27a860307c2103420980a101de00240d0803f18f631e463f92051fc2055460894b9184502860308c4918a6313c62c8c5718a20a640da847d01e64ab43d581148013095400480e9001a006c34982b503a613dc3018413081a0f8427a81e100c2166c36180a10f4a0802050cc5f18da31a46328c6718d611f414c80a125590956006867303a60ad433a825483c3003433981d3056a19d40f0825589ee173a0f0c00d0036074c15a859b0d2613dc27a84df18062fc45f68bfd17f211f403282990c060f8420983d5180202863d581e08037074c0068009056a19d4339837100362fdc27b84df0b9d006e0e9800d056a19d433984f70b9e0024074835703a6052c00682b509ea028400d89d4814300241b881d309ea328c27b8c9d189a03bc006800101d20d5c17682b50b360f8420684130342326c6508c630ad241c40508c1483a700340748009056a19cc33c831506e244b2006c00906c20ad42cd800d0b6616e412a84df1a0a0a5c1b8829f03a6314c62e8c33189e0a740d8920f07c210342098c5118ae03cc10741d38d261a54077815502a6307c61e8c43187604dc23f829d034e05cc01880c3209e1d341ea81d307c243c214fc2b509be166c3498beb17da301c5fe8bf9034a0a7430183e1081a104c5fd8c0101ee083a14bc2e918710956074830b0d9e0024361830106fd079634981418832180a006c0e9001a0c040a08c5b18821b3436786c30d96054c0a78c0520c630ba0a0c69301d200340ff8301056a19d450683d9290e333424a814104021c7c5658c47186a2fba0a0c023001219e43678b43125d003615a80e900121b3433a86cf0d861a4c34a86cb194e008c0ff81410592250c5068e6707b2521c0958783026e4e141ac829f001a05143ba8d0882831a4c100829681d303a484e86930646050412a82b50d9a19d4367871f0542365a074c2b50cea03a40f2931b0543106493f41e583ca037c349832304ab2fdc62686cd0d9e1b0c365815502a61e0c8168c3883cb002416482c724921b3c361869306462fdc1bf8c4d2282054c61c41418d9a1b3c36186930d2a1b2c09b814081d31a4c3018a0d1e69035633a86930baa49fc506400984aa035407486cb0d9e4254349831f056a19d433986770546451c87281e508c20d54862927f1bce00240a6425581aa3f7415a86930d9a19d436786c30d96095452190a308c103a684a8693063e080463188a1055647bc1a68c9881ab19cc33c869301aa0a8c150858481ab0ad4349809d228e439480b825101aa166c349869507c20f64193892912f631346508c9d08e21ecc0a983d5193630e43d181490e221f4c074895886ab1a4c06ac603141a0c9c653401b8d9a1a54365810506aa035400d84b286ab19d4339800d10590ad634985fb05690d4e36d8cc485f71a4c70f42b58d26177415a86930c760ea466342e997ee054c62642b585a618ec663862f05a618ec6638a730c5a2f720b2cacb18410506493878282770ad428682b50a1204ec379870106a60502044c54f011105060b2813b02820db4572861b06820b6c2a7815f02b60cec09e823f07f505960a0836d056a0d4c5378ae502ca099c56841658a9e04ec7f487a682830504174813b08820d3c56881cd06ea0592174c14102760db415a8de90baa05944158ae305d21e3c17d8a6e828304ec0b2836d02820ad4349882b069e26941aa86e71db90d562f38ad105b6) (q (ReplayFast.packedGroup 6 0x324c5fa8c7518263234015916307e232547f6813b0802323a024c007007e077c101805d04020944842802900161a4c024823d046231fc6088c791902458c3018fed080231ea024c00b007e421400381df040601741008251006200a43498c0117e22f945fd802b00c1001e365803f210a1b3400581df040601742358059007208041288031005200243498873009201a40038c0117ca2fec32a80618c9a458c6028c071fda16c45fe40078d961b34235859b0d2a1a240038c7f183232bc616828d096a0f8403b81e101ce1c2c0bd8773275a0b12003c59b0caa19340038cb118f232cc30485b11959001e2cd80070e0a1c1c3d087110436458c60d8c1d0b62305a024c00919262fd46098c8d0226001a01fc03100520024020803f01aa325201fc009008231840148c7503ae2fd401f800b248a324c34980470062166c30183e122ba1c1481b821323a216c49028c8e80831a4c01480470062166c00580090d9e1b2c024806118022fc432a864d239a3014603875d0c0601042d887ab07c20a1c04acbfd1762086c4c2406180621a4c01480470092166c00580090d9e1b2c922806118fe19543268c811906180c02085b107c20a1c63d915d0e0a1e84853821b18fa25d463c406180621a4c0148047009200fc2cd800b239a1d5481b87110e0a288c1f08f91013e180c66080a1000e247c65840498b3600a40058bef18be31ac30486550c9a31a463785b118e1011e023804917de08c462f4049846e0362023c00917ea31841168c74808300c42cd86930c060f8402085d50052002c0048e63008e2fd46308c75248a06848ae8acb0d3a1c143c39037257d011e2ea859b0c9a011c5f78c5f18e218242d88c68808f03e43498acb1f2a386c1478473036a04645f8803f04190106014800b0012300463f8c9318d64914118816d239900c600586930bba17ec6608009192a193431d8cc68053002c00486cf0d261b2c10480290bf617749198c05192a3304018804118de09fc11b8acb13f627e4326857c8083002436786cb03ba0422018c2510402002464a8c6f04a6321a014c029012a002c0208095008e027c018802900160184024409f80161a4c1f0860324b90186100859b00c216cc6608cb718de08dc54240618d2602741b082010b3601843268c71046e00fc9028cb880c3330c65a8c6b052208dc01f80e50e0a1c2c3d08773176203ac65d89751831012634980470062080401480950b36002c04f85b30c0601241f080611969027e92e841b02750126024859b0cea19cc34985c90c060f843268cb9196631c410d90c701c9011e0148095001616e42e28cc10c9a331a018c029012a002c0188041980a16cc603864d180100c60148095001600c465a8cb70b66193465c4031805202542cd800b00121b3c36580410b66330492e813b0836047c1438c6f12ea00fc07280311979010612880290b36002c33a86730d26172430183e1008e018404f8cb30082086c3d187ab0e221c348b180e5183a40ec638409f8c9a00a2030c009248a1a4c6618caf0522083c650832305fa0c0465481b1187d011e00486cf0d96047c1438975008e31ac65d803f1a920392023c64d18e232fc01f80e50063431c8534029812a166c00580090d9e1b2c64a8c9317ea16e42d980f3191e325c1f580e9013e304c018827f148632240148301191630dc14e81b1041e21140778c8c80630024005859b012a2fd464a85b9191e16cc64b8c93013e304c0748c611e6e1a4c5658da1191210dc0788031191a25d464890a719f21e8c6429045008d00c603080f300121a4c10d904f06460bf41808633191630dc0d8803081e300245fa803f0016324c64783eb027603cc2cd840d191a0e2410d87a30f561e6c38683b703ea01da04fc009192a324c07980e918c200fc1f586cf0d261b2c04b82871596368421b809f04ba518a04fc09f04de1c4a074c0090d26047c81d8201191a304c128877e812b002404a8bf50016324c1fa813b0baa166c3248c970b8a323c20d83f50012047c63080e90d6d03be4ba8c9081d311c491740958baa166c00580950c96195466185c5196a0fb409d841b023e08f400492450d9e1a4c3658c6b007e45f465d897518320a1c12c8ee11595025600586551801002e0058693141a0ff404a80e9055e4182074c3fd0016175404dc6750ce61a4c2e485dc812b002c2ea86750ce603ba005c00b0012025404d83e107fa101c20980491962301464a8c6f196e039438287a1255a449c2cd847d08fe33148928cc681cb08dc19040bd86c20272050cc6f0012325436786930d960a1c60d8acb152610dc73a409b82761a4c04d8603014203a405e8c5a81371a4c3018c04812b02546028413241d025604d859b001219d4339811502620f841fe84070826173c65b8cb1192a0e2411b80f122ba1c1438587a10ee60f445d8847d197a331404a80e518b504c69078ca700121b3c36186932115045600586931b3a31ba07fc62d178902f627b81531881026e04d86930c7617ec6558353198d026e90b8c05001631bc655809b0092316c27880bc81cb002464a8cab06c60a3c33c86cf254e03ac6438c1b054e03fc0988336817b069c0048c95051e08dc0788cb701d201dc0a3870b08fe11dc3b98cc7197a4a9c94c8c86809304545fd804917dd026e34980a1081217e2005c2550015) (ReplayFast.packedGroup 6 0xe4023800b005e01060ae861b0b8500e6014850d178e294c01c8613179900e6160925480530104014803908bd01060148a730052002c1a380410dd20b4c4748bcc8083002c00b8bc714a600a434c92530be220bc41386ff1f1e00a434c800b179a184c3da8ed9110251fc5cf82b306961264049400f86a2005c1408ceb06860b6c4af93bb06ee003c0b3850504c500f61a193768057127409d400d875e04ea005c00d0276141c0058041009e00aa005c00b00561a644d581c700790106539802a801700ac0058ad7137e049c5b285eb144100ae020802a80b3145c09d402b80161cdc4ee8b69161a049c3bc8b3f179e00ac30d81c7073206dc102402b979e2c344ee800d02762ad4283889717710036015800c807b396c503400d807a010400582a9001a2b5c58681c70d321ad4414883120ea1d0c3998a6102ae06ac086831702c1003601e82a90082002c0068b691772071c091872f12ed01463098214801b00f400591bb105220bc41987951b4200342f4858f0c7e088c55281c70c4e0d041b58bb703520acc47a400d807a0844006404fa6e22ed2006c00d03fe1ac45da402b8a0a00aa020c50d005500fe0288ad6805700ac020803f14a20d3c0058b63178e23cc575403f807e0104005804f0ef20146510882b16c9013e0058ad7140e07341ba8b08808300fc015800b158e2c7459c8041142501261a08c0f06720b540ad838705c9010653e878d00362cea01fc00b137e00ac4dc89ab13160d3457589da805700ac01ec98b135620ac4ed402b801600f401f869100562a2c020834b16ce1a4400586130c5a211c33485db0076088a020c2db0016303c5b3823f16ca184c5d7402b807a0b6c0058041155e2f1c0158c0f179208fc249880d032e1c64528402b80822f1c01f834b1792186c4a586910c5a00ac1cc870307f2212c0e581c305721b8c23c80c4808300fc01e8041008f2ac441589f48083073434882db0082186c05683990e960d2c18392c080831a445e68d9f0f1a29f4529403f80162b5c1a781cd00722c3409e8613007e1fcc3c69097140d00fe347850915f500f6005803d069e2b5c076868d161100f601e861f0d221fcc3c6800b007e065c40b403f80162d9201ec00b105609945104039890220a43458b071b3e2f32018c007071900ae6cf8bc8803707dc06d400b8056006c00581ff05b60d449dd833f26e61ab48e98319292e00ec0b894628057099c005401b8036002c5e98b0d0c2618b415b401b94b22ad439b800b1f960ca43b1400b8036002c014cbcf07722c3200dca7316763c8c58489db024e01ba006c9b927662cba005c50d0a1e04ec284800b069e276459c813505ae35141d78bc680171424287813b001a143c09d801b001626e44e882d729660ebc4ed401b9316143c09d8753054a1fb40918b2e801b26ac57d8781140d002e154873b0e5e1ddc0919257165d00260c780a4800f1a4c00386030056001e0068007082a002c004800b000e100c04d400d801a002c00380710d9a1b3c36186930d2a1b2c02584f727b6102c6638cb700a22264617819f12710036006800b000e1a4c00d803127b600e42ee800b001300240144039820615cc8a5403183ca001a00dc4f1001b001c54880070d2600340a086cd0d861a4c34a801b136100a66638c950c9a330200dc00b000e1a4c2018cb727b61772006c3cd1999002e00386cb0d9e002c100804f0406077c73c400b8036002c00380090d9a1b3c34986cb082a103c20c902f050e11ac17d8acb16c2003200dc00b000e002436686cf0d261a54365840500960764143896b00620592005c0290a9a002c3158e1b0d26006a014c0290d2a001c36686cf0e5500a60038029082a00c4014800700121b3436786c30d96106401c8c25185a195461740398d261a5449340318d2a04da014c029000e1b343618a910af100ae20c800680531a4c099400b800e1a540058ca1005204ec01583ef07d2326c8688c9c805748e4014c007005210646534029801232240f4800b800e105434986030d26334a003c0290016002434980310b36001c015803f17ea321463a92450eb640dc382803907c23e443018c948073002434a915d00ee318401c803d20d204e4612403f8d2600ac00380310b3600a400580090d9e1b2c020820120d20944477801f03aa00fc922804918fe0a348dc8757206e1dc438282c506c2011c1f08f910c063302024c009248a1b2c367820111de075400f825120d2166c36686c30d2a1954024805906c2018403b803d0272308c61781bb0c1216c461540618e0a1c2c81b877323720b141458c7280b3012434986cb00121b3c10088ef03aa007c834859b008e1c1481b91b9064e0002024c69307c2180c6a940478d2a01dc01e813912b100fe00386cb00121b3c020820111de07541418693005600c42cd8029001630045f886550c9a46e46028c070eba180c2d887ab07c20252015c007006200a400580090d9e1a4c365804704020a0c01f804918022fc45fb8bf30056301430183e10b361a4c19182ed23d21d743d5864d180e16c404a40498d2a08c438d8c2302aa312201fc007001200a4018800b0d26324c6428c75191200ac64a8603007e1034646403f8b36002434983d9191e086c3d4902706460bb48f440078052002c0048693007e08040ef908504a2080c02e80070092))))) (q (q (q (ReplayFast.packedGroup 6 0x2b2a0ffc0411dfd07d60208aac83df01040f741e9808221920f2c0410c49078602083a883bf0104a1b41dd80822dc20ecc041173507560208b2c83a7010455141cb80822be20e1c04116b106ee0208ba8836f01044c941b58082273a0d9c041133d06c60208ace835b010458241ab80822cda0d4c04114bd069e0208aba834301045a24197808227120bdc041148905c60208a7a82db01044fe4169808226d20b2c041141d05860208a1a82bb01044dd41518082293a0a3c041128d050e0208f9a8283010409e8141105602220a0c04114d1029602080a50111038e7cf80e2821b01046f54105808218b456040fb82d2002a068c2db00dd03265218225044e419a020c2d328c6446c53c804114e62efc9b8813c808300ec28380408143032400540278a8e009c31383410cfa092c05e90b90142041407d40bd8776050a04fc52f001502661d5813a81272d2c8ea8b2c8117142c2868545068e365c0458099027600c43748323013e33ac3c48be7012628343018da1111e227c0448a450e4e343204fc08b04ee043204cc545003209dc04f408b805e143401883470a8a36841e0819b1b2e283430181ef1b5605c48b34089811205440b08bd713ce022c5ba8deb034e2c5a044c08b16ea002c58b808913ce02645eb8575034e2f04a1b803b169208a437a4099962e02244f38127001611940458b751bd60264018883929162eb43eb8b49277600ec5f0815b29022f0204ccabf162e02244f3812709462992044cb1701162dd40448099032e50dc5a4918d02f5022600b8bd7162e002c0178089178204ac739852081172c5c1b0809d011602f44f383610282333c72e80d1169200ec5e0812d1bd606820a0c08b001602f44f38141028e2eb205ec36102ba02f40b28cf102d9069e093948b284e2d24a17942882c314145e08deb02a2279c4b38b168117022c0b041a18d220e64a13834b0302061c0ad825b25862afa0b0c1a1069a2d241a5815106c239744f38b1702c22f046f586f1067a056c9618aca82c32f5c0d0834d169211940a8836113ce00ec0b08abe834305445eb89e708ca37ac9d7415182a22dd426a815c82a306840a88abf06c214fc0cb8b49162e05ac7118a65012e1dea0d0c01702a30684057809917ae35040a841a1805e0d1c6cd40998a8a00c47cd86e9018a02645f0862d06c2065c69c8b49162e0b5c1a582f50d42220442786ff1dc61ba44b882b3125e0dc413a8fdb0cb229941178ef6832f2dd40b8800f16e905c6374854504d603120aec15d002e00bc0b88aa11bd60e620b8c1cf17ad05760ae802f002d05761a5834d16920b6c196815b085a002c5eb815d178237ac0af416582e21354005802f1782189c0578b7502c6059c0ad89711bd62c5c0b2846f10121f5c5a4834b23160c4420e8249024905b65d68f9b16ea05b45a482d1162d05b626a800b05b60cb41a5816c82e32eb426a846517c205c40bdc505178105c60ad8869001505b66c78be082cb1a4441c416181da2dd20aec5670a9a46b4667415181120216042800a81132f042ba808913cd05061b0862717c237ac31682d1169214145e0812d067a19140f8823f0281051e5328465086e051c3c690650a360d041a5834d16920b6c961833517c239cc7cd815b047e198a0a3c4371f361fca045ca6506c202740a3834b069a022c5a44147828e4192045c2db14ca0b0426a89e706820cd411f8be11bd618b404587630d5605443c688ea82a3408c80788cd178215ec685414797c21e2c7c7878d20461fa440c40ab815e0d043138043050e02ac8348d9482870efc6a3414186824ff45ab403d8a9602bc01e803106820cd43cc8242827f3d347a4851f1d1d04ce79e8efb04b2378a098cd110a3e35b208fc6d11d11001e00382608237001c3ce4119800e22fa08ac00707fd044e0038558821b001c6974109800e224a081c007061903e6003845081e7001c3b040f1800e1c72077c00706dd03ae003849681d3001c2e340e7800e2a02072c0071c89036e003864281b3001c9d140d5800e3e92062c007235102860038576813f001c7ea409b800e4ad204ac0072459024e003827880ef001c36b406f800e1a1a034c365228d019e003868105b9014e02981910e71011e29e800a8083117c0a18da100ce29cc0238041027646ec03488290eee3bf2034c4b9001629cc8dd88290e861a640348547098a17bc2508fe7035a1534298815b09e62792034ca7300de0b4c034406f94e62d044ef900d023501a625081ad0529019e02386af005e1462023cda100631ba4018404194e6282c3578603027617d4357832300ce0df201cc6a70d7d00a67ac82351ab9002e014850d008e00e4005813b0082281c57d834f027a01d4250848a8017002c5848b3b179a1ca45da403f8c8e04ea005c02904ce002c01f405986921c8201cc50f0051002e00580391611002e01c8a070c36179c0378a8910261fe402c800b027a005c0c78fef005e01a45784059800e00e4014806f00161b944498af1027a15fc480805880df00e451e406987622bea02dc24d26f1013e30d805a8037179c00d82c1250d011e2848028807300e402781cf008e205c7f4878c80c3177c09d404f8072013c0308029008e07e428b813b0bda0572030c5130051013e02381f90016364459c834305b6294412f801b047e1e345af8334808f) (ReplayFast.packedGroup 6 0x22430a803706961a3407e821a806f00242828037181e08fc11b8088806f00d40b580090116022416d824d006e12f4111804f035500de044803717a2050201bc24d006a0ccc16d82d502d6056c044868d1fea05042bf82e510c607c433e879f03a900d6004854501120d0c01a8339066e08fc12682d5028204342bf8b55100e3fd49c183c2806b002401a803d011607043c28343006e1a147eb89190496019a01bc009007a02240a0857f021a00dc053824d047e238c5aa403d8a8a0d0c23d40378012022c01a810d038236cc2a6834b0f0a02241a18037007a24641af867f0d060ab41268a6304120784084403d82820b6c08c8fd703c208fc42a40358012141467880350012022c3c28545068611ec0cd83c30242010401e938515bd00f604b8143007a022416d8fd7028208fc2bf8b55100e202c3e787bf09b6112c0ec40418082002201ac03d0012022c3c285450686037c1ae81bd169a33c423d803506d200dc09783251aea04fc020c50b03dd00d61a180090a8a11ec678803d01161e1401a80330a0a044c28581ef0782102c2fc82830b3100f600483430a8a066c004808b0f0a15141a180a90146010413c803d04ea038a01ec0090a8a022c3c280a90082028c01e404181f6002c1358036807b00240458085028609e446b803c80130024042800904ca05ac0dc800904ca05ac1a186eb018a010419c833704e21a14171819d04fe002c4008021005e04e2020c08903d20024132816b068600f4138819a807b0d2c0a0826502d60d0c19d86850cfe1a0c16d827f001610749cf8101218a4efc15685d3041100260048cf1001202240a0862d007a23440dd403d828218b4044857f0d1a0d0c2a791d5005e076425e803d047e207c42a81af03a900f62a7833906760d2c16a82db0dc21a840204009801206a404485e7007a063c0a0403d82b600240f58089005e06ec09a8213028100260ad803d037e03e4375815b007a06fc2a580af0c4e0d0c004824b20ce03bc021400986c202240ad803d028206fc2a78091017a0024a4985e702c102f604481410afe04342a7884b109e21443fc87d90dfe1fc48e19213083a1df40a283a7017a12647f7921101fe06ac7e0865b0bce207c07a875e837f05042a7804123aa524c42587d9005e484c0ec403d811200f40df868d285906fe01e815b037e050201ec02f05b6059c0ad809101120d0c0f180f90dd605041a8803d046a00220f1c2db0a9e076490987dd0fbe200c42881410c5a124c74686e2837f107c8e19481005e04d20dcc1bf0b4600b6130802d0015042634882f082030d0c19d8339038225e2016c26d04de00b207ec1c3058205ea075c2c51eb502d60b582650501009e283854b0c4e48f40138349016a1cf410140b581b61b9c283854b0c4e48f401380af06920b84125804303c6419c0dc8fdd162a47bc85c93f109c2254200cc0b505e6006205ac0fd04c603ac308800f277605ac0db81b31fd605a200cc00f0dd20c8c0448201040a385c81682f5021205ac00c8079020202d217ac505026d03f607e814085e71ba439640fd81fa257c11f826301d618440078089040a04142858a0c820b15fc3fb8105095628f207ec173001e0c8c10082051c2e04dc28380fc85d3339c1508e2e82ef20ac044404d82ee06da007c505001e1434493400f8242022c6dc850d001e0d1c2a286e90646013216ec0751a5903f610286030402283477a404d870a01dc07e827700990b4e6c28dc11a2d0b3e6ea8f3104b23bc2164c23516050b1e736814f1d710b167af851f1d250ade11a89c0844f1a342f141eb811207dc1268204839705c40ff8226830f0a7c7b040d18d5a03420b2c24d02d204340b280870d821d2c0c38505124d05962a1810d103a1b043e7874b0a0a05a40d6892709b249440c084bb02b6002a05bc24d02ca021c0e582b513c21ba40b88169021a20743e782b7089a0b1405b850503d50b162bc8541035a142c04c42b78dd2126401585790a22098c0d6892724a1059612682b513c21ba40b8810d0a8615e424c88230dfe05940868a3d0cb50ad6126817102d204343608795038e205a154c261013d04ee1fb813a854f0f8c09d42a587d204ea150c3e702750a7e1f5813a853b0fc409d429987ea04ea14bc3ed027501d603a813a852b0fbc09d429187ca04ea147c3f302750a36250813a851717cc09d42858a361592141c51b0861002e298800a850314cc005427f8a6a002a13dc537001509e62ae800a84eb157c005426f8ac2002a136c563001505ae0b5800a84d7133c00542658a7e002a131c53900150986264800a804f141c013425f8c2651fa12ec61b151102d604580b484b708ac8e640a78686029a12ac61b1c49044e55c811284a71a94314424d947a02240a08465021a09340e589430605093651e80890282043423288231286189c37c841d160628d45ca85d68363524c0d84165857a0592124c49f0395090e5838088847b23347468880846f0fec0a042358bca04ea119c3ad027508c635e8eb484530ef409d422782e2522c2d74225893604ea10dcfa90385084e25e8456814f0b8c7b54093814e0e640e140418082024a07fc04101fd022602080888423010413d420f80820a12043c041010d083602082ce811b01040464177808205da053c041014d07ae02081ea841301043b142058082)) (q (ReplayFast.packedGroup 6 0x612059c007014e0d1c28786e7016640bc43b84051b2e2a441c2811f0d7a04cc4f540b3800e029c1a3850f0a1a1b9c05980b7018a034635e83851ba2036c2cf40c5800e00bc9c2850f018a2aac6d540c5805e28140068a0a816f001c3e58b970d7a1ffa059cba1000e1af444f40a7800e14341a780a701661af401781370a1e02dc05f889f018a037c0e480d101c70a2c1b340df8516260a068ccdf051e1862062c0070a1e1434257845b08b2027205bc00706361af4286834f0a1e40bc43b8405152201fc040801f019a088405b81c9132a260c05ec28b026502de01781370cae0d9c70640b3800e00bc09b86a50dce1afc5d08241000e0b1c21d40a7800e00bc09b86a50dce029c35f80070dce2e8426f85a6815301d41458d82814f001c1a2802f026e143c37380a7017e40bc43b8405018e0e0413e8627027a0cc454f89a9135e269c2cb8982814f001c35e850f1522227c052c2350516282a051c075051633ca04ed3c1000d025e2878006812b3bec698828f1df1024e14782911aed016e7bc82a11b05010e02d8093012a025c14780431a29025e7b6851f1d2d025614c82950261024e0498299052a35c2049cd81051e3dc202dc2d30b320a7402d4091809a3574029c04d00a63d62047c34305b61a3c047882310723ff44018f8f0cda19a411e8bd4811f184c5ea408da12e2972002c12b02460012044c007010f143c1454085844607344c4405385323d52014c00100521ee45e5804c803305bc111400b8c6a0af444a4009869e263441589de800f00bc005824d00121a44086882310061fcc4258007067e050400c8052805b011c016407d8ad6135c97a407b801a01ea003c007001501ee11a8e2480e703ac687829f1eae3a4428f8f5280ab16742d08d6700020abc320404d809a0a5c1528d60809b061c6b2403d854e0a746ae403785d238b2003c02f000e05040868341049a00dc01e400784860d0416d8089028215fc086868d000e212c02681970446208c401823d0cd2176c126404d90260224003804d011a09740db4053924e3ff2026c10d10960504044868d1046200c3fe857f049a183412682db068208f433485db02a100f611181ab0c260b4201bc0070d1e20e43e487f31096093401e812d1ffa00640a040359c8e045c0a6400b8012027401b861f006a002c017895f0282249c11f862d0c8900f60ae82d1032d00d601b80350016187c7f181f9011100de0b68177001500d6005802f03ea083430f80b30099006633682d50cd208f2005c00b02d21cfc0178aa1006a006401b854d016d00de0868aa110723e3c0d6803702bd002e01a8169021a00bc550883f10721d247c7800b001e05940c0854d006f056c9dd81b10281002e0178aa102d2043441f87f10e920d3c01b826100a6153449394291ad6056c01e80470015014e017810d154249b201bc34f021a00bc5508add107d00d60178aa1056a2782017c5090a0e28342848035049a00dc0f88089005e0214318402f80a600d40178037106e0bba029c50900e6022201bc5050a1200d4017824d00a6022428380370c360a34107948b034100d62848507006e180c01a4053806e014c284809500fa151c282805480e70e9c0434055864a0224375807301e63a940ef809080a7025403e80530c4e1414047405380fa02547cb80550a0e00dc03d850505de226425b902d011e14242a3850701e6024c665805306e62474426409386f2180c426408f8a1200dc0ef80890122023a03dc50500aa01f422e83a70a120254283803700f62c54665809680f7141c02a8095096e01ec03e845d074e14242a38037090e122404b8341050e0c8c30180ef01263d8c36d8f64812f02240ef80911f990256284800881273ac46ac82f702aa40b4715407d80fa0152048c68d107e072c3f881f9069e35ac0b4408796060502042c5090285015648e805480cf08cc7b940558a1200dc02a405b9d3e3dfc28f8f7c809f33bc72682971c85010e6be851f1b0100ee146802b174900de284803b013a00dc26186ad012a257a01bc0370a8e00ec0f2854908ca02242a0804f02b620fc021874900b601cc0c18181024e021a02dc6c712be1bbc0c4824e8087152401d85470085013e01b8547007607942a48089009e010e0b480430365013e01d8205009d010e0da81f90085013e01b8547007607942a480890a821b54027817103a6010e0218226809f079423282db066e4eec19d834b047e081c04940378a1200da020c73102ad00de28280410242141c01d81df001202240a0803712be08fc1028a0d020900de0a0803b03be1194044807304d20b24397878d02b20a746898037034d010628480408087141c11940418a0a00ec0ef80890986141c2748235074e01040d3828d001205c40d981ff1ad647843f74041898613a41d385070a0a022411a8041069e0a3406880090af605a49788bab1ad50106261876b011100f6124834e806f205c0ee403586460842004c0a5000f050401a8009011600dc198816b02c6056c04480071bf60d7c8f7905b055a4a1414185050afe1854128862d007a07540e1805b02f500f6316841f048e479c79c8f271e3a155c2aa8223028e0b0c5534007806a00dc197800901160cc40b581630f0a0d6c356803d0a8a022c31380af250a001c0928fdd0a0100f601b834b006a05ac6c780090116) (q (ReplayFast.packedGroup 6 0x4a4706406d801e02fc2b38523205e3834743817900da0f3a070c04122a602fa023c00f0446073c502837515fd01060078007024203b40208fcf044628140e780f30e690106003800f013a02c4176813702e6048407680470d7a010439a81cf1402143c94980a8808303840e791b71d0e1fbc5ff804081c3003c00380f31401011e09b826501da062c0c881110eea2f643e98007013a1aec03b8611008e003c0e78a0101f603846988d6f0b1a2b6a07dc00701e7143c03a40ef81de3c8411d82391a86418c34b40ef845e08b41158d8320c63cf2076c0b3069d038600380e1013903ae21d8e4c81c31af46c140b98a2e001a058c00f063a0272053c033135102864aa80ba813b3ae404b809d1ac205545cb8e33002203ea04ec0070a1e001c8178dd51d724a4c7c98405010221dc7198f4b1de2033479882c701623e1c27b84f50e260bb43538f551ebe13bc8278757071211f41eb8cdb0b360454000408b80ea02246b2407b800e08a42ea86bd04621bf41508eb280cf04d40068135069e087c92640499f264a4c050404798aa344a01dc00700ea028c35e8ce6806700cc01d804716662bfc024834b05b6019c6078bbf047e184c316929b0c89019e57f8aa92536128a024c00f044641943c6878b1f1e2efc6cf865f1101011e0078223058227dc5df403b949600ce01980b3026900ce0078223039a1a3457b88c1015a186c1ba80ed1fea1f243ca874b07320dac1a582b3216a28140078223009200c611f84931499003e0038047006200ec017850f0066003c6af8345014e189c09b929b011500ce00380310a1e00cc0fb800f800e00c4145803b005e02cc09a828d001e1af403a80671df62a4469a4067800e00c4145803b005e02cc09a828d001e0c6c35e871b20d2101405484b71c91011e0038031007600bc0598135001e1af40198047173207dc2f3850f051a12bc05484051df5011e003850f000e00c402385e7007600bc0598135093e003c35e84af0782019a023c007007600bc0598135093e1874018800f06361af40198b330a1e169407084af1552274c02c80a88063001c2878007007600bc05981351496186c01986e7051a01ec07c8030807700cc0958007001e0c6c05c861f0c3600ec541861100661654a278047013900ee0038611271e00cc309861b01d6165402380b3000e186c439850f007503ae003800f06362d1a05cc2150065022e003800f0d7a031c051407b800e003c35e802f095e0f0414984b5046a3dca01dc4af0076001c00786bd051602a49498e4c801f001c00786e704a5003e0038811011600cc01780b901d6186c007828d00f600c60708988801f001c05c800f01d6186c93d85d51022022c019802f026e03bc00689671c5a4c7c4c0898d00620f02077c007005e143409a40eb800e02e4075850d14b503ae04580b9131e00bc5258033025a022c017817c81bf184c5df40b9811600cc07581f701be001c01980eb03ee2044045802f01e603bc6af813702fe02e2077c007006607dc1338811011600bc07782ab168200c41e08b29026e026471640ef800e00cc0fb88110dce0b5c2ca924d013202cc57a80ef174903ce003826701e61fb43bb87cd006600bc92b82e726da2cca079c00710220a3419f927b0baa1b9c2b583850566001c01986910a9e47ac30893c1008e4422077c04701e503ae00380eb1022022c01781371c2e101405c40eb811600cc41580df805e4a6a007c00f011600cc0178d18818b3bbc77682a11a5902e603a8ce6816f127c5bb408b800e0d1c373838501de025c0458273017212bc003808b068e1b9c1c280ef04e602dc05cc347005e36fa05bc007068e1b9c1c280ef0116025c7dc80b70526358475c81531cda00bc1e080fa816f001c1a386e7070a03bc0458273012e3ee40178bd90782099403a803f09e213dc78d8ba11a1e059c900408b812e03bc01783c1000e031404586e7012e00bc70185d5068e0e1407580ef095e0dfc151817306c200fc27884f701fa4e1406f8841227602e414980b68173000403284af0df619c416c80750536347405c8db481d7031404b817e818b001c373834706fe0e141519015000e025c07783470dce0e145138007005e0f0401f80330a1a13c406284b500ea03ac02f8ab681fb12bc5d080fb89ee00fa077c0070dce02cc07c40eb87823bb46968075096903161008eed1d663d2c7a08f4c8183071428e40b38a1a001a053c0070dce036a03dc61b00f500ce003850d0a1e0d3c146803280df339c14f8e2e806700cc50580070a1e00bc0198a05001a02cc12a4033800e02cc05384f509ee1434287802f00ea03046f48f8722ce35e46c18d851a2e12bc25b847d086e05340198db11ae60e24037859b07ae1e8c3d88e9b1afe120c90f406f800e029c0608de90a1a143c03a80b31f0e360c25b814d0d4a13bc08b8ff300dd030600380a70d7a143c03a850d069e13d406080c51ac1034609d91db0f59031609e81fb0c5a359a060c0070a1e00bc817929310ee1014548817f26720b3c0628998814f029c059c0070a1e0292053c007014e0d1c287850d0dce031405b80d1000e029c06280b7068e143c05980750a1a1a943738de924f2227c06f8acd01d6223c1b888c30182361c36d82191b0903ae017871a81bf00bca4f40c5800e0d1c287902f10ee10146cb86d1023e) (ReplayFast.packedGroup 6 0xbc75a802d1e8e12d404b828f1eb2015c038802f02aa0ba407c8136805b3ad404b872702aa38ba015c15500be087a010c4b10055007e146862f013a1d943208ebe802b007c024802f01fe02cc04b84f709ea13bc8b38021007a027401f8011223a36c443683c1029a03740658115013600b400387db00e6041400a8194807b01240108057003e13bc27b8097016603fc01784b70eca12bc089814d013636c4834807b0fb60314082803581b604c2010c01f09ee025c05980490042032c25b803c8043007c07f805d0d9200d436380b322ce025c017902d03320082024c11f003d00d60de8034808b043c6cc403d809a027401e805300b501063f694850ca646da015c12f1c0900a60878e048043008404c929b046a3d0a013c4af28da0272010c1371c6e04e4702401f812e02cc020834f003e285416b806714b5007e05980410042009c81788770102101403f9293019a007c2da8221043e4d3a013c0270052008401580a900020bac85c400181520d24128809d00ea01240458ba11a0234743928063034a03dc01f8d5b0b7216c400082d908ea0a6c061870f22c6011466a402b804e027405980410042020c05580751aa200ac0494067805e019a041c20115ea0b72013c0b30082008425781131522152c03c8627015e009c3b6407984022bd403c40418166010404b808305820a3404e8113152201d46a840b58c4e1dba021c4af0085020e0598097051a0274041804100422a440e78d1d016a2a445d0884d051e1c9c7344085a05e021405d4041808200bc0764041812e134c02040498d8e1b2402b8d970115010601080b3051a027454884af0082015c045884d046a03ca020cba101b61c6c08480788053025c01080b3005212bc04e804901920002014c0b3004200a402080b580ae03e2020c041082e2132014c041004202cc07c80c900ae239c01487b91e56045c1ef40498056020c146820b174d010602084190bf901068178021008202ec0864041812e4a4a010c02f0169007607e804b2526020480f807f1522012406580cf003a008404e8dff178601042808462816b025c05a40239c6e008c70240ef826e0d9c0828e04816b02cc05a40eb801a186c25240b5816a087c146809d1522041a05ac1371c0a043c00c800d1c5a407c083409983ce0d3409d812901d902567a78f47052e356a049ca3f058203aa041c293095e027203bc099044a04d202dcf4701063572021c28d0139010614689c8800f1754099829f000d000e04b80030a4a025c04e808700064a4c020805b0281010604e80e1012e021c0208003252613b427b80770e360254077804280ef0be40744043812e000c09b80b3027e010c07c84b48087000c04b92931ade39dc0a98ec48083000c04b8093005e07b404e8003012e04fc0499293010e13c40178fb3026e0d0c05a8043031a01dc308804081270274949808700b61c9c0a0405b8126016a0a0cd6f1ee60a5c7b4413f809e0272042c6c70d921dd2007c00f010900a600780288033003c00c400b801e002a09dc00f079d04e600782b6800f08c400341338dfa001a013c027000d00d60078034807300e40034131801e27ba034c00f00d104be00789c2825b10bc0034127801e27ca092c00f0a45047e7c380068233003c5b54117801e3f7208ac00f2129044e0078bca8223003c7e3410f801e2702086ce03000d042e66b80068213003c4504105801e2252080c6a7000d03fe352800681fb145400340f5801e2dca079c00f144903b6007822281d7003c5a940e7801e2b4a071c00f1401037e0078ada817f17dc00340a9801e0b32043c6bd000d017635f800680b3003c53640578d72001a027c6bb000d01060208215010d01160c9827700ed008e0078b6c8007025c00380eb0046000c71480451c7a0a3c43b8cee808b008c0018e2910fa13dc05f40238baa390c0278291203e38f2001c0e3001e000c70c80451c7a01741c98023013a44042dd84ed01ce0c72022c28f080a33ba001c007001e08e40018e3d051e33bc706850d112a01644f740038472038c88080df0b8a015c710800303ae011405440e38c96393a06fc393005e0f1a054c06104b5011602282590eaa1d4411a81fc810f021c06f861b010f038c043813501e6292c003809d0d7a145c054805901d903ce07180bc81db003c5258075044608046af8aa91a620aec43b8ee681c7021c09a8065000e038c28b823481c7003c111801b0d2248dc12f8a4c81c3003c18e40bd8066274a058c0331311021e007806504461a440e791b71a261fd43ca909700db184c526406581da011c003800f01da027402086bd0a1e019450080a9205e101443b80f31346016405e8a6c80cb03b405880650082073c8db87ed0fb201b416d832d02b60382036c007013a1af470680e31d9d019602080ed013a01b417f9167001e027417f84430c7a0ac415682891bf606f447e91ef00ca13d4003826104f60e6c90f40658ace153c1428e9d1d9a392c79d8f1f1e523e040d180f502ea43b4085806503b60e0c81e8639021d01b6007834b008203b4036808701fa2e1c11140fd800e003c19880bf01fa073c287804b080a21dc13e8a6d10be053c12b40fd82b615c43f687d901c348ec0b54087801e001c02080ed0ace029c07989a3135a38341b380870f9501b6070834b008201b407640f38392)))) (q (q (ReplayFast.packedGroup 5 0x3ea400b401981c603b40848606802f127c0734015a05e1b44369860a801f0384000400b8162029c41580bc800f0afc16089ea800b04dc1288007000a02a415f800f001600ca007c201133a3852005c61f038e403ca6d4005800e094409b800f016600140f98201015237f40058e14800b02cc09b8007001e09440828097000203b40438e0f000a0a3c084924a801f02cc00740119f263902007c00101c6049404380891c1d001e1b382bd04a202a4856929b0f2e179c0858118800302cc000800f0022001c07e80bf026e03bc01180891291001e000800f000e1754017813701de006c01d80750c36087c68e828d00420062003c001001e022c01780ee8003000400a800f0022001c04b801d0052044c257801f043a0c2401386810b5a00e406980168053005400f8309004e16b42df8090804f046c00a401f802a040408e84f70ba5007604b80070002003c008801502020c4c16f8e6b061e0b645d080d716620074426828f052a192c04e80691aa1007600a810100ae16e4072803f00f6031401a84ae800f0044000801502020b6c44685bd0235000604b8011002a0004257804900ae034c003821d0226005c340801d09da257200ec1fb0001005e2a5801501b224ac05a8016800f0044000804900ae005493284f70595000600a800f002200040488007003a13dc932401d860a03a2003c001001e13b40484001813a0004007802f174213dc27a806f0056001a000c011001e1c9c01f84ed0e4e00fc2d585b900ae027400a810101ca040c00e80db052600043ed401d851a01e2007c011001e007c00e804b252616d200ec01f0096007426f901f15224a4c04e838f004e38b471380770086024a00ec01d0029007e00a80fd017e00760428038801f025c007401b826e0112007c01f11320074022801f09320074038868d046a186c01081351a26186c0768135014e006c0074021801a034200fc09d005e04dc146834f026a087c07580288023004404b8015005a007c6ae80210072359404886c70d920a4425780551ab63474097845d017601ac0cd4027843e12bc013809d025602da00fc01f0043025c2fe401f812e012c017801500721b1c36480a1012e00bc09b802100c238dc04b802f2536087c49c828d003e09140068018802303ec008802d802a13dc276810105b603c2008c071012e00bc01682a1053e027401e81550022025401b8057026e012607c84ae8023025c00a84af08ba113c22c804d09ea052c0a4801100920aa47188e351bfe37da026c071012e1c9c5d04049802202ec07c403d80e2025c017807b095e113c22c87271742381427a821f1d76153c154402d812e) (ReplayFast.packedGroup 4 0x3e4c00a8d971282065419580131ecd00060048003012e00bc0088075051600a400080131c824a4c6b94013805e0302000c02f0682189c06380a30002035409b4011805e003c16d8a05014a00441a58c0f047e04f43168a0b001b00343ac4011805e28140078a0b001a00d4010801325260042009c02f004e14946d54003805e000c00485d90032186c00980ed14e20afc05c94cf069d006606f8a770c3e0afc05c802f01be17641a781112875004e01780090006186c00985e701720d3c00c800700665212009c003017200bc00485d90c360d3c40e8715015a2c1c3fd866b0cce1e543f6884b0b26154408487150982207439881cf290a52840e8839902ae0ae42a9834d002500d60178f670a4a38e2001c0b3005e02a4004834f051a000c10b802b039e001c7578c4b19fe50ea015c05901c60af40154009805e0024076821500a2186c07a402b80ea0a2c0964009805e02cc015813502461e3410a861b00a202340e38009005e003c059808f026900ae0178691039e1c5c0199485212e00ac1598127016228ec03693d3015500ce0e787930fe215c4016c097051900ae2e18123008100960e78025236d00a62928f9319e500060278000804f11540004023810e0002010c2ff00010076076801d2875007e0ad842102d5007674c80ec8037)) (q (ReplayFast.packedGroup 3 0x141a082db066a04f411f862d2536179c04b800c800f02a40154003805e0004059834f0006029c1b3812902760b040168024800700bc059834f000e002404b828d000601942a584ae801300bc4ad85d101c5001e0178349000202cc1a78121000e002441d92f500ca0994130854d013e22b40cf4009816600b41a74007800e197c059834f0a9a153c13282a9005e0d2400080b3001e0d3c0908951033e40bc456802700ca1954327801a800f00bc00080b3069e048400381cf12a203b400b80e700fa0ec406f4007869e15b452087ea800b00bc0028998800702a4000812100ea0a2c001802b000e3552001c02f205e) (q (ReplayFast.packedGroup 2 0x25445cc4007805e03b4525861b11820e643e4834b05b600c46074005805e0004001812b01da087c0e78691003a187c30d8aa88007003c01780b3069e000409080050006073c04b828d00ca12bc10b8951000d000e01780b3069e011c059834f000a000c1a582db003e0cb2002c02f00060d2c00080a706ce) (ReplayFast.packedGroup 1 0x1180b3005e0004001812b01da087c0e7800f0d220484002800b000e0b04415943b0c3a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31124 : (runProg 6 (evenMask 217) (s31124,get4 s31124 0) p31124).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 54] [57] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h56 h63 h64 h76 h80 h84 h90 h93 h107 h108 h114 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31124 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3789,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5075 u84 84) u90 90),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u108 Z1852 108),Z6010,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7070 u80 80),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4103,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1125,Z5215,Z1125,Z1125⟩,⟨(R u7 Z1997 7),Z6442,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),Z7292,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4330,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1375,(R Z5377 u90 90),Z1375,Z1375⟩,⟨(R u107 Z2233 107),(R Z6754 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3337,Z7566,Z3337,Z3337⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4904 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1656 u80 80),Z5670,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u57 Z2515 57),Z6875,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3572,Z7847,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3837,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z964 u84 84),(R Z5119 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1893,Z6114,Z1893,Z1893⟩,⟨(R u62 Z2789 62),Z7102,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z271,(R Z4152 u84 84),Z271,Z271⟩,⟨(R u71 Z1161 71),(R Z5264 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u56 Z2047 56),(R Z6550 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7398 u80 80),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z440,Z4483,Z440,Z440⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5448 u114 114),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6786 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3388,Z7625,Z3388,Z3388⟩⟩,⟨⟨Z705,(R Z4937 u90 90),Z705,Z705⟩,⟨(R u65 Z1703 65),(R Z5728 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2623,Z6896,Z2623,Z2623⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3877,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1044 u29 29),(R (R Z5142 u84 84) u114 114),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1937,Z6226,Z1937,Z1937⟩,⟨(R (R Z2876 u120 120) u127 127),Z7150,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),Z4235,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u56 Z1200 56),(R Z5308 u117 117),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u57 Z2093 57),Z6682,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z7459 u80 80),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u12 Z496 12),Z4570,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5488 u114 114),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u126 Z2386 126),Z6812,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3451,(R Z7734 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z751 71),(R Z4985 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1759 u114 114),(R Z5777 u114 114),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2656,Z6948,Z2656,Z2656⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4055,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1100 u30 30),(R (R Z5178 u84 84) u114 114),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1971,Z6358,Z1971,Z1971⟩,⟨(R u57 Z2935 57),(R Z7217 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4286 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5352 u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2171,Z6734,Z2171,Z2171⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7513,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4659 u117 117),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1606,Z5615,Z1606,Z1606⟩,⟨(R u107 Z2438 107),(R Z6843 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3521,(R Z7761 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z845 65),Z5037,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,(R (R Z5858 u114 114) u117 117),Z1818,Z1818⟩,⟨(R u56 Z2673 56),Z7026,(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3806,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,(R (R Z5081 u84 84) u90 90),Z917,Z917⟩,⟨Z1856,Z6029,Z1856,Z1856⟩,⟨(R Z2740 u61 61),(R Z7074 u80 80),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4124 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,Z5237,Z1129,Z1129⟩,⟨(R u71 Z2013 71),(R Z6494 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2965,Z7309,Z2965,Z2965⟩⟩,⟨⟨Z387,Z4350,Z387,Z387⟩,⟨Z1381,(R (R Z5391 u90 90) u114 114),Z1381,Z1381⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6759,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3353,Z7586,Z3353,Z3353⟩⟩,⟨⟨Z683,(R Z4911 u84 84),Z683,Z683⟩,⟨(R u1 Z1663 1),(R Z5687 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),Z6884,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3859,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,(R Z5125 u84 84),Z969,Z969⟩,⟨Z1902,Z6138,Z1902,Z1902⟩,⟨(R (R (R Z2821 u114 114) u117 117) u120 120),Z7123,(R (R (R Z2821 u114 114) u117 117) u120 120),(R (R (R Z2821 u114 114) u117 117) u120 120)⟩⟩,⟨⟨Z290,(R (R Z4167 u84 84) u114 114),Z290,Z290⟩,⟨(R u71 Z1169 71),(R Z5271 u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2067,Z6582,Z2067,Z2067⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7412 u80 80),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u12 Z453 12),Z4496,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u93 Z1475 93),(R Z5458 u114 114),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2332,Z6794,Z2332,Z2332⟩,⟨Z3427,Z7679,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z714 7),(R Z4942 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1718,Z5736,Z1718,Z1718⟩,⟨Z2640,Z6903,Z2640,Z2640⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1051 93),(R Z5150 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z1948 u46 46),(R Z6298 u80 80),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u56 Z2884 56),Z7158,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u71 Z319 71),Z4246,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1222,(R Z5320 u90 90),Z1222,Z1222⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6713,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3203 126),(R Z7469 u80 80),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4582,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u126 Z1546 126),(R Z5497 u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2393 126),Z6817,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3456,(R Z7742 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u12 Z771 12),Z4995,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1763 u114 114),(R Z5819 u117 117),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2660,Z6976,Z2660,Z2660⟩,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4060 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,(R (R Z5188 u84 84) u117 117),Z1105,Z1105⟩,⟨Z1975,Z6374,Z1975,Z1975⟩,⟨(R u57 Z2941 57),(R Z7249 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4294 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1312 u28 28),(R (R Z5357 u90 90) u114 114),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2187,Z6739,Z2187,Z2187⟩,⟨(R u126 Z3306 126),Z7520,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z632,(R Z4675 u114 114),Z632,Z632⟩,⟨(R (R Z1631 u28 28) u64 64),Z5630,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2463,Z6854,Z2463,Z2463⟩,⟨Z3531,Z7798,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z853 65),(R Z5052 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1824,Z5958,Z1824,Z1824⟩,⟨Z2680,Z7040,Z2680,Z2680⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3826,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z938,(R Z5090 u84 84),Z938,Z938⟩,⟨Z1860,Z6050,Z1860,Z1860⟩,⟨Z2772,(R Z7081 u80 80),Z2772,Z2772⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4130 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5243 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),Z6510,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7355 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4422,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1389,(R (R Z5399 u90 90) u117 117),Z1389,Z1389⟩,⟨(R u108 Z2279 108),Z6771,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3373,(R Z7591 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z695,(R (R Z4917 u84 84) u117 117),Z695,Z695⟩,⟨(R u1 Z1675 1),(R Z5698 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2581,Z6888,Z2581,Z2581⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z976,(R Z5131 u84 84),Z976,Z976⟩,⟨(R Z1921 u117 117),Z6166,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z7131 u28 28),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨Z294,(R Z4172 u84 84),Z294,Z294⟩,⟨(R u71 Z1175 71),(R Z5286 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2078,Z6622,Z2078,Z2078⟩,⟨(R (R Z3092 u44 44) u64 64),(R (R Z7444 u28 28) u80 80),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z484,Z4508,Z484,Z484⟩,⟨(R u93 Z1487 93),Z5466,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2344 u125 125),Z6801,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3434,(R Z7692 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u7 Z722 7),(R Z4947 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1729,(R Z5748 u117 117),Z1729,Z1729⟩,⟨Z2645,Z6920,Z2645,Z2645⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,(R Z5165 u84 84),Z1076,Z1076⟩,⟨Z1953,(R Z6318 u80 80),Z1953,Z1953⟩,⟨(R u56 Z2891 56),(R (R Z7192 u28 28) u80 80),(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4266 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5340 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 Z2128 121),Z6719,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3207 126),(R Z7488 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u12 Z548 12),Z4631,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u93 Z1580 93),Z5596,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u63 Z2409 63),(R Z6829 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3489,(R Z7747 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z778,Z5013,Z778,Z778⟩,⟨Z1788,Z5830,Z1788,Z1788⟩,⟨Z2664,(R Z6994 u28 28),Z2664,Z2664⟩,Z3712⟩⟩,⟨⟨⟨Z141,Z4079,Z141,Z141⟩,⟨Z1112,(R Z5198 u90 90),Z1112,Z1112⟩,⟨(R u7 Z1984 7),Z6398,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7256 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4299 u90 90) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1358,(R Z5365 u90 90),Z1358,Z1358⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6745,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3319,(R Z7526 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z647,(R Z4688 u114 114),Z647,Z647⟩,⟨Z1637,Z5636,Z1637,Z1637⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6860,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3547,Z7809,Z3547,Z3547⟩⟩,⟨⟨Z864,(R Z5061 u84 84),Z864,Z864⟩,⟨Z1831,Z5978,Z1831,Z1831⟩,⟨(R u56 Z2684 56),Z7048,(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z943,(R (R Z5098 u84 84) u117 117),Z943,Z943⟩,⟨(R u108 Z1864 108),Z6082,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u62 Z2781 62),Z7090,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z267,(R Z4143 u84 84),Z267,Z267⟩,⟨(R u7 Z1146 7),(R Z5254 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,(R Z6534 u28 28),Z2030,Z2030⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7375,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z428 65),Z4451,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1393,(R Z5410 u90 90),Z1393,Z1393⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z6779 u80 80),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3382,(R Z7596 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z701 u80 80),Z4927,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u65 Z1695 65),(R Z5711 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2586,Z6892,Z2586,Z2586⟩,Z3632⟩⟩,⟨⟨⟨Z35,Z3873,Z35,Z35⟩,⟨Z983,(R Z5136 u84 84),Z983,Z983⟩,⟨Z1925,(R Z6194 u28 28),Z1925,Z1925⟩,⟨(R u63 Z2839 63),Z7143,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4191 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u56 Z1191 56),(R Z5294 u117 117),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2082 u120 120),Z6650,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u108 Z3114 108),(R (R Z7448 u28 28) u80 80),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4535,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R u93 Z1497 93) u125 125),Z5481,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u126 Z2377 126),Z6806,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3443,Z7722,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z745 71),Z4958,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1736,Z5766,Z1736,Z1736⟩,⟨Z2649,(R Z6934 u80 80),Z2649,Z2649⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3927,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1088,(R Z5170 u84 84),Z1088,Z1088⟩,⟨Z1961,(R Z6338 u80 80),Z1961,Z1961⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z7200 u80 80),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4275 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1245 57),(R Z5345 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6726,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u63 Z3230 63),Z7498,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),Z4644,(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨Z1585,Z5606,Z1585,Z1585⟩,⟨(R Z2423 u43 43),(R Z6839 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3503,(R Z7752 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z817 1),Z5029,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u107 Z1799 107),Z5845,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2668,Z7003,Z2668,Z2668⟩,Z3735⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4091,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1119,(R (R Z5204 u90 90) u117 117),Z1119,Z1119⟩,⟨(R u7 Z1992 7),Z6418,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),Z7270,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4308 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1369,(R Z5371 u90 90),Z1369,Z1369⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z6749 u80 80),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3326,Z7541,Z3326,Z3326⟩⟩,⟨⟨Z657,Z4703,Z657,Z657⟩,⟨Z1650,Z5656,Z1650,Z1650⟩,⟨(R Z2504 u80 80),Z6867,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3566,Z7825,Z3566,Z3566⟩⟩,⟨⟨Z882,(R (R Z5067 u84 84) u114 114),Z882,Z882⟩,⟨(R u108 Z1846 108),Z5994,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2713 u114 114) u120 120),Z7063,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3801,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5076 u84 84) u90 90),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u108 Z1853 108),Z6018,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z7071 u80 80),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4107 u117 117),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1126,(R Z5216 u114 114),Z1126,Z1126⟩,⟨(R u71 Z2007 71),Z6446,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),(R Z7295 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4331,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1376,(R (R Z5378 u90 90) u117 117),Z1376,Z1376⟩,⟨(R u107 Z2241 107),Z6756,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3341,(R Z7568 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4905 u84 84) u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1657 u80 80),Z5680,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u57 Z2516 57),Z6876,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3575,Z7848,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3840,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z966 u84 84),(R Z5120 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1894,Z6118,Z1894,Z1894⟩,⟨(R u62 Z2790 62),Z7104,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z287,(R Z4160 u84 84),Z287,Z287⟩,⟨(R u71 Z1163 71),Z5266,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2052,(R Z6558 u28 28),Z2052,Z2052⟩,⟨(R u121 Z3046 121),(R Z7400 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z446,Z4486,Z446,Z446⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5450 u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6788 u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3390,Z7630,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z707 7),(R Z4939 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),Z5730,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2629,Z6898,Z2629,Z2629⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1046,(R (R Z5144 u84 84) u117 117),Z1046,Z1046⟩,⟨(R Z1945 u46 46),Z6230,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7153,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z316 7),Z4236,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u56 Z1202 56),(R Z5315 u90 90),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6686,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3200 126),(R Z7461 u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u12 Z499 12),Z4571,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5490 u117 117),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u126 Z2388 126),Z6813,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3452,(R Z7739 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z761,Z4986,Z761,Z761⟩,⟨Z1760,Z5781,Z1760,Z1760⟩,⟨Z2657,(R Z6961 u28 28),Z2657,Z2657⟩,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4056,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1101 u30 30),(R (R (R Z5179 u84 84) u114 114) u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1972,(R Z6362 u28 28),Z1972,Z1972⟩,⟨(R u57 Z2936 57),Z7227,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4287 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5353 u90 90),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u108 Z2173 108),Z6735,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7515,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u93 Z628 93),Z4666,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1614,Z5625,Z1614,Z1614⟩,⟨(R u107 Z2440 107),(R Z6845 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3522,(R Z7766 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z847 65),Z5040,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1819,(R Z5864 u117 117),Z1819,Z1819⟩,⟨(R u56 Z2677 56),Z7029,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3808,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,(R (R (R Z5082 u84 84) u90 90) u114 114),Z926,Z926⟩,⟨Z1857,Z6030,Z1857,Z1857⟩,⟨(R Z2741 u61 61),(R Z7075 u80 80),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4126 u84 84) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),Z5239,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),Z6498,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7322 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4355 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1384,(R (R Z5393 u90 90) u117 117),Z1384,Z1384⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6761,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3357,(R Z7588 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z684,(R Z4913 u84 84),Z684,Z684⟩,⟨(R u1 Z1666 1),Z5691,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2556 u114 114) u117 117),Z6885,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3860,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z971,(R Z5127 u84 84),Z971,Z971⟩,⟨Z1908,Z6142,Z1908,Z1908⟩,⟨Z2825,(R Z7128 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z291,(R (R Z4168 u84 84) u114 114),Z291,Z291⟩,⟨(R u71 Z1171 71),(R Z5273 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2069,Z6594,Z2069,Z2069⟩,⟨(R u121 Z3059 121),(R (R Z7413 u28 28) u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4498 u117 117),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u93 Z1476 93),(R Z5460 u117 117),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2336,Z6795,Z2336,Z2336⟩,⟨Z3428,(R Z7688 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z716 7),(R Z4944 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1723,(R (R Z5739 u114 114) u117 117),Z1723,Z1723⟩,⟨Z2642,Z6905,Z2642,Z2642⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3882,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1054 93),(R (R Z5151 u84 84) u114 114),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z1949 u46 46),(R Z6305 u80 80),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u56 Z2885 56),Z7164,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 Z320 71),Z4248,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1229 u84 84),(R (R Z5321 u90 90) u114 114),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6714,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3204 126),(R Z7472 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u107 Z538 107),Z4621,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1553,(R Z5504 u117 117),Z1553,Z1553⟩,⟨(R u126 Z2394 126),Z6818,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3458,(R Z7743 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z772,(R Z4996 u114 114),Z772,Z772⟩,⟨(R Z1764 u114 114),Z5821,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2661,(R Z6982 u28 28),Z2661,Z2661⟩,Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4071,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1106,(R Z5193 u90 90),Z1106,Z1106⟩,⟨Z1976,Z6382,Z1976,Z1976⟩,⟨(R u57 Z2945 57),(R Z7250 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4295 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5359 u90 90) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6740,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7521,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4676 u114 114),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5632 u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6856,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3534,Z7801,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5057 u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1825,Z5962,Z1825,Z1825⟩,⟨Z2681,(R Z7043 u28 28),Z2681,Z2681⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3827,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z940,(R Z5094 u84 84),Z940,Z940⟩,⟨(R u108 Z1861 108),Z6058,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7083,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4138 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),Z5245,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),Z6514,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7357 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4427,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1390,(R Z5401 u90 90),Z1390,Z1390⟩,⟨(R u108 Z2280 108),Z6773,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3375,(R Z7592 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z696,(R Z4919 u84 84),Z696,Z696⟩,⟨(R u65 Z1689 65),Z5700,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2582,Z6889,Z2582,Z2582⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z977,(R (R Z5132 u84 84) u114 114),Z977,Z977⟩,⟨(R Z1922 u117 117),(R Z6174 u80 80),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z7132 u28 28),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z295,(R (R Z4176 u84 84) u117 117),Z295,Z295⟩,⟨Z1182,(R Z5288 u117 117),Z1182,Z1182⟩,⟨(R Z2079 u120 120),Z6626,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z7445 u28 28) u80 80),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4515,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u93 Z1490 93),(R Z5467 u114 114),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2345 u125 125),Z6803,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3437,(R Z7695 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4948 u90 90) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1732,Z5761,Z1732,Z1732⟩,⟨Z2646,(R Z6922 u28 28),Z2646,Z2646⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,(R (R Z5166 u84 84) u114 114),Z1077,Z1077⟩,⟨Z1954,(R Z6322 u80 80),Z1954,Z1954⟩,⟨(R u56 Z2894 56),(R Z7194 u80 80),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4267 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5341 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2136,Z6720,Z2136,Z2136⟩,⟨(R u126 Z3208 126),Z7490,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4635 u117 117),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u93 Z1581 93),Z5601,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u63 Z2411 63),Z6832,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3498,(R Z7748 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z782,(R Z5015 u114 114),Z782,Z782⟩,⟨(R Z1789 u43 43),(R Z5833 u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2665,(R Z6995 u28 28),Z2665,Z2665⟩,Z3713⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4082,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1114,(R Z5200 u90 90),Z1114,Z1114⟩,⟨(R u7 Z1986 7),Z6402,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2949 121),Z7263,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4300 u90 90) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1361,(R Z5366 u90 90),Z1361,Z1361⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6746,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3321,(R Z7528 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z652,(R Z4695 u117 117),Z652,Z652⟩,⟨Z1639,(R (R Z5639 u114 114) u117 117),Z1639,Z1639⟩,⟨(R u108 Z2485 108),Z6861,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3550,Z7810,Z3550,Z3550⟩⟩,⟨⟨Z875,(R Z5063 u84 84),Z875,Z875⟩,⟨Z1834,Z5982,Z1834,Z1834⟩,⟨(R u56 Z2685 56),Z7051,(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3831,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z956,(R Z5100 u84 84),Z956,Z956⟩,⟨Z1867,Z6094,Z1867,Z1867⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7093,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z268,(R Z4144 u84 84),Z268,Z268⟩,⟨(R u7 Z1148 7),Z5256,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2041,(R Z6538 u28 28),Z2041,Z2041⟩,⟨(R u57 Z3020 57),Z7387,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4455 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1427,(R (R Z5413 u90 90) u117 117),Z1427,Z1427⟩,⟨Z2295,(R Z6780 u80 80),Z2295,Z2295⟩,⟨Z3384,Z7616,Z3384,Z3384⟩⟩,⟨⟨(R Z702 u80 80),Z4930,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u65 Z1698 65),Z5715,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,Z6893,Z2613,Z2613⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z986,(R Z5138 u84 84),Z986,Z986⟩,⟨Z1928,Z6198,Z1928,Z1928⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7145,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z306 7),Z4203,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1193,Z5296,Z1193,Z1193⟩,⟨Z2083,Z6654,Z2083,Z2083⟩,⟨(R u108 Z3116 108),(R (R Z7450 u28 28) u80 80),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4539 u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5482 u114 114),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u126 Z2380 126),Z6807,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3445,Z7724,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z746 71),Z4964,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1743,(R Z5768 u114 114),Z1743,Z1743⟩,⟨Z2651,(R (R Z6936 u28 28) u80 80),Z2651,Z2651⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3947,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1092,(R (R Z5172 u84 84) u114 114),Z1092,Z1092⟩,⟨Z1962,(R Z6342 u80 80),Z1962,Z1962⟩,⟨(R (R u56 Z2902 56) u64 64),Z7203,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4276 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5346 u90 90) u114 114),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2161 u46 46),Z6731,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u63 Z3231 63),Z7499,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z599,(R Z4650 u114 114),Z599,Z599⟩,⟨(R u93 Z1590 93),Z5609,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u107 Z2428 107),(R Z6840 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3505,(R Z7754 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z823 1),(R Z5030 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1805 107),(R Z5848 u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2670,Z7016,Z2670,Z2670⟩,Z3737⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4095,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1121,(R Z5206 u90 90),Z1121,Z1121⟩,⟨(R u7 Z1993 7),Z6422,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),Z7273,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4318,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1370,(R Z5374 u90 90),Z1370,Z1370⟩,⟨(R u107 Z2226 107),Z6750,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3328,Z7559,Z3328,Z3328⟩⟩,⟨⟨Z663,Z4704,Z663,Z663⟩,⟨(R Z1653 u80 80),(R Z5657 u114 114),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2507,Z6868,Z2507,Z2507⟩,⟨Z3568,Z7832,Z3568,Z3568⟩⟩,⟨⟨Z885,(R Z5068 u84 84),Z885,Z885⟩,⟨Z1847,Z5998,Z1847,Z1847⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z7067,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3803,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R Z5078 u84 84) u90 90),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1854,Z6022,Z1854,Z1854⟩,⟨Z2731,(R (R Z7072 u28 28) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z194,Z4114,Z194,Z194⟩,⟨Z1127,(R Z5218 u117 117),Z1127,Z1127⟩,⟨(R u71 Z2010 71),Z6450,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2963 121),(R (R Z7297 u28 28) u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4339,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1378,(R Z5380 u90 90),Z1378,Z1378⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6757,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3351,(R Z7578 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4908 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1658 u80 80),(R Z5681 u114 114),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u57 Z2518 57),Z6881,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3609,Z7852,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z967 u84 84),(R (R Z5121 u84 84) u114 114),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1897,Z6126,Z1897,Z1897⟩,⟨(R u62 Z2792 62),Z7107,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z288,(R Z4162 u84 84),Z288,Z288⟩,⟨(R u71 Z1165 71),Z5269,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2057,(R Z6561 u28 28),Z2057,Z2057⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7401 u28 28) u80 80),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z450,(R Z4490 u114 114),Z450,Z450⟩,⟨(R (R Z1445 u76 76) u84 84),Z5452,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6791 u80 80),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3424,(R Z7645 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z710 7),(R Z4940 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1706,(R Z5732 u114 114),Z1706,Z1706⟩,⟨Z2632,Z6899,Z2632,Z2632⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1047 u29 29),(R Z5146 u84 84),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R Z1946 u46 46),Z6289,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u56 Z2879 56),Z7155,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4237 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1203,(R Z5317 u90 90),Z1203,Z1203⟩,⟨(R u121 Z2115 121),Z6702,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3201 126),(R Z7463 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4575 u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u126 Z1541 126),Z5492,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2390 126),Z6815,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3454,(R Z7740 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u12 Z765 12),Z4989,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R Z1761 u114 114),(R Z5784 u117 117),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2658,Z6965,Z2658,Z2658⟩,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4058 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1102 u30 30),(R (R Z5181 u84 84) u114 114),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1973,Z6366,Z1973,Z1973⟩,⟨(R u57 Z2939 57),(R Z7238 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z334,(R (R Z4291 u90 90) u114 114),Z334,Z334⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5355 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u108 Z2175 108),Z6737,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3302 126),Z7516,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z629,Z4667,Z629,Z629⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5626 u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2451 u127 127),(R Z6846 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3524,(R Z7768 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5043 u114 114) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1821,Z5954,Z1821,Z1821⟩,⟨(R u56 Z2678 56),Z7036,(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3809,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z932,(R (R (R Z5084 u84 84) u90 90) u117 117),Z932,Z932⟩,⟨(R u108 Z1858 108),Z6037,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2743 u61 61),(R Z7077 u80 80),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4127 u84 84) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),Z5240,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),Z6502,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7337,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4362,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1386,(R Z5395 u90 90),Z1386,Z1386⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6762,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3359,(R Z7589 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z685,(R Z4914 u84 84),Z685,Z685⟩,⟨(R u1 Z1672 1),(R (R Z5694 u114 114) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2576,(R Z6886 u80 80),Z2576,Z2576⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z973,(R Z5128 u84 84),Z973,Z973⟩,⟨Z1919,Z6150,Z1919,Z1919⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z7129 u28 28),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨Z292,(R Z4170 u84 84),Z292,Z292⟩,⟨(R u71 Z1172 71),Z5275,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2071,Z6602,Z2071,Z2071⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7421 u80 80),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z459,(R Z4499 u117 117),Z459,Z459⟩,⟨(R u93 Z1481 93),Z5462,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2339,(R Z6796 u28 28),Z2339,Z2339⟩,⟨Z3430,(R Z7689 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z719 7),(R Z4945 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1724,(R Z5741 u114 114),Z1724,Z1724⟩,⟨Z2643,Z6906,Z2643,Z2643⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3883,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1060 93),(R (R Z5153 u84 84) u117 117),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R Z1950 u46 46),(R (R Z6310 u28 28) u80 80),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u56 Z2888 56),Z7165,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4254 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5323 u90 90) u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6715,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3205 126),(R Z7480 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z540 u76 76),Z4623,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u63 Z1560 63),Z5590,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2401,(R Z6819 u28 28),Z2401,Z2401⟩,⟨Z3469,(R Z7745 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z774,Z5005,Z774,Z774⟩,⟨Z1765,(R (R Z5824 u114 114) u117 117),Z1765,Z1765⟩,⟨Z2662,Z6987,Z2662,Z2662⟩,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4072,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,(R Z5195 u90 90),Z1108,Z1108⟩,⟨Z1977,Z6390,Z1977,Z1977⟩,⟨(R u57 Z2946 57),(R Z7252 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4296 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1341,(R Z5361 u90 90),Z1341,Z1341⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6741,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3317,(R Z7523 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4679 u114 114) u117 117),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1633,Z5633,Z1633,Z1633⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6857,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3545,Z7803,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z856 65),(R Z5058 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1828,(R Z5970 u80 80),Z1828,Z1828⟩,⟨Z2682,Z7045,Z2682,Z2682⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3828,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z941,(R Z5095 u84 84),Z941,Z941⟩,⟨(R u108 Z1862 108),(R Z6062 u28 28),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u62 Z2777 62),Z7084,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4140 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),Z5251,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),Z6526,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7360 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4439,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1391,(R (R (R Z5404 u90 90) u114 114) u117 117),Z1391,Z1391⟩,⟨(R u108 Z2282 108),Z6774,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3376,(R Z7594 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z699 u80 80),(R Z4921 u90 90),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u65 Z1692 65),(R Z5703 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2584,Z6890,Z2584,Z2584⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z980,(R Z5133 u84 84),Z980,Z980⟩,⟨(R Z1923 u117 117),Z6178,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u63 Z2836 63),(R Z7134 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z296,(R Z4182 u84 84),Z296,Z296⟩,⟨Z1184,Z5290,Z1184,Z1184⟩,⟨(R Z2080 u120 120),Z6634,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z7446 u28 28) u80 80),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),Z4523,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5469 u117 117),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R Z2346 u125 125),Z6804,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3439,(R Z7696 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z725 7),(R Z4950 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1734,(R Z5762 u114 114),Z1734,Z1734⟩,⟨Z2647,Z6926,Z2647,Z2647⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3903 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,(R Z5167 u84 84),Z1079,Z1079⟩,⟨Z1957,(R Z6329 u80 80),Z1957,Z1957⟩,⟨(R u56 Z2897 56),(R Z7195 u80 80),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4271 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,(R Z5342 u90 90),Z1235,Z1235⟩,⟨Z2145,(R Z6721 u28 28),Z2145,Z2145⟩,⟨(R u126 Z3209 126),(R Z7491 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u12 Z557 12),Z4642,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u93 Z1582 93),(R Z5602 u114 114),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u63 Z2415 63),Z6837,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3500,(R Z7749 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z811,Z5016,Z811,Z811⟩,⟨(R Z1790 u43 43),(R (R Z5839 u114 114) u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2666,(R Z6996 u28 28),Z2666,Z2666⟩,Z3715⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4083,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1115,(R Z5201 u90 90),Z1115,Z1115⟩,⟨(R u7 Z1987 7),Z6406,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2951 121),Z7265,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4306 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1363 u28 28),(R (R Z5367 u90 90) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6747,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3322,(R Z7529 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z653,(R Z4696 u117 117),Z653,Z653⟩,⟨Z1641,(R Z5641 u114 114),Z1641,Z1641⟩,⟨(R u108 Z2491 108),Z6863,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3563,Z7815,Z3563,Z3563⟩⟩,⟨⟨Z877,(R Z5065 u84 84),Z877,Z877⟩,⟨Z1837,Z5986,Z1837,Z1837⟩,⟨Z2686,Z7056,Z2686,Z2686⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z958,(R Z5115 u84 84),Z958,Z958⟩,⟨Z1871,Z6098,Z1871,Z1871⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7097 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z269,(R Z4147 u84 84),Z269,Z269⟩,⟨(R u7 Z1149 7),Z5261,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u56 Z2042 56),(R Z6542 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 Z3022 57),Z7389,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4470,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5435,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2306,(R (R Z6783 u28 28) u80 80),Z2306,Z2306⟩,⟨Z3385,Z7622,Z3385,Z3385⟩⟩,⟨⟨Z703,(R Z4931 u114 114),Z703,Z703⟩,⟨(R u65 Z1700 65),Z5725,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2619,Z6894,Z2619,Z2619⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z989,(R Z5140 u84 84),Z989,Z989⟩,⟨Z1931,Z6206,Z1931,Z1931⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7147,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z309 7),Z4208,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u56 Z1195 56),(R (R Z5299 u114 114) u117 117),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u57 Z2089 57),Z6666,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u108 Z3117 108),(R (R Z7451 u28 28) u80 80),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4558,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5484 u117 117),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 Z2382 126),(R Z6808 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3446,Z7725,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z748 71),Z4981,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1751,Z5772,Z1751,Z1751⟩,⟨Z2652,(R Z6940 u80 80),Z2652,Z2652⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4051 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1095,(R (R Z5174 u84 84) u117 117),Z1095,Z1095⟩,⟨Z1963,(R Z6346 u80 80),Z1963,Z1963⟩,⟨(R (R u56 Z2904 56) u64 64),Z7204,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4282 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1276 121),(R (R Z5348 u90 90) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6732,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7501,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z620 u29 29),Z4654,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1591 93),(R Z5611 u114 114),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2429,(R Z6841 u28 28),Z2429,Z2429⟩,⟨Z3506,(R Z7757 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z840 65),Z5034,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1808 107),(R (R Z5853 u114 114) u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u56 Z2671 56),Z7022,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3738⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4096,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1123,Z5209,Z1123,Z1123⟩,⟨(R u7 Z1995 7),Z6426,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),Z7276,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4322,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1372,(R Z5375 u90 90),Z1372,Z1372⟩,⟨(R u107 Z2230 107),Z6751,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3333,Z7564,Z3333,Z3333⟩⟩,⟨⟨(R Z673 u30 30),(R Z4715 u117 117),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1654,Z5661,Z1654,Z1654⟩,⟨(R u57 Z2509 57),Z6869,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3569,Z7835,Z3569,Z3569⟩⟩,⟨⟨Z887,(R Z5071 u84 84),Z887,Z887⟩,⟨(R u108 Z1849 108),Z6002,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z7068 u80 80),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3805,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5080 u84 84) u90 90),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u108 Z1855 108),Z6026,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2735,(R Z7073 u80 80),Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4123 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1128,Z5220,Z1128,Z1128⟩,⟨(R u71 Z2012 71),Z6486,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7302 u80 80),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z386 u80 80),Z4343,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1379,(R Z5390 u90 90),Z1379,Z1379⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6758,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3352,Z7583,Z3352,Z3352⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4909 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1659,Z5685,Z1659,Z1659⟩,⟨(R u121 Z2547 121),Z6883,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3858,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z968 u84 84),(R (R Z5123 u84 84) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1899,(R Z6130 u28 28),Z1899,Z1899⟩,⟨(R u126 Z2818 126),(R Z7118 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z289,(R (R Z4166 u84 84) u114 114),Z289,Z289⟩,⟨(R u71 Z1167 71),Z5270,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2058,(R Z6562 u28 28),Z2058,Z2058⟩,⟨(R u121 Z3048 121),(R Z7409 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u12 Z452 12),Z4494,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5457,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6793,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3425,Z7677,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z713 7),(R Z4941 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,Z5733,Z1712,Z1712⟩,⟨Z2635,Z6900,Z2635,Z2635⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1049 u29 29),(R Z5149 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1947,(R Z6294 u80 80),Z1947,Z1947⟩,⟨(R u56 Z2881 56),Z7156,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4239 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1210,(R Z5319 u90 90),Z1210,Z1210⟩,⟨(R u121 Z2117 121),Z6710,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3202 126),(R Z7466 u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u107 Z532 107),Z4581,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u126 Z1542 126),(R (R Z5495 u114 114) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2391 126),Z6816,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3455,(R Z7741 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u12 Z770 12),Z4992,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1762 u114 114),(R Z5817 u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2659,(R Z6972 u28 28),Z2659,Z2659⟩,Z3692⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4059 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,(R Z5185 u84 84),Z1103,Z1103⟩,⟨Z1974,Z6370,Z1974,Z1974⟩,⟨(R u57 Z2940 57),(R Z7248 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4292 u90 90) u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5356 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u108 Z2177 108),(R Z6738 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3303 126),Z7517,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u93 Z631 93),Z4668,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5628 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2454,(R Z6847 u28 28),Z2454,Z2454⟩,⟨Z3530,Z7774,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z851 65),(R Z5045 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1822,Z5957,Z1822,Z1822⟩,⟨(R u56 Z2679 56),(R Z7038 u80 80),(R u56 Z2679 56),(R u56 Z2679 56)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3823,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z935,(R (R Z5086 u84 84) u90 90),Z935,Z935⟩,⟨(R u108 Z1859 108),Z6046,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2744 u61 61),(R Z7080 u80 80),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4128 u84 84) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5241 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),Z6506,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7354 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4364,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1388,(R (R Z5397 u90 90) u114 114),Z1388,Z1388⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z6769 u28 28),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3372,(R Z7590 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z686,(R (R Z4915 u84 84) u114 114),Z686,Z686⟩,⟨(R u1 Z1674 1),(R Z5696 u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2579,Z6887,Z2579,Z2579⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3862,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z974,(R Z5130 u84 84),Z974,Z974⟩,⟨(R Z1920 u117 117),Z6162,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7130 u28 28),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z293,(R Z4171 u84 84),Z293,Z293⟩,⟨(R u71 Z1174 71),Z5285,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2077 u120 120),Z6610,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3071,(R Z7442 u80 80),Z3071,Z3071⟩⟩,⟨⟨Z473,Z4506,Z473,Z473⟩,⟨(R u93 Z1485 93),Z5465,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2342 u125 125),Z6799,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3433,(R Z7690 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4946 u90 90) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1726,Z5745,Z1726,Z1726⟩,⟨Z2644,Z6911,Z2644,Z2644⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3884,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1072 u117 117),(R Z5155 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1951,(R Z6314 u80 80),Z1951,Z1951⟩,⟨(R u56 Z2890 56),Z7166,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4263 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5325 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2126 121),Z6717,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3206 126),(R Z7481 u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4627 u114 114),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1574 u29 29),(R Z5592 u114 114),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u63 Z2404 63),Z6822,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3472,(R Z7746 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u12 Z777 12),Z5010,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1787 u43 43),(R Z5826 u114 114),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2663,(R Z6993 u28 28),Z2663,Z2663⟩,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4075,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1110,(R Z5196 u90 90),Z1110,Z1110⟩,⟨(R u7 Z1981 7),Z6394,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),(R Z7255 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4297 u90 90) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1355,(R Z5363 u90 90),Z1355,Z1355⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6743,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3318,(R Z7524 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u93 Z644 93),(R Z4686 u114 114),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1634,(R Z5634 u117 117),Z1634,Z1634⟩,⟨(R (R Z2478 u46 46) u64 64),Z6858,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3546,Z7806,Z3546,Z3546⟩⟩,⟨⟨Z859,(R Z5060 u84 84),Z859,Z859⟩,⟨Z1830,Z5974,Z1830,Z1830⟩,⟨(R u56 Z2683 56),Z7046,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z942,(R (R Z5096 u84 84) u114 114),Z942,Z942⟩,⟨Z1863,Z6074,Z1863,Z1863⟩,⟨(R u62 Z2780 62),(R Z7085 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z247,(R Z4142 u84 84),Z247,Z247⟩,⟨(R u7 Z1145 7),(R Z5252 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2024,Z6530,Z2024,Z2024⟩,⟨Z3018,Z7372,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z427 65),Z4443,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1392,(R (R Z5406 u90 90) u114 114),Z1392,Z1392⟩,⟨(R u108 Z2285 108),Z6777,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3380,(R Z7595 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z700 u80 80),Z4924,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u65 Z1694 65),Z5710,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2585,(R Z6891 u28 28),Z2585,Z2585⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z982,(R (R Z5134 u84 84) u117 117),Z982,Z982⟩,⟨Z1924,Z6190,Z1924,Z1924⟩,⟨Z2838,(R Z7135 u28 28),Z2838,Z2838⟩⟩,⟨⟨Z297,(R Z4184 u84 84),Z297,Z297⟩,⟨(R u56 Z1189 56),(R Z5292 u114 114),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R Z2081 u120 120),Z6646,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u108 Z3105 108),(R (R Z7447 u28 28) u80 80),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4527,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5471,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R Z2347 u125 125),Z6805,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3441,Z7717,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z742 71),Z4956,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1735,(R Z5764 u117 117),Z1735,Z1735⟩,⟨Z2648,Z6927,Z2648,Z2648⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3911 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,(R (R Z5168 u84 84) u117 117),Z1082,Z1082⟩,⟨Z1960,(R Z6330 u80 80),Z1960,Z1960⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7197 u80 80),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4274 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1239 57),(R Z5344 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6724,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7496,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),Z4643,(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨Z1584,(R Z5604 u117 117),Z1584,Z1584⟩,⟨(R u63 Z2417 63),Z6838,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3501,(R Z7751 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z814 1),Z5019,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1791 u43 43),(R Z5841 u114 114),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u56 Z2667 56),(R Z6999 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3733⟩⟩,⟨⟨⟨Z164,Z4084,Z164,Z164⟩,⟨Z1118,(R (R Z5202 u90 90) u114 114),Z1118,Z1118⟩,⟨(R u7 Z1990 7),(R Z6410 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),Z7267,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4307 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1368,(R (R Z5369 u90 90) u117 117),Z1368,Z1368⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6748,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3323,(R Z7530 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z654,Z4702,Z654,Z654⟩,⟨Z1643,Z5653,Z1643,Z1643⟩,⟨(R u108 Z2497 108),Z6864,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3564,Z7817,Z3564,Z3564⟩⟩,⟨⟨Z879,(R Z5066 u84 84),Z879,Z879⟩,⟨(R Z1844 u44 44),(R Z5990 u28 28),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2700,(R Z7058 u28 28),Z2700,Z2700⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z961,(R Z5117 u84 84),Z961,Z961⟩,⟨Z1879,Z6102,Z1879,Z1879⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7100,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z270,(R Z4150 u84 84),Z270,Z270⟩,⟨(R u71 Z1158 71),(R Z5262 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u56 Z2044 56),(R Z6546 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7390,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z436,Z4474,Z436,Z436⟩,⟨(R (R Z1442 u84 84) u90 90),Z5447,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2310,(R Z6785 u80 80),Z2310,Z2310⟩,⟨Z3386,Z7624,Z3386,Z3386⟩⟩,⟨⟨(R Z704 u80 80),Z4935,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u65 Z1701 65),(R Z5726 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2620,Z6895,Z2620,Z2620⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,(R Z5141 u84 84),Z1023,Z1023⟩,⟨Z1936,Z6214,Z1936,Z1936⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7149,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4232 u114 114),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u56 Z1197 56),(R Z5301 u114 114),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u57 Z2091 57),Z6670,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3119,(R (R Z7452 u28 28) u80 80),Z3119,Z3119⟩⟩,⟨⟨Z493,Z4559,Z493,Z493⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5486,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u126 Z2384 126),Z6811,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3449,Z7732,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z749 71),Z4983,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1756,(R (R Z5775 u114 114) u117 117),Z1756,Z1756⟩,⟨Z2655,(R Z6941 u80 80),Z2655,Z2655⟩,Z3677⟩⟩,⟨⟨⟨Z88,(R Z4052 u84 84),Z88,Z88⟩,⟨(R Z1098 u30 30),(R Z5176 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1966,Z6350,Z1966,Z1966⟩,⟨(R u57 Z2933 57),(R Z7205 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4283 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1277 121),(R Z5350 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2166 108),(R Z6733 u80 80),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7512 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z621,Z4655,Z621,Z621⟩,⟨(R Z1604 u127 127),(R Z5613 u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2431,(R Z6842 u28 28),Z2431,Z2431⟩,⟨Z3519,(R Z7760 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z843 65),(R Z5036 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,(R Z5855 u114 114),Z1814,Z1814⟩,⟨(R u56 Z2672 56),Z7024,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3739⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4099 u114 114),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1124,Z5214,Z1124,Z1124⟩,⟨(R u7 Z1996 7),Z6430,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),Z7285,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4327,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1373,(R (R Z5376 u90 90) u114 114),Z1373,Z1373⟩,⟨(R u107 Z2232 107),Z6753,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3335,Z7565,Z3335,Z3335⟩⟩,⟨⟨(R Z674 u46 46),(R Z4716 u117 117),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R Z1655 u80 80),(R Z5666 u114 114),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u57 Z2512 57),Z6872,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3570,Z7846,Z3570,Z3570⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5073 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1851,Z6006,Z1851,Z1851⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z7069 u80 80),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,Z3782⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31124 ok31124)
