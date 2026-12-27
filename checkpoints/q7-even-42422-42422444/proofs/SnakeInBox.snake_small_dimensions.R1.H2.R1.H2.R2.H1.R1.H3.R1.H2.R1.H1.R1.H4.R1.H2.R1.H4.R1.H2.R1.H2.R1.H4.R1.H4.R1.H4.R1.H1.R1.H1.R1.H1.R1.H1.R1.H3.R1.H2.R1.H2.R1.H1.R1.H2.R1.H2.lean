import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s19860 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138002265882656) (lf 57349) (lf 57349)) (node (lf 34638307581975) (lf 7969930293024530235454) (lf 34638307581975) (lf 34638307581975)) (lf 15369789635) (lf 7822194192156302082076)) (node (node (lf 1187981) (lf 1103500668712976446) (lf 1187981) (lf 1187981)) (lf 15235326147) (lf 974931) (lf 136350985551916)) (node (node (lf 990878240020267148) (lf 972878683977744396) (lf 990878240020267148) (lf 990878240020267148)) (lf 6375989319) (lf 1148555360443678942) (lf 123158724870216)) (node (node (lf 385067) (lf 936849888569327652) (lf 385067) (lf 385067)) (lf 51133398278219) (lf 3260741) (lf 134702523580428))) (node (node (node (lf 2483134469) (lf 1130534359360454692) (lf 2483134469) (lf 2483134469)) (lf 136352328261814) (lf 13208400242012121219110) (lf 109961632350236)) (node (node (lf 7748434236364146507923) (lf 1103500669920936016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8412670170696942895236) (lf 1859763) (lf 109963377180726)) (node (node (lf 12819095707) (lf 7969741118750436147220) (lf 12819095707) (lf 12819095707)) (lf 1513254010252492816) (lf 3260685) (lf 1867876)) (node (node (lf 97318390243469) (lf 828755801064947750) (lf 97318390243469) (lf 97318390243469)) (lf 6510321755) (lf 3539285) (lf 138001058529300))) (node (node (node (lf 581639) (lf 1130514568553513002) (lf 581639) (lf 581639)) (lf 106115691372719) (lf 7449976907) (lf 9371927859933582409756)) (node (node (lf 10671546515) (lf 828743704692031500) (lf 10671546515) (lf 10671546515)) (lf 48933703852103) (lf 17114783927) (lf 8486484158687564480566)) (node (node (lf 12013838499) (lf 101165404782618) (lf 12013838499) (lf 12013838499)) (lf 14698569875) (lf 3326231) (lf 136354877866086)) (node (node (lf 7449468967) (lf 855785096081817648) (lf 7449468967) (lf 7449468967)) (lf 105785658228184424664121374) (lf 3359083) (lf 138001058545686))) (node (node (node (lf 647199) (lf 138001461477438) (lf 647199) (lf 647199)) (lf 175926223028256) (lf 17114718439) (lf 109962706092076)) (node (node (lf 10404368998033204142098) (lf 855760899175350284) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1777865) (lf 2056381) (lf 136352327729216)) (node (node (lf 125355869642914) (lf 936853181466918944) (lf 125355869642914) (lf 125355869642914)) (lf 1777753) (lf 3391797) (lf 136354475212896)) (node (node (lf 11215908654132681342992) (lf 909835988728627270) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 53332690018337) (lf 3375485) (lf 1130500273828397082)))) (node (node (node (node (lf 286739) (lf 134705073340448) (lf 286739) (lf 286739)) (node (lf 101717107859607) (lf 8191327254005001420868) (lf 101717107859607) (lf 101717107859607)) (lf 1603340847750594628) (lf 9150359765465805717532)) (node (node (lf 1712273) (lf 1130514570298343492) (lf 1712273) (lf 1712273)) (lf 14161633475) (lf 2056437) (lf 9371954890327439704108)) (node (node (lf 990895282651824268) (lf 7231817312605183361044) (lf 990895282651824268) (lf 990895282651824268)) (lf 14027448519) (lf 3162371) (lf 9371954905720602493000)) (node (node (lf 11544125602) (lf 7231979450987862016036) (lf 11544125602) (lf 11544125602)) (lf 12765570287955625000986) (lf 3227975) (lf 1103496267310956556))) (node (node (node (lf 1155205) (lf 138001058676774) (lf 1155205) (lf 1155205)) (lf 21072527386) (lf 16040911047) (lf 123155772080156)) (node (node (lf 10537312403) (lf 1130534362313244752) (lf 10537312403) (lf 10537312403)) (lf 12027628456416746422278) (lf 2007269) (lf 123157516910646)) (node (node (lf 14966841503) (lf 936849887495585812) (lf 14966841503) (lf 14966841503)) (lf 14027448521) (lf 3244303) (lf 123159932829786)) (node (node (lf 8707709976289488486540) (lf 855785095410728998) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 6510321693) (lf 3391835) (lf 1103496267847827476))) (node (node (node (lf 1155085) (lf 1130525563669954602) (lf 1155085) (lf 1155085)) (lf 140200686117023) (lf 1630363545496207402) (lf 7379517379178834346028)) (node (node (lf 1237141) (lf 7453151215494289850380) (lf 1237141) (lf 1237141)) (lf 13490512069) (lf 206716307161176) (lf 8486529194683838267446)) (node (node (lf 15235080355) (lf 936833390257373210) (lf 15235080355) (lf 15235080355)) (lf 46734814781461) (lf 3178785) (lf 125358553464916)) (node (node (lf 12819243183) (lf 972878686393663536) (lf 12819243183) (lf 12819243183)) (lf 140202833862863) (lf 3482023) (lf 1130512368188047382))) (node (node (node (lf 1695889) (lf 134703731900490) (lf 1695889) (lf 1695889)) (lf 869299194305118384) (lf 140203773452463) (lf 119858310889516)) (node (node (lf 981871590655615122) (lf 972854491231813644) (lf 981871590655615122) (lf 981871590655615122)) (lf 13826089154) (lf 1941725) (lf 136352327729216)) (node (node (lf 88859811120685952352403462) (lf 999906875724562464) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 66526963769417) (lf 3359031) (lf 139653412798566)) (node (node (lf 106114751766673) (lf 1071965575314260038) (lf 106114751766673) (lf 106114751766673)) (lf 123710025212121) (lf 3473789) (lf 1130517866014703642)))) (node (node (node (node (lf 1335429) (lf 1130496975964553252) (lf 1335429) (lf 1335429)) (lf 9076653869361651925142) (lf 15369789637) (lf 8412535038512355262492)) (node (node (lf 1812111379) (lf 1103500669249847366) (lf 1812111379) (lf 1812111379)) (lf 55531042054213) (lf 2056439) (lf 9371981911925203976236)) (node (node (lf 4228128799) (lf 101165002129428) (lf 4228128799) (lf 4228128799)) (lf 14966972619) (lf 3252619) (lf 119860995244116)) (node (node (lf 26941055131661) (lf 7674737337554715590692) (lf 26941055131661) (lf 26941055131661)) (lf 122610245066907) (lf 3195211) (lf 1130534357749841932))) (node (node (node (lf 10000375941) (lf 1130517866820010022) (lf 10000375941) (lf 10000375941)) (lf 105565801250972) (lf 9076870067985174806694) (lf 139648446742556)) (node (node (lf 14295474325) (lf 1130534363252768862) (lf 14295474325) (lf 14295474325)) (lf 113263121064130) (lf 8121147447) (lf 139650191573046)) (node (node (lf 87046201075363972919820304) (lf 7010456384819777716246) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 15101206673) (lf 3178773) (lf 139652607492186)) (node (node (lf 3288719403) (lf 936849888703545382) (lf 3288719403) (lf 3288719403)) (lf 14832853149) (lf 3490145) (lf 1130525562193559572))) (node (node (node (lf 9887652997286160605188) (lf 1130507971886301232) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 1144019871287656622) (lf 7315693613) (lf 105564659515436)) (node (node (lf 14564139159) (lf 8781316788803793485836) (lf 14564139159) (lf 14564139159)) (lf 14564270279) (lf 16711884985) (lf 8265042170506912530496)) (node (node (lf 1351717) (lf 101166075904032) (lf 1351717) (lf 1351717)) (lf 119311307530437) (lf 3326241) (lf 9371954912317672259668)) (node (node (lf 16040452267) (lf 891817192172601406) (lf 16040452267) (lf 16040452267)) (lf 1144037465621479630) (lf 3375481) (lf 1103500666028621846))) (node (node (node (lf 113261375897744) (lf 134704671424600) (lf 113261375897744) (lf 113261375897744)) (lf 106115490054320) (lf 1958065) (lf 136350985551916)) (node (node (lf 1286173) (lf 7010510422517748121612) (lf 1286173) (lf 1286173)) (lf 1695823) (lf 69826975227967) (lf 9371954901322555981888)) (node (node (lf 126456052433063) (lf 828755800930730020) (lf 126456052433063) (lf 126456052433063)) (lf 14564368585) (lf 3522875) (lf 9371981940512506298464)) (node (node (lf 864788446912544912) (lf 1071971072872398928) (lf 864788446912544912) (lf 864788446912544912)) (lf 123709958095064) (lf 3383707) (lf 137999849668640)))) (node (node (node (node (lf 1597603) (lf 1130514568150859812) (lf 1597603) (lf 1597603)) (lf 12953526455) (lf 9003074083391570215076) (lf 8412580074508629049372)) (node (node (lf 14161191059) (lf 1103500669518282826) (lf 14161191059) (lf 14161191059)) (lf 125908377182341) (lf 2056419) (lf 8043645207327418089526)) (node (node (lf 6375596059) (lf 936830091722489876) (lf 6375596059) (lf 6375596059)) (lf 16040845519) (lf 3383707) (lf 136353669906516)) (node (node (lf 97318390292645) (lf 7969930278730879074340) (lf 97318390292645) (lf 97318390292645)) (lf 9224371956933029609626) (lf 3260753) (lf 137998641659924))) (node (node (node (lf 13221666949) (lf 1130500274902138922) (lf 13221666949) (lf 13221666949)) (lf 69823350956087) (lf 2040037) (lf 125354795368476)) (node (node (lf 1237015) (lf 6051198665889813790732) (lf 1237015) (lf 1237015)) (lf 126457663250626) (lf 17114800375) (lf 125356540198966)) (node (node (lf 2885984291) (lf 7969741119849947774998) (lf 2885984291) (lf 2885984291)) (lf 14698586323) (lf 3162391) (lf 139653010145376)) (node (node (lf 3154468903) (lf 828759099868315690) (lf 3154468903) (lf 3154468903)) (lf 1008927827197329564) (lf 3457381) (lf 1130494776001740822))) (node (node (node (lf 85771571798148) (lf 1103500667773452336) (lf 85771571798148) (lf 85771571798148)) (lf 1144019320927797406) (lf 1957999) (lf 8412580083304722071596)) (node (node (lf 1777849) (lf 7305604284502109274124) (lf 1777849) (lf 1777849)) (lf 14564270277) (lf 893021) (lf 119859653066816)) (node (node (lf 6778363941) (lf 104465953177632) (lf 6778363941) (lf 6778363941)) (lf 9003002018649834406036) (lf 3522857) (lf 126458467762266)) (node (node (lf 8781505959783715651750) (lf 936856486981271620) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1144037465621381278) (lf 3506553) (lf 137999044313114))) (node (node (node (lf 5435957261) (lf 1130511271360757822) (lf 5435957261) (lf 5435957261)) (lf 5033746499) (lf 15906513073) (lf 8486457131592242069548)) (node (node (lf 18143888187405) (lf 828759097855049740) (lf 18143888187405) (lf 18143888187405)) (lf 7449747535) (lf 1720444884563509310) (lf 136352864600136)) (node (node (lf 19864616996) (lf 7969786163542802956324) (lf 19864616996) (lf 19864616996)) (lf 16711950553) (lf 3522881) (lf 1130488178260787212)) (node (node (lf 2523172) (lf 7674728344649111994430) (lf 2523172) (lf 2523172)) (lf 1859683) (lf 981879282806915079) (lf 16845832224))))) (node (node (node (node (node (lf 155653) (lf 134704133701664) (lf 155653) (lf 155653)) (node (lf 65425170161687) (lf 8191291221909447508030) (lf 65425170161687) (lf 65425170161687)) (lf 15369789603) (lf 94568469331996)) (node (node (lf 11879456909) (lf 1130522266477199422) (lf 11879456909) (lf 11879456909)) (lf 13624729795) (lf 811091) (lf 139649520484396)) (node (node (lf 990895282651873428) (lf 7969876222341210996748) (lf 990895282651873428) (lf 990895282651873428)) (lf 7449731143) (lf 1148555360443678910) (lf 125357748158536)) (node (node (lf 96218878664867) (lf 972878685588357156) (lf 96218878664867) (lf 96218878664867)) (lf 51133398212635) (lf 3342661) (lf 1130507969470382092))) (node (node (node (lf 4630618117) (lf 1130496976098770982) (lf 4630618117) (lf 4630618117)) (lf 4228210715) (lf 16040911075) (lf 116558702215196)) (node (node (lf 1220629) (lf 1130522267685158992) (lf 1220629) (lf 1220629)) (lf 1026937276495052932) (lf 1728691) (lf 8486403093894271664182)) (node (node (lf 14966579355) (lf 855785094202769428) (lf 14966579355) (lf 14966579355)) (lf 1513262256791076880) (lf 3326221) (lf 1884262)) (node (node (lf 6936768500368374268044) (lf 828759099599880230) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 6241869909) (lf 3178841) (lf 1130507970007253012))) (node (node (node (lf 1187973) (lf 1130517867088445482) (lf 1187973) (lf 1187973)) (lf 106115691372703) (lf 7449894987) (lf 8412724189696705167388)) (node (node (lf 12282159251) (lf 7010429357724455305228) (lf 12282159251) (lf 12282159251)) (lf 48933703852101) (lf 2039929) (lf 9371927874227233570870)) (node (node (lf 15235063971) (lf 855768595756744730) (lf 15235063971) (lf 15235063971)) (lf 981901281160872082) (lf 3162395) (lf 139653412798566)) (node (node (lf 7449600047) (lf 882806693846089776) (lf 7449600047) (lf 7449600047)) (lf 12913288357932668928030) (lf 3391851) (lf 1130507970141470742))) (node (node (node (lf 9961593105864873607174) (lf 134703329247300) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106115691421881) (lf 17114718415) (lf 9150485875051465343020)) (node (node (lf 120407194837147) (lf 882782497342226444) (lf 120407194837147) (lf 120407194837147)) (lf 6107553867) (lf 2007277) (lf 8265096213702441074752)) (node (node (lf 125355399856260) (lf 972881979022753824) (lf 125355399856260) (lf 125355399856260)) (lf 53332287332425) (lf 3424565) (lf 139653010145376)) (node (node (lf 106114751783085) (lf 936857586492899398) (lf 106114751783085) (lf 106114751783085)) (lf 53332689952801) (lf 3391869) (lf 1130507970409906202)))) (node (node (node (node (lf 548883) (lf 138003608223776) (lf 548883) (lf 548883)) (lf 105015642742935) (lf 1603340847750594596) (lf 7084369465202851627036)) (node (node (lf 14027202705) (lf 1103500669115629636) (lf 14027202705) (lf 14027202705)) (lf 15235375299) (lf 2007267) (lf 9150611975841031946284)) (node (node (lf 1302559) (lf 7305604288900155785236) (lf 1302559) (lf 1302559)) (lf 14966989007) (lf 3187075) (lf 9150611991234194735176)) (node (node (lf 11678343330) (lf 7305793448880598712356) (lf 11678343330) (lf 11678343330)) (lf 122610379350227) (lf 3260743) (lf 1130517865075179532))) (node (node (node (lf 1220741) (lf 1130507971215212582) (lf 1220741) (lf 1220741)) (lf 12953559213) (lf 16040911015) (lf 125354795368476)) (node (node (lf 14295408787) (lf 1103503968992739416) (lf 14295408787) (lf 14295408787)) (lf 98531217785703672605851654) (lf 2007253) (lf 125356540198966)) (node (node (lf 53330676293661) (lf 999900282278887444) (lf 53330676293661) (lf 53330676293661)) (lf 15101206735) (lf 3260687) (lf 125358956118106)) (node (node (lf 8707709974640019669132) (lf 882806693175001126) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 6241820701) (lf 3211615) (lf 1130517865612050452))) (node (node (node (lf 9887652997286160605188) (lf 1103512761998884906) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 140200551833775) (lf 1941613) (lf 100067101294636)) (node (node (lf 14563860629) (lf 7674512144379207122956) (lf 14563860629) (lf 14563860629)) (lf 13490512069) (lf 25233924184) (lf 9371981917422762115126)) (node (node (lf 12013887651) (lf 972862187813208090) (lf 12013887651) (lf 12013887651)) (lf 48933972254741) (lf 3211553) (lf 136353669906516)) (node (node (lf 16040468655) (lf 7231979457584931782704) (lf 16040468655) (lf 16040468655)) (lf 140202833862815) (lf 3359091) (lf 1130514567211335702))) (node (node (node (lf 1433759) (lf 138002266783818) (lf 1433759) (lf 1433759)) (lf 106115624304824) (lf 1144045712428351662) (lf 123156845821996)) (node (node (lf 119857371906203) (lf 828752500785184780) (lf 119857371906203) (lf 119857371906203)) (lf 14631420107) (lf 1941693) (lf 8265123235300205346880)) (node (node (lf 100067236438178) (lf 999907975236206624) (lf 100067236438178) (lf 100067236438178)) (lf 1549291054346960968) (lf 3424567) (lf 139654620758136)) (node (node (lf 12953460909) (lf 972888582535184458) (lf 12953460909) (lf 12953460909)) (lf 123710025212113) (lf 3506557) (lf 1103500666297057306)))) (node (node (node (node (lf 1597573) (lf 134702523777060) (lf 1597573) (lf 1597573)) (lf 9076626847213796245654) (lf 15369789605) (lf 9371765730346996776988)) (node (node (lf 1812127763) (lf 1130525565549002822) (lf 1812127763) (lf 1812127763)) (lf 11953868501719538221060) (lf 2023651) (lf 9372062976718496792620)) (node (node (lf 6375612447) (lf 855765297221861396) (lf 6375612447) (lf 6375612447)) (lf 16040714443) (lf 3285391) (lf 123159530176596)) (node (node (lf 24741897609229) (lf 7969885242734605287460) (lf 24741897609229) (lf 24741897609229)) (lf 122610245001371) (lf 3178833) (lf 1103464382010146836))) (node (node (node (lf 11074117765) (lf 1103500667102363686) (lf 11074117765) (lf 11074117765)) (lf 1564735) (lf 1892581) (lf 116558702215196)) (node (node (lf 14295408773) (lf 5534689831825006821388) (lf 14295408773) (lf 14295408773)) (lf 1035941177416278210) (lf 8523800679) (lf 116560447045686)) (node (node (lf 10625756967207516225552) (lf 855766396733489174) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 1008921229322158224) (lf 3195157) (lf 125359358771296)) (node (node (lf 3288719399) (lf 972878685722574886) (lf 3288719399) (lf 3288719399)) (lf 15101305045) (lf 3514795) (lf 1130534358286712852))) (node (node (node (lf 95118293082253) (lf 1130512369932877872) (lf 95118293082253) (lf 95118293082253)) (lf 1144019871287656606) (lf 1941733) (lf 105564659515436)) (node (node (lf 1515669) (lf 828747003226963980) (lf 1515669) (lf 1515669)) (lf 1646791) (lf 1121531563521802424) (lf 9150485886046581620800)) (node (node (lf 368677) (lf 101166210138144) (lf 368677) (lf 368677)) (lf 121510330785989) (lf 3227943) (lf 8486529211176512684116)) (node (node (lf 12819226791) (lf 936853188446388286) (lf 12819226791) (lf 12819226791)) (lf 1008928926708908190) (lf 3408249) (lf 1130522263792844822))) (node (node (node (lf 1187857) (lf 138003608961118) (lf 1187857) (lf 1187857)) (lf 1597507) (lf 16040730801) (lf 139649520484396)) (node (node (lf 18143888236565) (lf 7969741114352389636108) (lf 18143888236565) (lf 18143888236565)) (lf 5436465227) (lf 69826438225983) (lf 1638472)) (node (node (lf 3288653861) (lf 7969759141945038684196) (lf 3288653861) (lf 3288653861)) (lf 16711885013) (lf 3350935) (lf 9372063005305799114848)) (node (node (lf 12282388643) (lf 999917876880851032) (lf 12282388643) (lf 12282388643)) (lf 123709958095056) (lf 3408255) (lf 138000118136864)))) (node (node (node (node (lf 106663500726404) (lf 1130517866685792292) (lf 106663500726404) (lf 106663500726404)) (lf 136902151184567) (lf 1892455) (lf 9150449837458353291292)) (node (node (lf 10403111059) (lf 1130522267282505802) (lf 10403111059) (lf 10403111059)) (lf 1026937276696404162) (lf 2056403) (lf 8265006136212335362102)) (node (node (lf 4228112407) (lf 972858889278324756) (lf 4228112407) (lf 4228112407)) (lf 8781650092566125297862) (lf 3178765) (lf 139652204838996)) (node (node (lf 97318390292621) (lf 8191291207615796346916) (lf 97318390292621) (lf 97318390292621)) (lf 9224362949183415074970) (lf 3342673) (lf 1130496974890811412))) (node (node (node (lf 13221798021) (lf 1130507971483648042) (lf 13221798021) (lf 13221798021)) (lf 8523341879) (lf 1876169) (lf 126454307012636)) (node (node (lf 10256632915856606773254) (lf 6124985642184786214924) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1646665) (lf 16712130791) (lf 126456051843126)) (node (node (lf 2886000675) (lf 855785094336987158) (lf 2886000675) (lf 2886000675)) (lf 14295916739) (lf 3211543) (lf 126459138850916)) (node (node (lf 4228243499) (lf 7969786166841337839658) (lf 4228243499) (lf 4228243499)) (lf 1826911) (lf 3506533) (lf 1130496975025029142))) (node (node (node (lf 94567664820356) (lf 1130522265537675312) (lf 94567664820356) (lf 94567664820356)) (lf 1581121) (lf 8523735143) (lf 8486367059599694495788)) (node (node (lf 118759605059732) (lf 7674539165976971395084) (lf 118759605059732) (lf 118759605059732)) (lf 1646789) (lf 25502253148) (lf 123158187999296)) (node (node (lf 125905692565667) (lf 107764488110112) (lf 125905692565667) (lf 125905692565667)) (lf 9002984002601856041108) (lf 3457325) (lf 139652607492186)) (node (node (lf 1450033) (lf 972885284000301124) (lf 1450033) (lf 1450033)) (lf 1144036915530023070) (lf 3539321) (lf 1130493676758532122))) (node (node (node (lf 3288604689) (lf 1130512370872401982) (lf 3288604689) (lf 3288604689)) (lf 13356277955) (lf 1712305) (lf 9150539918246993887276)) (node (node (lf 86322065875085) (lf 7969786150348663422988) (lf 86322065875085) (lf 86322065875085)) (lf 5302214727) (lf 140204310388959) (lf 116561655005256)) (node (node (lf 1400875) (lf 855785095276511268) (lf 1400875) (lf 1400875)) (lf 16711885001) (lf 3547567) (lf 137998104789004)) (node (node (lf 2523156) (lf 7969876249829001691198) (lf 2523156) (lf 2523156)) (lf 6913040483) (lf 13422362631) (lf 138001460477984))))) (node (node (node (node (node (lf 548869) (lf 138002668584992) (lf 548869) (lf 548869)) (node (lf 1396180759832092710) (lf 8191327250706466537534) (lf 1396180759832092710) (lf 1396180759832092710)) (lf 1035953273856082082) (lf 8264916049926136627228)) (node (node (lf 14026940557) (lf 1130525565012131902) (lf 14026940557) (lf 14026940557)) (lf 14161600707) (lf 203417570787410) (lf 8412724198492798189612)) (node (node (lf 990895282651873420) (lf 828747003763834900) (lf 990895282651873420) (lf 990895282651873420)) (lf 7449862223) (lf 1148555360443547838) (lf 136352864600136)) (node (node (lf 95669055742114) (lf 999900283352629284) (lf 95669055742114) (lf 95669055742114)) (lf 52232909840411) (lf 3162439) (lf 1103490769752735756))) (node (node (node (lf 2483200005) (lf 1130500274633703462) (lf 2483200005) (lf 2483200005)) (lf 21072691242) (lf 15504007335) (lf 1277980)) (node (node (lf 5704491029) (lf 1103503968455868496) (lf 5704491029) (lf 5704491029)) (lf 1026937276696404100) (lf 9224480056518695862450) (lf 116560447045686)) (node (node (lf 12819095703) (lf 882806691967041556) (lf 12819095703) (lf 12819095703)) (lf 12396644407632502259728) (lf 3162383) (lf 2031736)) (node (node (lf 8707709976289488486564) (lf 7231916401692590342182) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6241869853) (lf 3227993) (lf 1103490770289606676))) (node (node (node (lf 1646737) (lf 1103500667370799146) (lf 1646737) (lf 1646737)) (lf 140200686117047) (lf 7449698347) (lf 8486529180390187106332)) (node (node (lf 12282224791) (lf 7231790286609372577804) (lf 12282224791) (lf 12282224791)) (lf 114912455614661) (lf 206716307161176) (lf 8486511180285328752694)) (node (node (lf 11476983971) (lf 882790193923620890) (lf 11476983971) (lf 11476983971)) (lf 1744981) (lf 3195163) (lf 139654620758136)) (node (node (lf 11879702699) (lf 891813893100847152) (lf 11879702699) (lf 11879702699)) (lf 140202833862875) (lf 3457387) (lf 1130511268676403222))) (node (node (node (lf 1302673) (lf 134703463465030) (lf 1302673) (lf 1302673)) (lf 106115691421873) (lf 17114718383) (lf 116559775957036)) (node (node (lf 120407060603027) (lf 891789696731185164) (lf 120407060603027) (lf 120407060603027)) (lf 1486237360290619458) (lf 2007261) (lf 9150539929242110165056)) (node (node (lf 125355869642884) (lf 999903577189629984) (lf 125355869642884) (lf 125355869642884)) (lf 66526963769429) (lf 3473717) (lf 126459138850916)) (node (node (lf 11879702701) (lf 972886383511928902) (lf 11879702701) (lf 11879702701)) (lf 53332287299617) (lf 3416479) (lf 1130512368456482842)))) (node (node (node (node (lf 9518817198302440767492) (lf 138004682096672) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7010591510958326464662) (lf 1603336999258325028) (lf 100066027552796)) (node (node (lf 1204243) (lf 1130534361507938372) (lf 1204243) (lf 1204243)) (lf 8338874188302428700867) (lf 2007251) (lf 9371972904725949218860)) (node (node (lf 2214846491) (lf 7674539170375017906196) (lf 2214846491) (lf 2214846491)) (lf 16040730831) (lf 3195139) (lf 9372062992111659581512)) (node (node (lf 1417261) (lf 7674728330355460833316) (lf 1417261) (lf 1417261)) (lf 121510733439131) (lf 3342663) (lf 1103500665357533196))) (node (node (node (lf 1351813) (lf 1130512369261789222) (lf 1351813) (lf 1351813)) (lf 12953559197) (lf 15503777959) (lf 126454307012636)) (node (node (lf 117108525670547) (lf 1103512765085892696) (lf 117108525670547) (lf 117108525670547)) (lf 12027736546106405347334) (lf 8523817079) (lf 126456051843126)) (node (node (lf 10625612834976808796176) (lf 1071957876316946452) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 15101206729) (lf 3293455) (lf 126458467762266)) (node (node (lf 8707709976289488437388) (lf 891813892429758502) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 15101305051) (lf 3277151) (lf 1103500665894404116))) (node (node (node (lf 1206980094371930116) (lf 1130534359763107882) (lf 1206980094371930116) (lf 1206980094371930116)) (lf 140200551833759) (lf 893029) (lf 100067101294636)) (node (node (lf 1515671) (lf 7969660049559096819724) (lf 1515671) (lf 1515671)) (lf 119311039013063) (lf 16712130777) (lf 7822320312737077985344)) (node (node (lf 15235113123) (lf 828753601236353050) (lf 15235113123) (lf 15235113123)) (lf 12544200349672429731908) (lf 3244321) (lf 139652204838996)) (node (node (lf 11745452199) (lf 7969876242132420296752) (lf 11745452199) (lf 11745452199)) (lf 140202699612367) (lf 3391859) (lf 1103496267982045206))) (node (node (node (lf 1695903) (lf 134704134553680) (lf 1695903) (lf 1695903)) (lf 106115624304816) (lf 1958125) (lf 125355869110316)) (node (node (lf 119857237680274) (lf 7969732107153134878732) (lf 119857237680274) (lf 119857237680274)) (lf 14631395522) (lf 1810621) (lf 9371927879724791709760)) (node (node (lf 126455515504802) (lf 999913472794427424) (lf 126455515504802) (lf 126455515504802)) (lf 1549304248956297288) (lf 3359035) (lf 9371954915616207143002)) (node (node (lf 11879686289) (lf 972891881070067792) (lf 11879686289) (lf 11879686289)) (lf 123710025179345) (lf 3539325) (lf 1130534358689366042)))) (node (node (node (node (lf 1335443) (lf 1130507971080994852) (lf 1335443) (lf 1335443)) (lf 9076653869361651826838) (lf 15906676901) (lf 105563585773596)) (node (node (lf 10134659219) (lf 1130534361642156102) (lf 10134659219) (lf 10134659219)) (lf 125908377182403) (lf 2023635) (lf 105565330604086)) (node (node (lf 2080595991) (lf 882786895388737556) (lf 2080595991) (lf 2080595991)) (lf 14966972615) (lf 3318163) (lf 125358553464916)) (node (node (lf 26941055082509) (lf 8191246171619522560036) (lf 26941055082509) (lf 26941055082509)) (lf 9224371956933029675210) (lf 3211601) (lf 1130485979774369812))) (node (node (node (lf 13221601413) (lf 1130525563401519142) (lf 13221601413) (lf 13221601413)) (lf 4362592311) (lf 2040039) (lf 119857237147676)) (node (node (lf 117108525670533) (lf 5682263784414951669772) (lf 117108525670533) (lf 117108525670533)) (lf 126457260597442) (lf 8523800631) (lf 8486457137089800208438)) (node (node (lf 1335331) (lf 828752501456273430) (lf 1335331) (lf 1335331)) (lf 1728595) (lf 3227925) (lf 126458870415456)) (node (node (lf 4228259887) (lf 999900283486847014) (lf 4228259887) (lf 4228259887)) (lf 15101304989) (lf 3391845) (lf 1130488178931875862))) (node (node (node (lf 95118293049477) (lf 1130514568956166192) (lf 95118293049477) (lf 95118293049477)) (lf 1144019871287591070) (lf 1941677) (lf 8043645201829859950636)) (node (node (lf 1777813) (lf 7010456379322219577356) (lf 1777813) (lf 1777813)) (lf 14027399365) (lf 2089211) (lf 116561118134336)) (node (node (lf 6778363941) (lf 855775192826560544) (lf 6778363941) (lf 6778363941)) (lf 117112149942421) (lf 3309863) (lf 9150611997831264501844)) (node (node (lf 16040452263) (lf 999903583229689918) (lf 16040452263) (lf 16040452263)) (lf 1144037465621479582) (lf 3424633) (lf 1130525562327777302))) (node (node (node (lf 2214731789) (lf 134706147819630) (lf 2214731789) (lf 2214731789)) (lf 4765294659) (lf 1941713) (lf 116559775957036)) (node (node (lf 18143888236557) (lf 828755799320117260) (lf 18143888236557) (lf 18143888236557)) (lf 5436465223) (lf 1720444884563640414) (lf 123158724870216)) (node (node (lf 162730942447652) (lf 828759099465662500) (lf 162730942447652) (lf 162730942447652)) (lf 136904298930377) (lf 3408193) (lf 1130484879725854732)) (node (node (lf 12282388627) (lf 1071975470918910040) (lf 12282388627) (lf 12282388627)) (lf 123709958062288) (lf 3441023) (lf 138000520839200)))) (node (node (node (node (lf 1089541) (lf 1103500666968145956) (lf 1089541) (lf 1089541)) (lf 16711622839) (lf 61029808136231) (lf 9371810766343270563868)) (node (node (lf 12013756563) (lf 1130525565817438282) (lf 12013756563) (lf 12013756563)) (lf 954873085387358340) (lf 2056371) (lf 8486367065097252634678)) (node (node (lf 6375596055) (lf 828752501322055700) (lf 6375596055) (lf 6375596055)) (lf 1712209) (lf 3195149) (lf 1785946)) (node (node (lf 95119232770189) (lf 8191327236412815376420) (lf 95119232770189) (lf 95119232770189)) (lf 9224371956382669815962) (lf 3391829) (lf 1130500273425743892))) (node (node (node (lf 188423) (lf 1130511270018580522) (lf 188423) (lf 188423)) (lf 8523341871) (lf 2040009) (lf 136349911810076)) (node (node (lf 1252017190627065862) (lf 6272559594774731063308) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 44535120453701) (lf 16712130743) (lf 136351656640566)) (node (node (lf 11208532131) (lf 936849887629803542) (lf 11208532131) (lf 11208532131)) (lf 14295916691) (lf 3227927) (lf 136354743648356)) (node (node (lf 7449468971) (lf 891813892698193962) (lf 7449468971) (lf 7449468971)) (lf 69825498701915) (lf 3539301) (lf 1130500273559961622))) (node (node (node (lf 94568470126724) (lf 1130525564072607792) (lf 94568470126724) (lf 94568470126724)) (lf 35738356162593) (lf 7449927727) (lf 9150449846254446313516)) (node (node (lf 1269787) (lf 7969687071156861091852) (lf 1269787) (lf 1269787)) (lf 14564335817) (lf 2056429) (lf 125357211287616)) (node (node (lf 125905692565637) (lf 108863999754272) (lf 125905692565637) (lf 125905692565637)) (lf 9003002017000365523092) (lf 3309873) (lf 125359358771296)) (node (node (lf 4362477615) (lf 999906881764573252) (lf 4362477615) (lf 4362477615)) (lf 1843297) (lf 3187075) (lf 1130494776270176282))) (node (node (node (lf 5436088337) (lf 1130514569895690302) (lf 5436088337) (lf 5436088337)) (lf 13624713411) (lf 130857723101360) (lf 123156845821996)) (node (node (lf 103914386186389) (lf 855785093665898508) (lf 103914386186389) (lf 103914386186389)) (lf 6375989323) (lf 140204310388927) (lf 9150539933640156676168)) (node (node (lf 3154485291) (lf 882806693040783396) (lf 3154485291) (lf 3154485291)) (lf 1117015867454554312) (lf 3178821) (lf 1130494775330652172)) (node (node (lf 20669825044) (lf 7674737351848366751806) (lf 20669825044) (lf 20669825044)) (lf 827491) (lf 7084324429206577840156) (lf 138001863180320))))) (node (node (node (node (node (lf 155655) (lf 134704670638112) (lf 155655) (lf 155655)) (node (lf 105015777091751) (lf 8191291225207982391364) (lf 105015777091751) (lf 105015777091751)) (lf 1876069) (lf 8412490002516081475612)) (node (node (lf 1450129) (lf 1130534361105285182) (lf 1450129) (lf 1450129)) (lf 15235342531) (lf 2023669) (lf 9150593961442522431532)) (node (node (lf 8117414155484147122316) (lf 7010456383720266088468) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 14027448523) (lf 1148555359906676926) (lf 139651399532616)) (node (node (lf 11678351531) (lf 1071957877390688292) (lf 11678351531) (lf 11678351531)) (lf 50033349713947) (lf 3211591) (lf 1130514566540247052))) (node (node (node (lf 4630683653) (lf 134702523793446) (lf 4630683653) (lf 4630683653)) (lf 21072691226) (lf 16577847527) (lf 119857237147676)) (node (node (lf 10182981046450943836164) (lf 1130525566220091472) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1630279) (lf 2040053) (lf 1490998)) (node (node (lf 14966579351) (lf 891813891221798932) (lf 14966579351) (lf 14966579351)) (lf 1513262256791027728) (lf 3211535) (lf 2080894)) (node (node (lf 8707655931444491223180) (lf 7305703377987562766374) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 6510321749) (lf 3277145) (lf 1130514567077117972))) (node (node (node (lf 13422952580) (lf 1130522265135022122) (lf 13422952580) (lf 13422952580)) (lf 140200686117039) (lf 1630363545496207434) (lf 9371972895929856196636)) (node (node (lf 100066162565266) (lf 7305577262904345001996) (lf 100066162565266) (lf 100066162565266)) (lf 119310502125765) (lf 25233924214) (lf 9371954895824997842998)) (node (node (lf 12013854883) (lf 891797393312579610) (lf 12013854883) (lf 12013854883)) (lf 51132995624981) (lf 3244315) (lf 123159530176596)) (node (node (lf 11879702695) (lf 936849889374634032) (lf 11879702695) (lf 11879702695)) (lf 123710025195679) (lf 3285391) (lf 1103490770423824406))) (node (node (node (lf 1433745) (lf 138001998348358) (lf 1433745) (lf 1433745)) (lf 106115691389105) (lf 140203773452495) (lf 1409068)) (node (node (lf 86871888846994) (lf 936825693675978764) (lf 86871888846994) (lf 86871888846994)) (lf 119860593516738) (lf 2007229) (lf 123158187999296)) (node (node (lf 6912663591) (lf 972885277557686304) (lf 6912663591) (lf 6912663591)) (lf 66526426865737) (lf 3522869) (lf 136354877866086)) (node (node (lf 12953460911) (lf 999907981276201030) (lf 12953460911) (lf 12953460911)) (lf 12986944728738600517664) (lf 3441021) (lf 1130514567479771162)))) (node (node (node (node (lf 1204357) (lf 1130494776941264932) (lf 1204357) (lf 1204357)) (lf 9076653869361651925158) (lf 1603340847750348836) (lf 100066027552796)) (node (node (lf 1543675923) (lf 1130514570432561222) (lf 1543675923) (lf 1543675923)) (lf 1613893) (lf 2007219) (lf 9150620983040286703660)) (node (node (lf 2214846487) (lf 7969687075554907602964) (lf 2214846487) (lf 2214846487)) (lf 13893198023) (lf 3227907) (lf 1736788)) (node (node (lf 26941055131685) (lf 7969876235535350530084) (lf 26941055131685) (lf 26941055131685)) (lf 122610245066955) (lf 3162443) (lf 1130525561656688652))) (node (node (node (lf 1613957) (lf 1130514568285077542) (lf 1613957) (lf 1613957)) (lf 12684992669) (lf 131407143297191) (lf 136349911810076)) (node (node (lf 10537312389) (lf 1130534362850115672) (lf 10537312389) (lf 10537312389)) (lf 12027736546106338197510) (lf 8121147495) (lf 136351656640566)) (node (node (lf 10625756950164884652048) (lf 693636808134836246) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 14027399313) (lf 3326223) (lf 136354072559706)) (node (node (lf 1433647) (lf 909828290939273254) (lf 1433647) (lf 1433647)) (lf 14832853205) (lf 3342687) (lf 1130522263658627092))) (node (node (node (lf 1206988890464952324) (lf 134702523875376) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 864796144030826654) (lf 892973) (lf 8412535047308448284716)) (node (node (lf 1777815) (lf 8191020978444014092300) (lf 1777815) (lf 1777815)) (lf 14027399367) (lf 16712130745) (lf 109964048269376)) (node (node (lf 8338730055520019054755) (lf 972878684917268506) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12544200349672429731860) (lf 3277089) (lf 9371927890719907987540)) (node (node (lf 12819226795) (lf 882809992917844030) (lf 12819226795) (lf 12819226795)) (lf 140202699612319) (lf 3252619) (lf 1130517865746268182))) (node (node (node (lf 1695919) (lf 138002669437008) (lf 1695919) (lf 1695919)) (lf 106115624272048) (lf 1958097) (lf 126455380754476)) (node (node (lf 119857371898002) (lf 828753600296828940) (lf 119857371898002) (lf 119857371898002)) (lf 119860593516738) (lf 1126034063100707004) (lf 9150593972437638709312)) (node (node (lf 126456052375714) (lf 828753601907441700) (lf 126456052375714) (lf 126456052375714)) (lf 15101272277) (lf 3391803) (lf 9371981937213971415130)) (node (node (lf 12953460881) (lf 999913478834339920) (lf 12953460881) (lf 12953460881)) (lf 123709890961617) (lf 3359103) (lf 137999715434528)))) (node (node (node (node (lf 1597587) (lf 1103489671851704356) (lf 1597587) (lf 1597587)) (lf 9076653868811560468630) (lf 15369543845) (lf 8043645193033766928412)) (node (node (lf 10403094675) (lf 1130517869235929162) (lf 10403094675) (lf 10403094675)) (lf 125908377215173) (lf 2023603) (lf 7822284278442500816950)) (node (node (lf 4228112411) (lf 891794094777696276) (lf 4228112411) (lf 4228112411)) (lf 16040714439) (lf 3449251) (lf 126458065109076)) (node (node (lf 11068532859376786292772) (lf 7969903257133114802212) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 9224371956933029675162) (lf 3244369) (lf 1130488178797658132))) (node (node (node (lf 11074183301) (lf 1130534359494672422) (lf 11074183301) (lf 11074183301)) (lf 8523358271) (lf 1892553) (lf 123155772080156)) (node (node (lf 954848892909928580) (lf 666609712812425228) (lf 954848892909928580) (lf 954848892909928580)) (lf 126457663258823) (lf 7986798647) (lf 123157516910646)) (node (node (lf 2617548835) (lf 828753600967917590) (lf 2617548835) (lf 2617548835)) (lf 6107603027) (lf 3277077) (lf 136354475212896)) (node (node (lf 7449485359) (lf 1071957877524906022) (lf 7449485359) (lf 7449485359)) (lf 14832803997) (lf 3424613) (lf 137998775877654))) (node (node (node (lf 774704907479523460) (lf 1130517867491098672) (lf 774704907479523460) (lf 774704907479523460)) (lf 9371810785588483047582) (lf 15906676909) (lf 8265006130714777223212)) (node (node (lf 14564139157) (lf 7231817308207136849932) (lf 14564139157) (lf 14564139157)) (lf 14564270277) (lf 2056411) (lf 1572928)) (node (node (lf 827429) (lf 972868784883023904) (lf 827429) (lf 827429)) (lf 9003002018649834406084) (lf 3457321) (lf 9372062998708729348180)) (node (node (lf 16040583343) (lf 891820490707484740) (lf 16040583343) (lf 16040583343)) (lf 9371954918371161129118) (lf 3449251) (lf 1130534358420930582))) (node (node (node (lf 3288473613) (lf 138004682702958) (lf 3288473613) (lf 3288473613)) (lf 5033730115) (lf 1941681) (lf 8265096202707324796972)) (node (node (lf 15944730714125) (lf 7969759128750899150860) (lf 15944730714125) (lf 15944730714125)) (lf 6376005711) (lf 1720444884563640382) (lf 126457259802696)) (node (node (lf 19864535076) (lf 7231916400593078714404) (lf 19864535076) (lf 19864535076)) (lf 15101272265) (lf 3440961) (lf 1103464381473275916)) (node (node (lf 100067571941522) (lf 7305793463174249873470) (lf 100067571941522) (lf 100067571941522)) (lf 123709823844560) (lf 3539327) (lf 16443179040)))) (node (node (node (node (lf 1409392645) (lf 1130525563267301412) (lf 1409392645) (lf 1409392645)) (lf 16711688377) (lf 13208400242012121219142) (lf 109961632350236)) (node (node (lf 14161240211) (lf 1130534361910591562) (lf 14161240211) (lf 14161240211)) (lf 1026930679425286276) (lf 1859795) (lf 9371810780636921724982)) (node (node (lf 10671579287) (lf 828753600833699860) (lf 10671579287) (lf 10671579287)) (lf 12396644407632502259728) (lf 3244301) (lf 1835104)) (node (node (lf 103915460059277) (lf 8781623046772594769956) (lf 103915460059277) (lf 103915460059277)) (lf 1810525) (lf 3490133) (lf 134702523645972))) (node (node (node (lf 319495) (lf 1130512369530224682) (lf 319495) (lf 319495)) (lf 69823216672815) (lf 136354878750920) (lf 8486484144393913319452)) (node (node (lf 1252030385236402182) (lf 6493920523659648335884) (lf 1252030385236402182) (lf 1252030385236402182)) (lf 48933166964805) (lf 17114783975) (lf 8265123229802647207990)) (node (node (lf 11476967587) (lf 999900282413105174) (lf 11476967587) (lf 11476967587)) (lf 14698569923) (lf 3277079) (lf 139653278580836)) (node (node (lf 4228243495) (lf 972878685991010346) (lf 4228243495) (lf 4228243495)) (lf 12913153249393756454942) (lf 3424615) (lf 134702523662358))) (node (node (node (lf 647185) (lf 1130534360165761072) (lf 647185) (lf 647185)) (lf 175926223028272) (lf 8523735119) (lf 109962706092076)) (node (node (lf 6107144219) (lf 101164465258508) (lf 6107144219) (lf 6107144219)) (lf 1712329) (lf 2056413) (lf 126456722931776)) (node (node (lf 94569074278532) (lf 114361557975072) (lf 94569074278532) (lf 94569074278532)) (lf 9003002018649834291348) (lf 3375413) (lf 126458870415456)) (node (node (lf 4362477613) (lf 1071964475802632260) (lf 4362477613) (lf 4362477613)) (lf 53332690018385) (lf 3219847) (lf 1130496975293464602))) (node (node (node (lf 5436219409) (lf 1130517868430622782) (lf 5436219409) (lf 5436219409)) (lf 14161584323) (lf 974947) (lf 125355869110316)) (node (node (lf 846763051944411276) (lf 936849886958714892) (lf 846763051944411276) (lf 846763051944411276)) (lf 7449731147) (lf 140203773386943) (lf 9371900862525073948744)) (node (node (lf 368683) (lf 891813892295540772) (lf 368683) (lf 368683)) (lf 1794139) (lf 3227973) (lf 1130496974353940492)) (node (node (lf 1499191) (lf 7969885257028256448574) (lf 1499191) (lf 1499191)) (lf 843875) (lf 94568469331996) (lf 138001997414432))))))
set_option maxRecDepth 524288 in
private def p19860 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c9e26b84d5046e1b0a592c47110192c8e42882010f792c8658f87ec833304fc0cc4b1f844621322bfc5cf0afd2c7609f81a88b1b15cc2c64b1b8336061a563cac700c52c6629380629453018c1928a290a4906660cc818895f72bec0314b1789c2137c26b81c703e2019404180eb162b29a404b81088adf17942b74b138b3615cc2914b1186122c3e13d82b0961b00a40408058961705140e6818a96130f741e84b07838e05aa582c4c71607136c2e985e50bc52c062b285578b92155a57fc00f00522bf608480ec94ff29fc0984afb8b8e14aa579caf303f52be653281fa95ef1384069826a95eb087c1354af38ace15ec2ed8af094e7071c5394af1895a131a2d4c5e50b512bbe25884c68bab175c2ea452d8a5a018a576c7e3150e1f0a575c21904d52ba619683f68b3b17942ce4ae7831620ea572c87d05fe221a571c12104b12a1e08f8a8695c3135c04b80fb01d917be2f885ef09f12b7e3ef84450fcd2b760408ac495b7025c5474797885611aa3bacadb0f2e1dd407987788f2f03e407a879695b71e643ec80f70ef52a8626a8aa108d52b66400810f0f952b5e09483da95ab135c4208a47107d2b4e09d841d02d1154e2e78552902306540c8881095a301ec3f84513807a144a567c07f00c515b62f8856c959b01b412c4a6594ca131a565c82f083a223a28ec5df0a39286624284db1432172a28cc51909f12b2608680f500c60134563c5250bba146a562c02900ad2b0e27084df158303240814107805200ac0834abf860e2ada55ec2ff0606223a55dc52900c52ae62e78588905b00fc020882c956f135c1754ab589c2135424e8491042609c41284ab390a62ac613c82ae955f135c26a83da955b135c17f830310aa291c4294aab805a28ca554c07f05f21572550c2f10ab92a5e1838070915f22bc03145138a26018a513c5cf0a7922be29e85cf0a51144e289852a8abb018c29681e10a2b14542ae488d8bba14e243bc0290f6710dc023441f883e2a8426f849b091221dc014804705b60b8406982df101a223445783570f6622a45138a8b87ca0d2c3a345138a2614fc05d4a83822a02ea285c21904e1107e3c8880d00ea142c426841f0252049409088b10fae1fb401e8a7d15062a5c0c08062883f107c55281c909aa2a2c12a4aa78bbe1512285c791083e2a944068075150607240c684d709aa06640c58821002a00640108a8f0fda03d4025851b0a16150c553825500da04a409282ef11621f5c44f8093070a0382553c41f15162a9627084dd154706a40d681cf15392a8620f84e109ba1354032806704aa07a404081a9153f06b454ec13f031516162ee8584883f107c43b4a9b8a162a662a4812e952f024c01e8a92952b04b453fc06314fe1522546c4d701d5107e26a8a8d083e217c1338255152301940f8441f950a213420f818f104206445488790952714a4288c5110a7a02f2548c03309c2137c040815f00ae00540698103151f04845344a8d80ce2a14426841f0392217c0c7882103221e44019805700d600cc0af801514d2034c27084df020529e62a585338bbe14ca20fca8f10ee099c42f8a79083e13540b0882102e620dc546820704b12a3e53c84d504aa2a3620f81d3039220dc42f817302c22082545c26710ed2a2603e88a88b8717942e145558aaa018c28a852c950f135c5404a85839e061a0b0c16100220592541c10b09ae043408787ed0fae2a0604d80ee94ff17742924a7d89ae0c0417e8a7b912a291c44f4a798252048443b880d0fda22c427084df01b2034c45783f10f66040c1f080f30c0929de032806704b129ce09e816a883f10ec20f8a7314eb138426a804701b20194033808704e20952539c4dd09321224016802f083129c60438a6d805e011a509ca130989107e21c841e8d0709ec15a4517802600640af441f8d0610ec45784d50cc61a4c219868f09660ffc53685f50a2e16fc20f82c1057e22a44468a6f805e2882536c4d50d2608cc27b4a6b89ee14662f785190bc3178426d4a6989ae03ba341c2330d05285618a83da8d0713543418253895a2852128c25300d60942533c06d04a9179e23085028293179c2b64147828e052425244f9895a13e2532c5d30ac317942b04a638baa145c2bb825e94c3129c10e84d294bf04a412a806f07b1297625e84a70436134a52dc1430035296625a84f88ad317c42b44a578256098252ac0b10205294e2f785e78be2157a2b1c4db0bce158a528c4d50972140a525ca4b0949293e2eb8562949b07bc0f3807088db11b42774a4b802a005c2024a49845a13ba4e6c00f002e0a72481c903032a2732523c30f05060bba522c06500d20f4a521c4d5148308ac2774003800a000c00082f505820aa405e8a3f8b1628f62e3853e9477136c2db85e78bae179a0a1c1410286129251cc30f056128de18c8070946b0bcc1914a3385be011a518c4a70972134a517c087008d28b616d804694571614514c5dd0b25289e26f83f6944b0fac2774a2384fa0b9a1eac309058a09ec15943d187aa01b41e84a2181120b540234a1f86120b3c15942e7860e0b9a50ec309059e0ac250dc4db04be178c2f28574943317c42f04a1783a2061a2dac4c70816174c2f285b4942b131c27b8a138ba228462f885ee941f027c07444c989621322506c33b067a006a367c6cf06d21b9a505c16702e9) (ReplayFast.packedGroup 6 0xb3c56186bf002200a40c586ac8d7f019402346ad844621343bf87f316da212205cc095024e0124153806b018a02e434ecb77031502e611180b88c7f019426f84d709aa00a41e8804707830ddc1fb413b89c2137c08282230fe6208c3bf87bb01ea080430640b989be0fcc26b84d510861fcc56a884907c61afc11d876c809302544168471157a012443e882b083e21ec09d8279083a02e43e18093088a20ec3cd8199102a0084006850d0bbe161c55840b9905611c420f887b083a124424c843109c2137c26b80b916861fec1c2844510761e6c58d80f5020a18fa024c47b092202542388499086201ac24e84d5009220bc44f8acb0782085c3e582010d96088c11b884116e21a721e0c89709be1354093880107e622741f184f30ee101262388b39092212741e082170d5a012458d8b210d821df42228b608efb080411187ba8d83088c36046ad892212642188abd105a138426f84d5020a1ab43da877d0fe203d4306823b0c611ed659b88948d5b088c3da43c1812a11c459c8abd105a138424e8491024e088c1e08199019a083c1358699070a207c453880b16361ab43c743c1878221223dac8a916b62cc440686ad80f200845644095812a07140c58b770fae11c43f687dd0fc6127424c849108621f9420e8a15042e1ab43da47d7812a07140c58b77012a05ec3eb879b03322054010882b007e11c4572887d167207140c5813510f609e450a87c301260454006850d0bbe149c03180750ff51f5e04a81c503161f5c5bbc0870022203e16980468faf11c459c8095038a127424c84910862285410b8b7f16ee1f5c41787cb113e2b2c356c2010d591f5e0cc81c5030e06340c58491093210c455e882d026a05ec3eb8895166e2d84418880f00f2008456487f0966f135410087c9083a08ec3a1489589aa1ab422d86b08faf1f5c4548b5b166222540498b3696ff02540e28471010e2dfc0384a1989e228625bbc08b16e70c2c0384a15812a071450a818a966f09e40108079009e143e006850f0a3d285600a849d0922033410780c68d872b1c0274095812a11c456f811710fa211c41d4095812a11c45608471166e02562388adf093a124404a821709ae135441d884110461eec42682010d820a9c50a86c296df00a402346c389ae13544248ad509e61b0a360c84d09ae126424884d5107e10c45b786c10d962d361c3838309e2110c2208a18812b02542388ac1166f088c56f4ac190fa211e222841e8edf225c03e88008a8b21fc03e87fa8783213424c8491107e10c45b78b36812b2104238884d05fe208c01f80870fbe2c9c27084df0fe602541e0806300ea1dfc0148ac100b10f0626b84d507b614ac2e385ad0fe6213417f8087104620ec42484f3070a0f041f1876f169902563f98841109a0bfc411803f164e1264248809500c601f44218b7706160c245b7884908622cda04ac84d05fe208c01f85290b9e162404a884916e60c2c13c8b6f10860aac16080cf108d025629585c70b5a149c2ef85450fe60bfc41d84f3070a0f041f08094964f2c9c0dd81b910552c9e593883a97130f8c19145378b8e14da5c3c2f105f610bc43d4b8584ba04b25becb7d0fad2e0e42a8839088a217a59fc42b02d92cbe5978b3f10712e06222884296ff11ec18d4b7d888a1eea5b7c84d083a208a593c1bf10451dbe26b849909221354153841d08621dbc2798b6e8d332c9c34c4b7b84ba1a62556caad10bd2de62c682a894f703c402c4095812a211a447c2f105ea0be41798a7b085e223a5bbc843061220fa5bac1eb00b52dce4248315107d08f608b81191109060618e84df07c60fcc26b84d50eda060411e883a96e307ac0c34b6f914e21240458b6496db03d43204b6b8b260c925b4c58716cf177c2c84b65838a01c25b1c1ed00e12d864118b1b0ef91e6e3c18b1b1075025624e8491012a031c068820e812b045c0378015011a02540c580e104461e6a549ca9300c50ab60ea82ac96bf082c12c42ad85ea1354235841b055928ae26b82ee855b0ab4515832496bb071c0384b5b909a2c6c3c8442f83aa10ba3cbc4d503aa1e5a5a8c11716a12d6603783da96af0c2c1ed4b55836a06fc4124b5386320f6a5a8c0930402144a58dc1c51635221e2218a18883f107c4434b4f89ba11f23adc4d709aa20ec424884d09e61d6a55fc84910860e1455f8840969b14ac2e385ad107620fc3f98849109a13cc1e083dd07c60f844218847059a0cca5a5c52f00c52d263eb82ff0f95143e2e7850e96572cac5a44a7b89ae29ea56acad5070a21225a4c83b037a221a3cdc7f301e61e6a5a3c43302c52b7e56f87ec8c83135c26a84f3070a1902595c1bb16552d1626b85970b36173c2b985890a5e0aac031827304f206ec177884094530f8c5144ab796120c92217c4d5085d223e55b888e8407080c50c4abd957a225417d889e9687221409387c2968314940314b3f965e06d441d4b3d88e21f8259dc4d705fa0c0443e8a4710f52ce659c81c1038620aa59cc837037e221a59bc4d709aa20ec42084f3070a1dba59ac18d030d17362f285cd09092cce09f81ac964f08d4593469989ae135434c823b0dd92b9e0f5826c827701ac09a813b15cd2cc6426819910412cbe0dd81b110a12cb6036806b09aa0bec17f8893116210be217846a9657070c4264b2987c60c9253ec30514f9)) (q (ReplayFast.packedGroup 6 0x4c41678b6f0fe6138426f84d709aa041430b877e82632c2c41c87f304ba110c424807b05fe045c26b84d5107e010403185250bba152422f813107a1117e41c87f300820974221884909c2137c26b84d5020a2c243eb444389ae13541c2864088830bcc17f88a8885f025405c8b4e847b019403483da817311bc024809509c209b4585879706321b0204ac09510fa0124585883b08e2211a04ac09500922c2c3f6409588e2012405c809508f61114101ca89101902560438b0b0fe601f403a8843012a1dfa05cc47b009202e4238811704462c2c59581c7109a210c17f8203107e2ddc216816c8407021c26b84d50082018c29285dd0b262adc58582bb057a011c017883c8303060440280790ef5060603e80750f1502e60248b0b047a02e443e883b110a0e14423888505fa1fec585847300a221fc2a2887b03020f8c02080630a56171c2d683be8173012458587ed009211c458580b9027722c4222884881730e141118b0b0eb502560148a3280a30c5c217404980a21f743f380490fc62d543f087d9017202545a740b98fc61f7405c82f3012a1fa205cc07b022200fc12e855d031a05fc50b87de812b02240b98aab0fb5014604a804910fa014420f8b4f088a20ec04484e109ba0b7c5558047002200a40d6818880a3214441580b900a20224101813a870f0744235438380d60f6a101c4d709aa0cb41e8419d805a011a09dc173008e00b440a4051863221443fd807b021a20ac0d9803f09aa21fc35685250bba146c557806b00ca11ac43b87b30f06007401680f500a213c440840b988de1fec086885100f600fc0d9888505fa018c29585c70b5a0e1443f83e3077d025604a804916aa045c270849d0922135413680b900d604ec4178855113e200401f825d00f617f444e8127042e1f2c100869f0446117c4208b350ab904ee05c806b09c2012413680950276049c31f818709e2067410187f10fea05cc3f74203831a127424882170d320e0c1c38b55022e1b0c12e807b05c61bac22184410dda1ee4101869c8ddb00fc2ae46eb906e05cc41046c3893a124410b882510be2c8c34e86b189aa08dc358469d8d320e0c1c384d50d8518fe24e8491042e13841368b55170618fc11187f28c7f1a6403d82e316fa2c7c2228b51104504ee270804904da04ec3e140b989c20124136809516aa045c26b84d5017220bc42a889f100200fc12e807b0fda17f444e869d0c7e0f6a34ec855100201ec27084df09ae13543c3810509e203d4037861d07ae117c1ee8a7e8bfb200444f811709ae135453e84f300c61bb429280df0bba152409640b98092025405c85fd0d3a04ea361c4430882286434f469d89ae13541ed84dd063918fe01f806f0616061c0c6819d155205cc40d413187ba02040148a7b026104ee270804904da025431f86c30d3a04ec41a46c389c209b424e84910f76202a34ec08100521384136869d022e01ec01f8b5505fe018c29485cf0b121384136813b0d861df45a746c385fe00fc4498279083a0aba34ec49d092222c41c287b48c8313cc376463f89c209b426f81050c7e138426f8105101a202c1c286410d86034c3ba463f89ae135412e863f02761e3c30bc0f50c2e2d3430e463f89ae22c43c8838501ea185a2fec4e104da2d5408b84d709aa2094556885f027621742fe802901020f6c01f830b062a215c42986ad04f2107429485cf0b12011c15d82aa8bfb135c26a8b5909e3138426e8a9f030d04ee24e84910f7502e6024809509ba076405c813b010201c418ec30b08f904ee024809509c209b45c184df020a088c27084dd03522d5426b84d5109a208c3f9877f007e097407a87d70c2e17f430e83a1070e113c27888868173088c18e4095812a07440c5813f009202e4417885502e6206205cc049012a07440c584d501720194036846b00221eca05cc4dd09c207440c3818b027e06b405c8319010201c205cc4e104da137c26b813b010201c418683f30c7e20c43f880b9106918fe270826d093a124434e82170d320e1431f469d8c7e0e1406686c28c7f05cc40f413b89be135c26a87f510ba02041c28071061a0fcc42b83e30dd608dc3b640958fda135404a806d00d611ac032869d0c7e04ea3bec2cf008d18fe237863e82771274248809500ca01b426a806b08d61a74093821702751a76270804904da21dc3be431d89c20124136831d0d391fb61118840812b025418684d709aa0f6c18e47d7822e135c41c877f0fe603d403b825d0262185c2a782e315f50c76024822306391f0e24e849110ba1eee1c286c30f361a6218ec4e104da0c7424e849110721fcc55f87b596f61b0c3cdc0cd042d1df627084df020a088c26b88390efe1fcc42480f504ba0e1430b477985e62b3a361c4e1093a124410782690d311b06111869c8d5b0bcc031807f00fa1fd234ec4df07e6135c41c87f31092210c05cc25d070a0f8c375409589c2012413684d709aa2d4c11184df07e620e43f98849108609741f186da80930254035810b00921f8c3f387dd007e06fc05c8adf0fda066458d818705fe1f6c3bc818d00421b0c03a87d88173076c59e4049812a01ac02480b90d5a1a7441d46ad817211c456040b98092025403580b904461a7442040b980920254035869d012a127424880b9042e0124032813b0052203a05cc4710092025403581270172) (q (ReplayFast.packedGroup 6 0x3b40358065024605ac023813d034a016c08480d500a2080c3fc412d885e2a1c00a809702d6036c033809585c2011a031c0b90092037404a8b0b165e04b4576887d0ff6214401e810f01a601ec3d1808f01b2220c0318123083e2a4a031c04901ba2bb43fd80b910a201ec43e842f021e00f45858b2f09c2137c54680f102120714040887f008e288416782bb02ca21e443d806304ee2de4297412d89c202e4136804909be04cc42a880101a601ec12e80d9113604b4091889d07e20f84373412d950e1f2c3d3808f007a200456c8a8d01e204b4288854c826702e404a8b0b165e13841368049085e034c06c8051007a046c099806b00ca048c02382bb083e080c3cc808f0559080e26f83f102360c3403d825d0405107e17e8b2c840700f426b820301da03c454a430d89aa216c42e83e10dce08dc3b14203807a0054046816b02da07fc20d80bb0a7e171c295858b00c6080c03d82cf156504ce02480b909c22c2c5978051023600f421784df09ae2a340778109011a020402382bb02ca04cc156c0bd0a7e171c295858b0406288416787fd0ffe09dc154416585e201c40ea8441059e2af2099c049151a03c405c8b0b165e014408d803d026601ec12e8a948267012427084df151a042404084d701de023400a80b916162cbc5c181d500e205ac18681ff10ae01f4289405181722c2c5978049150e04cc0b282fb169201443e44133961601043e4805116f9025605c8049150e037404a813315da21f441587fb10a2043c21780d300f606cc3d1808f01b20ab45468123110a2cec54942ad89be220c3fd882b0366043c04a84e101e204240408047038a0b7c43f41c580f61de41f28a9b0a4904ce0248a87012a1274248821709c202e413684df0912126c0e2882f10aa2b6440087cb085e034c100807b04ba1e9c09880d90a720d6444d85dd0d2e15241a5813311120f945108896838b0124543849d0922085c27080b904da1a645aa809505c603640b2811b038a019403982ad00c5071602480b9150e1274248821709c209b434c82e301a60364217804705760b7c543809516aa059408d82030a4a14a42ee85cf0b2614f41568123083e03c40e2808f0f3a1eac3d787b107be0c7c03d8798883f046c543809509ae03b404680bc855b2a1c04a84d7151a03bc078808d0389080e356806310ae01ec40241c58236149429485dd0b9e152429e80bb040220943f88ad11709059654387b70f7a044403d825d00c614942ee8549026604b43e983e101e21f540918a8c8263023c05d40b981720124098887d10c22c2c41d816508e6211a0b2c0dd15da10bc04380d30f46023c06c8883008e0aec3fd810f007a2c2c41d887f0a8a0bcc1f28165160e111400a841f14d2014403682ad10f5059601e81ff017604ee29c85dd16d504c605c81c71616012454384e1093a124426e813104d6084458b8a73160e05c40d58011002a106c5708083008e29a406d82bb00da042c09182dd05a221ac34c82e3027600f43fc886f10ce21cc03e8b45165104ee54387cf0f6e1f543e4807d165201045a24131817201240988b07002200545348065008e0b7c02480b902622c1c00a8a690246004403280d90216135c07684df09aa0fcc09d8801113622741f086b704761d8a09dc047057603c45858a8708e22cac5be803d027504c605c8b0b00922a1c0ff8087085e011c069813115b221043e587a7037600f404780bb0a7e171c29582df150e1f2c01e8ad90ede225c44780628263021c024842f008e0b7c05c8087009210bc10c8b1701a6036402382bb16162a1c27084df09ae135426e83f708e22cac21d82db02ca04c41e881ab00b200f408d80f1027704ec0e287f3088a2c920e2c441038a080c03e8b80838b018c29285dd0a92164c0978b2907c2228a05cc049017221f427084df09ae162458d81c503160054076810901a621822c4c42f010e011c15d87fb01ba2bb40878a87012a2c9c41d8445083e11cc43f854505e6018c29285dd0b26218417980d9110606061f2831e81730124543849d0922085c27084df09ae02e458d81c50b1102e60248a87093a124410b84711672138405c826b030110be015842e83032a1c0c0886a8173021c06980b9146610be27084df09ae2bfa0c0cb7d0b2210ba0b2c4e109be135c0b18165002a068457e40b981a6021c0c08029008e02e4043802916e9060627084df02122a34091810b150e138426f84d709aa060408480ed011a17f44178801113e1f2c3d3889d0f0e080427980f90c2517f604a8b7d0882018c29485cf0a7a02ec2c8c2011046111441b458983160054076810915ee034c293c7c1085e0804414442f8d621a52098c4df07ee122424d83590f9e1edc3ca87d315161f1205cc43d0441025601e803f0f7101260248b0b012a1f9c56f80510fca0bec13c80b916161f8c3ec811100a21f9402087df03761f8403d80630a52173c2c4825d03aa04c409e816d08360aba098c7e100a21f9402081d516161f7c3ed818f08562a8205cc09500922c2c2388ade812b01245858095017221f441d8847170e1fec086885100f62c2c597805110f6010403185270bbe164413c8797063222141c282e48173012458587ed0092025405c842f044604c2278c0891465117e09e81628887030c0504131811213841368b0b165e20e442687f304ba) (ReplayFast.packedGroup 6 0x23860aa84510f7523760e3817091b70054007816291b304f40b748d58946084a443c08515890f5e18c812909fe0f5a3f3c037016d0e4644387e71295027e04f83908b9302042e448b186720e5a27ac4ad09e922be13b82e4915310a441c463f84aa18fc12748a782a6055c30342a5876a0a92451c22d04d5227e249848b0932127c0a3889d838e05b21a6c3a3066e0d3227aca1309e9226e53184ca912f0e4c0744895821e01ec3e7489382be0d72447c49104d9222651f82ae910f03e407988dc910b047405e488390f6288a43fc23710cd21f607c8075009921ee3d1829c90f314d42a345c5803e01d42e24877893e0b8a439c195009d21be1dd83f090d711ec1fb48678bde2bc23fdc7fb03f5155e55c8aba82ef15942ab817690c30ff4226840a90bf0fec20445c581f2171242ec85d128e03dc472485d81f203cc46c47af89521eba42dc4ad09e913e611b84f881af0ce41d780d705c5215e13c82e48fbf04543ef485582ae07e23fec7fd0995171602685c5014d214e11581eb04e1214622b84ee909b1fcc0fc48498472296412f88478a8a17da421c3b109dd210621c8162907f127c251814e907b09d415f82a890770edc1864839862e0aca41bc1d316bd16be03480670b5d20d613e82ee9063130420c4391872203ba417c28b094920b60408046905703f43da45278a4e157a412c461097e0e72240c29107fa10221a7c481069d208e1da83f290431304122839a903f13ac136481b8472098240cc9a1135e11144db481586e60ab2217c4bf085d20460ca88f4901b0de4156480b86c2036a297c52f069920161e9841e9003116411984188fff244448280f511811ff62e9856103f51fee29f85db09891fe622c84188feb102c3f9c5290ac9158e2b181f88fdb174c2b081f88b430ff4205434f869e07ec29f85a08847108c25247e98fda1fa448980f711c11fb63f6894287130ef41c447f181f203cc46d45038a060d323f7c4ed04e11fb648380f911a91fa607980f511851f9e07b88e88fcb07340a2816c8fc7071c3f045e1889e05fc2f0856d044905360a5814d09491f8609e816c893716241178058826f00fc09b849a8fbf024c3e747dd8fba0f7c1f289688fbb28241f189668fb70c5c15b45ef8bde17423ecc1c9049d166e013859a8faf073c03847d5811e024c45a47d388aa016a3e7c03d15251f2e037806902da1f2600880468f8b047c04d80c68f87043c45780be8f8304840e7824e8f7b293c2bb47bb87f6102a3dcc3b507e11ede1d9830c8f6b025c07347b186720c323d7c45309dd1eae25382a5845e1154277429b8536004c15247a780760a92281c52f0a051e8e1d7833906b11e7619c82e28f3312b426247978806100400d479583ca2d8a3c8c46508c601c419883f28f1f1194038478b81620d623c3c0d702051e0e0f5847c8eff04fc0c2477d960613123bdc30b066201c23bcc1cf15c51dd6007815e8edf09ec16382b08eb700d402c46ed806e058a375c51d0b0d1ba600f803d00ea012c098888d0a35012e07c804a8d9f12a40b146c3876a0422360c00f00b11ade08f809b01cd1ac61bb83f48b9f012c2e7812e8d5b021c34fc02f14591a7603c8023009d1a6607380eb013e0d7a34bc03500b51a5618583d88c830edc277463f89820e72142c287050a129230bc215053917f618482b28be3118c1ce45ed85ee15622f5c12500e117a617080da8bcf01bc19945e58252093a2f1c03100b1177e09485c88bbb09d415445d7802e0ac22e7c51d0a95172e18a82b88b93075c51b45c7862a0ada2e2c5350a3d170613d85bf862a0ac2193c511064d05260fc8149044916e618482b08b6f0f9409745b386120cca2d8c47509dd16be27f846a8b5b006414f45a7894e13ba2d2c029010228ca2cfc5591531166e1a580a6834f069c1274591806601620d3c1d70739068e0d384eb0345163e04280588b13021402d428189b615141304215850209fc252420d841a125c10a458385ee2ca22bdc04115a515e636786e88263043c0984573806e057a155c04105550aa602082a8855f01041574169807e05a205ec03d017902fe01e80be817700f405d45718bae16fa2b5c5d70ad5159e2eb85b68a031794280455b8b9e169229ac5cf0a6915662ee8b408937177424d454f8bba163a2a2c57b0af1150e2bd85708a7f15ec2b3453d8af6156229cc5b30b6114be2d9859e8a5717242e245298b9216e2242c5f10909149e2f885c08a4b15cc2d745118ae6166a286c5730b0514262e385ac8a0f171c2d345058b8e153a006c5df0019136e2f684da8a0717ac26d45018bc6136a269c5e909b512162e58484801b1434006449b8a120032248c1cf03151226049803d150511061db8a54885f13542f3441f89aa141a20cc4d50a050e7626a850087371354282435989560d621cbc4d7072d0e6626b8398872b135c1cd435f89ae0e521aec4a908310d6e255835e86af12ac1ad430d89560d5a171c4ab06b90ab625384d28407135c1ce41e1850628e20b2c02d145d04ce0448aaa825b100414641018aca17242ad40ff8456069205cc10109da03fa031c25d03c101462ee85428093018c43580490172018c24e8491150e0844270826910c2149c0288b0b165d014602480b900c610bc24e8491150e0844270826909be135c26e869905c6149c585812d14d2)))) (q (q (ReplayFast.packedGroup 6 0x20b422984a90bc20e242778573145707ac552826c911f04fc0c44573845a04140848a2b0ae50e262f0882d071208b422981eb0352056c44743898df60e22502c06700de1c22344c12101dd0e261d8839f045a20b4219838904d608cc5024389873e08641c486890e891dd600a87748bc308b4416845309521784277849906ba2a3e08281091456025c56d8039009209f400d4a8b8e8e25a22f0c3b1073e114c416822d166a17841358233140a1b945458a871661281659685a9940a16a459845e18df61782545c74712d21cda543c36515c225a22f0c82d0bc2114c1168b35073e2cb22f0c2190bc116a643383bd0b51259e0088019150d1786229882d045a2cd41c4c39f140a0e7c1d885e10712259c06e8ae1151602e2502ca8f0e6d0e262f08af112ce174c57083891409178633885e104761aba59bc08f01792cd60f581ac96631784338468995b21a22547c74712cd28ae00c801509ae03bc547806d14560122398c7310a02174c3a140d1841e034410b475183a605b232bc1d708d5195618a82b289eb1b343a8865502a613d232ac1530caa195a3a7c6e50e9e2cb656c894b0e89098611b82608f7b1c143de81f881cb0ec41a080e5165a2cbe5728394965b0ec41cb80e500352cae07183968ea32b0437046d182a61b420bac15302e91d3e3a787509587019c03282548ee7288423e46ff9392260c0c789be8d972bc4349c5d30ac22b22348c36f07ed1a26365877c8cb707cc3b94589806a162227ac68909ea196c43f845b0d1d13d627a86708d131a24349869115b21bfc5614a2180ce01a4235477383ea006a3abc30b06651c360ea816c8e130ccc23e46ff874e1c6a377c3b7141a006c05683588dcb1c3438486fe8da7035405c46d194421d12366c6cd0da61b941b186ee8d9b1b341b383650da11c36386875706c61dca384c36706ca1c2210ac1f704292ca61eb812704192c9e07780b88e87131c578874290b70ed427745d58baa216a398c7310e352c9619f82e8933f19d41b3866084af019c0328256932f25cc4cb8445133d0dde1bb8ae89207240c4c746f985221be2591c3c9083d1e461da879107392c861db8358963f0e9c38a4aef8a7e176c5774b1b949a09c22f7c4ad0bdd282e589831e8edb16f429e8a0a8ea31db43a84b17928e2c0c1e9474f874e0e843a7465b88b6196a584c3fd089116860ab85a0960f05642d0c84d0b412c0e5288319128d2bfe18883d28feb1fd40fc4afd850a0ae257dc06d06652bde03781d11009161e18882ea8a6714cc2c3496592ca0e52576c01500320d0a572c31105d116a65028966871316a41c44a9f87760e6a297ca9f0a5d2b8e227864a95c3113c3324a998022006414e4a05889e19a21c4c33707111d1e227866a8cab0ef432a46ff8ea20da437f46e389620812366c6cd0dc51c160ef825e8d9b0da436646fb8e8e1c1437d874a8e8f1d1c54c87608d9712b425884af0d95280e18883131529259618883d892c3258450183e512c925861f083df12c1258e4b18a0107c6281256fc0a714f204ba56cc44f0ce52b2e1db8aca95ab0da43834ad3889e19c2568c0b102112b3e0a1815e95970dcc55f4ac982a607e2561c4af0ef92b063f68af0957f02c41ad4abd87421caa55bc72f07421cda559c08308f923a61db88e89513114c5444ab18dde0ea430d4aaf82a61a22556c4ad0e8712bc3a14aab889a113c3034a9b889a2a6a1b8c37106b12aa639983a90c5500ee1d78339007600dc171489388a6224a388c1df143514be29787108f07113438a45778aee0612176c45305d60bb418383130f06224a531c4550f0516ee53184c68a5f0e8438944818522120429785ba92570d9438f4577880624aa2b3c5670aed1cc61d18730954328241754a9f87460e9c394476d87460e9c3b64a9b889e1962358c32d0d612a661b3870089931fb42644a9589720e72544c89315110176019805c9527021c0f8482f851220ba544ca8905d12a362268a8c912700640098892951301bc0348a88951b113c3364a8b81460d3a544c1f11411224e145827d11252a1e1ae843b05392a0e1b280a5069d188e541862307521c4a541c3a7075618a2140c12b050129fe3f981fc869f0d3c3fd4a7d82e6097a53dc44d0e6529ce226862a94130c1c5044a69814a2be252cc30705d12956260839a94a70d943994a4f85060c3c1744a3b940227fc15e89fa88170ff42268a3b081528e60eb847c946f11bc1ce40df81be08a2519c089008d28661ff84af0b9a28622eac5d50be928b652984f68137047c04d80e894431fb42654a198ba6131a37dc3690df5285625c85f09427004c0b14a09862611f2496c1e9035917be2f784c4925704fc1ae4923924624b4279892a8bab175457849698a02174c57847c3807a1f0a2dac4ad0b69251e25c839a8e0b0d8c1b287049013251c1ef83e51011259e256877c92972c0c2654947900e0f8c4554913844221c22e7c0750b9d21ce01088728903113424047d3810a1f4a488c0790099012e00f804a8b0701f42c1457b837a15ea457c2f3115d241e091889690fb007c43e4837824a20da482c23914b1126e042849a826300f4098480f810e203a44fc4d701da005c075806d05de0484024409f8246027a212c425113d20b6014882c91eb0c640e880708edf0c543b748e981620b8a472c2451061) (ReplayFast.packedGroup 6 0x204c43a8865104e10740ab8764814304840504b7788fe224215cc31705712dd6589832096e712a4255829a96e31f3c2ab8b6f80160aa204ec09d01cd29ae10e820c921f0ed41bb43918722243a482c3b516b112b62568a6a9037206c482490b8376144a140c3a90501217642e890a902305fc4084b6d81ea04ba5b1cab905552d860bb81fc96bf006400b81f68b4311342d04b5b89b22d225acc4d509dd22960d5808300b11d2e1d485008d0b055c0a9868488ff11fc253874b06ca1c923a5c47f0e3e1394253872506c20d9c57486f288ff229425584a90e92129c3a5844d08fd2d5607c88a68d9b12a40168163027e058427384e3105a1b325a8c4e709c60b4c407882d0351229625484ab02ae1d22404c51d10f9200e1b0880910060f841f288a4969f0cc41fb4b4d96ce0b924dcc02713712c060ab8ac082eb2c040ba4641812e241a029c05303590e3e255822f0c810a26144838f05dd16b600885ac9693055c23f4b4582ce08125a1c24504dd2d0625584d7075e13ba59fc36f06b52b7e047810f15bd25061d683b501d1246e27484ed035113d601484f491a7246c4a088d2928b0edc171491b81f2234a471c1d103150c2618482b6908f1b0c1cd481b908e206a46bc8d701ee03cc47148d791ae03e44a2490b9216231a48bc5b9122b004c023490f919a243c07a891a9213242407a89149217245c07a890a91a7237c07988d2928303dc4a0464f82ae054c3274b3d805a2b3a049c09301791bb60a186ec9677024c0704105845a041259cc14d030905160a28b3e96230efc046837f01d124c60888930858b0b14588469187661a42596c00f16592cc609180e6965b005c14f42158032005c10a496394de0fda286c50d0a4516de03e85b692c325844b141cd828a07340b54b1b861e0a0c15c4b15884a1f8c1ae418185820602584c27d15c903fe22a80fe95e70eb41e283968feb07540b8447f95ce11fc3fa4ae78fda131a55fc2f306410a2e24f8397072a0a2c572492d89ae24b255bc24304dd2abe1158ae6953f051c0b74a8b860220f253ec2f5107929960448a3982522dca516c2fb04f20aa24ddc2c50b810476048810d01c102ee08e80ba937309d415f899f86960a4a4b9c2dd011225c61f6875691630ebc458496786e628c2496c3b10b4d23ee22a8a4291db08cc54f478b876e1e2a43fc47104d90dc61db80b106e121de1db8a4890e712842498212901b21dc1ae47bd889a2c223d7c4d50f5d172609485c88f6301dc439404b80ea012a3ccc3af0f611e3e25e821d1019155e01e85568ee3043c59b41e9805a296a0f1c1e903c601c235fc3ad0d7d11a625f846908311d0e05281fa8e63293458d84eb08f91bbe231878e8dcb072451c46d9879217c2361c249048e01c235fc3c507e50f9e09583a907cd15c6029892c8187030c10944f58102016a210c6bf0db1066611686c281fb0ce419e80ee815320b407e822f01520edc56840a981fa08bc4168453095210840d481ad027e13d4054819889eb20b422980fd045e10840d681a9027e0ed42b8442182ca108407e822f105a13d2054c85b0d86041454584d701521a2403686d185d60122366c165035106660cc85708be7100c47d45718352062c033806f03a21c2227ac453035606b41ae81e50806062a210c0fd045e20b422984210032105c1c4442181fa08bc4168453053a00440ae8389835606b40f2818a84ff02c41b783f10172027c1ac40fd886603f2114c237145a07e207ec0fd0e8a0e2436880fd8ae203f427a836108420fdc5378abe81fb0e242f984a908a610842b884f5105a2a2436684d710b6267c3a185d30ac215bc0bf80fd03f205441ae849f04520e5207ec0fd017208a606e822881fb00e407e829d04fe0e52366cad90e6117ce1c484f50ae20d8421086cd0be5065e0bf81968d9b0fc41dd887e8d7f0e8c36a44218ae210843a28ad50ee22abc2bac4af14c9108621085750ae20d8405887a28aeb1bec2b84421871215c41b084f50aea2afc2104575871215c42108299052a15c441686bf06c215d400a86ee8d7f02c405c45758d7e03ba210c6cd0a5e1b942ba84208cbb0dbc1f845718ae21972293c17f1592149c2244571871220b43de87990ba615bc2b888ed0ca11b46368842091db2bcc4768afa8f7b19c4368c6e1046e1a3e0a987bc8cbb1b4433945f78ade089a2bacad3156e259c28085748be71b2c32845718d261e62210c65d0d1e08dc25983ff08b613dc2f985f50bee15842b8854503f229f42104967846e1c1239bc719074e1cda47dc45312cd23de2b9847c91db037405180b8902326e4408897089e726fc4e481911201064e4e789dd09e6277a0c7c18f137623ec0c98978831f23b40c7819511ed23b6476819112e52bee11b82269413114c5048a86955f2abc0fc4adb806e0422548c3a70da92a2e2778b1502092a1e44982e88ae701bc2b94653889e194a27ac3b7076a1bec27a474f82fe0892372c6e5150e2a2a27ac3b507120edc1d8839f086613d22d4c06515f513d63a784f5046e16a2547c983120206544e4417983be05e2515c06b152115ce03481f0871320b422984a9045a0e241da885b020a04242b98adb15cd0e26116882d08a612a41c483b709de28ac22983b70ae5244644982ee8bc3008c4884573895208b42778499151e15cc1ae4389845a)) (q (ReplayFast.packedGroup 6 0x22448b41a1828a06f423788d105be082445988b703aa233c182810f118e13c4008802f0aae23140d0827511760abc20d85550f85071618981c4827309ec09c45fb86220e4c17745bf80d20ac22aac1ff02dd154e08987ea8a4b231c15d82e1119a20f42c14513918a231c13a82f500820aec3d48009062211c446888b7010e1e145ae8b65039222ec45e88c3083a04445b1855488bb0c5c00481c583961e120d9c03f02260bdc1f287a9001206cc0e28b4b0fbe1f3c0788525162222d20eac32101120c2c00481d5117e2d743e688ba83ab29bc099808906160aac4638009118a09d415f80711182051445b807b11720334459810f063a0c0c46881d502e622ea18ec55705510aae2df801309e205ae009880f117e051445b807b0506232413d88c5002e232c179831d119a0f94161831f0bf616542c98b670ab21a6c457810d11860dfc34488b482d300240d781b70f0a22fa004c00905761f1c4658065118203644668a6d0586231205dc2d103c100263e388cb001205ac22e40098f8e232c08588b70012230c0928121025222cc3ea88cf017a212c2a040098f8e232c3d482ab116e02ec45d803f021606fc00488b3024e1fac4674009817622ec01f87c711961ea408581bf1576154c10081690012144a425c5110b051ea603e88b68557106c0b588c705a605ac463806d056d05ae0b588b30556033c3d44845857a17723d4c7c7119605ac45988b7024e233c1f188cd07ea0b0438042ab8f8e232c0b588b3021602ec45d803f116e01f409288c3037e049c46782bb0fd505ae19088b70f8e232c03e884b017622ec3d4816b05551f1e05d88bb02661f1a3c9c0d9119910c60a6818a8557080446141bd80f622da0b5c10b024a048445987d5017902ee21880bb00d605c4216806b02e210ac463806b02d600440328047039a22f408588d1060606f415d88b705be232c03e8b7081771e4c20d842b085a2344463830300ca1a7c46281ff116e02ec46582df108a230c43a807b0f8902ee181827500fa0af443a82ab1186162c0908129147a1f5405d88ce8f270194035816d02e2004400c81ff008e22dc170869f0f260b7c46688c5118e232c3d48a3f14f90b3616681e090eb070c18187c290d30494063484b8f1214442a0483d85ea165c55c883c908b074c04488b7021e29bc02388c5002209d40b6841b111202fa3ffc2cf122a287a3f5c2f714511f36044819d0f8f22e40b987c588f622fa3d2c5590b251e4e169842d0f960aca3c2c08700e11a6e08881b50ab115560dd8aba88bb0bcc17c88c7119223442148b1a884f0a1450e4377850628720c0c3770302109c45f418180fa09e417980870aaa233c22e8111021e043446188b3116a033c46685df030223442cb8ab9055610743e2820b1175117603e827905e611741558ab90b2e2afa22ec32100fa010417981810b26156422e847111a1155603e82f307c60c7c2cb8ab91459109e213810f086308244594427828a0104179807d084715642c9831d00fa1e244664145835e06c40d981b7117a22ec0a288d086ef0b04190428986220a22190c8cd063b036446042f183c22322104c0cd1181068620e827506060aba0cdc427084504e616488a882630d643c587b4818301c4377831d0be102862288672812b234c3ff408d84761a6a012c3b11655000e001802501b211fc403402580061fda006c47f1039000e04684a7095607b40f5800303fe0884006802b0192011c05b80d50f7e0aec07880a1021e11ec436807d07ca16dc2a885110f120c9443282f3149e21a2006c47b03d6129c00181ff04421e7c0c6800d0f0221b401287bf019e11fc05040258096148c28885210a0a03e400f8075094e0884255810f0b9e16dc1ee80a106fa0b4415d886505ea0c82006c1eb000607fc0f6802908fe025405040038006009400684e703da115404a8029161606aa012c02d0371003606080d3001a11fc3d6400d81a6129c0f580030442081c104818d08fe1f442aa8881007a043c047813103360684416853b0a82211440e82bb0a2204e41118025001a1fac1398377114201f42c1890b05e222aa1bbc47314b222b42228898837312a422f4003800606e423f88328373036441340038006033c06680c188fe21c2001c18d0372000c06080d90f7e1ba406a80d90f3d030606c878080070ddc0dc808d03d606343c9847b000610c406087850f8e1ba43d240c180fa1e242cb8595144e147406087a9821e02fa001c4ab01a600ac05b80f10f021efc432886d021e0f9400185ce8f27121c24780a10aaa034c109478985ea06021bbc1b906ee034c06c818d08fe15563c687d10dd21eb2218c7890f521ba43e6437789ca121c24781ed031a084c3c087bf0dd21e7c01580d5008e21c41bb82cf10da0f9435441b98f26066c238847b037200a45a841b9837212a42458487094e10c421f82e108fe15522bdc08f0a25155601f8845112222843e8857b05ea01f408785548f2711c441682e108fe22b20dcc1b90382212a178c2f102461e523bbc039016d03063c9804b0eed02862538912811b12a446d800f002a07b40f281eb008e11ec238880f086e0b840b680a10f2a0bc443a808d094e088406681ff08fe22843e888ad1066201c0e0807d021e144a050c4a911b6121c24784a7091a030443a822101a6028410b48758952) (q (ReplayFast.packedGroup 6 0x1c6a5a3c3ab0c552d1635283ab0c191aee25886ba96232c440d24b358f5e02a2595caf70f45197e227865e964b02140d444c982a613222f6c3ad0bd92c8e1b3874895b7092c26083b3149e0dbc18e483d845e20f22e5c2b90b960e720f1c1e3045609b2019c03315b5092e1258465106123b6476873484c7098c27745eb86620cac2f54b1b8432090c062c0c504192c4e3a3836515c12c462c881a894af100c0554a4f8982093452748ed874e1c5a1f3c3e711da295a585c3ad09dd2c1e3f287e103492b461168ad087870f0c0a348b191620c4457b4aff80320612519c0db005628ca57bc339075e1ea62f6809707291e6e11587a8865f12ac26b833909490ca6194832f00e1083e3cd820e95e700cc05c4aeb849601c202ac00f00aa235255fc09701d92ade410831911c9030e0fa80c2956709145754a83848601c240dc3bd10351ee63dc886695030f3c4a38121116121de255887694f313044108219079a0f3c5268b428f7b05fc3de46f5941a0d6230fc61f07521bd252dc68901de293e1e5839a949703bc0824215842a0a7a425c65b0425156e5af855a84ff0edc13f884b01620dbc49d83f707e200d404f89a6903f0f2c13681ef103d221e217843e903f29343778b228107020c562476d82aa23840ef876c891b0f145798b25073111e64438ab31589009611683b1078a208c0128b5908f20cc419586c3103d00961e2848d090e00943c84851848a2142385c18b11c6073c20c46fd845609c237cc6fd0df21c2a520c3c5073928fe1168270945308ac41e47b987761ee250fc951130a0f8c4c04a1d854a016a507c0ff09222aba3cec3af0f39281e17a82a885df0dfc177438f88ae0e3a4d3c103093602e24d2c22f0349261e1b787b692eb25d44bf44bb89760ab24bcc97f12de25d620e898692b30ce45074889839e22224a1c97509a225e249dc3b706b52466015804691cf239c07b80f51231239e00480f311cd23e61d683b3068501fe49d88ff00fe23e249dc07700f2271a499c4e704e11f763ee8a068b7f09ec16585be91fb256449d86e911f9117e016845f008e019c3f0813d168d013e179831f1626013a22fc43b08bd24c60558356925f0d0419f801a922f10641ed4913805a058a22fc02d08bd205604c87e68237087425e8814822f0cc423e4115822e0454087811b1285045e489810d022e24ca489c931125d1bae18982e88d3b082c375869c9217048404e46f78dee1c5c148873a8fdb1fb426248d988fa0e7404482df0ead235605c810907621a22468c84516d228b2467c12301d521be4c189c902e626ca372c22101b5187643784f884ab1b9412a461382da1f940e381a283b323640ec460b8a9a289c049423b8c26187411d860a8c2708dc11a8612919b12843e748cb813a292c07348c989da13ac145835c917b023c2e241bb837e06ec4d048b381e60982444c497091e127425184308bdb17b41ca40ab815602cc00d4789821a22ca0c0c07d0301065e03e878881cb113c0cb4015802a03922b8c22d0ae1215e03588bc908b0bec42b448b89162222105c2f510890496105812481ff07ac07f411d81e60472463c219156d22ee22a88ba918b047c54048c3810a1d6a460c4550711039600780e484ff0ed413f48bf889e2c1a45ec24715ed22ee1158b3491730eac54148b782c2058c09f891a88470e4c21148b5806e296a459c07516d9024e08a8092915b00d413e829e915309942774899892a2352444c493094212641e341d383a605c22b5c455071d08162b5820490eb12dc5a245f1843e214a1e6c3cd0be11ea622a81eb0f522cd2134c24504d10dc619c837090a308b4575484b86de1e2a41ec4a910a1203e20f847304d91ffe22a8a408cbb0ecc32e432184560c823f9c113022217ba3f5c69907311f7e47181a28fab2d7c14247cf8422084c0e981468447268411189a88f9b12c458247c782ae158a3e2c9a7057e2692286c0230526143402647a982c2058c22a8b1c8f270b6414d4701821e04ba32bc42b0fe9119e25f83c908ce0e722f6c0e701da048c1af455b850a0ac2030c1d30bc9017e1b585a30ab616142a682a900c2017c09741a7834e0e6a092c12503a6093a2c7c2fd07c20efa2abc5b714f2166a157c22b055d155604b80e88a4b00c42c743c7850a0ad2012c3c70049144e1e88129085d11762268b48885b08bc081440d8fe61032211c12315fd0f0e24a84a304210c860f58268863b1b645a7807085e314d405342af88aa2d02155c12907b108262508493041d051603d814483ab08b413641c5824202e20dec07d0bd906ce1f183c283430aec0f0416b89fe195a0a3c14702d905a604487fe828b06dc55d4009834205a44688009118e0b4c0b588a88013002445f8145041222cc0d088cb116e1ea4190818185ea043c1608b7082d3002445f81450342232c3d488b7041222cc087803d05f205a421188c682d30b4c0de88c102d222ec16982f1001222fc0d088cb041222cc45b81b30f2505a6169842d0f960ada004c00911a205a446040098342232c45b800908ba07144638181119105a60b486ad118a068446588b705a6231c2928181119e144c46441698d5a231406c8168837b0aac46741698342232c46682c3116e0f9417c87a9041222cc087870107ea0aac463818104ea0c74464831102d106863e281a105be) (ReplayFast.packedGroup 6 0xd3e28c84ad08b61d621a4c65f0e8d03f610c80fc85db02cc176831b845a142a176c4c300ee1bec059807706c2086428584ed07ee0fc4519830b0d6e1b1453788c880ef02cc03b885100ee082626180a881070edc5684077886601dc059836f016601dc0418aeb0432114c1a7835d084a11ec2388b1b0412122c1328b4105da0f4418d8730810701dc0f5807701660dbc23c834906ce01dc04180b30986114c2f981e706ba05b443986b7155a0df430686230bfe113c3be44b184d613ac1ae8b15041111e61a4836700ee020c05984530be6079c1ae836f02da11ec250849316360824061821301ce08cc06783f5077617bc306863086df11c4472436780ee0d3e0f78a6c83132a6456640778866130c0c4834f016601dc12dc2190df903f646383b306de1974348830b096a1b14584879880ef02cc45881890166114c1a4827100ee03f425880cb89c212a45b8880d093e128406587ce81fb114c24984b116e101de05981890692282413884ed118e12d4229836708f2096c59580fd07a201da25ac36f0cba1a445958b5680ef1bfc4e48901137e27ac4a789f300ee06c417e8119070a17e42ae4367830e285c502426981aa12d20c4c4c3016606241a4822d04d202a20c4c0b30312115c11581a5043217cc24883208313130c05983490be60624229836706fa22c423c818f0bfe17ac2548b71093e126425084930f9e1adc306c0c9072117ae22984b194de19a2082c3b5020a292a1b3c45306ce0d7424c84930952127c05984a106921f3c1fc8271048213b406785eb07ed0d9e05988b106cd0fe610c826e86cf114c4218a6c86cb09141354349843202ce26180b3069216ec1a7c22d16690d261a780b30b7608b425484c308a617cc2fa834906ce03fa1a4c34908660d3c3548ae306c90d2605984c3069208bc59a85bb069217cc5074349816616ec1a4822d09862cd21a4c43308a618341a7852f0962131c1b28af90ba62b84589859d069a0a3c1a483f88c1b02cc1d885bb09ae2922264c4c30ee50d3e05984c3069e08b42dd43678ee6215c0c5434f88a62412059c0b30e1e0d3c1b384c908761a821a7c0b309922d141a780a50c19187e195880e899302cc2dd861f096213142e985610e8617cc2648a0f0bfd187e1b3861f0876188230fc4b114d102ce21d80b30b7615d641688ba816702cc21985750c92187c33084af09622d2c35146618d26131a324c5750c92132c2e986610e9617fa330c0b30cd5192634984ca8aeb10cc05986490aea198405983690e8d15d62ba865f86d2197a2bac7350aea2b22324c4cb0ba6158456486668c3f19ac1b4861f0f9a1922059c43b01652bae23d869081670ecc348836f066229b402380b306b51b161f88ad704dd1a8e3e686c506d21a8a4b2c9650a011da604e8768938313b40d6497b92f626a40b989c0941b22942f1806703151dce21d80a88cd31ab43b98a6c88f32b145108478869b113c570834d0cd11d9e32f836715c11d56228864a829f12940a78a0c8e5f093457546bd948a07c4060466589d611f4196843e874f0e9c332405388aa014a1b2c36512951a1e26a814d0e1518ce599870a88d3091c234436586ca2c121d2c62f074a1cba19bc633066e18d2194c24704920ca453144b78d7a12dc3b3408b81160cca1d4c60907521a1a37cc7550df12426275879706b9235e46b8909001128de51b83f29477285c542841881d703ac090812307351cb652786ee8143028439f44f78e2e0e8c3964365895e12c41b2408d89ee08dc04648439442045a171c4ed05c51bc65b686328d8f28ec36389f9058227da363c2bf058627f2146c4a3051917d626b884289ef1bc411a86c6896b13d40844205896a13dc10285f4914b22940d2475596f61d54148873c96f70a4438c4b798e4e1a9c11c86d69617135c5854965874a1ca61d487288ed325941cb47598eb21da25b8c45306b92db614889ce96d3105c21f4b63927a274c10089b096bb005c1504afb861a13a41ae4acd88a6100c1ae480f8d86203a520c01305691a9635286aa8a07091c060428d89420a32269c5c70fb62a52241c06f159910262698529052210242418502816b0a6405a879c891b1c741d286248627293c26083ad078a29043f5831305d2123400b80e69167130452045cd874a18a20fdcafb116607ea2ddc5bb0d4d0fe62e683f906b92416254890516a3243c05440538f2a014c0384497892e238c4448418901b13b4275880c968f1d0c31246e381461b8a5a1c82d0d5a06b2591c44f0ccd1c0e59187028b771b5c25884c70ba215a42e98561046a16ea371c3b306de258c1ad45bb896207e42dd81730dc502b605a80ad0f2d2cd61db843b16692bde26a856a8c4f2d1c31348b184322d0a081c22d020504c617b81308f6b04840754015802e005226ec4e109ba0e223d2c4e109be00a401581088d3700f43d2458f8226163a0dec07b0d3506ce08981bc8263044c0d940fd81fa04c2036caf705d201b43da88b08e9b14bc4a546a585221a92383c70706ce1d32082c3b50332025c0824b47874218a246fc4b10d711a764af88df12b61a744ae46c9896212bc3644b1f968e1c52529ca530e91207e27f881e8d7712bc35d47598eb20ef43af46b5963e1cca1b2c6c506ca1ad2524c45309522922354c6a9074e1a925a5c60d07521aa21d5c6310756))))) (q (q (q (ReplayFast.packedGroup 6 0x1941278b1686a3019c2f3434f83a61fd45284305860a0c0c4f3434d8b8e1f6c1ce4349856a27921a3c9ad060226d219ac929124a0af4493432986120adc3ed88f6863b124c1a742a191ae217415e829991ce252447387f112190a5646b8391057e2172147c3bd0c69098622b840302b60d720a6c143029900ee19c803a84a712bc3af403b89ae12ac01d8ace848700b4067884a828f05b457681468297128c3b4413d827a052a113c67b014a1822104c22b06c9081e25e84a7078608320fdc4eb04e1075655b83d31041061e116824304d5053e20386f6829b053445240b38c4e02cc394414b8e1a1f8c23e40c5849a0312092c02f0541041600c8a128207058401240e38a9e2daa06ec07708ba1c8206bc3e70711032e0a58496816b135443b40b387421732050c89f1195020e03e855280ab08bc02a4025814202cc4288077014202cc261802508aa07ac2b881d50492091c37780c1065212fc21f402580ee00945468b48804b01dc0128083151a237c3998abd1609020e0508077016600940418233151a0ec45a4822d11be02d406e81030882028c52987fa816b04942634083951a10bc5a48a8d016a020c35a402580ee028405984c3004a08b440f80e2804b032c01280d7049213d408241258bee174a071c22d10460cc430f40d7885e035a06fc245155d02ce0598b0d1175032e11580cb08c2207c358843e819707ac22a8a63022e0cac19686c3110d02ce05082650166032c5a440d7883e0f241e58a4d0cca09b2065c85515de1d5205ac6c9160902ce03b87208143028403b845d0e7d028605a80a1016603fc0f5845506362abc11981cf04b2094c22c847d05be16a205acb01014203fc0bd80b515e2174c2b78077155225a406582af0c56037c39540cb94f61e0c45c8a72816b028445d81eb08aa2abc119825308b2045c02c8011141d02ce07f81eb045602cc0ea8233039e090c433805307760cac41140b3876a08ac07f8aaf10a608cc3bc87870f71028603b80b3016a02845a440b5960202ce03b873f00ee1b2c336408389ea020a058cb5b0d6902b65af882e80ef10cc21d81fb019601dc26a856b0be608bc41688c080ef114c06580e300ee02b41ae407781c60a6406b80cb016607ec26084c3166a02d4125818700ee114c25480b106c21e2c24f84a3024902c607180cb01620a5414c80d7016607ec26084c3166a02d4125818700ee114c25484cb0ba615bc32d8125093e100c3cb878b02da110c06880dd0466089a092c0b10496130426a814f094a0d4425a86bd14aa049410380da816b005405a879712120cbc14a865a81c7035c07184c30df62c8c3a640e383f602cc12584530982032c2548015079a17d410489091192038c02180708413035c06584c303f602cc26083cd150e1bec26585d106fa17cc125818704c20a3c27f820911da265c25783ff02a60e9c3fe8485068e19da147c3b106be00bc497426183f602cc418845901ae130c37d84cb0ba6170c10484d911da0ffc224817f04bf0e9c33e420981ae130c37d8b23129507ee10480ca81af035c13f80ca81af032c22980d70166130452781fb0be6092c1da84d5107a01dc12f835d02da28dc250826106c20c72130c4cb0ba6098426086d90496293c038831d01a208cc2d7889b03b6045a130c6530842140212fc0cb01ae0ed422980b30982293c0fd86d90496135441e8077051e01c418e83610996174c2ce834d0a02097c25784f684bf132c2e9859d069a170c582842109ee0ffc50c825f08b220c408b823303b6226a12fc44707021c720fdc3c50f21013e03c804e81af1324065c0cb06c2097c23c825b091a109458240cb893202cc23c81fb08a6097c260836704b62d0420880d70195097e05981fb098211e4225825f06c210ec125849906921c8c2578a1915f20cd4051835706b213b4218425f893207ec059824b08f2132c2ed85450bb214e422584c100ee113c130835508222b341ae818b02da128420080d1015608cc40681a503b6097c36b441185320a541a8841086ab112c23c83550959104626084d50952196c20884a486ab11e40fd84990c4a02cc03b84c10996176429c85db0a8a113c130825b09aa112c125843109da0a5414c865b09620d5405984c101d62c341c844b580ca29b2258c4a9094a295c1ac44318532135425487af114a0d4c21842618ca609842ff449983f611e456d80b287cf00c450643678996252c1b385d284c30f9c3a341fb80ee130c21d81fb09322ab413044ad86ba2b3424f8401126112663938479076607ec1b0807709322bc20fdc727155a13142ed85450ba615bc2b080770dae07ec31244998ba2284430e86d6891702ac3ce436792ca189a130c3670af2131c2e985d10bb615842b78a110a8a09840fd84f907c218da23cc70f168e14fc2ed84c7084b12bc39143f992561c3a1b7c06f14cd02b624f80ad12890d3e24f8499119901de21d807685db08641904077816601dc132c8e501fb091423883f880ef130c05480fd03d601da12dcb2b0f461e6413e806c80ef02cc03b825b05da10cc10c8453069203f41a782650d5a12c21a7c367168209ac2468233069d0bb612d8aeb01f9096e03b84c30df601dc3b3807706c203f4383886b073e25a207ec4c3015202cc12d807701660bb407e836106ce0d245048b2b091a25a21b3cad50ec5) (ReplayFast.packedGroup 6 0x1448f8091021a151c070837f00022a5c05f89b701c603de52389ac81c704340208303028902fe0e581d71346024c4d440bd84fa00bc16a888281330014405409786ee26b2049c07b170901ce1ee895306020104002891f0002044c03a80f90b3e04bc0d7854d152e289c08f8b37126d00e6002891f003e0c0402083dd0122046407b895300ea1e242e7859f0a9606340d78aa701c20dfc0be82e715fe2682018ca8b0a66166a002c03100e626b405e82d300e626b400280d507ea0c542eb403180e626b401c80d5006200144138829005602dc1d9830d092a128c213869080e700e44d580d5136600c400283dd057e01cc1a283b3061a0264064893706d6168c2c2888d06ce28b404989b5092e26ba039c19100e626bc17d8031007226ac06a89b3057e1774468858b06fe28f40498abf129901ce00080310bc623bc153800507ba032449b8073068e254c04b86411299025e305878880e700c406a89b3007226ac15f800507ba17742c58a3d0a0e024c1b6894d01ba025c3f34039807229bc4d84039807226b406a89b305ea0b0405f8593019224dc4a9810f00e502fe01c89ad01aa066c4d9403981aa26cc16582c5136200e437940319052209c00280bf11de00040188a1c817f254c09889b1000a02fc4d580e301aa26cc07883dd07ea04ec4d682c105ea0644087870100e6152209dc2cb0b8104c605f80fb9356000416a8a6c81d326dc0db89a2817f02fc071c07512a502fe0c88005004603c41ee804d0a4214143808952800b001405ec2df0361001600289ab01aa26cc4d881b10576254c16580c9135a24dc17a810f00e6164c0cb40738b0a2234154800b0179001606a89b3136206c415d80e3136a254c0c8811300fa0bdc1ef807302620efc1bf8005129a04ec0494005812e0014074831f0242165c34d89a9144e08fc05f400581e203ec00288ee80e701f403940e392a606444d880d513660f9403e81b105760a2417c894d012e048c48380e301d10be614482f9136203544d983e50f1223bc00085e285f326c40d880d513660f9403e82bb064e1542144c10f136203544d983e501e216dc2a6854b1572289c553851d14fa17844d688ef062a03ec4a6848916760dfc1e981291352228c11a86e6837b049c51941b388720a6a0d8c001123100e600082c3007226aa0cdc19712a504e615f86f2807300e402340f588e6268a041c07916ea0132039c5090b320c92002ca0b0bc1000609c89b30002066c04489b100e6019404088ef12a60f9400289ab010603c407c80f5123e253424c855501c726bc1bf82f301c622ba041c08111de02244d88005135604e44d9895307ca066c03985e1064e148a002c0050b7e26b2002c08913620bd44a98139136600040cd81970b2e165455c8b670a3a020c00282a88323032449b4083810223bc4a9887d123e01cc032804d010603c407a837f0aaa253209cc2e103361bca041c07300ca21f402688450379000600089b5011226c4027c3e312a500064da8001135a02044778953008202244d8819b010604e404489b105ee021c4d181b11342013c2ca851d0f6225bc09f88e2827326dc0c88041011226c40cd81b70106254a000c9b5000204e44d78283010e268c0db86eb136d04e604489b105ee013c2ca8b670a3a04e40c8c087134504e604489b1036a06dc4d489b7010223bc0c881391355064645785e106fe0e1407887b51299013e0cd8089136201cc18f400180020204477400192a602244d889b505ee066c03382890366000404389a305f226bc027818d032a06444b7877f13410be602281e08513066c04489b100e62daa0cdc089136201a415d819b13660b0c16089ab161e26b20dec91f093226ba0cdc19b05760e9c4db808913620be403980870102033c4a989a311de24dc25681b7007a043c563419b811226c403989ad010e020402082f5134623bc4a984ad0a3a066c4db81b7095d066e04389a3008202244d882f512a6020447784ad0a3606f44d485230a22153c28e8073051226d40cd89af108a0dfc1eb83dd1469066e04389a312a606f44d48073104e20a40cd89a1036212be58c810f019e24da144c08111de02244d88953095a148c28882f500e62e220cdc8890512066c2d744ad90fa035448f449981e203d44a68097112d125e483894c890b12e454a85e508310fe628b87750685097e2b388e081cb21343dd40b18162097c072848484bf0e7c311852f09ae292412f86b482ff05fc0a4425f917e02c612f83f90162174a1fcc73707f2132a058c5610e6e07e40a880770161121654886da84bf097c311839f0f56135c2974479907e24ba227c7d711ea245a220c3b3167d089626d85430ac6054450d822503b605ec22044498da213ba019c3b5045a22ec019879a888f292421f444382a619c2177c2ef01c1110622a89a487a30dfc1e8443182ae054c345442588662882190c1290fad05d60b38ac903be05d20aec44f0a4d04060ae832081cb077c0a980e502022b220aecaaf0441056e0ae815b0035108621d8453083e0d7453786ad08f9107e099816508f9100e02082fb157510060ab81530cb1018632b806087cf156c15843c380ce019412743a788521f6a1c0c7070ed50d9e446858506022dbc442414395da050a142c2850b950186528806115290d96522875686bf003c5ae435580ce)) (q (ReplayFast.packedGroup 6 0x110c4ba4075850e0d72031c2a10c5d017e1c882990586235a02dc45b0cdd015e0ab81530d1901462188812809b229c342812b080101060b38004807b02943214039887a011c007802b006321a406d401f85921a0a00bc2b916be2bf2005c1670d5d00160028952800f0c640b54005800a002c00f4005800e002c4d883e300fa005c4d782fd000a247c15d8031135a00e44d5802704ee0c7c2cb82d10afe267c4d9403980620b2c4d640318576005c4d78279000e002c4d883e300fa0bf418f85971572281a005c00b05ba002c002891f006223bc43e80390a3d00c6005803d000e044c00b89af000a247c02089ad0062100c01cca27007101060008827105216e400987d30b66016424d885a8073033c02d400b936629bc4d58017135e001448f80070082253400580391366005c4d7800714de26ac17e82770b1e2d342d54041812203cc1c2859b10f2047201ec47b08de03a201cc37f1189001e00b89af000e0bec4d682f313620bfc4db82cf074d002e00280da800f00e44da8007001601444d8400b81f6017c4db80391366001c15d82bf074e26b2003c05f136e01344d48039136a00140008057000e002c0dd88f5024e036a003c039136626d4002891f007a001c0208937135a04ec4d5834b0131015e03e807b00e9002e4da805f136e0c6402689a9022200e44d98005123e000429685590a2a152400588ef0052020c07880f300ae25340c6812300e2072c03189a2810704442ac8549012616dc03ac9a308e626c2005c111000a247c07c800b012603d202fc09b11de002c002891f01f201d402f89ab009a26a40e18111136a26ec4d680411632147409980830095026e02f89ab009a26a40e18039136626d40008827105204ec4d68041013626c4185858911860b541178455144a0cca04dc111000201f41f2859f01e21d6a02fc0391366001448f834b00be00f400389370b8a23bc04b8099802e26bc13b8005123e009c149857d0b02153c29b82e5014e0dfc07880f30136253202fc04d135204440e18005123e017c04b88ef00ea202458c4097857620b202fc039136601344d4805f00fa01d44d885a511dd017e00b89af0222070c13b8005123e0d2c0138abb0afe0a4a026c9b5000201342ef89b6809b26d40948001009a0c2c3eb8017135e11144d0404d801623bc01c89b3136226d4002891f009a26b402f89ab02fa26e202fc2db003d013618a804c80a326cc15d82c3058226ac2e089ac80730b8401c801f8016007a026c0170002172409487d7103100e64da82e1000225c2005c005123e03e4005403180ea007e41688ee802f001448f801f12a6005c47780f90072002a00bc953009a26c403e8017062200c200bc051003e001458684f500be0fa400b842c80bf13d45868051000a108c21683b105d501464a9804d136201f4018c9b502260f8c0188097025d00c600f8031017626b2018c0311356153455c820a809f2c3415284f4809b007c01cc2cd007100d615e82f5110a15042c685dc8063001448f803111de00d400580f912a500d600f80e3007100c600f82d7006a000402c869704fa20a414e838f1159007e002801f11de00a4018804d13560b2c027404d828a03c40188283061e017c4a68099136a0464002891f012226cc2cd853100a20bba018c01f11de00a40008059013226d44d989ad000a247c02f894d012203c401889ab017a26c402682db0de5026600f88ef00522c244d5801f11de000402c80f112a6001448f89b300be2534048859b0a6a04342ab89b1017e049c04c405f803e23bc00080e1136a017c07886c1120d017e02f89b1136603844da8311072620d44d58005123e04c449b808f0b3614c42c28a7d01ed05f62bf8597032d04c607081311369038602f89b113660f7c0708953022601f409785510a2201342c14145803e2c3447740e1803e025c477405f803e23bc02f809781e22c3202fc017136a0c1c4d9895305d20f84002891f04e609f414189ab135a0d2c15f805e802f0e4c09185fb002e03ba00fc9b3000a247c00f895300ea03e404b800b136a03844a68393144626ac1a58131126e2b7c1ee842282630e4c46240e192a6025c4da8005123e03e400589b30132049c05f853501c102fe2a680be812f001448f89b300ea044c07c83e1001604bc05e854d13562ae45458096810725bc0ca89a308f6002a03cc3b30535013e13e887b148d013616081a11359002e4d88079000a247c00f804f136601344d582c306961784286851f00160bc2026c04f136626c403c8005123e007c000813104f605144d782f3009a020c29182bb0a220c8c01787b307be19544da414582620b2c0f04131809e26cc4d88005123e007c4d682c105ea020a08fc2f50261013e4d88079000a247c00f811f135a0b440f089af05e6013428d85230a9e144419181450ede013a0a2c3dd05a207844d789b1135622bc1bf8145009f013c4da41458b8e0c5428983d2823f26c4002891f003e0bd408f89ab02630af4041411f80020b6453640e3858e0782039c771101214ea02dc771126d00e64d683070002209c414803905ba25cc19989b500e623bc014805b054a2c3201cc9ad129a0c1c002800105ba25cc19989b507de00e44778029134e0162070c005123e03cc04889b30b3602f44d540bf80022a5c18380bf13462d940e48222817f) (q (ReplayFast.packedGroup 6 0x10cc09684530fde01741ae8acd093e0364498405d817e054402e8ae700c60242055c1c3048a10cc03d846308a610e405f891109aa047c2548017025a02d407587af04c602ac0e5412d867604b20e5c80d02a20174573804e8157070c1228433087202fc0558acd02a22b9c39241c3887601ec000811f073629140ce80470056203443f411f80f6125427e847104de09b406982e280f7114c0e1807b0002124c1ce843b148a011a03dc1cb09260e7420c8249002610e4000806f0866047c22985cb148a0304133841300ee1d0403d80048397114c0e1c43b083e2dc20dec43b06f901be035806f048e119440241bb80ee06de0a881b183f214fc2ed80f1099506861b1840883370c6427f82aa832f0f2422741958836074c005419186e600c20bec03109a209ba091c1210246251a0bbc3cb09a20fd201cc82d007105ae19987571429057601280df02c1024e26385d30ac2024c0fc415b825e244a0a9c85502ae059c0bb414586f200c209dc241150504c612481eb08aa140a097cb1d035901d61108074825327144e8825d12b9047e0b687e1159902460488740823b1e7c3d084ee82330d6c01786f4822f129c26a84b90509044e4c9898f057a2662088c1670c95043645b81ac81c7105407140fb82ae03ca018c21f006100e60d6802d116d00c621c80310072297407d86b8806300e40188a5d10a6055c0868a7f11c10436326815702ce2d8207cc22d15e900e621c80310072055c0fe85650a52218201cc4bb0ec900c60188039097603e438b403981f212ec05280390c5900c6051803081f303e407dc4bb14ba059c00281d311ba09ba01cca5d045a2bd41388087007100c621c82ad092a10f41ab8b2d06b213b401840f994ba1a9a018ca5d006209aa07bc00f164d03d62ef826c81e303d407880f70126158a07bc44d0e4103d600080f101ea0da437980dd02a210ec205872081eb03c406e81510ac607e453d853f0bb6131c219825281e7054c33f40f181e603c407a8361073e2ba45ad870281eb03c413f848d06c2096c07880f500022c7a07ac0f10092136406e83ab02a20ff42da40f3800203c607880b301e20d8412d80b081e302c438f83a106d21bcc1b8871c81db1bbc0388419039211f2074c3e3127d038e22a816081c3280c17440db84be1c12068c04914b502fe35d84b6817b0b6c5a14053845e014a011c023023d02ee23783650739029e10d8208813709343ca40998f7a20043a7409382a20372024c3ad0d7e0f141f883c5104a0cb41bc843f000310e40008724800f10e43b940018952114c0008b0b000e08b42dd80490d7e22cc198872c8093001c2618b50800f01dc0a884a908a600045858433000e08ac2dd8313155a2b9a003c43b0866001c03b81510986000402483c5155a1fb45608380809300041d680770eea145c02485ed092a10cc0a883f1146e0d8455687ec809300041d68ae514b20fca003c0010672261c20b80768003001c0008453087210cc0248417033a04cc20f816508be210c1f983f5154213b406c80cf0fb609c404984c104260a3412140938b7601d60058740809310e4024846f00021084249839d0ee6114c219800700ea29bc278802b001e11ec03b8741105a024c06c83f109da06b4076809901220a54317409380ee03b40274049887201dc003882d00020fcc34883f51046035406c80490d3e27340328941009f025431e404980020fcc1fa80d9019e137c219843900ee1d0422984a906ba127c249831d153e002e0058004800f1ac4000c4390002019421d8725033a01da000c00108a602ec0244001886610ec21c800708a612a426a83c9054a1e54027847d08ca1bbc27d84ff03c6000404984ed07ee1a4426a85c70b0e12a40a380d1019607d404d8b0d0345026e20b828d02b5024e2548453000e11f427d84d5054a114c5868633035100062dd82210fea00040058740809f001c21c84d5086610ec254833107d6024c3ff85bb0d5e088404d80410e8101265a98b5708f9001e21c800708661d0402483ff02ba19c2003c0a7086602fc05e804f000d02fe21980a7073e01241dd85bb0baa02fc5568ad9160902fe03b80a709be12a426087750a2e23e40f440a7817a02fc2dd843300ee114c25484d507920f2c5ac8093049613041fb80710fc2036c2d780a708f9036e28b877501de034411884a30cb622d457940bf886601dc229888f017a0f241e5804f017e0cc408b83f709fe036413740bf8dde1b0c03888e503b102f621d8077047a0672003c45309da0fac136800708f9012602480bb814e02a621c8724814f10ec0b28076809f0f241e58a4c809311642c3845308fa0cac024804f08a610ec20f80768093135456b8048809f114c21d845908fa10cc02783eb145210e422383a515a6110c2b1409988b61d12027c45908a611f419584330872045c21d8587009e08842dd874101320f2c184809b000a10744e2895d13c21b8412e89d10fae11144de409b88661f240b7409988b2114c21c804f044211f4195843b07b60fb40de404f88b2114c23e832b022e161c049809907b601ac0948049013610ec254804f033a068a04dc18b002213c204cc45908a611f4049832b070611642298117087210ec23e809301520fac19584a9147208c422440938796092c3bd40918cc6020e1ff815c80eb17f41ea807480f7) (ReplayFast.packedGroup 6 0x263415f899082030b04161898a8103020404bc379009212e426a802d02660fdc1d981011081020604084b906f228c423d81770db21e52040c4b90102068c0568097025a0de41f8412d80920f2c0cb4097810202b41bc8b4e8103025c09340518022003c009805103ee0d0c0404127887a1bca056c4e9138101e603c83f68007000c056411f8006085208ec0030299043e00187d48207000c23641018006050a07ac00307cd03c6001814681bf000c34340dd80060f1a050c0030141032600188a88183000c37640bf80062ce205ac00303d102ce00185b08157000c52140a980062892046c00309dd020600184a480a300440098404808b02340a44037843600c411687a514ea09aa01ac2910de500960aa8178800711fc012808905be04cc00184e50952139c271882d008e06b4015804501b200dc40e878d006a201a022c4e30006139c0d684e50952204c08e87810fee00d60848b54804b009400184e308f900960128051019a036402282df05a60b6c5bb8081006e1f44450888b1156023c01a4081804a0364022805105be13941f88093094e200c3b04045804a138c27380a90952058401686cf01a6000c09780cd0102117c0288487091e177c10b804481530144170847f012602a40518051004a000c25484e7094e138c40e82df05a60b6c4508891111610c40d681a5010203340e888070fa2043c04780351156177c059842b160d02a6012847f006f036401b4045808a009406680d90006139c25380f50dc9014623f8025000612a425380d910b210fc366842b103a05cc419403781a61eb2012c025006e0b6c43182e110e20b4c43282df10da000c42784e509ce12ac27187f712660f94389834b023a03243df818103ba1b9a01bc46f006e0e9c432403790da1bcc5b982bd10c5009623784e5004a0b8401b88650852171c1f94037804a0b84379886d095212ac15e879310c5009627283f6801b0b0c37940038006199c254818d02c2063400684a7095612a414d80dd08621be440b400d815602a410c800d09ce09ac55988370bd200dc01280ab015208640018050806f00dc0dc40ab801a02ac21b8170801b139416f82e10782000c05f84a90152000c0b0847105c20b4c24384a704ce02d420c800d00ae11fc21887f3100d02fe25484ab00a221c422e8a52816b02a413380cd05be0b84069847f01671f4440388a11066220444887ad040201f40df82f50af502ae0f380a98152071c0018a928153000c5498487091e0724001820f0151014625484a702c20142054c4a7044212a40b08813013b024c218409b89e21b1a04ac0d5105a0252049c1b701b901de04984c100ee16ea049c4b90e490246251809d16be2cba03dc82d02ca246a03bc1bb00ee057422e86c9012501de217846108d212fc06e8103153a08ac22a81eb14c62c94098406f81b2090a036c1bb0151018e034819c80bb18a41478630809f0f3c52a403b9062026c23e4007809e001c01d813b05d900ee22b81eb00ba11f401d8424800f115c0f5805d08fa00ec003822b00d2016658888e300220164097405d887600ec00381eb0456000422b806d04c20d4402e806903162c4202ec43b03d608ac000845706662abc0428aa2809f018c531806d04c20174000843b009d01b601d8007082e230c45d4063955e00ec219805d09060e1a02ec03b03d608ac22b80ff0352001c2c88a77155d013e1a8818a807700ec02784390201013e0278457000210ec037822b00ba105c05e405d83d612a447d826103160172027c4a9055e091c21d88fb03d6013c02ec82d1235013e2488a9d031100ee06f800a802f183c30a860302ea18ea005c43900ba10ec416806d098228ec000800b0df6114c03a8087002e104c0c780770ce1005e229806d00ea01a40318017000210cc260800b09aa12a4252835d009e00ec1fc40638876005c260800b09aa12a40178616802f10ec26084d50952128c2508421167a018c231801680eb092c260807101822adc2b9406d898210ec219800b049613542548065049a29541e78127028e085c2508063833a29b45b8405d8002002c0de404f8496130426a8a791042239410c81471652075201dc43308a6000421d843900760ccc07683cf073609342dd8221032a1d0201dc4390866019c00b87e10a2e054401680750cb6083c11981b10dc21a3c338401780ca019c005843b000210e437d837d0be601dc0c284f50f0a063c338400b8876018c21c800b002e114c000843306522a2402e812d00da1dd401d80bb08fa04f423285770de601ec0a0809109ea0674522839b046601d402780d30d1224ec14a80b303762b4c30d87110c11013e27a82130192231449d8335009e234c07884f30bfd024606c824300eb16ec03a407b805a057a036c4530866005c1948a8900ba04b403184390016000403b835d159a01b424580bb08fa1c3406780d910e601d2036c49f1261017621c843300b9018e005801708a600042388a890ae628ac20c839d07a607241d7833916820e54118882b049e23a42088b208017005c24984c1097208842dd8421097e12e43a084c10fea002a00bc4330872005c14b805d96d201dc392401788a602d400b83af06721e743d4889300d9005e03d846f00f6118c48884530386092421d8a4d09aa047c21984a9048a005c05a80eb08b210e405587ef01a6)))) (q (q (ReplayFast.packedGroup 6 0x8bc001844b087a10e4054882d007206ac23881ed14a20c8454a4003800600ec09384390092046c38a4049824e01243e3811b016100ee0938049029a00ec00584d500a21154117892d068a02c412584b9044a087411980f1018a2c5a028c049068a02c4093843d0de610e402881a101e601241a280b10ac500ee01d811300162144001403b80761b5c0538002807710e4001826500760164119840100be1004029405f82fe196202cc00304ca00ec21c883108b20164041865880b3000c21c8265080200ec029ca9b01c900ee0a686de802b044c21c86dc8017000c01d814d0016014c02c8471002a09140be843e802b005426a8059020600ec118405989aa01240a684c10076002c0298831002a23941188059151a02cc119805f02c21bcc260811b043a0a6c4c0834d017225f202fc68508020a0445340538076002c0a68049087a051c049809d00a620c4472840b0466050c06d813080a700ec00a84d5020603f411840158076002c1cf8053087a0054049405389d200ec12584c10092014c41888e5073a093402f83cd00c2057c043847c80c301240f8870880bf0124522807480a711c4237803b098201840a6800b087e134451d804900a6033c02f824d09fe01c41c680a080a7053401d800b00a610fa038c16115ba02544088605114e287a030c14d0076002c2608a61087d017e125814d09aa134410340538092046c1dc403b80ee00ec001404f8c22059c322403b824e10f410e8a31007603ac04a862480772c3402983cd00be02240298065009e01b410e8a31049611540a684d50076033c10384ff0fd60ba400c81050fbd017e08d806d09da10f422a80490772013c01c40598126026407a405389820f34125807080a31a142b1404f83da13041e6872f009e1e52021c2d10b8d010621e85ac802b02742054003808212e40248015000613540a68439008601441aa843d008d010e020896700820dcc02084b9000601240218b170246251c522814d087a134c21c8a6d00a5010e02080ab002a0f0c21e800300860cf43448a6d0972053421e84d30872014e56586f3009202ec58680d3033a011c150835b0202004427484ed0712229a021c0ab0086034c1ab4043808200541e1843d14d90056020803106e6010401880150086036451f40438006010425c80eb010a10e400a8031029a012426a84d103f6236405a846f105a0a6c37980d50259005602080850006012426a81ef08ee11c4528824901920ee44168047005603da001c041087a010400180590872053402486f309a6022c0b0801500ca2a0409183cf0b520a6c1cc8101105a011c01583b100bd005602084b9011600c40a684d300b210e400a8a5108de1bbc0b086f309aa010c08f809b0202193c11a8400802b010425c808b0062069c02c843902c201840a6800309a61bcc02983cd00920f0c0b580ed09d213ac00a8339013e11e414d8101105a00ac083805f80be229a00ac39501420054416804700562352045c04109720f34045809114a202dc52687d8816f0104268809114a212e402480ab016e0f0c0fd88d8816f01240a680410972000c21c829b00b205841a78091152a022c26986f300a60f340b580ed09d213ac05b809f08f220b40158107025902de1ca8269014102ae1b98040812301640208439029a0584029847109a20d3c416800510220444337408b829a010425c800309a61bcc02c8053079a10e402480651502048c1e785a9108e0a6c1018399076201840b08ac508f200ac09640038972135400180e080b30164042c43d0081016602c804908aa014c02084b9079a05ac0458351010a246c055846f0909016604880410972053426a80cb087a02d402c4091808212e421c814d15ee0ce41d78a8101420a2c1cb8091065d02d6087883880b3010421c845500a612e426a8059020a236c41680e1033a02a403d80b5016e0194117809f0d31032e22a804114c611f40f28484816f010421c88db020a0a6c37984550972135405480b5045e2054096405980a620b407f804103460794238848480a7010425c83cd0872053426a80df1476032c3858341067e0ce422a8117002204fc0c1805914a2251c1e7838b013e014c2d380b7033e0a8c237843d0de604b6150862480b3010425c80df009228ec38581830be212140cd87c10786115419f80e1073213b41d8847100b102660ac81f90aca157c295856d013101060a68147025a0594020822102b603d4564855f0ad221d411980770ff2020a0b2c14d0fea074c03b841882bf0d44532414d886610d40a6415d87461202024c049024d001e11581eb000e1154557815d011a20b4552415d845600e20adc007029b1684049c0930e7905260498226828f024c3a0414381260ea20a0c0930df104c60498ab0825f024c38c412d81261aba093c0930e49044e04986e081eb024c34040d1812618f2037c45f00dd02e615e897e815320b40b2815a812f18e4052874880e31cbc027807081030dd40184033800e243c416803280930de421e8049036601241d98962809312e426a804905a61e3c1a6846701e9012651880310102135402482df09e2034c416800f012e02e42378475152a08c4054409789720342024c3f7076a0fd40248097010213d451880d3119e044a04bc081012e10e44534097812e04040934113852a049a080c1130202) (ReplayFast.packedGroup 6 0x224001806d029a0acc0308a7700c601940698025003a0d6a032c06d0062125403280250b5a0c32032c14d00d20224030800314ee0064159806d00c7049402c806313fe280402489fa80c7018c4fe813913f1018e006804113ed018601e80430061000600086d680bf0004549400b8016049a00ac0010029007600e812680bb00041b7405b840e049a02cc00116f1005e000801680af29ac09340559462049a026c0011585012e0008a5e80870874093403d897a049a01dc0010da900e6000825080630ab4093402980021942013c37b024d0086093843d0042018c0938439024e00c4002803f004200a41b987a7020a05844ec82b1031a278c13a80cf01aa20b4016893d125223fc4af8163011e009c02581350a1d00c60938021086a038c09e4021824e10e44c080fb130200a40c68021138e20b447f81a3019e035449e892912be1ba40ff81cd02e60012010c021105a23fa010c127031a26040148021086a07b40f280cf01aa29c4023893d1252257c4ec80110026023c025816d056a146c00289e304ea04da014c127086a00a401582b500d22452014c9e3105a049c00089ed0272276435689c7146201fc21c82ad165a1a7c25e806700ca01a44af807904ae05c41ec80c713a627bc49e8b63036a0c043e1400f86e6049a003c379024d0006093821f024e10e40938007087a00a401c803d0aea03ec000835f0eee00ec48e4001824e00f40a6843d005200c44be800f01aa260448e8049000225fc0218a1e807b214c0b04007824e10f4003812702ae10f401e8039053625f201ec127087a00c401a803d01aa20b40678951123a23ac45e8934807b049c21e8007800e0582000c001007200f4389403b8072025a01bc00f024d00a6093822d04e211dc01884cd00a610d40268037030e00a402a87cb018600ec41686d280ab049c116827103de04ec07c404d824e08b413880f90392014c001803104b220b406a81c4808b016c33940398322049a019c9df13e201244f4402b824e10d415b4025824e10f409384ed09d200cc21c8025055a12540158045053e041405e4025824e046c21c80550066137c26780250056047c0224025824e10d426f84a301ba049c1a98025076610e408d83b709da13a4018800f015200e40ed86d7024e000c1e884390062016402e87dd02ae0134095896d009225aa02ac3b30e3d00ce02a812700ae00941d9800307a20edc018811b09d210d421c832902c20164019805d824e26544ce8041001e266a02cc3bd0e4d015e09383b308721d7202ac003089a049c20383b70062046c01283b3073e00cc2b14045861a0d5c41d802b008a01b429284ed09d211ec0864045824e0c343db805500ae10f409382ad097a009451883d102a200c40ce807b04ae05ec0228127146200c45bc896080af049c02a8357061a137c267806d01810156029830d09da13a4015805509262bec517803880ab0d5c186802b107613b427484df023a035a029c43d024d00ae017802b06ad0146235847c809f059c1024029845a00a4046404d8c8e184442486188067100434280570c9e013440d400180020204371812f014a00cc000808101a100063718033028a00040ad8093013a05242288141109a103a019c0a3033200cc27a4049857a1bca020c2c10de500ee1bf80ee80530ec438e4025875e1c7200ec4390081005e0018254801f29bc005800f086a05a4237847b05be13c409986f3105a0044009802b003a00c40128441159624c42d48959052a005a012c4390016003c21a846f08f629bc0b482df026613c4008801d0062009436a803b0cf21d4c0aa81df029e25da012c4390016003c21a846f08f629bc0b482df026613c4008802b003a05bc41686f3004a21bc0668049009e059c39d80290cdd013e352864f131d01264798957124201cc49c40258872002c007843508de11ec537816905be04cc2788011003a00c40b780250e7619fc3798a6f0d72059c3e281df0db90096537800b001e10d40b4846f08f60b7c09984f10022007401886f305221c8c0a9875510be16f429e86d7004a193201dc7490cea1db435940298522240a00ec16f0de610e42688373000a1c8c4bc816702e61acc35c82911385003e0c6800b0872000c21a847b05be13c4099882d000e0044007801d005602b430984dd0f5600a408c8a6f16f20944416803b0b52039c3f4862480770f74416897b019a0fc459881150fd200ec47885cf12a900ee379804f00761a940a9814e807726240b989ca805313c400782df06f213441b98a6f000a00ec04a8b3101ce01ac014403b84a21bcc11d86f1009d00a612880890b522a5c07387eb012a017411d89d4801712f421a847b05be13c40058133105a004410e81a30c260ab4067849114d5002e01580290872058425e81ff000610d4237847b05be05a43c7821d055a0d84067800b00d606bc34a803b00ae0124491820d04de1f942008811046e23f2024c02902c2073c40881570cfd00ee4a1897f123a24d44a889850602023c44a400b843a12f415680cf06c21e3c08d80b10de600a4007801102c205b4535821311322ad453280bf1022002c31f831b0fde039c0a580950e3a0cdc300815d0c0d002e01580290242071404a88a71556158a001c00b1646000a005c12700762c0c034843d0016011c05780548077049c26a800b0f56)) (q (ReplayFast.packedGroup 4 0xa2002c01f009a0004013805d0666008400d882d001a033c536804700221d44002803f056e012c06a81ff002e01ac08581c502420254004801d031a1a7403e805108e200cc18281c10b3e15ec074401d80be007200fc01b0002009c416800d019e01340238011007a1d4410980d509d213ac084890b08aa11dc04a801d950a20442ff401b80da00340008105007a01ba009c12900920182006c14d0002003c013806d053600dc01080030036011c00982b50072003200dc02100d229dc15b800d80b20032004c9270012008c492400d939e01244e84001806e053401080530002006c006806d01f5006e0ce85170eea00b400c801a801b260c020800d12fe1a0c4be400180a6053401b802100020074031400180da00ac00f800080570674016801902c5007e01b882d015a0fda00ec00d0082021c53880471482275a000c02f006e00840008041001a00c401e805513ae00ac241801c80030154017803700420104018803d029a1a7c00f8a7702520002017c14d00da014c018803d00c6011423783a70cae00844f2804913b61a7c017801902c621ba031c05308f600840438a71008e276c0098049069101164fa805300aa20b401b847d08aa038c547804480c3273c4e1825d12b5007602089d7062e0c544ee819307be1ce200cc01900d2) (q (ReplayFast.packedGroup 2 0x12cc0ab82288013001c00080030e35001e029803507f6055c003400180a6003c0048025000229b400c811880130094000835a800f10340fc400181a60002002c0430003000c0008007029a003400080cf004e20b400d803d000a015c10887cb0fca12740f982b700b622743098067102229b400580210026) (ReplayFast.packedGroup 1 0x40a687228003000c0008014800701b400280010006116c00386aa80070004001873e800f08e402740018002001c01d800908b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19860 : (runProg 6 (evenMask 217) (s19860,get4 s19860 0) p19860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h43 h64 h68 h76 h80 h84 h90 h93 h102 h107 h116 h117 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R (R (R (R Z4518 u38 38) u43 43) u102 102) u107 107)
  have u5 := (R (R (R (R Z4519 u38 38) u43 43) u102 102) u107 107)
  have u69 := (R (R (R (R Z4520 u38 38) u43 43) u102 102) u107 107)
  have u20 := (R (R (R (R (R Z5139 u38 38) u43 43) u84 84) u102 102) u107 107)
  have u29 := (R (R (R (R (R Z5533 u38 38) u43 43) u93 93) u102 102) u107 107)
  have u53 := (R (R (R (R (R Z5721 u38 38) u43 43) u102 102) u107 107) u117 117)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s19860 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6328 u80 80),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1358,Z7787,Z1358,Z1358⟩,(R u121 Z2541 121),Z4927⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z6586,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,(R u65 Z1695 65),(R u57 Z2940 57),(R (R Z5283 u43 43) u107 107)⟩,⟨⟨(R Z700 u80 80),(R Z6997 u28 28),(R Z700 u80 80),(R Z700 u80 80)⟩,(R u7 Z1995 7),(R Z3258 u128 128),(R (R Z5673 u43 43) u107 107)⟩,⟨⟨(R u53 (R u29 Z1038 29) 53),(R Z7526 u28 28),(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,Z2300,Z3637,(R Z6062 u28 28)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6400,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1442 u84 84) u90 90),(R Z2635 u52 52),(R (R Z4993 u43 43) u107 107)⟩,⟨⟨Z436,Z6674,Z436,Z436⟩,Z1762,(R u121 Z2962 121),(R (R Z5445 u43 43) u107 107)⟩,⟨⟨(R u71 Z745 71),Z7103,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z2053 u38 38) u56 56),Z3376,(R (R (R (R Z5719 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨Z1114,(R Z7568 u28 28),Z1114,Z1114⟩,(R u62 Z2351 62),Z3715,(R Z6132 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6472,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1584,(R u53 Z2722 53),Z5035⟩,⟨⟨(R u76 Z520 76),(R Z6891 u28 28),(R u76 Z520 76),(R u76 Z520 76)⟩,Z1823,(R u121 Z3057 121),Z5483⟩,⟨⟨(R u65 Z845 65),(R (R Z7297 u28 28) u80 80),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u121 Z2128 121),Z3430,(R (R Z5745 u38 38) u102 102)⟩,⟨⟨(R u7 Z1148 7),(R Z7688 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2425,Z3801,(R Z6196 u28 28)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z6536 u28 28),(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u120 Z2856 120),(R (R Z5249 u43 43) u107 107)⟩,⟨⟨(R Z621 u5 5),(R Z6937 u80 80),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u116 (R u68 Z1864 68) 116),(R u126 Z3199 126),(R (R Z5606 u38 38) u102 102)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z7456 u80 80),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2242,Z3564,(R (R Z5800 u43 43) u107 107)⟩,⟨⟨(R Z1206 u56 56),(R Z7748 u28 28),(R Z1206 u56 56),(R Z1206 u56 56)⟩,Z2461,Z3873,Z6252⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z6338 u80 80),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1375,Z7812,Z1375,Z1375⟩,(R (R Z2581 u52 52) u58 58),Z4935⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z6608,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,(R u65 Z1703 65),(R u121 Z2950 121),Z5297⟩,⟨⟨(R Z704 u80 80),Z7060,(R Z704 u80 80),(R Z704 u80 80)⟩,(R u71 Z2010 71),Z3317,Z5692⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z7531,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,(R Z2318 u61 61),Z3645,Z6082⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z6412 u28 28),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R u116 Z2645 116),(R (R Z5005 u38 38) u102 102)⟩,⟨⟨(R u76 Z467 76),Z6688,(R u76 Z467 76),(R u76 Z467 76)⟩,(R Z1787 u43 43),(R u126 (R u121 Z2996 121) 126),(R (R Z5457 u38 38) u102 102)⟩,⟨⟨(R u71 Z751 71),(R Z7132 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u120 Z2062 120),Z3385,(R (R Z5725 u38 38) u102 102)⟩,⟨⟨Z1126,(R Z7588 u28 28),Z1126,Z1126⟩,(R u62 Z2364 62),Z3735,Z6150⟩⟩,⟨⟨⟨Z247,Z6484,Z247,Z247⟩,Z1589,(R (R u53 Z2741 53) u61 61),Z5210⟩,⟨⟨(R u76 (R u68 Z574 68) 76),Z6895,(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,(R u116 Z1847 116),(R (R (R Z3094 u28 28) u58 58) u64 64),Z5494⟩,⟨⟨(R u65 Z853 65),(R Z7302 u80 80),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2145,Z3469,(R (R Z5755 u43 43) u107 107)⟩,⟨⟨(R u71 Z1163 71),(R Z7693 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2435,Z3830,Z6208⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z6546 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1654 u128 128),Z2869,(R (R Z5260 u38 38) u102 102)⟩,⟨⟨(R Z647 u69 69),(R Z6942 u80 80),(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R (R Z1920 u69 69) u102 102) u117 117),(R u126 Z3207 126),(R (R Z5623 u43 43) u107 107)⟩,⟨⟨Z943,(R Z7465 u80 80),Z943,Z943⟩,Z2259,Z3572,(R (R Z5810 u43 43) u107 107)⟩,⟨⟨Z1222,(R Z7753 u28 28),Z1222,Z1222⟩,Z2481,Z3877,Z6276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6356,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1390,(R u116 Z2589 116),Z4960⟩,⟨⟨(R u1 Z392 1),Z6638,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1726,(R u121 Z2954 121),Z5306⟩,⟨⟨(R u7 Z713 7),(R (R Z7072 u28 28) u80 80),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u71 Z2018 71),Z3322,(R (R Z5709 u38 38) u102 102)⟩,⟨⟨Z1079,Z7547,Z1079,Z1079⟩,Z2334,Z3663,Z6100⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6432,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1547 u90 90) u93 93),Z2665,(R (R Z5011 u38 38) u102 102)⟩,⟨⟨(R u76 Z479 76),Z6708,(R u76 Z479 76),(R u76 Z479 76)⟩,(R (R Z1813 u67 67) u107 107),(R u57 Z3022 57),(R (R Z5463 u38 38) u102 102)⟩,⟨⟨Z782,Z7179,Z782,Z782⟩,(R u120 Z2076 120),Z3412,(R (R Z5731 u38 38) u102 102)⟩,⟨⟨(R u7 Z1132 7),(R Z7592 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u126 Z2384 126),Z3762,Z6160⟩⟩,⟨⟨⟨(R Z273 u38 38),Z6500,(R Z273 u38 38),(R Z273 u38 38)⟩,(R Z1601 u93 93),(R u62 Z2790 62),(R (R Z5236 u38 38) u102 102)⟩,⟨⟨(R u76 Z582 76),Z6900,(R u76 Z582 76),(R u76 Z582 76)⟩,(R u68 Z1853 68),(R u116 Z3117 116),Z5591⟩,⟨⟨Z864,(R (R Z7401 u28 28) u80 80),Z864,Z864⟩,Z2164,Z3475,Z5773⟩,⟨⟨(R u71 Z1171 71),(R Z7734 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2448 u107 107),Z3858,Z6218⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z6554 u28 28),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R (R Z1658 u80 80) u128 128),(R u120 (R u116 Z2911 116) 120),(R (R Z5266 u38 38) u102 102)⟩,⟨⟨Z652,Z6962,Z652,Z652⟩,Z1977,Z3229,Z5637⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z7502 u28 28),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R u76 Z2283 76),Z3596,Z5846⟩,⟨⟨(R Z1229 u84 84),(R Z7762 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R (R Z2503 u80 80) u128 128),Z3881,(R Z6300 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6380,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u76 Z1426 76),Z2611,Z4985⟩,⟨⟨(R u65 Z422 65),Z6658,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1758,(R u121 Z2958 121),Z5435⟩,⟨⟨(R u7 Z720 7),(R Z7077 u80 80),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u71 Z2023 71),Z3341,(R (R Z5715 u38 38) u102 102)⟩,⟨⟨Z1103,Z7557,Z1103,Z1103⟩,Z2345,Z3692,(R Z6112 u80 80)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6452,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1560,(R u120 (R u116 Z2703 116) 120),(R (R Z5023 u43 43) u107 107)⟩,⟨⟨Z493,Z6887,Z493,Z493⟩,(R (R Z1817 u67 67) u107 107),(R u121 Z3045 121),(R (R Z5475 u43 43) u107 107)⟩,⟨⟨(R u1 Z817 1),Z7223,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u121 Z2115 121),Z3422,(R (R Z5737 u38 38) u102 102)⟩,⟨⟨(R u7 Z1141 7),(R Z7633 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2396 u102 102),Z3780,Z6184⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z6518,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,(R Z1605 u93 93),Z2825,Z5241⟩,⟨⟨(R u76 (R u68 Z592 68) 76),Z6925,(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,(R u68 Z1859 68),(R u62 Z3191 62),(R (R Z5600 u38 38) u102 102)⟩,⟨⟨(R u26 Z882 26),(R (R Z7444 u28 28) u80 80),(R u26 Z882 26),(R u26 Z882 26)⟩,Z2185,Z3515,(R (R Z5791 u43 43) u107 107)⟩,⟨⟨Z1177,(R Z7743 u28 28),Z1177,Z1177⟩,(R Z2452 u107 107),Z3863,(R Z6236 u80 80)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z6572,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u1 Z1672 1),(R u120 Z2920 120),Z5272⟩,⟨⟨Z663,(R Z6982 u28 28),Z663,Z663⟩,(R u7 Z1987 7),(R (R Z3234 u61 61) u64 64),(R (R Z5661 u38 38) u102 102)⟩,⟨⟨(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),Z7518,(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52)⟩,(R u76 Z2287 76),Z3619,Z6040⟩,⟨⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z7771,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,Z2507,Z4221,(R (R Z6312 u28 28) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6330 u80 80),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1360,Z7788,Z1360,Z1360⟩,(R u121 Z2542 121),(R (R Z4928 u43 43) u107 107)⟩,⟨⟨(R u71 Z363 71),Z6588,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u65 Z1698 65),(R u57 Z2945 57),(R (R Z5284 u43 43) u107 107)⟩,⟨⟨(R Z701 u80 80),Z7012,(R Z701 u80 80),(R Z701 u80 80)⟩,(R u7 Z1996 7),(R Z3259 u128 128),(R (R Z5674 u43 43) u107 107)⟩,⟨⟨Z1050,(R Z7527 u28 28),Z1050,Z1050⟩,Z2304,Z3641,Z6068⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6404,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u29 Z1461 29),(R u116 Z2640 116),(R (R Z5002 u38 38) u102 102)⟩,⟨⟨Z440,Z6676,Z440,Z440⟩,(R Z1763 u102 102),(R u121 Z2963 121),Z5449⟩,⟨⟨(R u71 Z746 71),(R Z7128 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z2054 u38 38) u56 56),Z3380,(R (R (R (R Z5720 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨Z1123,(R Z7578 u28 28),Z1123,Z1123⟩,(R u62 Z2354 62),Z3725,Z6136⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z6476,(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,Z1585,(R u53 Z2731 53),Z5036⟩,⟨⟨(R u76 Z522 76),Z6892,(R u76 Z522 76),(R u76 Z522 76)⟩,Z1829,Z3071,Z5487⟩,⟨⟨(R u65 Z847 65),(R Z7298 u80 80),(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z2131 u107 107),Z3441,(R (R Z5746 u38 38) u102 102)⟩,⟨⟨(R u7 Z1149 7),(R Z7689 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2426 u43 43),Z3803,Z6200⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z6538 u28 28),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1633,(R u120 Z2859 120),Z5256⟩,⟨⟨Z629,(R Z6938 u80 80),Z629,Z629⟩,(R u53 Z1885 53),(R u126 Z3204 126),Z5610⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z7457 u80 80),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2253,Z3566,(R (R Z5801 u43 43) u107 107)⟩,⟨⟨Z1210,(R Z7749 u28 28),Z1210,Z1210⟩,Z2463,Z3874,Z6260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6340 u80 80),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1384,(R (R Z2582 u52 52) u58 58),Z4953⟩,⟨⟨(R u71 Z370 71),Z6614,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u65 Z1704 65),(R u121 Z2951 121),Z5301⟩,⟨⟨Z705,Z7061,Z705,Z705⟩,(R u71 Z2012 71),Z3318,Z5696⟩,⟨⟨(R (R (R Z1075 u69 69) u93 93) u117 117),Z7539,(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,Z2322,Z3647,Z6084⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z6416,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R u126 Z1541 126),(R u116 Z2646 116),(R (R Z5006 u38 38) u102 102)⟩,⟨⟨(R u76 Z470 76),Z6690,(R u76 Z470 76),(R u76 Z470 76)⟩,Z1788,(R u126 (R u121 Z2997 121) 126),(R (R Z5458 u38 38) u102 102)⟩,⟨⟨Z774,(R Z7134 u28 28),Z774,Z774⟩,(R u120 Z2064 120),Z3386,(R (R Z5726 u38 38) u102 102)⟩,⟨⟨Z1127,(R Z7589 u28 28),Z1127,Z1127⟩,(R u62 Z2367 62),Z3752,Z6152⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6490,(R Z268 u5 5),(R Z268 u5 5)⟩,Z1597,Z2772,(R (R Z5211 u38 38) u102 102)⟩,⟨⟨(R u76 Z576 76),Z6896,(R u76 Z576 76),(R u76 Z576 76)⟩,(R u68 Z1848 68),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z5502⟩,⟨⟨(R u65 Z854 65),(R Z7303 u80 80),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2151,Z3470,(R (R Z5759 u43 43) u107 107)⟩,⟨⟨(R u71 Z1165 71),Z7697,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2437,Z3833,Z6212⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z6548 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1655 u80 80) u128 128),(R Z2877 u117 117),(R (R Z5261 u38 38) u102 102)⟩,⟨⟨(R (R Z649 u69 69) u93 93),(R Z6949 u28 28),(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,(R (R (R Z1921 u69 69) u102 102) u117 117),(R u126 Z3208 126),Z5625⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z7471 u80 80),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R (R Z2264 u12 12) u43 43),Z3575,(R (R Z5816 u43 43) u107 107)⟩,⟨⟨(R u120 Z1223 120),(R Z7755 u28 28),(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z2482,Z3878,Z6278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6362 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1391,(R u116 Z2590 116),Z4965⟩,⟨⟨(R u1 Z398 1),Z6644,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1734 u38 38),(R u121 Z2955 121),Z5312⟩,⟨⟨(R u7 Z714 7),(R Z7073 u80 80),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u71 Z2019 71),Z3324,(R (R Z5710 u38 38) u102 102)⟩,⟨⟨Z1082,Z7548,Z1082,Z1082⟩,Z2336,Z3689,Z6102⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6434,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1553,(R u120 (R u116 Z2693 116) 120),(R (R Z5012 u43 43) u107 107)⟩,⟨⟨(R u76 Z481 76),Z6884,(R u76 Z481 76),(R u76 Z481 76)⟩,(R Z1814 u67 67),(R u57 Z3029 57),(R (R Z5464 u43 43) u107 107)⟩,⟨⟨(R Z783 u12 12),(R Z7193 u80 80),(R Z783 u12 12),(R Z783 u12 12)⟩,(R Z2078 u102 102),Z3413,(R (R Z5732 u38 38) u102 102)⟩,⟨⟨(R u7 Z1135 7),(R Z7593 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u126 Z2386 126),Z3763,Z6168⟩⟩,⟨⟨⟨Z287,Z6508,Z287,Z287⟩,(R Z1602 u93 93),(R u126 (R u120 Z2809 120) 126),(R (R Z5238 u43 43) u107 107)⟩,⟨⟨(R u76 (R u68 Z586 68) 76),(R Z6922 u28 28),(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,(R u116 (R u68 Z1854 68) 116),(R Z3120 u128 128),Z5596⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R (R Z7413 u28 28) u80 80),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,Z2167,Z3501,Z5774⟩,⟨⟨(R u71 Z1172 71),(R Z7736 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2449 u107 107),Z3859,Z6220⟩⟩,⟨⟨⟨Z334,(R Z6560 u28 28),Z334,Z334⟩,Z1659,(R u120 Z2914 120),(R (R Z5267 u38 38) u102 102)⟩,⟨⟨Z653,Z6967,Z653,Z653⟩,(R u7 Z1981 7),Z3231,(R (R (R (R Z5654 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨(R u20 Z971 20),Z7508,(R u20 Z971 20),(R u20 Z971 20)⟩,(R u76 Z2284 76),Z3613,Z5852⟩,⟨⟨(R u121 Z1276 121),(R Z7763 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2504 u80 80) u128 128),Z3882,(R Z6304 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6384,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,Z1427,Z2613,Z4989⟩,⟨⟨(R u65 Z424 65),Z6660,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1759 u102 102),(R u121 Z2959 121),Z5436⟩,⟨⟨(R u7 Z722 7),(R Z7078 u80 80),(R u7 Z722 7),(R u7 Z722 7)⟩,Z2024,Z3372,(R (R Z5716 u38 38) u102 102)⟩,⟨⟨Z1105,Z7558,Z1105,Z1105⟩,Z2346,Z3696,Z6124⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6460,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u29 Z1566 29),(R u120 (R u116 Z2704 116) 120),(R (R Z5024 u43 43) u107 107)⟩,⟨⟨(R Z514 u12 12),Z6888,(R Z514 u12 12),(R Z514 u12 12)⟩,Z1818,(R u121 Z3046 121),(R (R Z5476 u43 43) u107 107)⟩,⟨⟨(R u1 Z823 1),(R Z7248 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u121 Z2117 121),Z3424,(R (R Z5738 u38 38) u102 102)⟩,⟨⟨(R u7 Z1143 7),Z7639,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2401,Z3782,Z6188⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z6520,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,Z1606,(R u53 Z2836 53),Z5242⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z6927,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,(R u116 (R u68 Z1860 68) 116),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R Z5601 u38 38) u102 102)⟩,⟨⟨Z897,(R (R Z7445 u28 28) u80 80),Z897,Z897⟩,Z2186,Z3531,(R (R Z5795 u43 43) u107 107)⟩,⟨⟨Z1182,(R Z7744 u28 28),Z1182,Z1182⟩,(R Z2453 u107 107),Z3864,Z6240⟩⟩,⟨⟨⟨(R u7 Z342 7),Z6576,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u65 Z1689 65),(R u120 (R u116 Z2923 116) 120),Z5275⟩,⟨⟨Z683,Z6988,Z683,Z683⟩,(R u7 Z1990 7),Z3254,(R (R Z5663 u43 43) u107 107)⟩,⟨⟨Z1023,(R Z7522 u28 28),Z1023,Z1023⟩,(R u76 Z2288 76),Z3620,(R Z6044 u80 80)⟩,⟨⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z7772,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,(R u57 Z2509 57),(R (R Z4469 u38 38) u102 102),(R Z6316 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6332 u80 80),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1363 u25 25) u28 28),Z7791,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,(R Z2556 u117 117),Z4930⟩,⟨⟨(R u71 Z364 71),Z6592,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u65 Z1700 65),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z5292⟩,⟨⟨(R Z702 u80 80),(R Z7058 u28 28),(R Z702 u80 80),(R Z702 u80 80)⟩,(R u7 Z1997 7),(R Z3260 u128 128),(R (R Z5678 u43 43) u107 107)⟩,⟨⟨(R (R Z1072 u69 69) u117 117),(R Z7528 u28 28),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,Z2310,Z3642,Z6074⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6408,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R u116 Z2643 116),(R (R (R (R Z5003 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨(R u26 Z459 26),Z6678,(R u26 Z459 26),(R u26 Z459 26)⟩,(R Z1764 u102 102),(R u121 Z2964 121),(R (R Z5454 u38 38) u102 102)⟩,⟨⟨(R u71 Z748 71),(R Z7129 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z2055 u56 56),Z3382,(R (R (R (R Z5723 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨Z1124,Z7580,Z1124,Z1124⟩,(R u62 Z2358 62),Z3727,Z6142⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),Z6478,(R u76 (R u68 Z185 68) 76),(R u76 (R u68 Z185 68) 76)⟩,Z1586,(R u53 Z2735 53),Z5042⟩,⟨⟨(R u76 Z525 76),Z6893,(R u76 Z525 76),(R u76 Z525 76)⟩,Z1845,(R (R (R Z3092 u52 52) u58 58) u64 64),Z5489⟩,⟨⟨(R u65 Z849 65),(R Z7299 u80 80),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2136,Z3443,(R (R Z5752 u38 38) u102 102)⟩,⟨⟨(R u71 Z1158 71),(R Z7690 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2430,Z3806,Z6204⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z6542 u28 28),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1634,(R u120 Z2860 120),(R (R Z5258 u38 38) u102 102)⟩,⟨⟨Z632,(R Z6939 u80 80),Z632,Z632⟩,(R (R Z1893 u5 5) u38 38),(R u126 Z3205 126),Z5615⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z7458 u80 80),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2254,Z3568,(R (R Z5802 u43 43) u107 107)⟩,⟨⟨(R u120 Z1212 120),(R Z7750 u28 28),(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2472,Z3875,Z6268⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z6348 u80 80),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1388,(R (R Z2584 u52 52) u58 58),(R (R Z4955 u38 38) u102 102)⟩,⟨⟨Z387,Z6628,Z387,Z387⟩,Z1706,(R u121 Z2952 121),Z5302⟩,⟨⟨(R u7 Z707 7),Z7063,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u71 Z2013 71),Z3319,Z5707⟩,⟨⟨Z1076,Z7541,Z1076,Z1076⟩,Z2328,Z3651,Z6086⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z6424,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R u126 Z1542 126),(R u116 Z2649 116),(R (R Z5007 u38 38) u102 102)⟩,⟨⟨Z473,Z6698,Z473,Z473⟩,(R Z1790 u43 43),(R u57 Z3019 57),(R (R Z5459 u38 38) u102 102)⟩,⟨⟨(R Z779 u12 12),(R Z7136 u28 28),(R Z779 u12 12),(R Z779 u12 12)⟩,(R u120 Z2073 120),Z3388,(R (R Z5727 u38 38) u102 102)⟩,⟨⟨Z1128,(R Z7590 u28 28),Z1128,Z1128⟩,(R u126 Z2377 126),Z3754,Z6154⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),Z6492,(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,Z1598,(R u62 (R u53 Z2777 53) 62),(R (R Z5213 u43 43) u107 107)⟩,⟨⟨(R u76 (R u68 Z580 68) 76),Z6897,(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,Z1849,(R u116 Z3105 116),Z5588⟩,⟨⟨(R u65 Z856 65),(R Z7322 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z2157 u58 58),Z3471,(R (R Z5760 u43 43) u107 107)⟩,⟨⟨(R u71 Z1167 71),Z7708,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2441,Z3835,Z6214⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z6550 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1656 u80 80) u128 128),(R u120 (R u116 Z2905 116) 120),(R (R Z5262 u38 38) u102 102)⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z6955,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,(R (R (R Z1922 u69 69) u102 102) u117 117),(R u126 Z3209 126),Z5631⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z7480 u80 80),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R (R Z2267 u12 12) u43 43),Z3589,Z5822⟩,⟨⟨(R u120 Z1224 120),(R Z7759 u28 28),(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2485,Z3879,Z6292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6368,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1392,(R u116 Z2599 116),(R (R Z4982 u43 43) u107 107)⟩,⟨⟨(R u65 Z415 65),Z6652,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1746,(R u121 Z2956 121),(R (R Z5432 u38 38) u102 102)⟩,⟨⟨(R u7 Z716 7),(R Z7074 u80 80),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u71 Z2021 71),Z3326,(R (R Z5711 u38 38) u102 102)⟩,⟨⟨Z1088,Z7549,Z1088,Z1088⟩,Z2342,Z3690,Z6104⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6440,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u29 Z1554 29),(R u120 (R u116 Z2697 116) 120),(R (R Z5021 u43 43) u107 107)⟩,⟨⟨Z484,Z6885,Z484,Z484⟩,(R (R Z1815 u67 67) u107 107),(R u57 Z3031 57),Z5468⟩,⟨⟨Z811,(R Z7205 u28 28),Z811,Z811⟩,Z2083,Z3415,(R (R Z5733 u38 38) u102 102)⟩,⟨⟨(R u7 Z1137 7),(R Z7594 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u126 Z2390 126),Z3776,Z6172⟩⟩,⟨⟨⟨Z290,Z6512,Z290,Z290⟩,(R Z1603 u93 93),(R u126 (R u120 Z2813 120) 126),Z5239⟩,⟨⟨(R u76 (R u68 Z587 68) 76),Z6923,(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,(R u68 Z1857 68),(R u126 (R u121 Z3151 121) 126),(R (R Z5598 u38 38) u102 102)⟩,⟨⟨(R u20 Z877 20),(R Z7414 u80 80),(R u20 Z877 20),(R u20 Z877 20)⟩,Z2171,Z3505,Z5777⟩,⟨⟨(R u71 Z1174 71),(R Z7738 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2450 u107 107),Z3860,Z6224⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z6566 u28 28),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u1 Z1663 1),(R u120 (R u116 Z2916 116) 120),(R (R Z5268 u43 43) u107 107)⟩,⟨⟨Z654,(R Z6972 u28 28),Z654,Z654⟩,(R u7 Z1984 7),(R (R Z3232 u61 61) u64 64),(R (R Z5656 u38 38) u102 102)⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z7512 u28 28),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,Z2285,Z3615,Z6032⟩,⟨⟨(R u121 Z1277 121),(R Z7765 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2505 u80 80) u128 128),Z3883,(R Z6308 u80 80)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6386,Z35,Z35⟩,(R u76 Z1430 76),Z2632,Z4990⟩,⟨⟨(R u65 Z430 65),Z6664,(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1760 u102 102),(R u121 Z2960 121),Z5438⟩,⟨⟨(R u7 Z723 7),(R Z7085 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,Z2030,Z3373,(R (R (R (R Z5717 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨Z1108,Z7561,Z1108,Z1108⟩,Z2347,Z3708,Z6128⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6464,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u29 Z1568 29),(R u120 (R u116 Z2709 116) 120),(R (R Z5027 u43 43) u107 107)⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z6889,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,Z1819,(R u121 Z3048 121),(R (R Z5479 u43 43) u107 107)⟩,⟨⟨(R u65 Z840 65),(R Z7252 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u121 Z2119 121),Z3425,(R (R Z5741 u38 38) u102 102)⟩,⟨⟨(R u7 Z1145 7),(R Z7645 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2404,Z3783,Z6192⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z6524,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,Z1614,(R u53 Z2838 53),Z5245⟩,⟨⟨Z599,Z6928,Z599,Z599⟩,(R u68 Z1862 68),(R u126 Z3197 126),(R (R Z5602 u38 38) u102 102)⟩,⟨⟨Z909,(R (R Z7446 u28 28) u80 80),Z909,Z909⟩,Z2187,Z3550,(R (R Z5796 u43 43) u107 107)⟩,⟨⟨(R u20 Z1187 20),(R Z7745 u28 28),(R u20 Z1187 20),(R u20 Z1187 20)⟩,Z2454,Z3866,Z6244⟩⟩,⟨⟨⟨(R u7 Z343 7),Z6580,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u65 Z1692 65),(R (R u120 Z2928 120) u128 128),(R (R Z5278 u43 43) u107 107)⟩,⟨⟨Z684,(R Z6992 u28 28),Z684,Z684⟩,(R u7 Z1992 7),Z3255,Z5670⟩,⟨⟨(R u29 Z1025 29),(R Z7523 u28 28),(R u29 Z1025 29),(R u29 Z1025 29)⟩,(R Z2289 u107 107),Z3632,Z6052⟩,⟨⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z7777,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,(R u57 (R u53 Z2512 53) 57),Z4924,(R Z6320 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z6334 u80 80),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1372,Z7809,Z1372,Z1372⟩,Z2560,Z4931⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z6600,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,(R u65 Z1701 65),(R u121 Z2949 121),Z5296⟩,⟨⟨Z703,Z7059,Z703,Z703⟩,(R u71 Z2007 71),(R Z3261 u128 128),(R (R Z5679 u43 43) u107 107)⟩,⟨⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R Z7530 u28 28),(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,Z2313,Z3644,Z6080⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6410 u28 28),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R u116 Z2644 116),(R (R Z5004 u38 38) u102 102)⟩,⟨⟨(R Z462 u12 12),Z6680,(R Z462 u12 12),(R Z462 u12 12)⟩,Z1765,(R u126 (R u121 Z2992 121) 126),(R (R (R (R Z5455 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨(R u71 Z749 71),(R Z7130 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z2056 u38 38) u56 56),Z3384,(R (R (R (R Z5724 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨Z1125,Z7581,Z1125,Z1125⟩,(R u62 Z2360 62),Z3729,Z6148⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z6480,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,Z1588,(R (R u53 Z2740 53) u61 61),Z5046⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z6894,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,Z1846,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z5493⟩,⟨⟨(R u65 Z851 65),(R Z7300 u80 80),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2143,Z3445,(R (R Z5754 u43 43) u107 107)⟩,⟨⟨(R u71 Z1161 71),(R Z7692 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2431,Z3823,Z6206⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z6544 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1637,Z2868,(R (R (R (R Z5259 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R Z6941 u80 80),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,(R (R Z1919 u69 69) u102 102),(R u126 Z3206 126),(R (R Z5618 u43 43) u107 107)⟩,⟨⟨(R u20 Z926 20),(R Z7464 u80 80),(R u20 Z926 20),(R u20 Z926 20)⟩,Z2256,Z3570,(R (R Z5809 u43 43) u107 107)⟩,⟨⟨(R u120 Z1217 120),(R Z7751 u28 28),(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R Z2477 u64 64),Z3876,Z6272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6352,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1389,(R (R Z2586 u52 52) u58 58),(R (R Z4957 u43 43) u107 107)⟩,⟨⟨(R u1 Z389 1),Z6632,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1712,(R u121 Z2953 121),Z5305⟩,⟨⟨(R u7 Z710 7),Z7064,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u71 Z2016 71),Z3321,(R (R (R (R Z5708 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨Z1077,Z7542,Z1077,Z1077⟩,Z2332,Z3661,Z6092⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z6428,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R u126 Z1546 126),Z2658,(R (R Z5010 u38 38) u102 102)⟩,⟨⟨(R u76 Z477 76),Z6700,(R u76 Z477 76),(R u76 Z477 76)⟩,(R Z1791 u43 43),(R u57 Z3020 57),(R (R Z5462 u38 38) u102 102)⟩,⟨⟨(R Z780 u12 12),(R Z7173 u80 80),(R Z780 u12 12),(R Z780 u12 12)⟩,(R u120 Z2075 120),Z3390,(R (R Z5730 u38 38) u102 102)⟩,⟨⟨Z1129,(R Z7591 u28 28),Z1129,Z1129⟩,(R u126 Z2380 126),Z3757,Z6156⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),(R Z6494 u28 28),(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,(R Z1600 u93 93),(R u62 (R u53 Z2781 53) 62),Z5216⟩,⟨⟨(R u76 (R u68 Z581 68) 76),Z6898,(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,(R u68 Z1851 68),(R u116 Z3106 116),(R (R Z5589 u43 43) u107 107)⟩,⟨⟨Z859,(R Z7358 u28 28),Z859,Z859⟩,(R Z2159 u58 58),Z3472,Z5767⟩,⟨⟨(R u71 Z1169 71),(R Z7733 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2443,Z3854,Z6216⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z6552 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1657 u80 80) u128 128),(R u120 (R u116 Z2910 116) 120),(R (R Z5263 u38 38) u102 102)⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R Z6961 u28 28),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,(R (R Z1923 u69 69) u117 117),(R (R u126 Z3210 126) u128 128),Z5636⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z7491 u28 28),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u76 Z2281 76),Z3591,Z5831⟩,⟨⟨(R u120 Z1228 120),(R Z7760 u28 28),(R u120 Z1228 120),(R u120 Z1228 120)⟩,Z2491,Z3880,(R Z6296 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6370,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1393,(R u116 Z2602 116),Z4983⟩,⟨⟨(R u65 Z418 65),Z6656,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1752,(R u121 Z2957 121),Z5433⟩,⟨⟨(R u7 Z719 7),(R Z7075 u80 80),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u71 Z2022 71),Z3333,(R (R Z5712 u38 38) u102 102)⟩,⟨⟨(R Z1098 u30 30),Z7553,(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2344,Z3691,Z6108⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6448,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u29 Z1557 29),(R u120 (R u116 Z2698 116) 120),(R (R Z5022 u43 43) u107 107)⟩,⟨⟨(R Z491 u90 90),(R Z6886 u80 80),(R Z491 u90 90),(R Z491 u90 90)⟩,(R (R Z1816 u67 67) u107 107),(R u57 Z3033 57),(R (R Z5474 u43 43) u107 107)⟩,⟨⟨(R u1 Z814 1),(R Z7217 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u57 Z2089 57),Z3417,(R (R Z5736 u38 38) u102 102)⟩,⟨⟨(R u7 Z1139 7),(R Z7596 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u126 Z2393 126),Z3778,(R Z6176 u80 80)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6516,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1604,(R u126 Z2816 126),Z5240⟩,⟨⟨(R u76 Z588 76),Z6924,(R u76 Z588 76),(R u76 Z588 76)⟩,(R u116 Z1858 116),(R u126 (R u121 Z3156 121) 126),(R (R (R (R Z5599 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z7419 u80 80),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,Z2183,Z3512,Z5788⟩,⟨⟨(R u71 Z1175 71),(R Z7741 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2451,Z3861,Z6232⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z6568 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u1 Z1666 1),(R u120 (R u116 Z2917 116) 120),Z5270⟩,⟨⟨Z657,Z6978,Z657,Z657⟩,(R u7 Z1986 7),(R (R Z3233 u61 61) u64 64),(R (R Z5658 u38 38) u102 102)⟩,⟨⟨(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52),Z7514,(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52)⟩,(R u76 Z2286 76),Z3616,Z6034⟩,⟨⟨(R (R Z1282 u90 90) u93 93),Z7769,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R (R Z2506 u80 80) u128 128),Z3886,(R (R Z6310 u28 28) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6392,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u76 Z1439 76),(R Z2634 u52 52),(R (R Z4991 u38 38) u102 102)⟩,⟨⟨(R u65 Z431 65),Z6672,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1761 u102 102),(R u121 Z2961 121),Z5442⟩,⟨⟨(R u71 Z742 71),(R Z7097 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z2052 u38 38),Z3375,(R (R (R (R Z5718 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨Z1110,Z7563,Z1110,Z1110⟩,Z2348,Z3713,(R Z6130 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6468,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1571,(R u116 (R Z2716 u84 84) 116),Z5031⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z6890,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,Z1820,(R u121 Z3055 121),Z5481⟩,⟨⟨(R u65 Z843 65),(R Z7254 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u121 Z2126 121),Z3427,(R (R Z5742 u38 38) u102 102)⟩,⟨⟨(R u7 Z1146 7),(R Z7648 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2423 u43 43),Z3787,(R Z6194 u28 28)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z6532,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u53 Z2839 53),(R (R Z5247 u38 38) u102 102)⟩,⟨⟨(R u29 Z609 29),(R (R Z6936 u28 28) u80 80),(R u29 Z609 29),(R u29 Z609 29)⟩,(R u116 (R u68 Z1863 68) 116),(R u126 Z3198 126),(R (R Z5603 u38 38) u102 102)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z7448 u28 28) u80 80),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2188,Z3563,(R (R Z5797 u43 43) u107 107)⟩,⟨⟨(R u20 Z1193 20),(R Z7747 u28 28),(R u20 Z1193 20),(R u20 Z1193 20)⟩,Z2459,Z3868,Z6248⟩⟩,⟨⟨⟨(R u7 Z344 7),Z6584,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u65 Z1694 65),(R u57 Z2939 57),(R (R Z5279 u43 43) u107 107)⟩,⟨⟨(R Z699 u80 80),(R Z6996 u28 28),(R Z699 u80 80),(R Z699 u80 80)⟩,(R u7 Z1993 7),Z3257,Z5671⟩,⟨⟨(R u53 (R u29 Z1032 29) 53),(R Z7524 u28 28),(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,Z2295,Z3635,Z6056⟩,⟨⟨Z1341,Z7778,Z1341,Z1341⟩,(R u57 (R u53 Z2518 53) 57),(R (R Z4926 u38 38) u102 102),(R Z6324 u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19860 ok19860)
