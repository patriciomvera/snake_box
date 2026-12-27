import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s35757 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 936857580050448454) (lf 57349)) (node (lf 88859811120685952419553286) (lf 1008926172627337306) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 56630151028807) (lf 1026940568519524404) (lf 56630151028807) (lf 56630151028807)) (node (lf 15772442819) (lf 882786900220870668) (lf 15772442819) (lf 15772442819))) (node (node (lf 900803497552822404) (lf 3219847) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707655931444491223180) (lf 8412553050711841521688) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8634004080183119200394) (lf 9150639005135377612858) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906676941) (lf 909815095591780384) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161240211) (lf 123154362794024) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091751) (lf 1053965465221333020) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008921229322191048) (lf 9150621011627589025888) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2105533) (lf 7305658335394219212826) (lf 2105533) (lf 2105533))) (node (node (lf 6375596055) (lf 1008906381418037302) (lf 6375596055) (lf 6375596055)) (node (lf 175926223028272) (lf 1035953265466703912) (lf 175926223028272) (lf 175926223028272)) (node (lf 999920078253867210) (lf 7010393326728413020168) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3473693) (lf 909817290588504100) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335429) (lf 3244369) (lf 1335429) (lf 1335429)) (node (lf 26940786647049) (lf 1117015860944044043) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933166964805) (lf 9150449851752004452406) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927719) (lf 7453178237092054122508) (lf 7449927719) (lf 7449927719))) (node (node (lf 42333143932933) (lf 900803497686532120) (lf 42333143932933) (lf 42333143932933)) (node (lf 11879702695) (lf 9150566928849641881624) (lf 11879702695) (lf 11879702695)) (node (lf 114912724082829) (lf 9150620994035402981440) (lf 114912724082829) (lf 114912724082829)) (node (lf 909361) (lf 909823891684802608) (lf 909361) (lf 909361))) (node (node (lf 1253401) (lf 837764092583575563) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 116553870114856) (lf 1531963) (lf 1531963)) (node (lf 14698569923) (lf 792710508083281932) (lf 14698569923) (lf 14698569923)) (node (lf 2105593) (lf 7674755346455666966554) (lf 2105593) (lf 2105593))) (node (node (lf 87045020344130017658339344) (lf 1026922976333217803) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 141300197695649) (lf 9150449846254446313516) (lf 141300197695649) (lf 141300197695649)) (node (lf 1576312652513787934) (lf 7453178234893030866952) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3457321) (lf 999900283486847014) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2483134469) (lf 3473755) (lf 2483134469) (lf 2483134469)) (node (lf 129204361732267) (lf 864774695634042904) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933703852041) (lf 9150593966940080570422) (lf 48933703852041) (lf 48933703852041)) (node (lf 991335) (lf 828755799320117260) (lf 991335) (lf 991335))) (node (node (lf 385031) (lf 102258473926667) (lf 385031) (lf 385031)) (node (lf 4362477585) (lf 136347495235612) (lf 4362477585) (lf 4362477585)) (node (lf 5436465223) (lf 9150539935839179931724) (lf 5436465223) (lf 5436465223)) (node (lf 111830139851395718072385586) (lf 909815090625380374) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 50031738724379) (lf 102258474123275) (lf 50031738724379) (lf 50031738724379)) (node (lf 855786745484361882) (lf 954865381221548072) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1818834) (lf 909811795379175450) (lf 1818834) (lf 1818834)) (node (lf 3383707) (lf 909828290536620064) (lf 3383707) (lf 3383707))) (node (node (lf 2886000675) (lf 1008916277022687304) (lf 2886000675) (lf 2886000675)) (node (lf 14161600707) (lf 1035927976698888244) (lf 14161600707) (lf 14161600707)) (node (lf 1843297) (lf 7453232278088559411208) (lf 1843297) (lf 1843297)) (node (lf 3375413) (lf 7453340383171314171946) (lf 3375413) (lf 3375413)))) (node (node (node (lf 581639) (lf 3457387) (lf 581639) (lf 581639)) (node (lf 1351106279510458404) (lf 7084324427007554584600) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 50032947060803) (lf 8043735281518988918842) (lf 50032947060803) (lf 50032947060803)) (node (lf 13355992209000575352874) (lf 8191264172823892541452) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 2214731789) (lf 9060122664) (lf 2214731789) (lf 2214731789)) (node (lf 12282388643) (lf 981886979388424220) (lf 12282388643) (lf 12282388643)) (node (lf 14966972615) (lf 8634112170965712289876) (lf 14966972615) (lf 14966972615)) (node (lf 8121147495) (lf 111056580591638) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888236557) (lf 125353654517812) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691405487) (lf 1026930672914726952) (lf 106115691405487) (lf 106115691405487)) (node (lf 12691900407449987383320) (lf 101166881923120) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3326223) (lf 7305658340891777351716) (lf 3326223) (lf 3326223))) (node (node (lf 88253503491431971867082756) (lf 1053954472319729740) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125908377182403) (lf 918844280247222324) (lf 125908377182403) (lf 125908377182403)) (node (lf 1013431976714698912) (lf 891787498916200456) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3244351) (lf 909834889216999492) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548869) (lf 3342663) (lf 548869) (lf 548869)) (node (lf 127005875364007) (lf 1053962166686400523) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736546106405347334) (lf 1035951066443415604) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 6778560549) (lf 81373256417292) (lf 6778560549) (lf 6778560549))) (node (node (lf 221195) (lf 3441021) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 8633941001194523066392) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 8412634137495366893632) (lf 1679437) (lf 1679437)) (node (lf 7449960551) (lf 792723704303190052) (lf 7449960551) (lf 7449960551))) (node (node (lf 83572884127876) (lf 125351036780555) (lf 83572884127876) (lf 83572884127876)) (node (lf 104465954168998) (lf 1117019159478976540) (lf 104465954168998) (lf 104465954168998)) (node (lf 123159329734856) (lf 9150639028225121796196) (lf 123159329734856) (lf 123159329734856)) (node (lf 1941693) (lf 6494019610548032061466) (lf 1941693) (lf 1941693))) (node (node (lf 14966595743) (lf 1053942375476805643) (lf 14966595743) (lf 14966595743)) (node (lf 106115691421881) (lf 1117019159478976552) (lf 106115691421881) (lf 106115691421881)) (node (lf 999919527894007962) (lf 747678911131074568) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211553) (lf 7453250308979743342630) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335431) (lf 3391829) (lf 1335431) (lf 1335431)) (node (lf 10920688686960707141640) (lf 1053967666459263076) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 5436416071) (lf 8412616117599299239990) (lf 5436416071) (lf 5436416071)) (node (lf 131407143526567) (lf 6272631652368769122316) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81000833945388945089052676) (lf 1008889888743620632) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226795) (lf 9150593950447406153752) (lf 12819226795) (lf 12819226795)) (node (lf 114912724033677) (lf 8043735289215570313288) (lf 114912724033677) (lf 114912724033677)) (node (lf 958563) (lf 122058139926622) (lf 958563) (lf 958563))) (node (node (lf 48930482233353) (lf 1008900880973791243) (lf 48930482233353) (lf 48930482233353)) (node (lf 11585104751532957843482) (lf 126450682724392) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1531287650886656082) (lf 134700510380058) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 17249018049) (lf 7453223284083444187168) (lf 17249018049) (lf 17249018049))) (node (node (lf 123705863954585) (lf 1116994970222805003) (lf 123705863954585) (lf 123705863954585)) (node (lf 9445602264933595480224) (lf 9150566939844758159404) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15101321435) (lf 7674566185375712411656) (lf 15101321435) (lf 15101321435)) (node (lf 3260715) (lf 7674737338654227218470) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10000343173) (lf 3244383) (lf 10000343173) (lf 10000343173)) (node (lf 102816082649251) (lf 1116976278524887064) (lf 102816082649251) (lf 102816082649251)) (node (lf 110514274869385) (lf 9150620988537844842550) (lf 110514274869385) (lf 110514274869385)) (node (lf 991333) (lf 828759097855049740) (lf 991333) (lf 991333))) (node (node (lf 81605370723245044590002182) (lf 119856096296988) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879694508) (lf 105557411659804) (lf 11879694508) (lf 11879694508)) (node (lf 6375989323) (lf 8486529206778466173004) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 101166210138134) (lf 1859795) (lf 1859795))) (node (node (lf 85232590831888008332066826) (lf 105562444922932) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105565801365676) (lf 1053944574500093992) (lf 105565801365676) (lf 105565801365676)) (node (lf 53332287332425) (lf 909815093914058784) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260681) (lf 7453367399271520305184) (lf 3260681) (lf 3260681))) (node (node (lf 15235063971) (lf 1035937874786959432) (lf 15235063971) (lf 15235063971)) (node (lf 8338874188302428700867) (lf 954865381221548084) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332287299617) (lf 7305676339897124077576) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506485) (lf 936842186887659562) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1122313) (lf 3408241) (lf 1122313) (lf 1122313)) (node (lf 97318390292645) (lf 900803493190074392) (lf 97318390292645) (lf 97318390292645)) (node (lf 99740291179273090748661770) (lf 9150539925943575281722) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130307900137643) (lf 12349243414) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 3288473609) (lf 100064886702120) (lf 3288473609) (lf 3288473609)) (node (lf 837769598262853778) (lf 1116994970222805020) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53331750412365) (lf 8634085152666482901082) (lf 53331750412365) (lf 53331750412365)) (node (lf 1693419988264583256) (lf 7453205266386399789082) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1279039888305635340) (lf 136347495333895) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953575607) (lf 1117004865827602472) (lf 12953575607) (lf 12953575607)) (node (lf 12765696389844703002698) (lf 134703731900490) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3277079) (lf 828755800930730020) (lf 3277079) (lf 3277079))) (node (node (lf 94569074278532) (lf 981901273039798283) (lf 94569074278532) (lf 94569074278532)) (node (lf 117111478853765) (lf 1026930672914726964) (lf 117111478853765) (lf 117111478853765)) (node (lf 1153045214430625952) (lf 8191264170624869285896) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3375425) (lf 111063023157322) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548875) (lf 3342667) (lf 548875) (lf 548875)) (node (lf 1035927981531652230) (lf 1117012563684425818) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13893181639) (lf 1117019159478976564) (lf 13893181639) (lf 13893181639)) (node (lf 130307497435301) (lf 882782497342144524) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1269899) (lf 3383707) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 9150485864056349065240) (lf 7449485359) (lf 7449485359)) (node (lf 44535388872717) (lf 9150539929242110165056) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927727) (lf 891803995617148966) (lf 7449927727) (lf 7449927727))) (node (node (lf 116558232961156) (lf 126453166161960) (lf 116558232961156) (lf 116558232961156)) (node (lf 136901614297241) (lf 900814488306286632) (lf 136901614297241) (lf 136901614297241)) (node (lf 6107586579) (lf 909801899371872264) (lf 6107586579) (lf 6107586579)) (node (lf 17248936127) (lf 765696604954247194) (lf 17248936127) (lf 17248936127))) (node (node (lf 999903581619609754) (lf 864793392096739386) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 106115691389089) (lf 1008900880973856812) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101305045) (lf 909808497716707336) (lf 15101305045) (lf 15101305045)) (node (lf 3195173) (lf 7453277330577507614758) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 3539285) (lf 1335443) (lf 1335443)) (node (lf 58827831877675) (lf 1117019159478976523) (lf 58827831877675) (lf 58827831877675)) (node (lf 4899528713) (lf 8265096208204882935862) (lf 4899528713) (lf 4899528713)) (node (lf 130857387704486) (lf 7453223273088327909388) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 94567463469188) (lf 1116976279532273688) (lf 94567463469188) (lf 94567463469188)) (node (lf 16040583343) (lf 9150638986443679940632) (lf 16040583343) (lf 16040583343)) (node (lf 8707854109071898132676) (lf 8265123239698251857992) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974947) (lf 909835986312708166) (lf 974947) (lf 974947))) (node (node (lf 101715631349897) (lf 1053936877918584843) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015911276715) (lf 900819985864507432) (lf 105015911276715) (lf 105015911276715)) (node (lf 121510330671253) (lf 134701584121898) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195139) (lf 7453232291282698944544) (lf 3195139) (lf 3195139))) (node (node (lf 123156108132504) (lf 1026926274868150283) (lf 123156108132504) (lf 123156108132504)) (node (lf 5033730115) (lf 9150620983040286703660) (lf 5033730115) (lf 5033730115)) (node (lf 15101321375) (lf 828752500516749320) (lf 15101321375) (lf 15101321375)) (node (lf 3391789) (lf 8191264187117543702566) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074117765) (lf 3408225) (lf 11074117765) (lf 11074117765)) (node (lf 8633913991695816810634) (lf 900803493189976088) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 936859236700815496) (lf 8412580091001303466042) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 991305) (lf 909828289194442764) (lf 991305) (lf 991305))) (node (node (lf 1302663) (lf 126450682527755) (lf 1302663) (lf 1302663)) (node (lf 1466419) (lf 125351036878876) (lf 1466419) (lf 1466419)) (node (lf 7449862223) (lf 8634058127770183745620) (lf 7449862223) (lf 7449862223)) (node (lf 2007157) (lf 909823886718533654) (lf 2007157) (lf 2007157))) (node (node (lf 120407194820755) (lf 116557292929076) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738356211759) (lf 1008911876090232872) (lf 35738356211759) (lf 35738356211759)) (node (lf 48933972287513) (lf 1103492970386636836) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195149) (lf 909815091565248544) (lf 3195149) (lf 3195149))) (node (node (lf 12013887651) (lf 954875280517398604) (lf 12013887651) (lf 12013887651)) (node (lf 55530505183301) (lf 1035930175722176564) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401054597152) (lf 7453277314084833198088) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3424567) (lf 1071957878195994672) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79791760533807327459983364) (lf 3252619) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130303739125925) (lf 1035911484024455192) (lf 130303739125925) (lf 130303739125925)) (node (lf 129206509478091) (lf 9150566947541339553850) (lf 129206509478091) (lf 129206509478091)) (node (lf 1071986469458690250) (lf 792718206745051162) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 5436219409) (lf 109960223064104) (lf 5436219409) (lf 5436219409)) (node (lf 1499191) (lf 1116998268757737500) (lf 1499191) (lf 1499191)) (node (lf 5436448841) (lf 9150612001129799385178) (lf 5436448841) (lf 5436448841)) (node (lf 140754200461496) (lf 6493992588950267789338) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 2214846491) (lf 837769590141796363) (lf 2214846491) (lf 2214846491)) (node (lf 12819325111) (lf 1117009263874179112) (lf 12819325111) (lf 12819325111)) (node (lf 104576584825607806998102042) (lf 909831586185822270) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3195163) (lf 828759099465662500) (lf 3195163) (lf 3195163))) (node (node (lf 1026915284114751620) (lf 1026937272601968724) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907840311429) (lf 1035940071326974004) (lf 125907840311429) (lf 125907840311429)) (node (lf 7181492323) (lf 693635715870965772) (lf 7181492323) (lf 7181492323)) (node (lf 3506497) (lf 7453367415764194721854) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 1035951068926492768) (lf 2751782949) (lf 2751782949)) (node (lf 15503843527) (lf 7822257256844736544822) (lf 15503843527) (lf 15503843527)) (node (lf 9003074083391570215076) (lf 6272586616372495335436) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 24740957921293) (lf 83571943735320) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228243495) (lf 8265096191712208519192) (lf 4228243495) (lf 4228243495)) (node (lf 1495237412451287052) (lf 8634085138372831739968) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16040911055) (lf 855777397621375018) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256524826167014998022) (lf 136348770959400) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1116998273120780440) (lf 100059182432296) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 14295916691) (lf 134700107661324) (lf 14295916691) (lf 14295916691)) (node (lf 17181819070) (lf 936849887898239002) (lf 17181819070) (lf 17181819070))) (node (node (lf 53328528777241) (lf 954865384644313146) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115557171361) (lf 8486322023603420708908) (lf 106115557171361) (lf 106115557171361)) (node (lf 1826911) (lf 909801896485765128) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 891813892429758502) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3342681) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 1117021359777448042) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5973286981) (lf 8486484158687564480566) (lf 5973286981) (lf 5973286981)) (node (lf 843877) (lf 7010510422517748121612) (lf 843877) (lf 843877))) (node (node (lf 253969) (lf 9060122652) (lf 253969) (lf 253969)) (node (lf 35737416605737) (lf 109955994943516) (lf 35737416605737) (lf 35737416605737)) (node (lf 8707854107422429315212) (lf 8486529204579442917448) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007667) (lf 765696601867108374) (lf 1007667) (lf 1007667))) (node (node (lf 101165808427144) (lf 100064618266676) (lf 101165808427144) (lf 101165808427144)) (node (lf 855787295844221098) (lf 1035927976698888232) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 9003002017000365523092) (lf 765696606900404250) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3350935) (lf 7453277327278972731424) (lf 3350935) (lf 3350935))) (node (node (lf 1335331) (lf 1053947873035026443) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 900819985864507444) (lf 13624713411) (lf 13624713411)) (node (lf 14967070879) (lf 6272640657369000624136) (lf 14967070879) (lf 14967070879)) (node (lf 3522861) (lf 7453277332776530870314) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221798021) (lf 3424613) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 1026904284635398168) (lf 26941055131685) (lf 26941055131685)) (node (lf 114362699776136) (lf 8043681238323460374586) (lf 114362699776136) (lf 114362699776136)) (node (lf 1925227) (lf 7453367388276404027404) (lf 1925227) (lf 1925227))) (node (node (lf 1695903) (lf 136347495137291) (lf 1695903) (lf 1695903)) (node (lf 3959873587) (lf 1026920777309929500) (lf 3959873587) (lf 3959873587)) (node (lf 16040730831) (lf 9150593983432754987092) (lf 16040730831) (lf 16040730831)) (node (lf 958517) (lf 909831583300042774) (lf 958517) (lf 958517))) (node (node (lf 981871590588432522) (lf 119856096297012) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 11732417495893935505438) (lf 918844280247222312) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 66526963769369) (lf 792727000757698602) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211535) (lf 6272640672762163413028) (lf 3211535) (lf 3211535))) (node (node (lf 29140078370853) (lf 1026932874555457612) (lf 29140078370853) (lf 29140078370853)) (node (lf 112713432342723) (lf 1008911876090232884) (lf 112713432342723) (lf 112713432342723)) (node (lf 123710025113761) (lf 7305766411889671651336) (lf 123710025113761) (lf 123710025113761)) (node (lf 3473723) (lf 7674755358550294872112) (lf 3473723) (lf 3473723)))) (node (node (node (lf 110511187370117) (lf 3449251) (lf 110511187370117) (lf 110511187370117)) (node (lf 103915460010125) (lf 8264961083723387158552) (lf 103915460010125) (lf 103915460010125)) (node (lf 129206509461699) (lf 8486529196882861523002) (lf 129206509461699) (lf 129206509461699)) (node (lf 1071985919098699946) (lf 936833394821169178) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10403094675) (lf 116557292929064) (lf 10403094675) (lf 10403094675)) (node (lf 65425170161687) (lf 1117004865827602460) (lf 65425170161687) (lf 65425170161687)) (node (lf 101553310987325458780586000) (lf 8486529217773582450784) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 25502367860) (lf 6272640667264605274138) (lf 25502367860) (lf 25502367860))) (node (node (lf 2080595991) (lf 954863182198259723) (lf 2080595991) (lf 2080595991)) (node (lf 12819292319) (lf 1117012562409111592) (lf 12819292319) (lf 12819292319)) (node (lf 122610245066955) (lf 5682227753418909384712) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326235) (lf 909828290805055524) (lf 3326235) (lf 3326235))) (node (node (lf 56628540153895) (lf 1053958870366240852) (lf 56628540153895) (lf 56628540153895)) (node (lf 8412670170696942895236) (lf 1026937269984591924) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369789603) (lf 765693309909024780) (lf 15369789603) (lf 15369789603)) (node (lf 3195205) (lf 8191264200311683235902) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90117) (lf 3227975) (lf 936859779073704010) (lf 90117)) (node (lf 88859811120685952352403462) (lf 1026940568519524363) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027628456416746422278) (lf 1035947767908483124) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15772442787) (lf 891794099475628044) (lf 15772442787) (lf 15772442787))) (node (node (lf 109961364447366) (lf 3375485) (lf 109961364447366) (lf 109961364447366)) (node (lf 8707709976289488486540) (lf 8486340027006813945880) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8634058124478226456714) (lf 7822320312737077985344) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15906676909) (lf 936836693356052512) (lf 15906676909) (lf 15906676909))) (node (node (lf 945853788618653843) (lf 123151745089547) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 855785096552530086) (lf 1117015860944044060) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 114912791199944) (lf 9150639026026098540640) (lf 114912791199944) (lf 114912791199944)) (node (lf 2007277) (lf 7453232287984164061210) (lf 2007277) (lf 2007277))) (node (node (lf 6375858207) (lf 1026920777309929483) (lf 6375858207) (lf 6375858207)) (node (lf 175926223028256) (lf 1053967664244621352) (lf 175926223028256) (lf 175926223028256)) (node (lf 999920078253867162) (lf 7453115184498247565320) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3490077) (lf 6494019617145101828134) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597573) (lf 3260753) (lf 1597573) (lf 1597573)) (node (lf 3288670245) (lf 1117015862219309152) (lf 3288670245) (lf 3288670245)) (node (lf 4899528773) (lf 7822320307239519846454) (lf 4899528773) (lf 4899528773)) (node (lf 6912794663) (lf 693631314334793740) (lf 6912794663) (lf 6912794663))) (node (node (lf 42334217674757) (lf 954846692946640920) (lf 42334217674757) (lf 42334217674757)) (node (lf 12819243183) (lf 8412724187497681911832) (lf 12819243183) (lf 12819243183)) (node (lf 121509793849541) (lf 9150639008433912496192) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449747505) (lf 111063023648842) (lf 7449747505) (lf 7449747505))) (node (node (lf 18143619768329) (lf 864785690750451723) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638576050203) (lf 119852807651368) (lf 34638576050203) (lf 34638576050203)) (node (lf 14698569875) (lf 792710508485935116) (lf 14698569875) (lf 14698569875)) (node (lf 2105569) (lf 909811793030365210) (lf 2105569) (lf 2105569))) (node (node (lf 87046200935750735069642768) (lf 1035930175722176523) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 141300197630113) (lf 9150485875051465343020) (lf 141300197630113) (lf 141300197630113)) (node (lf 1576312102422429726) (lf 6272613635771236352008) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3162411) (lf 1071957877524906022) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630618117) (lf 3490139) (lf 4630618117) (lf 4630618117)) (node (lf 102815948431523) (lf 1008889885857382424) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436416009) (lf 8486529194683838267446) (lf 5436416009) (lf 5436416009)) (node (lf 843849) (lf 7010528436916257636364) (lf 843849) (lf 843849))) (node (node (lf 385055) (lf 102263909990428) (lf 385055) (lf 385055)) (node (lf 91880723694654925561987088) (lf 1116987273641295900) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6376005711) (lf 9150566957436944203852) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 1071944679626637334) (lf 2007267) (lf 2007267))) (node (node (lf 50031738740763) (lf 102263909990452) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559227) (lf 981886979388424232) (lf 12953559227) (lf 12953559227)) (node (lf 1720518) (lf 134702523744288) (lf 1720518) (lf 1720518)) (node (lf 3178761) (lf 936849888300892192) (lf 3178761) (lf 3178761))) (node (node (lf 11208532131) (lf 1026930675263766600) (lf 11208532131) (lf 11208532131)) (node (lf 15235342531) (lf 1116992771199516724) (lf 15235342531) (lf 15235342531)) (node (lf 53332690018385) (lf 8781397851398063046664) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391797) (lf 8781541985277836836906) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1122439) (lf 3506539) (lf 1122439) (lf 1122439)) (node (lf 1351106279510458380) (lf 9150359763266782461976) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 58829979623499) (lf 8265096210403906191418) (lf 58829979623499) (lf 58829979623499)) (node (lf 13355992207350703931434) (lf 8781559983183671934988) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 3288473613) (lf 3489988619) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 1008908577555300380) (lf 12282388627) (lf 12282388627)) (node (lf 16040714439) (lf 9150621005030519259220) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 999910174259494934) (lf 8121147447) (lf 8121147447))) (node (node (lf 1279039888305635340) (lf 126450682724363) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691405471) (lf 1035937872303685672) (lf 106115691405471) (lf 106115691405471)) (node (lf 1794139) (lf 909823889604427824) (lf 1794139) (lf 1794139)) (node (lf 3162391) (lf 7453232293481722200100) (lf 3162391) (lf 3162391))) (node (node (lf 88255274378863047984037892) (lf 1117004866834595916) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747322053) (lf 954873077803057204) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564941984) (lf 8781541966586139164680) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3277119) (lf 936856486981271620) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 548871) (lf 3162443) (lf 548871) (lf 548871)) (node (lf 819750800901554310) (lf 1053962168901124186) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12027736546106338197510) (lf 1117015860944044084) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13134604253569890156580) (lf 999880490532716556) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 352267) (lf 3473789) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 9150449835259330035736) (lf 3288719403) (lf 3288719403)) (node (lf 44535388921925) (lf 9150503900445091135552) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449960527) (lf 909817294615035940) (lf 7449960527) (lf 7449960527))) (node (node (lf 954846693886673028) (lf 125353654517800) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 104465887019174) (lf 1117021358502264860) (lf 104465887019174) (lf 104465887019174)) (node (lf 1728595) (lf 9150639029324633423974) (lf 1728595) (lf 1728595)) (node (lf 1810621) (lf 828755800259641370) (lf 1810621) (lf 1810621))) (node (node (lf 12819095707) (lf 1053942377691824182) (lf 12819095707) (lf 12819095707)) (node (lf 106115691421873) (lf 1117021358502264872) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101305051) (lf 792714907404861448) (lf 15101305051) (lf 15101305051)) (node (lf 3244321) (lf 8781415882289246978086) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1204363) (lf 3424597) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 1117018059967332363) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 9150485880549023481910) (lf 44535120453641) (lf 44535120453641)) (node (lf 127008828350631) (lf 6493992581253686394892) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81000834017446539126980612) (lf 1026904287253135384) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452267) (lf 8486529178191163850776) (lf 16040452267) (lf 16040452267)) (node (lf 121510062301325) (lf 8265096218100487585864) (lf 121510062301325) (lf 121510062301325)) (node (lf 958547) (lf 130854232948846) (lf 958547) (lf 958547))) (node (node (lf 88520954912905) (lf 1026915279751708683) (lf 88520954912905) (lf 88520954912905)) (node (lf 11585104749883086422042) (lf 128649974415400) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1531287650685304900) (lf 87970863341600) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 17248821441) (lf 6272640670563140157472) (lf 17248821441) (lf 17248821441))) (node (node (lf 123708011454623) (lf 1116994971498381370) (lf 123708011454623) (lf 123708011454623)) (node (lf 9445602263833815416992) (lf 9150593961442522431532) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 123710025195679) (lf 6125057697579801018376) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309867) (lf 8781541983078813581350) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074084997) (lf 3277151) (lf 11074084997) (lf 11074084997)) (node (lf 129205167022243) (lf 774702701744554008) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912455614601) (lf 9150639002936354357302) (lf 114912455614601) (lf 114912455614601)) (node (lf 827465) (lf 7010555458514021908492) (lf 827465) (lf 827465))) (node (node (lf 1302667) (lf 123154631229468) (lf 1302667) (lf 1302667)) (node (lf 105564995961004) (lf 109955995041820) (lf 105564995961004) (lf 105564995961004)) (node (lf 7449731147) (lf 9150611993433217990732) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 909818389160312854) (lf 1859763) (lf 1859763))) (node (node (lf 85232590957989897477251082) (lf 109955995041803) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564735) (lf 1116994970222805032) (lf 1564735) (lf 1564735)) (node (lf 66526963769429) (lf 936836691275677728) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293449) (lf 7674728328156437577760) (lf 3293449) (lf 3293449))) (node (node (lf 11476983971) (lf 1053952273296474184) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 981886979388424244) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315920) (lf 7453250292487068925960) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522869) (lf 891813893100847152) (lf 3522869) (lf 3522869)))) (node (node (node (lf 22541666230281) (lf 3457393) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318390292621) (lf 981868287690702872) (lf 97318390292621) (lf 97318390292621)) (node (lf 99740291233317385855918090) (lf 8265123232001670463546) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407411962059) (lf 111060607123478) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5435957257) (lf 102258474024971) (lf 5435957257) (lf 5435957257)) (node (lf 1387172460461703204) (lf 1026926274868150300) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 5436465225) (lf 9150593986731289870426) (lf 5436465225) (lf 5436465225)) (node (lf 17181909236) (lf 8781370839695903424538) (lf 17181909236) (lf 17181909236))) (node (node (lf 156132597514252) (lf 136348502523956) (lf 156132597514252) (lf 156132597514252)) (node (lf 12953575599) (lf 1008922871206674472) (lf 12953575599) (lf 12953575599)) (node (lf 12765696389844703002650) (lf 111063023444042) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3293463) (lf 7010528450110397169700) (lf 3293463) (lf 3293463))) (node (node (lf 125355869642914) (lf 981901276328181844) (lf 125355869642914) (lf 125355869642914)) (node (lf 125907571875973) (lf 1117002666804314164) (lf 125907571875973) (lf 125907571875973)) (node (lf 1859683) (lf 8781559980984648679432) (lf 1859683) (lf 1859683)) (node (lf 3408193) (lf 999910180299456586) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 286739) (lf 3375437) (lf 286739) (lf 286739)) (node (lf 8486322024707295297670) (lf 1026943867054456843) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127007486189767) (lf 1117021358502264884) (lf 127007486189767) (lf 127007486189767)) (node (lf 1099008066820260036) (lf 909804095509020684) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1400971) (lf 100064886702087) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 8265060162915189489688) (lf 3154468903) (lf 3154468903)) (node (lf 1495239061920104516) (lf 8412697187890150195264) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16040943847) (lf 909818394126663718) (lf 16040943847) (lf 16040943847))) (node (node (lf 116558434312324) (lf 128652189450280) (lf 116558434312324) (lf 116558434312324)) (node (lf 136902151184537) (lf 954857684640038952) (lf 136902151184537) (lf 136902151184537)) (node (lf 1745107) (lf 1103492968507588616) (lf 1745107) (lf 1745107)) (node (lf 17248805055) (lf 7453277323980437848090) (lf 17248805055) (lf 17248805055))) (node (node (lf 1318945) (lf 864793387331960843) (lf 1318945) (lf 1318945)) (node (lf 106115691323553) (lf 1026915279751774252) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101305037) (lf 81372987981832) (lf 15101305037) (lf 15101305037)) (node (lf 3227941) (lf 7674638259462424887334) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597587) (lf 3178841) (lf 1597587) (lf 1597587)) (node (lf 58827831894059) (lf 1117019160754192486) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933703852101) (lf 8412670160794827784246) (lf 48933703852101) (lf 48933703852101)) (node (lf 127008761233574) (lf 6272640659568023879692) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 112159649513604) (lf 1116976279800709144) (lf 112159649513604) (lf 112159649513604)) (node (lf 8781505959783715651750) (lf 3489988636) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8117504253868195217548) (lf 9150566955237920948296) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974931) (lf 936859783100235850) (lf 974931) (lf 974931))) (node (node (lf 87971199090824) (lf 1116987273641295879) (lf 87971199090824) (lf 87971199090824)) (node (lf 105015911276699) (lf 954863182198259752) (lf 105015911276699) (lf 105015911276699)) (node (lf 1098999269653364932) (lf 96766956363824) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3227907) (lf 828755800662294560) (lf 3227907) (lf 3227907))) (node (node (lf 123158188531870) (lf 1026926277485690944) (lf 123158188531870) (lf 123158188531870)) (node (lf 5033746499) (lf 9150638997438796218412) (lf 5033746499) (lf 5033746499)) (node (lf 15101321423) (lf 7010501413119470108680) (lf 15101321423) (lf 15101321423)) (node (lf 3440941) (lf 8781559997477323096102) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221601413) (lf 3440993) (lf 13221601413) (lf 13221601413)) (node (lf 8633913990596238000266) (lf 954846689523728408) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 936859236700815496) (lf 8486367067296275890234) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 991273) (lf 936849886958714892) (lf 991273) (lf 991273))) (node (node (lf 1433735) (lf 128649974218763) (lf 1433735) (lf 1433735)) (node (lf 3691421747) (lf 126450682724380) (lf 3691421747) (lf 3691421747)) (node (lf 14027448523) (lf 9150566961834990714964) (lf 14027448523) (lf 14027448523)) (node (lf 991349) (lf 111063023042582) (lf 991349) (lf 991349))) (node (node (lf 120409073901723) (lf 116553870114827) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576148527) (lf 1026926274868150312) (lf 34638576148527) (lf 34638576148527)) (node (lf 66526426865689) (lf 134702523793446) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244301) (lf 8191264183819008819232) (lf 3244301) (lf 3244301))) (node (node (lf 15235113123) (lf 981896878281670732) (lf 15235113123) (lf 15235113123)) (node (lf 55531042086981) (lf 1116994970222805044) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025212113) (lf 7674638242969750470664) (lf 123710025212113) (lf 123710025212113)) (node (lf 3359035) (lf 7453340386469849055280) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79791760605864921497911300) (lf 3375481) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318390243469) (lf 1116976278525083672) (lf 97318390243469) (lf 97318390243469)) (node (lf 120410282221763) (lf 8412724206189379584058) (lf 120410282221763) (lf 120410282221763)) (node (lf 1071986469458690218) (lf 101165405732890) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1204243) (lf 109960491499560) (lf 1204243) (lf 1204243)) (node (lf 34638307680279) (lf 1008916274136809500) (lf 34638307680279) (lf 34638307680279)) (node (lf 6510223437) (lf 8634112174264247173210) (lf 6510223437) (lf 6510223437)) (node (lf 1007723) (lf 828752501724708890) (lf 1007723) (lf 1007723))) (node (node (lf 2214846487) (lf 864791188308672523) (lf 2214846487) (lf 2214846487)) (node (lf 12819325103) (lf 1026940568519524392) (lf 12819325103) (lf 12819325103)) (node (lf 122610379350219) (lf 909831586588475454) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244315) (lf 7010555471708161441828) (lf 3244315) (lf 3244315))) (node (node (lf 125355869642884) (lf 1035944471588290644) (lf 125355869642884) (lf 125355869642884)) (node (lf 125908377182341) (lf 1117004865827602484) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504023779) (lf 720657313635237900) (lf 15504023779) (lf 15504023779)) (node (lf 3522881) (lf 7453376422963449479230) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3539277) (lf 1106053) (lf 1106053)) (node (lf 26940786663433) (lf 1053965465221333003) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486430125394151096454) (lf 8633913996089433210934) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1099008066820014244) (lf 6493947545257412608012) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 42333143965709) (lf 83572212170776) (lf 42333143965709) (lf 42333143965709)) (node (lf 7449468967) (lf 8486457120597125791768) (lf 7449468967) (lf 7449468967)) (node (lf 1495239061920055308) (lf 9150593972437638709312) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16040911023) (lf 909820593149919274) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256632912558071889926) (lf 94561490010123) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 136351858475160) (lf 102258474123304) (lf 136351858475160) (lf 136351858475160)) (node (lf 1794259) (lf 81373256704012) (lf 1794259) (lf 1794259)) (node (lf 17181687998) (lf 999900282681540634) (lf 17181687998) (lf 17181687998))) (node (node (lf 53330676293661) (lf 954865381221548043) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557105825) (lf 9150404810258172526636) (lf 106115557105825) (lf 106115557105825)) (node (lf 53332690034767) (lf 6272586614173472079880) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260711) (lf 909828290939273254) (lf 3260711) (lf 3260711)))) (node (node (node (lf 872488965) (lf 3359067) (lf 872488965) (lf 872488965)) (node (lf 90068884532267570048622602) (lf 83565568294936) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48933166948361) (lf 9150566945342316298294) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121016421) (lf 7305658327697637818380) (lf 8121016421) (lf 8121016421))) (node (node (lf 385041) (lf 9328558108) (lf 385041) (lf 385041)) (node (lf 3288703017) (lf 116553870016540) (lf 3288703017) (lf 3288703017)) (node (lf 8707854109071898083468) (lf 9150611991234194735176) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811091) (lf 101165404733462) (lf 811091) (lf 811091))) (node (node (lf 1269787) (lf 100059182432267) (lf 1269787) (lf 1269787)) (node (lf 855787295844221082) (lf 1053942375476805672) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1098999269653250196) (lf 765696607303057434) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3416479) (lf 7674638256163890004000) (lf 3416479) (lf 3416479))) (node (node (lf 2617548835) (lf 1116998269764829248) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 981884780365135924) (lf 14161584323) (lf 14161584323)) (node (lf 14967070927) (lf 6494001586253917896712) (lf 14967070927) (lf 14967070927)) (node (lf 3178801) (lf 7674638261661448142890) (lf 3178801) (lf 3178801)))) (node (node (node (lf 73735) (lf 3506533) (lf 73735) (lf 73735)) (node (lf 26941055131661) (lf 1035911484024356888) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 8265042167208377647162) (lf 1663051) (lf 1663051)) (node (lf 61030076604459) (lf 7453376395475658784780) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695919) (lf 136348770959388) (lf 1695919) (lf 1695919)) (node (lf 3959840803) (lf 1035927976698888220) (lf 3959840803) (lf 3959840803)) (node (lf 13893198023) (lf 8486529211176512684116) (lf 13893198023) (lf 13893198023)) (node (lf 2040053) (lf 909834881834975254) (lf 2040053) (lf 2040053))) (node (node (lf 981886983952621706) (lf 123151745187851) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 11732417495893667069982) (lf 954873077803057192) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 66526426767385) (lf 909820591069544490) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244303) (lf 6494001601647080685604) (lf 3244303) (lf 3244303))) (node (node (lf 55528357437477) (lf 1035940071326973963) (lf 55528357437477) (lf 55528357437477)) (node (lf 117111478853827) (lf 1026926274868150324) (lf 117111478853827) (lf 117111478853827)) (node (lf 123709890896033) (lf 7453340364479616499720) (lf 123709890896033) (lf 123709890896033)) (node (lf 3506491) (lf 909823887658270768) (lf 3506491) (lf 3506491)))) (node (node (node (lf 83572078723204) (lf 3506553) (lf 83572078723204) (lf 83572078723204)) (node (lf 130303739076749) (lf 9150404799263056248856) (lf 130303739076749) (lf 130303739076749)) (node (lf 129207314800843) (lf 8634103149472806371386) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726117) (lf 765699907515662368) (lf 15906726117) (lf 15906726117))) (node (node (lf 12013707411) (lf 116553870016523) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 1117009263874179100) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709085573325) (lf 8634103170363527299168) (lf 123709085573325) (lf 123709085573325)) (node (lf 2105589) (lf 6494001596149522546714) (lf 2105589) (lf 2105589))) (node (node (lf 4228112411) (lf 954863185889493046) (lf 4228112411) (lf 4228112411)) (node (lf 7084410014100092207262) (lf 1026943867054456872) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 122610245066907) (lf 6051162634893771505672) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375389) (lf 1071957877390688292) (lf 3375389) (lf 3375389))) (node (node (lf 56628540203047) (lf 1117009264881107028) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670172895966150788) (lf 1035944469373550644) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772475619) (lf 792714907673296908) (lf 15772475619) (lf 15772475619)) (node (lf 3227973) (lf 8781560010671462629438) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 8781587038866296668234) (lf 155653)) (node (lf 100617059360931) (lf 1026940571136852058) (lf 100617059360931) (lf 100617059360931)) (node (lf 98531217785703672605851654) (lf 1117012562409111604) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8634112179769926238370) (lf 909808497985142796) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1138699) (lf 3391869) (lf 1138699) (lf 1138699)) (node (lf 8707709974640019669132) (lf 9150422813661565763608) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8634058123378647646346) (lf 8265042170506912530496) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906480301) (lf 87970863054880) (lf 15906480301) (lf 15906480301))) (node (node (lf 117108257235091) (lf 123154631229480) (lf 117108257235091) (lf 117108257235091)) (node (lf 104465954169010) (lf 1035953265466703900) (lf 104465954169010) (lf 104465954169010)) (node (lf 123159329751244) (lf 8634112179761805312100) (lf 123159329751244) (lf 123159329751244)) (node (lf 2007229) (lf 7674593216869081333786) (lf 2007229) (lf 2007229))) (node (node (lf 10805829787) (lf 1026920779927552054) (lf 10805829787) (lf 10805829787)) (node (lf 1441187619047604256) (lf 1117018059967332392) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 999920078253801626) (lf 81372987441160) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3522845) (lf 828755801064947750) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1138823) (lf 3342673) (lf 1138823) (lf 1138823)) (node (lf 2751766537) (lf 1035953265466703883) (lf 2751766537) (lf 2751766537)) (node (lf 40136939708425) (lf 8043681236124437119030) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029808136231) (lf 7453205258689818394636) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 42334217805837) (lf 1008889888475185176) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040468655) (lf 8486511163792654336024) (lf 16040468655) (lf 16040468655)) (node (lf 130305886871749) (lf 8043699260418551283784) (lf 130305886871749) (lf 130305886871749)) (node (lf 663601) (lf 114361558532176) (lf 663601) (lf 663601))) (node (node (lf 48930482233367) (lf 918828887084204043) (lf 48930482233367) (lf 48930482233367)) (node (lf 11585104751532957909034) (lf 123151745187880) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1744981) (lf 909804098797781004) (lf 1744981) (lf 1744981)) (node (lf 2105537) (lf 936833390794637338) (lf 2105537) (lf 2105537))) (node (node (lf 87046201075363972919787536) (lf 1053944574500093963) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 9445602264933595545776) (lf 9150503889449974857772) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101321435) (lf 828750301493461000) (lf 15101321435) (lf 15101321435)) (node (lf 3195179) (lf 7453340380972290916390) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630814725) (lf 3539291) (lf 4630814725) (lf 4630814725)) (node (lf 129204227498147) (lf 1035911484024258584) (lf 129204227498147) (lf 129204227498147)) (node (lf 5973286921) (lf 9150611981338590085174) (lf 5973286921) (lf 5973286921)) (node (lf 843817) (lf 7231889365801174908940) (lf 843817) (lf 843817))) (node (node (lf 647199) (lf 112159514787868) (lf 647199) (lf 647199)) (node (lf 106114751783085) (lf 100059182432284) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449747535) (lf 8412724216084984234060) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 765702099425329174) (lf 2007251) (lf 2007251))) (node (node (lf 50031738707987) (lf 105562176487476) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685107373) (lf 1008908577555300392) (lf 12685107373) (lf 12685107373)) (node (lf 1818822) (lf 101165808181280) (lf 1818822) (lf 1818822)) (node (lf 3211529) (lf 1071957877122252832) (lf 3211529) (lf 3211529))) (node (node (lf 11476967587) (lf 1026930675532202056) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 864793387331960884) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018337) (lf 6494019600652427411464) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424565) (lf 7674755355251759988778) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1368199) (lf 3539307) (lf 1368199) (lf 1368199)) (node (lf 1351104630041640972) (lf 837753097467363352) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 58829979607107) (lf 8412670162993851039802) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407546245323) (lf 87970862596118) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 5435957261) (lf 9328558120) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 1026922976333217820) (lf 12550824099) (lf 12550824099)) (node (lf 16040845519) (lf 9150639019429028773972) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 114355115524118) (lf 7986798647) (lf 7986798647))) (node (node (lf 1279039888305635340) (lf 128649974415371) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953575611) (lf 1053952271081603112) (lf 12953575611) (lf 12953575611)) (node (lf 52232909840411) (lf 1103492971191943216) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211543) (lf 8781397866791225835556) (lf 3211543) (lf 3211543))) (node (node (lf 125905692565667) (lf 1117004865827602443) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840344261) (lf 981894675969933364) (lf 125907840344261) (lf 125907840344261)) (node (lf 9445746397716005126304) (lf 7674755336560062316552) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3309887) (lf 909835988728627270) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 155659) (lf 3195211) (lf 155659) (lf 155659)) (node (lf 1035923583015338118) (lf 1117012563415990362) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512067) (lf 1035953265466703924) (lf 13490512067) (lf 13490512067)) (node (lf 130307497681093) (lf 1071938084570775564) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 614411) (lf 3506557) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 7822320290746845429784) (lf 3288719399) (lf 3288719399)) (node (lf 44535388921869) (lf 8265096213702441074752) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449960495) (lf 765703206050545702) (lf 7449960495) (lf 7449960495))) (node (node (lf 116558434312338) (lf 126452897726504) (lf 116558434312338) (lf 116558434312338)) (node (lf 106115288719513) (lf 94561490010152) (lf 106115288719513) (lf 106115288719513)) (node (lf 6107603027) (lf 747672312786239496) (lf 6107603027) (lf 6107603027)) (node (lf 1153055660864929980) (lf 7010528444612839030810) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 14966579355) (lf 1116992772206690358) (lf 14966579355) (lf 14966579355)) (node (lf 106115691421857) (lf 900814488306352172) (lf 106115691421857) (lf 106115691421857)) (node (lf 14832853205) (lf 101165002981384) (lf 14832853205) (lf 14832853205)) (node (lf 3277089) (lf 828759099599880230) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335435) (lf 3473749) (lf 1335435) (lf 1335435)) (node (lf 32438747504683) (lf 1117018061242564708) (lf 32438747504683) (lf 32438747504683)) (node (lf 5973286983) (lf 8486421108292781178934) (lf 5973286983) (lf 5973286983)) (node (lf 131407143297191) (lf 828752500785184780) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000834017453136398098442) (lf 1053925885017407512) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819226791) (lf 8634103130781108699160) (lf 12819226791) (lf 12819226791)) (node (lf 130306155323533) (lf 8412670170690432434248) (lf 130306155323533) (lf 130306155323533)) (node (lf 958515) (lf 909831588266197054) (lf 958515) (lf 958515))) (node (node (lf 101715631349909) (lf 1035922479140667403) (lf 101715631349909) (lf 101715631349909)) (node (lf 105016045559979) (lf 136347495333928) (lf 105016045559979) (lf 105016045559979)) (node (lf 1531287650886656068) (lf 134701181468708) (lf 1531287650886656068) (lf 1531287650886656068)) (node (lf 3162371) (lf 828753601639006240) (lf 3162371) (lf 3162371))) (node (node (lf 123708011454617) (lf 918839882200645643) (lf 123708011454617) (lf 123708011454617)) (node (lf 1597507) (lf 8486529189186280128556) (lf 1597507) (lf 1597507)) (node (lf 15101321423) (lf 6272631650169745866760) (lf 15101321423) (lf 15101321423)) (node (lf 3326251) (lf 7674755353052736733222) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (node (lf 6862972516324592599178) (lf 837753097467265048) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912455598217) (lf 7379562422871689527354) (lf 114912455598217) (lf 114912455598217)) (node (lf 827433) (lf 7453277316283856453644) (lf 827433) (lf 827433))) (node (node (lf 1433739) (lf 125351036682251) (lf 1433739) (lf 1433739)) (node (lf 12886352046) (lf 116553870114844) (lf 12886352046) (lf 12886352046)) (node (lf 6375989319) (lf 9150621000632472748108) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 101166478606358) (lf 1728691) (lf 1728691))) (node (node (lf 85232590957989897410068490) (lf 112155286732811) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244535) (lf 900825483422728232) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332287332377) (lf 1103475378200330276) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326217) (lf 7453376406470775062560) (lf 3326217) (lf 3326217))) (node (node (lf 12013854883) (lf 1117002667811340360) (lf 12013854883) (lf 12013854883)) (node (lf 42336097181763) (lf 1008908577555300404) (lf 42336097181763) (lf 42336097181763)) (node (lf 1585320401457315872) (lf 828759097586614280) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3359031) (lf 909828291610361904) (lf 3359031) (lf 3359031)))) (node (node (node (lf 40134926082057) (lf 3482023) (lf 40134926082057) (lf 40134926082057)) (node (lf 103915460059301) (lf 1008889885857579032) (lf 103915460059301) (lf 103915460059301)) (node (lf 99740291233317385788735498) (lf 8412697184591615311930) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411962027) (lf 9932832790) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3288604689) (lf 102263909990440) (lf 3288604689) (lf 3288604689)) (node (lf 169332575739954) (lf 1035933474257109020) (lf 169332575739954) (lf 169332575739954)) (node (lf 6510223439) (lf 8486529214475047567450) (lf 6510223439) (lf 6510223439)) (node (lf 140754200461496) (lf 6125057707475405668378) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 156132798865420) (lf 136347495333899) (lf 156132798865420) (lf 156132798865420)) (node (lf 12953575583) (lf 1026937269984591912) (lf 12953575583) (lf 12953575583)) (node (lf 12765696389844702937114) (lf 114361558327376) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3326231) (lf 7453250307880231714852) (lf 3326231) (lf 3326231))) (node (node (lf 1026915284114751620) (lf 1008922873824018516) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377247941) (lf 954875276826345524) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913040483) (lf 936823495189987336) (lf 6913040483) (lf 6913040483)) (node (lf 3440961) (lf 1071967774337515594) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548883) (lf 3391821) (lf 548883) (lf 548883)) (node (lf 26940786663461) (lf 1026943869671735392) (lf 26940786663461) (lf 26940786663461)) (node (lf 15503794375) (lf 7084387493895012302902) (lf 15503794375) (lf 15503794375)) (node (lf 1099008066820260004) (lf 6051225687487578062860) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1663115) (lf 126452897726475) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 8412634115505134338072) (lf 4228243499) (lf 4228243499)) (node (lf 12248998395249496195084) (lf 9150566950839874437184) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16040943823) (lf 792727002838073386) (lf 16040943823) (lf 16040943823))) (node (node (lf 30238650343447) (lf 136347495235591) (lf 30238650343447) (lf 30238650343447)) (node (lf 105565532897432) (lf 1026915279751708712) (lf 105565532897432) (lf 105565532897432)) (node (lf 14698586323) (lf 909801899774525448) (lf 14698586323) (lf 14698586323)) (node (lf 16040845503) (lf 792718202718519322) (lf 16040845503) (lf 16040845503))) (node (node (lf 53330676293663) (lf 864793392365174842) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197744817) (lf 1035922479140732972) (lf 141300197744817) (lf 141300197744817)) (node (lf 14832804045) (lf 765686706262425608) (lf 14832804045) (lf 14832804045)) (node (lf 3162407) (lf 855785095410728998) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597603) (lf 3227993) (lf 1597603) (lf 1597603)) (node (lf 58827831861283) (lf 1117021359509012586) (lf 58827831861283) (lf 58827831861283)) (node (lf 5436416069) (lf 9150539923744552026166) (lf 5436416069) (lf 5436416069)) (node (lf 130857387475110) (lf 6494001588452941152268) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 918828891447050372) (lf 9328459804) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1450033) (lf 102258474024988) (lf 1450033) (lf 1450033)) (node (lf 8707800064226900869260) (lf 8412724213885960978504) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974899) (lf 111060607238218) (lf 974899) (lf 974899))) (node (node (lf 101165808427156) (lf 1116987273641295883) (lf 101165808427156) (lf 101165808427156)) (node (lf 105015911211163) (lf 1008906378532012072) (lf 105015911211163) (lf 105015911211163)) (node (lf 1098999269653364884) (lf 12349243515) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3252619) (lf 7453250305681208459296) (lf 3252619) (lf 3252619))) (node (node (lf 1008911880453079192) (lf 1035933474257109003) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 6644359235) (lf 837769590141796404) (lf 6644359235) (lf 6644359235)) (node (lf 15101321375) (lf 7453223270889304653832) (lf 15101321375) (lf 15101321375)) (node (lf 3457325) (lf 936839987864404006) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074183301) (lf 3490145) (lf 11074183301) (lf 11074183301)) (node (lf 8633913991695749628042) (lf 981868287690604568) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 110514207752328) (lf 9150449853951027707962) (lf 110514207752328) (lf 110514207752328)) (node (lf 598057) (lf 1071957875780075532) (lf 598057) (lf 598057))) (node (node (lf 1695879) (lf 128652189450268) (lf 1695879) (lf 1695879)) (node (lf 3959857203) (lf 136347495333916) (lf 3959857203) (lf 3959857203)) (node (lf 14027448519) (lf 8412724220483030745172) (lf 14027448519) (lf 14027448519)) (node (lf 958565) (lf 122058139484182) (lf 958565) (lf 958565))) (node (node (lf 120409073868947) (lf 119855827861556) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576148511) (lf 1035933474257109032) (lf 34638576148511) (lf 34638576148511)) (node (lf 66526963769417) (lf 101166210834470) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293453) (lf 8781559994178788212768) (lf 3293453) (lf 3293453))) (node (node (lf 8338730055520019054755) (lf 1008918476045942860) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926090784102505085681668) (lf 954868679756480564) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025212065) (lf 8781442887394336833544) (lf 123710025212065) (lf 123710025212065)) (node (lf 3391803) (lf 7453367408067613327408) (lf 3391803) (lf 3391803)))) (node (node (node (lf 79791760605869319544422404) (lf 3408249) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 103915728511117) (lf 7379517368183718068248) (lf 103915728511117) (lf 103915728511117)) (node (lf 129206375243971) (lf 8634085135074296856634) (lf 129206375243971) (lf 129206375243971)) (node (lf 1071986469458493610) (lf 855768601528352794) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1812127763) (lf 112155286634507) (lf 1812127763) (lf 1812127763)) (node (lf 30239992635415) (lf 1026930672914726940) (lf 30239992635415) (lf 30239992635415)) (node (lf 5436448785) (lf 9150621008329054142554) (lf 5436448785) (lf 5436448785)) (node (lf 1007707) (lf 7453223280784909303834) (lf 1007707) (lf 1007707))) (node (node (lf 4228128799) (lf 900819990360948790) (lf 4228128799) (lf 4228128799)) (node (lf 12819325087) (lf 1035947767908483112) (lf 12819325087) (lf 12819325087)) (node (lf 122610379350171) (lf 936859781019861066) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277083) (lf 7453277329477995986980) (lf 3277083) (lf 3277083))) (node (node (lf 1368103) (lf 1035944469373550603) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 981901273039798324) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772459235) (lf 738671712144752652) (lf 15772459235) (lf 15772459235)) (node (lf 3547567) (lf 7674755366246876266558) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 1138821) (lf 1138821)) (node (lf 3288670247) (lf 1053965467436007520) (lf 3288670247) (lf 3288670247)) (node (lf 1646665) (lf 9150422830154240180278) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 828747003226963980) (lf 1892455) (lf 1892455))) (node (node (lf 42334217707533) (lf 83571943833624) (lf 42334217707533) (lf 42334217707533)) (node (lf 7449600047) (lf 9150539907251877609496) (lf 7449600047) (lf 7449600047)) (node (lf 114912724082885) (lf 8486529200181396406336) (lf 114912724082885) (lf 114912724082885)) (node (lf 1076488969238724782) (lf 93468421193770) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10256632915856673923078) (lf 94567328546860) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1116998273120780440) (lf 109955995041832) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1728707) (lf 747674511809495052) (lf 1728707) (lf 1728707)) (node (lf 140753462083774) (lf 7453340374375221149722) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 53330676293657) (lf 954865384912748602) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115288670369) (lf 9150422824656682041388) (lf 106115288670369) (lf 106115288670369)) (node (lf 12913153249393756454942) (lf 7010456377123196321800) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309863) (lf 936849888703545382) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3391835) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 819738698689249304) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 4899512329) (lf 8412724203990356328502) (lf 4899512329) (lf 4899512329)) (node (lf 6913040457) (lf 7453232280287582666764) (lf 6913040457) (lf 6913040457))) (node (node (lf 647185) (lf 100064886702108) (lf 647185) (lf 647185)) (node (lf 4362477613) (lf 123151745089564) (lf 4362477613) (lf 4362477613)) (node (lf 1695823) (lf 9150620998433449492552) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 909811792090447894) (lf 811059) (lf 811059))) (node (node (lf 32437673631771) (lf 100064886702132) (lf 32437673631771) (lf 32437673631771)) (node (lf 855787295844155546) (lf 1116992771199516712) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14967005383) (lf 909811794976522266) (lf 14967005383) (lf 14967005383)) (node (lf 3449251) (lf 8781442900588476366880) (lf 3449251) (lf 3449251))) (node (node (lf 2885984291) (lf 1116998268757737483) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 1008906378532012084) (lf 15235326147) (lf 15235326147)) (node (lf 1827023) (lf 828753600028393480) (lf 1827023) (lf 1827023)) (node (lf 3211569) (lf 909828291207708714) (lf 3211569) (lf 3211569)))) (node (node (node (lf 188423) (lf 3539301) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 1053925882802274328) (lf 24741897609229) (lf 24741897609229)) (node (lf 50033081294923) (lf 9150485882748046737466) (lf 50033081294923) (lf 50033081294923)) (node (lf 13355992209000575549514) (lf 7674755338759085572108) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 927837191354269830) (lf 94560953106443) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 3959840787) (lf 1116992771199516700) (lf 3959840787) (lf 3959840787)) (node (lf 14966972619) (lf 8634103163766457532500) (lf 14966972619) (lf 14966972619)) (node (lf 2007269) (lf 909835981346619414) (lf 2007269) (lf 2007269))) (node (node (lf 981886983751221386) (lf 123154631229492) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11732412989545260630046) (lf 981894675969933352) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12691792317210304249880) (lf 1103492970789290026) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3260687) (lf 828753601907441700) (lf 3260687) (lf 3260687))) (node (node (lf 55528894308389) (lf 1035940073810214988) (lf 55528894308389) (lf 55528894308389)) (node (lf 125907571876035) (lf 1035933474257109044) (lf 125907571876035) (lf 125907571876035)) (node (lf 141302345375905) (lf 7453376393276635529224) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522875) (lf 891817192172601406) (lf 3522875) (lf 3522875)))) (node (node (node (lf 900803497552822404) (lf 3539321) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 6936768500368374268044) (lf 7084387477402337886232) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 129207314768067) (lf 9150611983537613340730) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906726093) (lf 101165808386080) (lf 15906726093) (lf 15906726093))) (node (node (lf 14161191059) (lf 116557561364520) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 1117012562409111580) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709085573321) (lf 9150612004428334268512) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105581) (lf 828753601236353050) (lf 2105581) (lf 2105581))) (node (node (lf 6375596059) (lf 981884780365135883) (lf 6375596059) (lf 6375596059)) (node (lf 1581121) (lf 1035951066443415592) (lf 1581121) (lf 1581121)) (node (lf 122610245001371) (lf 6272523563778688778248) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391773) (lf 7453340379872779288612) (lf 3391773) (lf 3391773))) (node (node (lf 88858040197222780681601030) (lf 1117009263874179083) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 1117009263874179124) (lf 1630279) (lf 1630279)) (node (lf 15504007363) (lf 101165003014156) (lf 15504007363) (lf 15504007363)) (node (lf 3342661) (lf 936853182003937342) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 1071971067906162768) (lf 286725)) (node (lf 127005875298467) (lf 1035947767908483083) (lf 127005875298467) (lf 127005875298467)) (node (lf 12027736542807803314182) (lf 1026943867054456884) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1876069) (lf 936830095749414924) (lf 1876069) (lf 1876069))) (node (node (lf 106507) (lf 3416479) (lf 106507) (lf 106507)) (node (lf 8707709976289488437388) (lf 8412580072309605793816) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8634058124478159274122) (lf 9150485886046581620800) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 765702106538917924) (lf 1957999) (lf 1957999))) (node (node (lf 117108257235077) (lf 125353386082344) (lf 117108257235077) (lf 117108257235077)) (node (lf 101167352135846) (lf 1117018059967332380) (lf 101167352135846) (lf 101167352135846)) (node (lf 123159329751240) (lf 9150621013826612281444) (lf 123159329751240) (lf 123159329751240)) (node (lf 1941725) (lf 8781397861293667696666) (lf 1941725) (lf 1941725))) (node (node (lf 12819112095) (lf 1035927979182309430) (lf 12819112095) (lf 12819112095)) (node (lf 175926222913568) (lf 1053968763756265512) (lf 175926222913568) (lf 175926222913568)) (node (lf 990912328639266970) (lf 720657313366802440) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178785) (lf 7305676356389798494246) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1204359) (lf 3375445) (lf 1204359) (lf 1204359)) (node (lf 3288670217) (lf 1053967664244621323) (lf 3288670217) (lf 3288670217)) (node (lf 48933703852103) (lf 8265042165009354391606) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407143526599) (lf 7674566187574735667212) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 80999653353768227677749252) (lf 1008889885857349643) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 8634085116382599184408) (lf 11745452199) (lf 11745452199)) (node (lf 112713566560397) (lf 9150503904843137646664) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317522141232) (lf 12349243480) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 48929945346057) (lf 981879282806915083) (lf 48929945346057) (lf 48929945346057)) (node (lf 11585104751532957909018) (lf 125351036878888) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12544308436063486623812) (lf 936825696159399948) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17249018081) (lf 6272631663363885400096) (lf 17249018081) (lf 17249018081))) (node (node (lf 106113677910169) (lf 1116994971229945914) (lf 106113677910169) (lf 106113677910169)) (node (lf 9445602264933595545760) (lf 9150539918246993887276) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 123710025195727) (lf 7453205256490795139080) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244331) (lf 7453376409769309945894) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9463472261) (lf 3162463) (lf 9463472261) (lf 9463472261)) (node (lf 129205167038635) (lf 1053925882802176024) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912455614661) (lf 8634112154473037873206) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121016361) (lf 7453250294686092181516) (lf 8121016361) (lf 8121016361))) (node (node (lf 647215) (lf 116557561364508) (lf 647215) (lf 647215)) (node (lf 105564995961004) (lf 102258474123292) (lf 105564995961004) (lf 105564995961004)) (node (lf 5302214727) (lf 9150593979034708475980) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 909817289648668694) (lf 2007219) (lf 2007219))) (node (node (lf 85231410240267290920763402) (lf 105557411659787) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953559213) (lf 1026922976333217832) (lf 12953559213) (lf 12953559213)) (node (lf 14899888326) (lf 909815093511405600) (lf 14899888326) (lf 14899888326)) (node (lf 3227913) (lf 7453340377673756033056) (lf 3227913) (lf 3227913))) (node (node (lf 12013838499) (lf 1035937874518523976) (lf 12013838499) (lf 12013838499)) (node (lf 15235375299) (lf 900822184887795764) (lf 15235375299) (lf 15235375299)) (node (lf 53332689952801) (lf 7010528434717234380808) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473717) (lf 909820589123387434) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1630343) (lf 3285391) (lf 1630343) (lf 1630343)) (node (lf 1351106279510409228) (lf 864774695634239512) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 99739700883462732043010058) (lf 8486457139288823463994) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407546245291) (lf 96766955749398) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 2214731785) (lf 100059182333963) (lf 2214731785) (lf 2214731785)) (node (lf 12550824083) (lf 1035930175722176540) (lf 12550824083) (lf 12550824083)) (node (lf 1712209) (lf 8412724223781565628506) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 828750302701420570) (lf 2039929) (lf 2039929))) (node (node (lf 156132798865434) (lf 128652189450292) (lf 156132798865434) (lf 156132798865434)) (node (lf 106115691372703) (lf 1117002666804314152) (lf 106115691372703) (lf 106115691372703)) (node (lf 50033349713947) (lf 111063023394890) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227927) (lf 6494019616045590200356) (lf 3227927) (lf 3227927))) (node (node (lf 125905692565637) (lf 1117004867103031372) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377215173) (lf 1008916274136809524) (lf 125908377215173) (lf 125908377215173)) (node (lf 1153045214564843680) (lf 909801897425715208) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3350935) (lf 936859785516154954) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286731) (lf 3293515) (lf 286731) (lf 286731)) (node (lf 1035927981061849222) (lf 1117012562409111563) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127007083520195) (lf 1117018059967332404) (lf 127007083520195) (lf 127007083520195)) (node (lf 125909316706469) (lf 765688905285681164) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1155211) (lf 3539325) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 8265042148516679974936) (lf 4228259887) (lf 4228259887)) (node (lf 42336231399437) (lf 8412670166292385923136) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927759) (lf 101166211039270) (lf 7449927759) (lf 7449927759))) (node (node (lf 954846693886673028) (lf 126450682626059) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 136902151184567) (lf 837764092583575592) (lf 136902151184567) (lf 136902151184567)) (node (lf 6107586627) (lf 891787500862357512) (lf 6107586627) (lf 6107586627)) (node (lf 17248936159) (lf 7453250302382673575962) (lf 17248936159) (lf 17248936159))) (node (node (lf 14966841503) (lf 1116992772475125814) (lf 14966841503) (lf 14966841503)) (node (lf 106115691389105) (lf 954857684640104492) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832853197) (lf 891794099207192584) (lf 14832853197) (lf 14832853197)) (node (lf 3178789) (lf 7305703377987562766374) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597579) (lf 3490133) (lf 1597579) (lf 1597579)) (node (lf 32438613270563) (lf 1053968763756265483) (lf 32438613270563) (lf 32438613270563)) (node (lf 48933166964745) (lf 9150503894947532996662) (lf 48933166964745) (lf 48933166964745)) (node (lf 130857387704518) (lf 7010501415318493364236) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 112711552835717) (lf 1116976278524854279) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452263) (lf 9150611964845915668504) (lf 16040452263) (lf 16040452263)) (node (lf 121509793800333) (lf 9150539933640156676168) (lf 121509793800333) (lf 121509793800333)) (node (lf 1007735) (lf 909834886801080388) (lf 1007735) (lf 1007735))) (node (node (lf 101715094446217) (lf 1035922481624170540) (lf 101715094446217) (lf 101715094446217)) (node (lf 105016045559963) (lf 837769590141796392) (lf 105016045559963) (lf 105016045559963)) (node (lf 117112149942421) (lf 91269398224934) (lf 117112149942421) (lf 117112149942421)) (node (lf 3187075) (lf 7305658338692754096160) (lf 3187075) (lf 3187075))) (node (node (lf 105563922088088) (lf 981890277923356683) (lf 105563922088088) (lf 105563922088088)) (node (lf 4765294659) (lf 9150611975841031946284) (lf 4765294659) (lf 4765294659)) (node (lf 1843423) (lf 6493992579054663139336) (lf 1843423) (lf 1843423)) (node (lf 3375405) (lf 909818390100131878) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000375941) (lf 3342687) (lf 10000375941) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 864774695634141208) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114362699792580) (lf 8043645209526441345082) (lf 114362699792580) (lf 114362699792580)) (node (lf 8120999977) (lf 882806691430170636) (lf 8120999977) (lf 8120999977))) (node (node (lf 1695883) (lf 125353654517788) (lf 1695883) (lf 1695883)) (node (lf 12886352044) (lf 123151745187868) (lf 12886352044) (lf 12886352044)) (node (lf 7449731143) (lf 8412697198885266473044) (lf 7449731143) (lf 7449731143)) (node (lf 134155586912434) (lf 909820588183601174) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 102815008776339) (lf 112159514787892) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738356244511) (lf 954868679756480552) (lf 35738356244511) (lf 35738356244511)) (node (lf 66526426865737) (lf 792723702625468452) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178765) (lf 7674755349754201849888) (lf 3178765) (lf 3178765))) (node (node (lf 15235080355) (lf 1117002668079775816) (lf 15235080355) (lf 15235080355)) (node (lf 46734412161093) (lf 1026922976333217844) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457250336) (lf 7010555456314998652936) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3408183) (lf 936849889374634032) (lf 3408183) (lf 3408183)))) (node (node (node (lf 79790579942186610048679940) (lf 3359091) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 95119232770189) (lf 1026904284635496472) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410416455883) (lf 8634058113476532584506) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411765419) (lf 765696608980779034) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5436088337) (lf 105562176487464) (lf 5436088337) (lf 5436088337)) (node (lf 169332575739940) (lf 1053947873035026460) (lf 169332575739940) (lf 169332575739940)) (node (lf 53331750395977) (lf 8634103167064992415834) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712106168) (lf 6272631660065350516762) (lf 16712106168) (lf 16712106168))) (node (node (lf 1302559) (lf 136348770959412) (lf 1302559) (lf 1302559)) (node (lf 105015911309471) (lf 1035944469373550632) (lf 105015911309471) (lf 105015911309471)) (node (lf 12765696388194831515674) (lf 12349038680) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162395) (lf 7674611236765148987428) (lf 3162395) (lf 3162395))) (node (node (lf 125355399856260) (lf 1008922874092453972) (lf 125355399856260) (lf 125355399856260)) (node (lf 117111747289221) (lf 1026932871938015284) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181475939) (lf 81373255876620) (lf 7181475939) (lf 7181475939)) (node (lf 3473729) (lf 1071971072872398928) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548899) (lf 3457357) (lf 548899) (lf 548899)) (node (lf 22542605918217) (lf 1035951066443415563) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503777987) (lf 7379535399074901999670) (lf 15503777987) (lf 15503777987)) (node (lf 1099004218327990436) (lf 6125012663782550487052) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1155085) (lf 136348770959367) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 9150503878454858579992) (lf 7449468971) (lf 7449468971)) (node (lf 1495239061920104460) (lf 8412724209487914467392) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16040943791) (lf 101166479474730) (lf 16040943791) (lf 16040943791))) (node (node (lf 84022336846697872777953286) (lf 136348502523944) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136352328261814) (lf 1116987273641295912) (lf 136352328261814) (lf 136352328261814)) (node (lf 14295916739) (lf 81373256654860) (lf 14295916739) (lf 14295916739)) (node (lf 17181819102) (lf 909828290133966874) (lf 17181819102) (lf 17181819102))) (node (node (lf 35736342732825) (lf 918836583665713163) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557171377) (lf 1116987273641361452) (lf 106115557171377) (lf 106115557171377)) (node (lf 1008927827197329612) (lf 855758700152012808) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3211559) (lf 882806693175001126) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7158066364012550996100) (lf 3277145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 1117021358502264843) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120437257) (lf 8412697182392592056374) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071983720075411622) (lf 828753600296828940) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 112161729912970) (lf 94560953008139) (lf 112161729912970) (lf 112161729912970)) (node (lf 4362477615) (lf 105557411561500) (lf 4362477615) (lf 4362477615)) (node (lf 8707854109071898132620) (lf 9150593976835685220424) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1007699) (lf 738675003700232214) (lf 1007699) (lf 1007699))) (node (node (lf 101165338624136) (lf 1116987274916986924) (lf 101165338624136) (lf 101165338624136)) (node (lf 102816351084699) (lf 1026920777309929512) (lf 102816351084699) (lf 102816351084699)) (node (lf 1098995421161226388) (lf 720660610626617370) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3318163) (lf 828759099197227040) (lf 3318163) (lf 3318163))) (node (node (lf 123158188531864) (lf 1035933476740448320) (lf 123158188531864) (lf 123158188531864)) (node (lf 13356277955) (lf 864791188308672564) (lf 13356277955) (lf 13356277955)) (node (lf 1827035) (lf 8781388844198808289288) (lf 1827035) (lf 1827035)) (node (lf 3506477) (lf 7231916403891613597738) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 1008889885857480728) (lf 1417261) (lf 1417261)) (node (lf 114362699792520) (lf 7822320309438543102010) (lf 114362699792520) (lf 114362699792520)) (node (lf 8120770601) (lf 7453340366678639755276) (lf 8120770601) (lf 8120770601))) (node (node (lf 1433759) (lf 136348502523932) (lf 1433759) (lf 1433759)) (node (lf 3557187603) (lf 837769590141796380) (lf 3557187603) (lf 3557187603)) (node (lf 14966989007) (lf 8486511196778003169364) (lf 14966989007) (lf 14966989007)) (node (lf 958549) (lf 130854232637462) (lf 958549) (lf 958549))) (node (node (lf 837756402512576650) (lf 119852807651339) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 96111964126363120197550110) (lf 1116998268757737512) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332287234073) (lf 1103492970520854566) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162383) (lf 8781587015776552484896) (lf 3162383) (lf 3162383))) (node (node (lf 1351717) (lf 1026932871938015243) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 981890277923356724) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345490641) (lf 909828288926007304) (lf 141302345490641) (lf 141302345490641)) (node (lf 3440955) (lf 7453376415266868084784) (lf 3440955) (lf 3440955)))) (node (node (node (lf 79791760605869320014209030) (lf 3424633) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 130304007577741) (lf 7822239225953552613400) (lf 130304007577741) (lf 130304007577741)) (node (lf 129207314784459) (lf 9150593969139103825978) (lf 129207314784459) (lf 129207314784459)) (node (lf 1062978719843958954) (lf 909811797056897050) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 5570256915) (lf 112159514787880) (lf 5570256915) (lf 5570256915)) (node (lf 34638307581975) (lf 1117002666804314140) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510223433) (lf 9150639022727563657306) (lf 6510223433) (lf 6510223433)) (node (lf 1007675) (lf 738675007189975066) (lf 1007675) (lf 1007675))) (node (node (lf 6375612447) (lf 918834388870463542) (lf 6375612447) (lf 6375612447)) (node (lf 12819292335) (lf 1053962166686400552) (lf 12819292335) (lf 12819292335)) (node (lf 121510733439131) (lf 666609719791681544) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293467) (lf 8781442902787499622436) (lf 3293467) (lf 3293467))) (node (node (lf 56628003282983) (lf 1053958868151468043) (lf 56628003282983) (lf 56628003282983)) (node (lf 8412634141899923931268) (lf 1008922871206674484) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369789635) (lf 747678911399510028) (lf 15369789635) (lf 15369789635)) (node (lf 3178821) (lf 909831584239665214) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 1204357) (lf 1204357)) (node (lf 2751782921) (lf 1117015861950873696) (lf 2751782921) (lf 2751782921)) (node (lf 44535120453701) (lf 8412580088802280210486) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927751) (lf 7231817308207136849932) (lf 7449927751) (lf 7449927751))) (node (node (lf 24740957888517) (lf 819738704393715736) (lf 24740957888517) (lf 24740957888517)) (node (lf 11879702699) (lf 8412697165899917639704) (lf 11879702699) (lf 11879702699)) (node (lf 121510062301387) (lf 9150611986836148224064) (lf 121510062301387) (lf 121510062301387)) (node (lf 909393) (lf 101166882127920) (lf 909393) (lf 909393))) (node (node (lf 10256632915856606773254) (lf 819749693805658123) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136352328261784) (lf 112155286732840) (lf 136352328261784) (lf 136352328261784)) (node (lf 1728659) (lf 1103475376589717516) (lf 1728659) (lf 1728659)) (node (lf 15973728446) (lf 7453367395972985421850) (lf 15973728446) (lf 15973728446))) (node (node (lf 53330676293649) (lf 981886979388424203) (lf 53330676293649) (lf 53330676293649)) (node (lf 141300197695665) (lf 8412580083304722071596) (lf 141300197695665) (lf 141300197695665)) (node (lf 12913153249393756454942) (lf 7305604282303086018568) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326247) (lf 101166210547750) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3440987) (lf 4630585349) (lf 4630585349)) (node (lf 102816082665643) (lf 837753097467166744) (lf 102816082665643) (lf 102816082665643)) (node (lf 5973352521) (lf 8486511180285328752694) (lf 5973352521) (lf 5973352521)) (node (lf 6913040425) (lf 6494019602851450667020) (lf 6913040425) (lf 6913040425))) (node (node (lf 385035) (lf 102263641554972) (lf 385035) (lf 385035)) (node (lf 4362477609) (lf 126450682626076) (lf 4362477609) (lf 4362477609)) (node (lf 5436465227) (lf 9150639012831959007304) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 1071941381091704854) (lf 679987) (lf 679987))) (node (node (lf 32437539397651) (lf 102263641554996) (lf 32437539397651) (lf 32437539397651)) (node (lf 846779546229620890) (lf 900822184887795752) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14899888326) (lf 1103492969715548186) (lf 14899888326) (lf 14899888326)) (node (lf 3482023) (lf 891813892027105312) (lf 3482023) (lf 3482023))) (node (node (lf 3422855203) (lf 1116998270033264704) (lf 3422855203) (lf 3422855203)) (node (lf 13624729795) (lf 1026920777309929524) (lf 13624729795) (lf 13624729795)) (node (lf 1826975) (lf 7010510420318724866056) (lf 1826975) (lf 1826975)) (node (lf 3244337) (lf 936849888971980842) (lf 3244337) (lf 3244337)))) (node (node (node (lf 319495) (lf 3359083) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 1116976278524985368) (lf 26941055082509) (lf 26941055082509)) (node (lf 58829174317131) (lf 9150503897146556252218) (lf 58829174317131) (lf 58829174317131)) (node (lf 13355992209000575549482) (lf 909804096448970764) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 1140957193) (lf 94567328481320) (lf 1140957193) (lf 1140957193)) (node (lf 12550856883) (lf 900822184887795740) (lf 12550856883) (lf 12550856883)) (node (lf 16040714443) (lf 9150611997831264501844) (lf 16040714443) (lf 16040714443)) (node (lf 2007253) (lf 936859778536783894) (lf 2007253) (lf 2007253))) (node (node (lf 8043618172539877081226) (lf 125351036878859) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691405495) (lf 1008916274136809512) (lf 106115691405495) (lf 106115691405495)) (node (lf 12691900403601361141784) (lf 909820591472197674) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3293455) (lf 7010510435711887654948) (lf 3293455) (lf 3293455))) (node (node (lf 55528894341157) (lf 1053954470104891403) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289283) (lf 1116998268757737524) (lf 117111747289283) (lf 117111747289283)) (node (lf 1153045214564942032) (lf 7674737322161552801800) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211583) (lf 909831590682116158) (lf 3211583) (lf 3211583)))) (node (node (node (lf 109960357789828) (lf 3187075) (lf 109960357789828) (lf 109960357789828)) (node (lf 8707709976289488486564) (lf 7379535382582227583000) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8043708269824413548682) (lf 9150620990736868098106) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906726061) (lf 855771900063236128) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013756563) (lf 119856096297000) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 1035951066443415580) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085556937) (lf 8634112177562782056544) (lf 123709085556937) (lf 123709085556937)) (node (lf 2105565) (lf 7231871359099246788634) (lf 2105565) (lf 2105565))) (node (node (lf 4228112407) (lf 981884783653765174) (lf 4228112407) (lf 4228112407)) (node (lf 35738356162593) (lf 1117015860944044072) (lf 35738356162593) (lf 35738356162593)) (node (lf 120410684874907) (lf 6493884492663606050824) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440925) (lf 7674755351953225105444) (lf 3440925) (lf 3440925))) (node (node (lf 88859811084653856798556166) (lf 1117009265149542484) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 43435608825923) (lf 1008926169741606964) (lf 43435608825923) (lf 43435608825923)) (node (lf 15504007331) (lf 855765302456598540) (lf 15504007331) (lf 15504007331)) (node (lf 3162439) (lf 8781560015069509140550) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p35757 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbdc869518981ea461e17b90faa30b08f40098146a30700ec05551818b8216828bfd11f0f4d1cde07484c70e6d45ee25f805b076645ea8bec05b22f710ac20247618ec203228bcc05b024604628bbc0d7059145d632d846ca2e70bc41054737844e10c439ac05b0e690be639b840885e70be41799028a2e31d5c06450c9a19207fa3cec1fd0f3a21343b5811ea2df016c10b803d00dd45b61918356a2d7447c3df51698246039c10d828d21a5459e02d803f087a01c28b2c16f01ae0d6c1be82cca1a7016c884884d0f3a07f4009800721a5442602d874b0ed6442287bd0f70401458e02d812302391f8e43387e2a2c3035c166515f84ae0b1a8aec273059d456e07a817901160c8c17b8147229e440c3b950df8032032486f8730a2b321343d547fb90e21fea404c7e71011455e1c782cca2ab07140f451538eb2032289cd139070d448689081a0a1db070c8765151a23e1d4a8a7c0f5022d08de1918236a17f019485f514d811608da8a5c2a304fd452615c83868fab221c3ea5147a2061e2a8a2c8670f51450e3d5884d0ea9450613982c6a27f0a84166513d811e09cc88b513b835a17a289cc8770fd944de13982c8a26b0a8410548858df221d444388848f431f1c43687a0a17f0a8485f51338472435e86b87a6907b221c41e51318dc60bec88ac21d070121de43c88768ebf1d7c0644829910e20a283dc6d905aa0bb23d1c7a320f60b0a3e9c1c1222a431a3a0c3810e821f4a897c2d505d544b626c80dca2371b6488d512b82620e440d7511b85aa446a894c239224f032486f87a4a24b21fc3d1512390e21e62890c78b223f21c43a3511d80ba046287dc05d21f5446e17590a3064d446644887d280fb012403e475191021d42814c6c10df240a4437511780a202c2886c08b00be0704886911584721e5c87fc8810f4943de87f87988f2b017c8864739811e011c05847379012032439c87608e5f1e543ce872f0e6e1d0c40390f6a2271d6c064473581921d5c3ad872f0e6a1d0c40190f7a1ee01ca888c8711005443e3ce884d100d44360e081fea2170ecc205510980de001408b5107814e0b0c3a888810f79441604a84d301b9440688080c8a1fb43f4064510390e21d9a880c76721ff21c43ad50fd8eba41bc08b50fb81921d6c87cc7350ece047a87bc009080943d602881e8a183023c86050f390fe1d8a86dc05d21b543c6090807aa1df017401e80e70246430e03780c921861d0a876c2ad00ca0c0410550eb90ce1dd2874c37d0341433e8678794a1cf05e408b50e5855a0c1a871c87f0f29438644087708fff21fc3ff50df91021d6286ec37d097a068406490c30f0d056e048815aa1b703d486cc0c90eb6435e39a876702314356097807a8ed31da4433879aa1a7045c03790d18ec6433e43f874283e7024c0f95065812a4192866c7370f39432e023807aa1931e7406487370ebd07ce154825083d707ac01081f2a18f07040fe50c5858603243dd90c390fe1d5a860c04f016142fe0e1820a90d7018c040473f8e7e21aa85ec023006a07a281ec04d2079220e44186f882bf02440af50bb87fa150a85cc30d05c20c1285bc6df07c6165429950a3a1461f4a85ac1cd039e1b3a375c6db0dd542ce0cc85cca16305040b350af89ee172a3e1c8870f8542b615a8380a14b1be42e790a511091bb636d8729061e1bb2855c7f107051fa683380368e831d043f450a9833a0e0a3e6c8910f99429e41490a5910e21423e2c19b07051cf63e283830e7a1fb2851c8910f81428617690698df241a43e2509f870642763f5873b8e76221437c46e98da61ba2415c8791055426e07f86cea13301540f6483b912220ea84bc33b067a0b941275095a11e1b3a849c77f212321e43e2508f806200cc302508d83a60aac127508b85520932844c2a7049d421e2ca868107da12c2842c6dd0c261c1c299508386760cfc04981c50552093a136c1c504da0932840c06300f541fe07d8108a0870efc821507d812a136c1df84869993332431c8649199933266658641199110fe21f8ded08523782378c7270de110fe21f842d1bbd41ee43f87baa0f30d1419f50778e4a41d61a3870ca0e703640d8407d80c604ac03e40018012001400084c1084e100c08c9071900a41be4338768a0db033c06a8036a0d71be442c906990f22222833c1c703921b3a832c4dd090d418e0968108a0c3139406e505f8b2612da82ec6c90a81416e39486f0a0b3018c82bc13100f5211e43f8846a0ab164c25d505397420d1462a50518db61bb2827c4d70a0d4136166904b81ae06ca824c06300fd411e1ce82cca08b13e43ff887f1039410e04a84db08fd175e2ee85db0e19174e2eb85d30e1941060c481af03621cac2ea870ca06f02541dc9036a07f13540338447076e106a81ac4d5206940f6031844d00fd40ee03184d50896106a81cc063089a01f281bc49d09a611fa81ac44b0a0d40ce37c8381110a221c3f550318dc61564374502f8dea118c816c56920571be441d90299122220a813c2ab04a140960e5824ca0471bd42318660a043098480fc6f90f6a21b4445501d8b261c3280dc6f508c615ba80cc62d2019405e27e80dca02b04040ac50138d9218cc31782af0415404636986e30dd1146628b8519006d403e37b82d9069a0c92806c1cb054e084a805c2bd04c1402627884f7198d) (ReplayFast.packedGroup 6 0xda81cc1291f8d3fc63e387b590da1ed2426c1291e451ef604081a08f5712b42eb47a5811e02cc05881af0f261a141a3827e8f27023c05980b1036206bc34282790e5640723c4ce8102c238123b8c28f01da0dfc161475984721e9444087bd05860df40d7411984b6096471840c9811605ec19191d1028d0206045878d0f12219c44087a90ee2461203dc11900f63e947e98f1d1f823b6402f828d011205e40e087671e8e03b43c98e5704b6058411c87a50f56220442687590eaa0324053803900863fc47568fdf00c604bc040903908923fd42608ff28f273c7407a81790112475c023806321e20704146805f22651d9e3b38e570f263df40259057a0b23f7a3c9c28d0112070412d82390f4e21c43c982150082443431c81e28ecf018c02390571fbd01ee03d8f131f223ee4768808902f60c8c07a805f0532070417b91dc80f70a3c3b1807b0ece3c3c7678e4702f603d417b80e30f3a3db48e78f3506fe05848e9d1d323c704947e351d382f6445c8a381a0a39f012c8f1479d80be06ec10a879c8ecf0a3c04581c10ece3af4709817b0646038c12d823d0f4a1eac440884d0f7a1d543bb8ed3239e3b040b080a7000a051a8e7c25b01c6469c0988ec7042a0b0c8b6c37d06291d9e0e0808b051e05fc17b87990ece3884774825b06fe08e48e787a48ecf0bdc0bf81c101160a3c191823d0f4e1e9443888810ece1f7c88b916d02420df41bf90c7862a3d023ccc2f70382022c02f828f23be388412d82390f4e21c43cc90c7042a474c0258ef4a3bf0bdc0bf81c10116017c147832323bd01ee14780631f123c0c7658e3d011605ec19180f504b608ec3d5884d0eee051c0b08f311d260124095807aa29f13343ddcfad08963e9a3b1c063008e0f348a78f0f1d9e43c4023828f222e1d8c43f87bb23c63cd4076837f0e72095c10e82c2a3c741647de514fa29e47628f0c04723b7018c87851d9808e435478b51d784ae1ce286ac06321aa39da8e9c06320ae3c5a8a7c1c101160a3c191823d0f4e21c43b3804700c643c40238063222e3b4c86a8e6aa22f05ec02f82f7229d0f361e68f02a1eb03d43a3c05d21ad0f36023806321e23b2c07a805d02f63e24191828f21ae43d208cc3cd02323e947e98f1d1f82376c76c8747024e3fda3a3c17901d20704044821b051a017c3a347d381ea05e43a1887f0ec645e23a3c7d3221a08e430e87a70f4a21c444087470eb201bc03b80c9007e10048e947d3811e095c12c91171ef904661e687d31f223e246e08f031d960c8c0bd80f500b60a3c87a87a710e21d9c08c50f5811608f411d81b9037a095c87a8f62a38b03d40bd805b06460a3c8d6c11f0ed61f941ae47d3879a017c14c87d323860bdc75e8ed11b323b3c044817b04360c8c0e0823d0f4e1e9443888810e8e1e643ac87df03fe18748d68ee3238a3b041bf8358a38b05ec0c491c506fa06bc0968e6aa38b0a641ac51ad81d203248d684cd1dbe3b7481f8edb007e01cc21d8ee0a1f3013c08447d38532017c3e98da11e263c3c10d808b0382431c3cc88711cee1e9c860825704711f4e14c805f011205ec3e98323038208f43d387a510e222043b387990fbe431c8b691c506fa43e4768914f02420c5287cc17b00be476a3e9c17b0532475c7dc43cd879a1f4c87c8f911f1237047818ecb1c7a0a3c045832302f603d412d823b0f4e21c43b3805b023304648e6c1271f5d43e617b91cd1d791f4e1e687d3079a02240bd91d91f223e246e08ecb1c7a0a3c191805b01ea096c87c823aa3b305ec044805f053247647dc8ed1064607048efc0f523bb08f487cd0f90f4d476614c805f02f602248ec8323038208f43d388710ece1e6486391db8436366407a811ea3b30a640bd91d79d9e372c10d80e923ab434c1ffc1271f8d0f367d28fd31e3a3f046ed8ed91cae017c14680890382086c074817901ea00ec12d8239221a1e9c3d287ab0c3a21c4440884d0e661d1c3ac8755003201cc06480ab079a0ffc8e9c4eb1fe23fcc81f8ff48fa73c0c6d08f131c423c3c02f82990436021c12d87d2a3a31dd411e51cf91021f7c1ad5145868a0cf23bad1450ee947360bd808900be0a6417b8ed11b323b3c709821b01d20c8c0e0803b04b608f43d387a50f5621c4440884d0e8e1d643aa8073019202ac20e84bd09d612242818edea39744243f2c84d0fc91f8614c805f02f645b43f090c6a3931bfc38583a4a38f0a640bd8323218e0d743f0c79910e21f828e2cfcd0436375a8e1cf9b23830bdc76948118fce20428dfc04b21011dbe43f876ea37b0c3416651bb80660fea8dcc0f9006d46de15082c8a36b070c0f751b3882a150a3aec0c90eba219c425859ca24f449c11e50278126409a8d8c04d207101fe031804b00fd46be2708636a18b097c07190c4a35b03c426180c8a357011c82c51a98eba03228d3c04b20b1456e02f915aa34b135406e51a389ae03728b9c2a505991d6e02d80c900b61d6c438876722e6045a8d0c08b21f5467e3ff8742a33b4384400519ba28e06928ccc3b322e943de87b80c8a32f0a4c863519590022036440880ca327024c14f80dc89070254241475780b603243ab887f0e8601cc00390c8900703243ab875b10fe21c43a1880300e200242014487812a121a8c8c065054203728c7c43709f146260bd80892311463606d82c8a317)) (q (ReplayFast.packedGroup 6 0xa2c04582c30f461efc003911f00dd3ebe0768ecb1f5e048c8f7d1ef0e8647c62228076a3df03d48798880a3db11047d751eb876e0fe28b6d16d0f4545fe0de803d229f08e48bf806e8f77477c798807b229e38f40b091eb116a1eea883c25b0516022c88380070f4547ae7988ecb147604947d751e98cfe0a0a8f3c041037a450e05391430471453e7988fb1811e473c3ddc12101da05c4145808b1d96017407a8fb11ec601fc3dd90d89f630a2c12c81bd0e8f1d1c11c47bb8f76063c7d884c3229d47960458259037a1e8a8efc07b1f3646b40968e92a3bb440c88e51d58f323a4a8e9c2271b810ef61de83bb0d9d474603791c7a1a2439a8e2c12d0f4946b61c891a5830e06ba8ccc7230b5e1c5a8bac06f1fa71d0c3b1d0f322390f363e687c080f701ec17883cd0ec63f4c7898fb9052a0c8c0bd81c1047a1ea43f1835c8f3304ac3b3c04921011d8e3b183cd0ece1e648ba8fc08b97222442a85caa2eb391c79a8f0f1d9e0584071837f23a51e661e6807b05e2070414687630f321e9c891821d03f91e6611c917504b638823b3c07b079a1d9c78787630f32391a8c7c81911111e667e0817b05e20c2476780f50f32372c10d82f101c60a340bd80f50f3247546e5479d8f3641bc08f4799851a469c3ce8f6c8ecf0f340e0828d0ec601ec17883090ece3c747108ebd04b61e6411c8da10f4e086c8c4d123232d1d9e0e0828d22ea1e9c881912303fa086c8c487671bb5462610d821502f646248b88d98a313469c8ef8ec6a2eb08f411c832304b6395a3b1c3cd00f60bc43b191751fa63c4c7dc8dd1052a0c8c0e0823d0f4e448c10f81fca2fb048c87351758ec60f3403d91751e1e372c074821b051a45f28c1c5070f56140a3d2c04f0f4945f67e0817b05e23b3c86981211d3643e4171830aa2eb0f343b1917500f51f7e11e90ff0fbd45d60e0828d05e245d46ed821b232e1e5c87f823904ae4304756517585e207041469175043636846cc832302f603d411e87a722f3440c08f517583820a348cb879721fe08f411c832304ae430473b47638ec63a848e7812f1f991d8e1e6807b05e21d8c76c8fc11e3a08748cb879b20de4784873510fa21e10121e6c07b05e23c0c7d28f891f220c8c14a817b079a38f412d823b0f4e440c765917181ea047a1e6cfa51f123e4403d82f1079a370478191c51d950f367d283cd1f211d6e032875aa2d3060c8d650d78302435a88dc17d21b51e8e14587a2a20f021c88350c5810e4312864c05f219143de02f90f68e6f023439b472f80c21cba877c17321dd032614a80c8a21b017c8e34237811608da885c0eb231d22460469174911f02348cc488d85324622445c4c92215221e03391a4910305cc8bc487f82e645a243cc4c122f921c6043918290db0a4c88648678dee446a430c05503d101ce02d807280df016c037407580b601d2038c05b00e101de02d80768cc31bcc33046638de6198a32fc6f30cbd1976379865c8ae31bd42b8456d8dea15b22b4c6f50ad1182e36a860a828f02240a341fd80be07f2055c087015508e60458238829302240a4414d81120532203c061080d10160308404814f021c0534469811a11a2201c0610805102e030840a88130184204414b8112052a101c05f040507fe02f81fe8403017c100411f80ba047a08dc05d0235047602e811c822f017408b4467811a119a235c08d08d502a604380a8815b021c056485989e6124a176c6d905d90bbe36c82ee8a5b1b5c296452b8dae14aa294c6d70a510bae36c82ea847b022c11e446d811a11b2192c6f7064915be37a856e8ad71bd42b5432b8dee0caa194c6f706510c9e37b83268a4f1b5c293423b811608ea3e8c8790fa1215e43c8858902b221c40a47b1910e1ec23bec8870ef900664388018906b21c441a480b90fe45c2396c87f0e591fd643f880a8fe71fd43f947dd8fea1f723e5c7f50f951ee63fa87b88f0b1fd43c2485590ae2152421c857108520be42b882e9033215c40c478390ae1e0a42fc86d10c1205e43688168d832244360484f9122217a3f3c7e7109d20e63f38838904b1f9c41247fd8fce1ff2425c867109520de43388368f1b219c3c6473191021cc23fcc8810ff11e4644087908df3223c37c4889911a1be2437c88b0df11cce44486f88d8321bc36040198e660062398c73100311cb63968018a243039c02d912086af0c8c0bd829506ad465e02f9196a1cf03d402e90e6a0c7015483151cf808e420289ac065226944be36c912ea257061c895508d81264232844c0932111422e049908a8de31b6c378507f80aa41fa136c09304d9416e36d905a88ff025423f40b5811e02d230ac6dd0c2940660329018841701941054481812a1202242c0950909084e0328212841f0194107420d80ca0832108c065042109560498254849b024c126424f8126093a128c09304a14096049902484a7024c12945358dbe14d220dc0670835020e03180828167023c05940b1811e02c205bc08f016d184e36e86128c371b7430d46178dba185a30cc6dd0c3114ee36f853a8a6f1b7c29b45338dbe14ca29cc6df0a711bbe36d86eea02b024480a4159812205620abc09102ad0576048815ca01b019480651858e461c32899c2b122591eee03184bd01ba0ac47d984c5099e1eea3d1c7a304713fde0948ff6a243448403750f18c02) (q (ReplayFast.packedGroup 6 0x46608c91aca3a70b64863c3271f03446444141c983d619ec0e44db5806a0fda3a5d2130382017c1458f4900f61d2c10a821b1b6a36846f280511a9205c407890c68e971d2c09092130382017c7a4811901da3e046d08f211cee013c75e817309d53e063a581191bce04847c086a51dbd3e060768f810886474a7c0c0ed23de400a758c0f5110113ae90684ea823304849098f490232368477487a5025a3bd46eeceb100a248323a5d2130382017c145808b1e92023c03d8f81043636846f28d4902e203c46ee874a9f03484c0e0805f1e9246b40768f811b423c8473b804f1d7a048c0b987a509d63bd412b80b5243629727c0d1ad2426379c7c0804f00a23ad41404f819f0247ce09481231dc13e060b88f8114ba487407681c100be47cc275837d1dbe0c54178887e9f031e940768f7f1d8e1f4c03b84411f0113ae145808b04721e9c87f911f22a613ac03b521d84ae02d490dc67d0391474e3e980769d6b04a475a51ad80f604648d68ee89e93474c0238f4922da42028a3c5c50346451c88e521983fe43563cf8809080d3d260238f4921a9484e3dd8f02a3a7473c0978ea0a2db04bc74d4f4980d21eec10e8de78f7635247a48171242a379c0908d9901ea013c90681c105161d1a863c08f011637748634de78f7635247a492151b3245b40928de6a2db1eec6a48f49242a0704909804f01da022c058825722d9431e3af9159218d377625e84c3098213146f48ddd1bd6063c03391d2a42b013c8fb4f499e9248546c8521782e21e9c881911d1b31485609081c10516011c86381710f4e440c9028e6aa4270bc48ef8d989f5f0bc47d74f49a39e36426a4c7bb043a04623a5c75f22b21d2a6a3c12d035d1d2e15d823882331eec0e0808b00f60d2c08c80e90e963d246a38d491c4a096c84f87a2a40301bc01d8e50a29f0704871912503fa08f41788f5186420dea7a4c74b023203a43dd81c1051601ec7a48f51024204b4728825b0076453a7a8c18703821d647a891f59c26049c72f4f518382061c3ac8e510722384c7aa91de9e9f03a40e0828b10da08e43d3864323e93d263a581190f763d240908eb104b63812758c1c1051621b411c861d0f4e447c7584f4980f6061c3a581190f760704702875981d20a2c045825b0eb11d2e3a581191e923b040938f509e931d2c08c87bb0f4a3ca402880e905163b040bc80f51ea2480412b8ec1016a03d40bc92131e9e12a47a4803f22e9484e07a817908823f4c03b520183821d1a3bac1470eea08f23a5c11901d21eec0e0808b00f6061c3a5812124023a8c8608257035e0df43d15211a0ce07c2900c12123593d3673581271d6935ae2718793876e106a3a5c18701d2070414587931ad60144900874b1e9a430412b91f304720df43d3911f00ee483e6b48fe90f5611047f34f4d8f263a8c3a5cd6b00a203a40e0828b025a483c3cb90cd21fe1d2c11c80771e9a095c75a8441016a12a4759520f83820a2c3ca861d1d621d0c89290c7a41a08e2758c0e900ee3d3475a8441085e3acc81f8eb09ad71e947bc87a5025a3a2a3c9c187235a1e4c6b54f4d81d201bc01f8eae8f2701446b487929ad746b47bc87a581d20a2c12c917e85831b6c18c428185020964745428181d20a2c8bf8e8a82331eec0e0828b011601ec16081210f4a0464712825b01c608e43d187a706fa448c0fe82f1218d0466090828101c6360c72881c105160e448d3811904721e9c891920e850304840e0828b01160a046c1825b1e990a06090834b225646fc0e082811ace35ac84f47a585821e948f08da6a31346243d34d1386f60ac438b47a580f6061c160812123c2344c3d28d90a41f07f47aac2f106293d3611c87a30f4e0df489181fd05e20c546eb42c180f63d340718f551c4a360c16091a71ca129861d784048583038c13e81191ca20e4409882c114c13d567a68f551b4e3d048e7812f1d01483612b80b0a4171c4433a4f5580f63d5490547ab81661eac0d9520b9a26061c6c891c51bad3d5603d818701e2011c7aa807d025602cc89581b109fe3f9a256c4ad016944ce3888fec9eab473c0988ea29e9b1eec0e0828b011601ec7a68f551c4a369c12d82390f461e9c1be912303fa0bc47409133218d3d560e0828b1eaa360c12d82390f4e440c6cc920982f2481607a911c9eab1e647aa51e589c603727aad12b1d450a0604591e50f46096c718427d85021c2413e4f4d8f7601ec7a68f551b4e473c899c12f1e813d560e0808b030e430412b87a306fa06bc095812d1bad3d363dd807b22663d346d34f5387ca184a7a6cf4d0e7107260f481c90ced3d361a58d471a92481479481c100c6023c02f828b0116095c436823921fe45647aa805f011605bc0c791531ea6130c2668f4f1e9a112c03f4f559eaa1d7c903c1791d813d5625e868f01ba0ac47aa5205a13e4792899d1331b21480e40e84f8a403014413c80b0a3ff41bc88e51ab8cfa1c32899c07b235644ca8fed06b0c1544ce0c3808f00c644ca8efd1970ed2439a8e9c2b101b93b7676d8edf207e3b72899c6a50d423f9c8998fec9f631a943118eb308963ac23ddc07b23be3cc43dd8fb123a547ee07e86ce9f633e6c14580ed1f6238f412d816123ce47e67b1804b1d2647de09790809f5f0df41bd459b9076166c2b447bba3be3cc43dd8faf1b8147d688f8076a3e7) (ReplayFast.packedGroup 6 0x398e0bd81711e8d31d62628ffb064613b463a4e5f9fea445c76f4deb864608f470987a71bcb440c88b47bd8e7202c40278d9089d700e415280d705260704045805f1cbe06cc27585d90f7a376c6f58de9064605ec26891268f7b00e415280d7036617643dd8e571cc6398470984d111191eee023904909fe02ca275c0d7035e06cc01c82a5011613ac6ab87ad1bb61eec6f547ad8b820a9439c804704ae09dc82480b30472107424485930f5a12c4412844909f213142608ffe89d700e47fa8de51cba13ac191813104ea09dc18491c3067a1ef272fc2c5073a394439c8dd69aaf022c72b8e630f770c8c0bd84c5224d13ae6f287391cb9046601c8e5f023237043dd8e3d01be00ec7c48f0300723e9414a832302f63b446ab80810e9e1d0c05380a900e2095c244841d23da3eb47898f3109d6068c1be85c1058e036c2804f13823237047c48fa5052a1eec71e80df1da200ec7818d570e8601c43a780a9014e095c8f68fad083a12240bd805b011200e428180db097a0b1c8d487e31d693b4678187bb1c7a00e40b08f311d263e6c1ce812d035e035c8234eb586fa0e748e183569d631c9438c4e5f8546455c7cd4de7854637761c982cc8f7700e408c8dc10f7644f41128f628bb7413416785dd0bb609d413b870c8f7700e408c8dc11e061eec7988ddd007a44f47b14ddd81ce01bc3a190f31d623b2a6e8c18f06f535962ca870c9aaf0c8c14a876f224a21fc009823c9a930e4c151914090ff0c8c0bd81468f773e6c01c8f030232370489e8f63007a3b2c0bc80f50f7603ac7d68ddd083a355c1ce82cd059e036c13a918282333c0c01c811923aa3cc47cd8e3d01c205847c4887f1f4a306e1c7886c90ff0a543e991f890db0a8c166411982323e6a3dec67518350d8e1b180dc8f4b0a8c0c791a28393063c0e447a38a2642da0d0c1a11f5e439a347c5c909f113ae0b887bc85eb0ebc201411980c6432c0978e92807304647e6811900723ef213dc03b02c244820e4c2b120c101ee2fa86768073046478b81c902420bd40e0828d00f6096c11c915901c6022c02f81191a9205c40b08de70ebe1d6401c80431bae3f848d88fe709823f94224886a8393046478b82f503820a3403d825b047245643aa87a90f1a038c045805f023235240b881611bce068c3af8759015a010c2e084bd091213a47f08dd71fce1134280407b82323c5c08c8e511a920bd408c807b0392375c13d81291fd109ee0b88ea304361e947bc804f01da070402f84eb1fce0a040588d690382022c146805f04ae09ec11c886d21fe454c347913289d7013c07684ea8393478408c8ed305ea35248eb8171051a070487a8238823301ec08c81c91f223c4c7dc8e4d0f463ce40b880e110fe37446b2803b1da203d410f917494bb03843a4878d2066068243fce4d1f220a4c7898f3902c203843e98f751d4204bc8df47d384ba479a3d1cf131c9a44ac6e880df00763b440bc821f1d6a049c7ed47598076037c8a141c982320bd4146875901da07247878e210382096c11c87a7223e3af43d18da1043600ec091806e8f470a347878e21038239dc12d82390f4e448c04580ed025e087452e87a2839307243e98e47207200ec0b08d5b1abe086c0b880ed224201bc3a1876f0df21f7476780f510fe403c0a34e3185aa0c923e9c28d03821f4c01d8de68fa703b410d8e1302461f4c03b84451cbd07260e48e3123c63b3a718c21d0392391c0b08dcb22da28ea0e4c1c902423c7c7188e129e3f04940908e5f1c63058410e80ed04b6070414682390f4e448c8838a5da32e0df47aa41c9843a0722525c5950a69072607681930392297401c8a4b1b3129760e481c1051a379c70941c9838203b40c9828d039200e452e8a4ba3ee0a343c48a4b1c0a096c4368fb100fe3a2a52ec0f51b06096c90b8238949709648f38e048393477c17881c1011203b41468de71b063c7c0e08049025e292c718831514ba0df43d182570391292e0eb825904fa292a6f3c0ed02c2379a78fc1c101da064c14687891c0a379e12d91428eb30bd4146811900f6379c7878e211dd2070412d80e3030e08e43d3911f2256368410d803b00de04843ac4de785ea046403d8d491c8e3cd48958dcb1bce0ffc7674de7a256372c10d80e31d9e00ec3ddc06f0e971d0c879920885eb3c0c3dd8f88823301ec7a481191f223c4c7dc8dd105ea3ce46b2874b1fb2087c6f34edb85d61f0c3f583809bcf359407381710112379c7688eb581ea45d26f3c2930382017c01c803f1faa12a405a8257047221b43d390ff0c3a447c8a9903f00ee10047eb4d6582463b423a5c0e702e23b4410f874a8e8f095c3a34763a0ce07ba3a5c0f50ec61d0c3a5807685eb359417a8ea09bbb3f4c03a4d5d89aa14023a5c4411fb504667a4807b02323e246ae8f0f1b963a6c767817901ea0bd479a81231d9e03a410d8fd300ee11147e344ab9fa645ba17ac18723890466909821d023109ee13d82790e190a0625580b282331d2c90981c105163d2403d834b023203b41408d3d1a82368473b804f1d7a048c43f817305ea3ad412b80b509523c7c01f806f0e864494863823c850304649098de7050247cc6ee4eb581da070402f828b011608e43d390ff223e440c8a9806f00ee12f4002803f083a140c25488811db53776027920d1e9d0a0675a8ddd0501)))) (q (q (ReplayFast.packedGroup 6 0xe2c6eb8d9901ea0a8c1c781c1017203da1c5c0bb1bce485405c8f4101de3f9c90a804f050212b41c582a303823b4c07a873887170e2c1ca8d690e1912b613b84ac8e8f39440708f4081ef477405d87a701ed1ce63a382c68957306c751417b8102046439c817b0f7612ac3c98a5d1b0603846d34a5d9a2a2972255c17b0e72046404080bb095648547ef8a5da2b63b4a3ddc739023202043dd87bd8f32375a0bdc11901021ce43dd80bb1692355c0bd47bb8176345425547398232020405d87388f27395c0708f468edf3a040708e048eb30e748b081ae8e730704756859b864608f43d39103222e39aa0bdc1c102f612ae0e087ba84f7462411e417b9ca21ce412b82390f4e3f7c6f28ed2828f0bdc8ef4081823200e4040827b02f6051c7de43598a1a15a20a3c21f071e0a8c1a58f0f1ab6357c15a8e9b1d9e05e407a83591c8e00ec03791d10e860bc43b784ab028e0c8452e837b030e3cd2255c38f02c23cd4200c1871a8d0d6676780f502f20e3c151914109563db20bdc081023209ec10f8f0f1f8205ec14c918b1d9d09ee0408dcb014f3ef468a8e9a8103046401c8081014e0a8c1ac82a304f605c42008ddd1e81100613d817102f2166c10b875905460a4c0e0838f0f2638943de84008f270e3c13d817102f2166c10b875905460b1c12b81c1052608e43d39123223e1e4c73547598eb23de46a48f408b3709ec2cd8d111ace09ec0b782a305260e4c7304d119ace09ec6e88d110b3537460b8816f05460a4c8b78743229e0e4c7a04d6784f605e40b782a305260e3c8a7874322de01bc01d8e130eb30e3c15191411d8d09ee10f827a8803457c3ac427b9ba23abc0e082930802397411e834b0dee0ad47288f4104f6359c8194eaf9ba2397415182930726061c730d14f0e86480272ec1c10526100472e4dd1852637443a181c1224a08e412b8e6121823a8a730cdd10e860a4c0e091251cbb08e412b82a31cb70e3c1634dd1854645bc166838f226e3de2688cd491ef1029e0538f1d1a2205fc75e4d73854a1c62688c081014e046478e821f1a2135c610b913d1de93446149918b1d791f8639185af0e351ef670981611d81029e0408119043e029a3c9ced31c2604b401d831500e20bc47708203088210bc21d861d1db9029e0408119014e00e2200c2930116017c3d390ff223e448c8a9806f00ee1e5425e803f00761074200861d1cb21e4c72d47ad8cfa19da053c2930382029c76c8323047a1e9c88f916f00de3b1c01d87bc814f1eb414982b521a60bdc6b88d730fc23d1c0538e570076058452e806e814f0a4c3d690d305ee03d42558f7d014e45723f0c2930f5a434c17b8fdf05e2029c756812d0629029e1be82930382029c76c83230fc208f48e087a7073a447c760916f04f63b1c3ded13d1c25029e1be829321a60bdc7ef839d1e8e3ab413d8e572182095c139917f1ef9020608c80390102029c3de4c7b8d2a1c5a3dec2a306b30d6416644e99a2a3c5a1acc38f1e2d029e0538c1b1bad06861c781871a8e36420a5c35922a503de0a582c6814f03dc6f382930382017c2cd80a709d206840c78ed301ea3d047f491471fd51dd6266911a8343379c02f81c10526166c05384e90fa6018c3de8ed3003a00b41518293038203d43ba83211ef23d040f4825704721e9c3d491030f1a06823dec59b05460a4c0e0808b00be037425e880b22a61e1c87f823d04720c8412b8d11058e43a476047558bea184a274c1611e81029e04b82a301160e3c68a82c70f12095c11c87a921fe45643c691530eaa3a0405380ad0346010c2748eaf207a3aca07bc0f70526070402f859b0f7a384c72880f505460e3c163825704721e9c88190e705e234543c4877518f60c846e88e609a2b01248fb4d118526022c02f80dd097a444c88190e705e234447a047bd9836166c14981c10f7a095c11c87a7220648147694d1181ba43741bd4c7b81ea435a2cdc171240d03de0c382a322563b4c14981c100be05e407b8e5086b30b1c87f814b84ae08e207bc0630116023c39c80dd04ae12f489440818232020478e8da11d7a39dc17b91d91c4203dc774817502963bd48df812f1e2d052e14981c104ba08e43d39103023903de3cc8e768103046414981c10116017c1ac8b491cc6355c63d8d111a2a376c6d383230192020411e80f703461ea487f90eb22a6220c2cd814a98f70a4c3e98e5d1efa31ec8df4e5d85261f4c8ad8e6b1d8e46fc0978ed29aaf0a4c0e0816118eb3d1c191823d0f4e440c88b8ec096930a4c0e087bb16923ab4024905696930a4c0e08323047a1e9c88191170f3239aa275d1c3232d0d6601c8119052607042758c750f760a4c0e08b49059a0704149873904ae08e43d487e31cc60df48e7835918f73ab40978fde86b30a4c191835898eb046414981c10f76046414981c116920a4c0e08739008e095c11c87a7220641647ef91171da51eb60bd81791db113ae08c8293038200e427587ad0f77376c191823d0f4e440c88b8d988f5b0a4c0e0805f0f5a1eec5a4cdeb1cad1eee73182a5011644f439c87bb04ae09d413b903504720cf433a903d21fe186c8a98b4906463fec2678ff296932d243268c7a8f5b0a9414981c100be1eb46ab8e5c8f5b398c15282930382022c02f873904ae09d413b8239067a19d43d390ff2206454c72f87ad18e9) (ReplayFast.packedGroup 6 0x15b42b789f50b32142c29f85df207e14ca52ec089011a162c2c88a070f7627d24b1c34b07051b461238672865329741948d5b136a359c4d189630e1a1b4436f86db13ea28c42a587df0efe1e1443b8d718df21abc3744963810e022c3ef83450f0224b44b187b504ca07644874d679ace1bdc044808b1b05356e044808b1ab6268c37b89630db235c26c1c9631ae3220c16a91190655356e6ad8a0706ca35a62db871a9ab70ca452e88d10dea02240468d5b0e1a1b4436f888313ea20ec3dd4d5b8dea02240468d5b0ade210c4448d678db2258a6adc08901161aac35f88830df244643c2832b109a268c1a189b49aaf091c19c4d3d8da22222194c8d1065226d4044808d109a1e043bd8785102e20ec6ad8a070dea15bc35586f886530224046832913460d9438d85991aae281c2c785750ae6276c6a08d3d231e34fa6abc089011a1bd42b688411086205c4448d3f0dae276c2ca89f486531bdc044808d0116355c194832b06961ab438d886f1106166440b883b0ada281c6adcd3f0b1e276a6abc089011a1f6c3ee88430df21b5c35589f50ade16345034d51868635264d189631a8f0b541954d11838a093a52eca5d1a2234fc4ed867d0d0228bc3de8a249a7f0234043886c9a23023404588171a22289433d8a2f0de6198c354886e9a23206c3dc808701161ef4517867f18eb31d449647bd811a022c3de4a5d811a021c431885f1032297433e8681145e289437986d510dd31d613281db121d2d2644286e894bb276c436c4f3092d213604480870fa51f7e044808711a21f4e0cd81688f7b17bc33147bb8a1a15ba3d4c165092e1e9e40b87808f27017c4039111219a444c00781fe8edf0234265880a8eb3023c06e4747803e07a239cc58f0b0d179e02980b28bc301540f745dd876610c42ebc40509d7467c03944ab8312468a212c05d111641c408f43ff8dba07ba1d1c03f01d2089c21e8072873717ec33842c1807e1094202827ba33e01c213bc047016509d615284d90d3906d628d8580835f15ec80a41a18bce1bfc2f0411982fe0bdc08b40f78a36162c2d28580819303e4053c18502ad01ee33d807a8103055c0ad81010b0100e604080391d9e029c1ff8dca80d706240d74039810200e408c80f7019201ac07380eb01be06847a08ee91d8206d460d8f46836b0a4c0e0832305ee09ea0d0c1b5034204841608e510eb24304027827704ea06dc08986df0bad0b0675181a19e9a47d414981c12182095c13b82750472068416041b59dbe049c80140c981ee020409081b501923684774806301c2432c71040c9836a03dc08c808100720e6c0648dd70e720202064cd151b4e366468a80c90e8d0e6e6c8812100c6432c3b741b589d61ef404084ab007103de04083a301ee06d44268ee8836b03dc1d18081007206d4151839b0246455c76945dba0ce21820dac0f7010204640da83a2895b180c87841b59cc606d48f984ac89d3189c36744ad83820a4c191823d0f4e440c3d48ec0836b3fdc7a341af854a037207bc3a3010203dc75e81271e4503de01c8119035e21b401c8081023206bc07b9161024206d42ec85dd0e3506be14981c10726176a07bc0390102046409084ad01ed052e30286ce81ef04843c982930382017c04581af01ae05bc0c480f71fea052c7fc40f78526070402f832301ee08f43d3910309d21ea607a82f7023d1e4e14981c10bb70e742ed8fde8eb3430402782770166044c2ca86df072913a676f84c31dc50e8e08c8081007213a41d18da71bae36843a380c91b311d1e60d8dda819307041498323047a1ea43f180f505ee03240cb83568747020408c83a30e7304843b343a39cee0a4c09091bf00c6432c3c483a289d3046414981c10102048401c84e90f32368439c81af0526017c0c381891bb636646f4832301ea0bdc8b447398726376c2edc3230fbe3ad22cdc5af0bbd13ae01c808109d312ac75144ad87264692255c1210eb1052e261814a87473a2c3e98e04828f0f0c1e086ce8233020408c8dc1239a3b2a08cce931a2a3e6a07bc08b052a0c8c89340818072046404080bb01ee051c6e580e701be3cd47238f0f074644f47b643a39bce0e8a200d0cf03fd0e8e10b81bb1f823b3c139c2f7222e1da40fe4147814e03de04080bb023200e40e080f701ce03ac06f81471a7e3ba47908e211ae239dc02790c1095a0a0412b82750bae0e5411c87ab036e1e9c0c3812d224613ac78e4147810203dc06f80e70176046401c81471c4a09cc1d18e571ca2061c1c98d46874707046f5427384e6379c72b42738382166a0a3c08101ee03ac07380bb023200e40a384ab07460e6c151804f0726061c8608401229e09d41398f790e8600f490780748957085c25590c104e63de46a88f7f073a176a1d1c147010203dc07580e70232070405d803918ea0704860825704ee09d411c87a72206448c8cb82f11cbe0b048e18fde85830e7409681b70582175a0a3c08101ee00e41d18146895744f479443a381ce379c1cdcc1b1e81051e07b8119010202ec01c8147042e0e6c89e8f7c87370704191823d0f4e440c88b913d1d8d051e0a38118872b0e8c1cd870c83430bc48c4417b89aa106a0a3cead028e39aa07bc0f71b4213a473b40f78102046401c817b095603dc1ca8d8301c2369c0d08dd6872b34543cc87468717144c29940f78956)) (q (ReplayFast.packedGroup 6 0x24c0ec8ef11d8a0c8c7af8db304363dca762cf6b1d8a0bdc7ac51978f961bd437c518988c615a28c1c54d22ff14342944eb7812a02442c68eb6a2df03dc4bf51338e521baa433c9ab10ce44cc46d516d8a520bb48b4c7cb1061454670c825f1e113bc6047809301223854777825b1de13ade28a858690cf3adc8a8891912de07644334eb7a2a2263c066802d012245a410589191d6e07644b7516984ae457e00e915b805a07a28a8c98f05b21bdc066802d126e0d1c8a8820b123225bc36c915b03ae457683482eaa2b7023c0498091050a1a0c51681dd1d6f3bb417b8eb6a2a30d1c0478093123225bc43381d703ba0a143418a2ca29f1c9438d51478b3215aa8a1c8550b9d4506166827ca2670504895cfc7142144a636c896e9f031bdc0498091065634e47c05127868e023c00e8093005a41dc1ff8284a243217c3ec511b9232445e3268a2ca20f024c0488e6e9e47217c32f4f21812a02447918ee90b923c82880c28321eb033416645dd898e1772878c5f30d9d43a600e802d03dd43764d1865ea1b3194c45a50d790de1cfc35350d38282282a7e3c09501223f1a7d2c6f70e7539fe37b8fa49ceb023c0488e7f1ce93f561a5871a9d3b024c1918e9c9cff3f5473f48858da61bdc4658885118d433e286854b0a51432e015801d0221431e2d785e2a0af141c25b504d85b21b4c37b90a1117540e616a90a0a06b00ac00e86df02213fee04a80911ff3146c2c34ff785aa1b4c37b90a090e300ec038915110e10f3637182d905da0f3417e4ff593d6152c5004ff393f2152c50e4feb869a427a442c54b11093fa64d58fe58ca623b27efc2571fb7033416449f593ea1cca7eccde70a4d3f5e10f8df69fab05846ff4fd38e421baa7e3c51b0b6e16227e0c2a7039608327d8d16721a2045a7d7c2a11f213eb602980b49f4b08c444191190649074e0e881d30d9d3e460e1820c88db131c1d9840b232a11b27c4c39d058d3dfe26583b30c4a102a7bec481090e163c1974eff9e06123c77f41838532060c8894f75824e04727b6c5c30b413d560c380dc9e9f062406e4f4d89aa140a7a4c29f04d23d1e0e2824c9e7314342b54f358bde182a794ced901ba024419f4f1f891a122c7004f1d8da6221644290109e2f0af4819427b84f6100a789ce09024e37ba787c6790cfa11fa77ac56110721d32771c0670a8913ae27584089dc318b4109476f85460dea005c4cb0cb60a5c072848d01521d3c89287f508d211ac00580170ede050c11e4edf90aa222276ec0eb097e3b0276cc09305520372769c67d0ce53b4681b8e049d9f03d46f84ecb8b5e1502763c7eb07053b0602e90d89d7b016401b4eb5837a09748a64eaf8e461c5a756c5fd0d9d3a6e267861f0809289626d8a249d1705cc880811c9d03062c19a82a906f539de84887ec9cd70d7c16f83389cc73984596864d181d39863298649164d397e2c88532822703e40ab410d8226007c0864e5d8d92184a72bc5150a65391e155826c9c4b1b5c43743138e520c4c8284a25877e106a24ac78502d50f461e884f10f7a289424a4e13944a12626f5c3b907e937a616987cb05d5379e41788889bcb163428a85349bbb145429c4dd7810e022c4684dd187da14e26e5c883109e19826e0c3e71b4f144c29b4d9990de217c33143bb8d921854309805907760fd26c1c5130a6935461f686189a931f5c848907a9a7b091c83c4c758bea19c2518c58f08ee1602517c783111128964278812942f17e401b4a07907e27d6415852893b7214442988290fbf21dc29486b30dd111be2fc85f7006d0ca623783290b6e281a194c32908de16643908a310da6022404686f5205615b2237c46f140e1f7c2a049b58da61cea496c6b50dd11f7e19486f50e4228c43698089011a142c815856e88df11bc517851b06521c8c50b8725136a1bfc04680870b0211dc4ed84f3092e206c3c287de921f14542c0446f86521bcc3908a310da61c8c50b8725136a22243c187de865f146c2c1432993ea0ca450b892d140e162c23788450fba0cbc3868d49121d0cbe1948a17125a281c2c585a90d8a0cbc2c049f588de21043da8087011627d4517867b0cfe31d451249f588de210442f8329142e24b450385a9011a022c33086870e2d24b64fa846f108a1f74420885f0f6a210c6a88a2f0f7a289469e8683121f243c4964d3d8dea34f24fac6f508de210c1948a170b2227d436b88889aa311bc42086f5108a1f743da88431a7a243c33f892c9a7b0224043808b1a7a1c346a4892d04c60af46a889b49a93022404583451a91243e23788410f6a021c04582630576243a6adc08d0116198252ec3450e19234615e8262912b0ac434e446f8652285c52e8d5b140e03dc197c46f13b6360c4fa86d70652285c2d488950e361c5c332866f1b3228c436d870d11a2022404586f7065e34ea468c089011a021c44487831032125c27388d10bca064c0b44da189ce177a6ccc653121d364640d87b904c9225638b84df0d3a0ac438d446f8652285c2d4871b0e2e0ac444a847708de1a7244ac329142e16a438d87170562225404285851b221a7426c85de9b231c6c0c5871705621a5406e49a390be21ba197c32f1345360e1948a170b5214542c185810dbe1c6c38b818b0562137c34e866b0d9e0cce1998d6781fe055a6adc329142e2974044808d0f76) (q (ReplayFast.packedGroup 6 0x44ba1a9c4b9127a12da10bc8ff0da61bdc0f680930122366c1a9897b0df23adc3c2897f0282144c4ba8217072a3c44118898a842f17040658091042e227a1cac5130dbe023c04980911c463c44052825b04ba25dc78a8ef70b2a42dc33e839500fe04e24bac55512ea42dc4f8c977138b02940b5435383da23fc6cd864906a50e668e480a5056a098a1a9c6e30b821b4c37b8095011e0214049809111121cec42a887520621ba42aa8353073201ec4f889c51d6e144c50290b7028227641aac0a51c390d4e16c82311cfe3c2c7668e411f7a0d541a9809902c2436c25f84c90b9d0e6604780911fe6272c75b85131ed642dc1cc8e1c9b371bdc3ef4d959cfa39cc0b08dfc9a53162c51442178362066477341eda266219c0f68885042e23fa4c2c34b0fc1258625c84b709fe0fe249ec3e30a0d23fe32988de91d30bb43e5887d0dd1085e4308347011e024c341828503ae1bdc36986530e66085c47248b5811e024c141827d0d0643a2442d1331fca219a361c2d305d907b6899886703da3f92230c513236511762c88d82873302944f04217a12244ba10ac45d08c2437a0f6d13310ce023c0498091073207b410a88b5042e26148658eb70b2a23fc47b8141014a386210bc8b5003a0e741c8905911d2050447f858d0b16432c47e890512c2152c74e4215805a095c00e81e9042a0334016820b04ae007404980911dde3d6410b86c31ecd085e04880931dde0334016820b071e3e247fd4215819a00b4105825701260764442893d042a36e411082c91f050856066808f0126085c10a8d951afa0e3c7c48dc71b460bdc0b088bc927b007482c8d15130a22ea442c257019a023c04980911c5e3862361c21b1b5a416436148618ca6192448541ed819a095c16481ec8743125437c41ed84620e648998867005a095c04a801d01260e8470d81ed1de10e8637f870b07420ea4118870704ae0254049809122be0ffc03d86750cee1c5436485891c563f7c2ca85930dee1b4c39d8875127a1b8c3748ff5028222121ffc6f70da6262c7b586e30b1a162c7f98b488743095c047801d005a0e441d0832310c207a469443a184ae00740168f26873344cc4338257003a0ffc1ce839120b20e6447482311c360e8477848e9819a00b4105809301223ae477c8f091e1a366c17b88e887330e640d6831a842b085c10a8dc491d3086c474496181263a62430c25d04b2392a1d0c095003a024c01681ed83da01ec6bc439987320e841c8839d019a00b41058257012a023c00e809303d238a449e886106463dcc03d89611a5124f637b86d311d224f40ec8a0ba0d244ba430c257003a00b40f4808f01263b144b086dd0e1a1a0450580a51c66383c17b8e4287ff44cc43388611b6639d41ff90d9130a05048658eb7206b194c47f46c381263d9c36182bb11693fee76286c311790ffe12b80cd22be3dcc16483fe9ee708c44898f7303b2259a1ffcffb012a024c03d8e2b1fbe19f439283fe9fbf23140a089d29c5746b47158a049ee7262c7b586e31d6e3fcc374896710ea1f0c8974e7584ae00740168e751fbe3c9e70d81e91de139d60668257011e024c0488e1922be3bbc717c25f05923c226d9c08f012602441cb8e751b66454470dc08f0122097412c8e1a9b670e241cb8e29028236cc71789849ceb0e241cb8e2904ae007401681e91de205043618db31c5f0c8c73a4e2984ae007401681e9019a082c0478093117a22d445d81d91de23b141918d299c5e096c7b94861a266219c86c8257003a00b443081e9072e0e248998867012a024c7148db3130a39d4694832300f625847784db384ae007401681e9072e0e24066820b2196345475b897f11fe36cc4ac4e2984ae007401681e9012a024c0a08ef11c5201ec4b0c96103b2077c485496191ca076c4b04e299c5239ee32988e49c530b540ec89131a9b08c47c04a0b91ee07644a748618e5644cc43383ff10c2282c86c8985046235346bcc653122535360a08257019a025400e8093005a01ec33e81ed0592469477888f703b62762505d13310ce1cac1ff88611a9a28a45054d29930a08c46944a0b9192282c11889849a9b44cc433872b07fe095c0668095003a024c016807b0cfa07b41648a29140a38ac4e94a29812a02445144d29812a02445058a298b5216124c2c093220e26140b08e7a930b023c0498df88d87023c0498e2902c23c9a1ffc095003a024c01680910e1a1b14361903507fe161c33b8d29130a25645058a2911fd34a600e802d07fe024c45d88b511aa28a60ec82311a99261604881411a5121868658eb71a2a00b412b8861019a082c0478091145222f4474897f028226144bb80a51af238524c2c8e9019a00b410582570d0219f44c282c921a528a68658eb71a2a00b412b88610e560b64514919f1fbe38ac46288f713a605040ed8ef09c57023c8d688c911fe029415d81db1c5546b686c91a5811e024c0488141014a3bc470d82591c31467e016825710c234548658eb7019a0b2416c8a29012a023c049809107520d2c8cf807b13b2233c4858a05014a050415d8e1a9af3385c10b8d78a33f0b64329919e9453095c36980cd0d0219f416483a90696467c8698e7f1451467e3698e7f1225434e04981db1de23dac1188f671b5a086c7ac4f6ba1a623523efc6d30a962224399882f0fbd3d7e231865c9b67) (ReplayFast.packedGroup 6 0x35420e850700ce018c2218dde9bc33784221c443088a4002393c7270dd53a76402911120de444c006911c9bdb170474e841d01aa141c6f64ecb8be6185275cc6c90a8537b627b8fd300c63ae46f64ec58532462a75cc5550a9238744fd4e9d89ee107406a80670862111428390009d3316546c14dd18a2616546e84e9785ee0a647454e758766119a735c17921b5396643a87c305d5392e853852c8baf005c00385d69c8f0f5c3fc87449c8b1d0c3ff84029c871a0c3864315862a1bba720c3110ddd38be1698eda9c571f0c3f58e29857e0e1a711d09d070d0b061d782c09c3f019c2a14e1d80ce386e28985429c2339f40918e688f3b1e741014e0f86860ea26f5d16920f536e603283711b670b7c1854da380da36926cdc01708153536341861a9453019c0328a1d8be618ca505c0d50a0d281638c838f0ddd280684089f98042082a4f8c749100a10ac201800900e11cbe39781fe93df095412789eb85be27861a2833a93b30ebc210840293ab06ec4e9c29b03fd2746271841a939717ec33c498b894e26061dc847e8af715ec0af497fa16a082a4bdc565029925de0bc917092eb14741e386ce92c30a4c101493d82fe047a485c3f300aa186247fc86f10be1972472c85f108123561a18e6a919f018c0d6813291970194106802d01b923261a1870c918f144c36748c58e5641d245ec6b30d6a45b2456c369229d227e28d8581144a151a449c1871db122162fa807b1c8e19c2433c5f30c2518f630a861300b237aa2b3c0a509eb21bc40b849a88cb463c42c44018d1217c432e43ff87ba0fac01b4395803e46ea1a9c1d705bb1b64505422f9f0a3e6c32d8fa2845b28cc3228918842b194c3208910828b17cc0a1c4150c65028e44286f700720d1c047809301461b4c324865312161a0c14288e503ae282a051c1ed20b6219a01cc039110902762008072813316642e7403983da02743959051013a026401c81ed126e236c0518593028628a45084143926e236c16c81410286353451c4143812a023c049807b0cfa28b482f867709fe17ec4e7863d1465028e047809113ce029469483ff1421027604c82d9007207b404a809305ba24dc1ca8eb714220d4c4f3809d119e28e204ec03905ba07b404c82d9072a0d4c4f38eb7142224dc44b8095011e021400e8093005a024403d8a2d12de07c40ef8ef31c5a3de47b48143028a028c04e822d045e08521ffc1411c390d4e0678095011e16541ff8a390cfa0d4a1ffc93704623adc5088f810282236a1cac03905ba24dc04c82d90dee07b44ff86d707fe1194437885f09ea28e41188e7f06961c9438c86870cbe17ac2f78a2d0d02288c06783951ea6141a1cac095011e024c25a839507ca13dc4e744f5812a024c33e86770bd617ec81486e5146512de1a5871888cb0254048850b0a1a1ce450843ff819e14140f6803905ba24dc51189e713fe0254017801d012613cc1ca8a3900f628b41fd83d31fc50e561188fbe85bb1ca40f6905085b7033c2834217819a027e016820a813300e40f6905b131d00e60f6809511fe085c01c88bd13020e548b7897b0da61bdc0a0850d0df2220c3c2883b109e1eec2b589f109920504449808f010a024c04885930732262c11884651c323ae47c08099013e060435e82dd05b6197c398868d22a50e5675b897f02820254047801d012602447858e1d0462029412e898b12ee486c779403983da00e482683951d6e3fdc4ac43958da60334016809102820b6437b8ebb0df21f7419382f704163bf21aac5131d9500e647f821703da00e41aa839504620b64047802b003a024c7c083ff1c8205847998e97035a042a1ffc2d904623e040a08fc714010e5647f82170da61bdc04a809307fe287403d8a150df21f2c1ca895c87ff23fc10b81ed00720d54047809107fe27e41cc89d1014a38740a08a2913d50ffe47f821703da00e41aa86f7011e02441ff84b713c2029470e8a291ed512de37186d30e7621d4374872b0aa6153c45689cb035a13fc2f443ff91fe085c01c8355012a024c03d839907fe19244ec43ff805e007404a809300f60e641fd81ed011e02440528e1d028228a405286d30dee1cec43a888910320254049807b011e02140488a0507a640447228e110936396470f8553045a03d425f84f5027a3b021ccc095012601ec047802f003a0ffa1aac095011e00bc00e809311961c944638355118a0e6446a807b07ff19f44b0439985b21b4c4c28e7e86ab0b6436986f71106213c1aa88d5046239fc1a58a291192143481790230b321a1c38e43558da61bdc37c87cb012a024c03d84b6807307b447f8217012a024c1ff858b0b2600e411883551192227c462435585b21b4c11886f71cfe1be47c0834b0f720e647ef403991fe085c0f683ff0b26162c38382d90dc61b4c37b8039012a024c46388c911aa14344ba403985b21bdc0478091007227847b5835480731b8c36980cd012a023c049802d012201ec33b85eb0bf6084c01c893d014a40a470e85670c92281249ec9d1205214344e943ff8e0e0b6437186d30dee025404988cb13de0ffc2c78a010a1a050449e8a1d12eb19dc2f59028927b0b646a643ff83da232c4ea80a513de0254047802f003a024c0488e411c3a08c41ff807b142a0fec1e98e4e919f08c444fc4631f79085e10b90d8896f233c45d839583be))))) (q (q (q (ReplayFast.packedGroup 6 0x237433d8707011a021c37a89210f7a12641e5818d035e16a4330815907a603e429c89e88f7b206c3dc8dd70f791e9e69f881b0f0a1ee44268dd7116d15ee3d4857107a2234c2bd86f5141216a43d3457b8ae20f4436c87070dfa022404680870df221bc3c2881702d2213424b81930af62372333cd3f0ccd2486044808d011635043348d3a8f5315c42cc83d1011202344dc867f0cf626943d787b7107620642b68d3f135e199e2d488dc82cb0c3c0b283d10e0e1bf404680871242268c3d486d90dfa0234045881710de1c5c33286671abd2696043808b1246256c4d849218f5215c41e884890dfa237427989208f5315c41e888d313721ea43d3c8dd1a7e1e9c42647a987a21c1c37e8089011a021c2ef85e309ce064c3d449a39b42125a4b2c6fd0e2d248638b8667011a022c33286950a0a3f120b2c30f0ae20f4437e816511ba34fc40d88170f7225944cb89210cfe26924cbc6d90dee21ba490c6d910de1bdc4d2867b124125961b2871a9243021c04589a112b624820b2c30f0ae20f4438386fd0112023404385df0bc6139c0c9849710361e140b288cd82d2234a0b2c08d010e0f44273849710361ee43c28089011619fc33d8165119a22dc4adc1df04c924c605b808d010e022c6fc86691c0924a6494892b0cf624c2494c6830cfe289a46ec0870116286c33f867b125223745094925a1220bba47ac5990112023440c88431a7e15b449487bd8b52249a330c8f5142515c61e885710db21bf4046808b124a1ef433086630d0e1aec38b895b0b321bcc437902f102e280c69f85a91425256e37e87170b321bcc341886f205e205c4938d3f0b5224a24a6c1c30415249637986d9134515c637986d9011a022c6e5808d010e022c80f82630d4621bc40b849687a31b6437e808d010e022c2b8867b0d061a044ef89250de6268c33086630d0e1af438c83d11297407c13143d186960af44d68e7f07a115c62b886d90dfa021c04589d70d0a19f44958a270de6252c13182bd1362268c3798089011a022c33086630d0e1af444191190e320cac1b289a092971bcc80f48f58b52280a2b8c94b0ae21a1432688f49297022c04388dd83be09943d990910f721b64432c2eb0d721be22b8c64d11b90f461b28996861f0c3c43285711296023404386830cfe1a144af896507a225322bdc4e70bd115c61878571129a1a1443245718ae228144af830f011a021c24b8813109e1ef44b2867f10c915c6502895f0af62534279857112b515ee18786a30daa0234045867d12ca1bcc6e5457189ce15c438386fd0af52816187868310cb246c15d88e28af716942ef4571861e0234043808b12ae15c44a688651082205c24b86a30af6217c784457b92ae1bd436a857b111121964ab8a0512b621944a987070dfa0224046856f0ada142c2cc8e5f0bbe111c29f457b8ae22534383808d010e2064421857b093115c6502895b12ae21944a987070dfa022404686810cfa42dc27f895f12ca142c2ef87bd0b32218c421857090cb022404687bb1082217c4328089011a1eec420885f102e0c3c043808b0932125c1e986a31e13257c811867b12c928164ab8089011a2814420856d0b321bf42b7850b0a7e105437583290c8225b2502c81710be34fc432c94d0d0219f44af87bd12c915ee044808d07960f4c4a9857b0a650c3e471830f12ca19ec8b8457b8a1614542b78956861f238c187919f12350c3e2bd896d061e1bba2bdc65311c50c3e471830f0ca625b225bc3690e310c3e12b8087011612dc187857b10ca1ee4131457b8cb21c0c37e8089011a022c33084010cc61a1c19485eb0e2e281438c8631031e0d941b58f81041642d478480310af512de37e80870116251c13191a50f6a1fbc25b8380a34b238c046808701161a1c8cf891b04c61ebc427866112ca199c33282cf1f71467e34191718c9a257a8b7c2a10421200e018801f03dd09ee4018003002209ea8b6c33b06820d14846516985fe083a8a8c1c3041d441e3658632a1b717d433d86149e1f3c3c3394ec582463b1286cc6cd060d434e1d784068ee309643b8472f89be0aac337869c8baf175c397496183822582865c51b0b6e14fa853c5b7065d4226391871aa10701540884c798c92190463c4d058c9219046824f3587a63cd2800c64b200141d632586430ca2341a82fc5f30c5d32f665e905b8c82194c5b14cbd96ce191465e504d867e09a48415029a00232ec3298b60a00319543288b849ff7338c1e98ccc9fef18e43258649197932e665d864119713fd6080857a9fe71da408e4fe58a2a160a089c18d02253f7e36783bd1f7f17fc01b4fbd8762122c2334f838cde3df27c0c1cb21113dce167829f050910d602284350c120f5a7b5c02302113da6123827e9ecf42d47a9c2a104192296452854b1fa622c24e9c62513a53cce2ca85389dbf3b7c2e8432d8afa0562136c32d04d93c9e0778ec08b371c8c2cd4f1583024472786cde507e91406280845d07e93c2e15e83869def16a42834ef38d9214e2778c5950a753bbe03380650c653b9e12f80aa9db708c48074ecd8f960bba6f6c1c121911e5614987949bc3144c72f4ddf824a05cc0d2443f887e282e2d78ee288871a4c38c443f80c6110c20e8067141610fa221c431088527b62ca838a888737b42218e1d09ce3f4c50f806700c627b42a78de08887) (ReplayFast.packedGroup 6 0x33a637a86f319d143c636e90f0969335c43e582eb0d721ad45a445518aa24a8a955c54b0a9e154c5474cd18dea1bcc66845518a9a154465b52a985760982953cc410a9230aa646c2d30dc60bea641cc8319192f8e675850d19b1280e5018beb181615245fe4a03a54e280c2aa8be2a54f2f9c2a78bf69907155464152a59862153c61352a395522a442a48a9ca0af023c04a80cf20ad4a869478338a53f13cc27b8be0a53b17c4344865ea53719443218c10a53319443298b1ca52f19445f3529586760cf4049928ea527166485b52918122024c19e528f85ca0b9c01b4edd811a3b72946c5f903a9425e19e8093212d428636c90a0a51741f42a352898dea1bcc67b4d7190fa35c28e1d1c309714a1e14f824ea12f1c941b29097067a4a161558718a5070ce433486cea503220c41d901aa4ff13cc2e5527d87721202931c6dd24c549ee3d185069427284c2b5527983b20baa8b4c68122d149de83381e8a4eb04ec939c2df06e20cea938c2df06e20ce2937c1d9243549b637191dea4631bd4918526b833649a692b816ca4ab1f0c92a873a892f13cc0528496a4cf17cc30b5265806e0b947ef526385ca17e43674e578b1a395a930c25f05dd497e1dc84849c33144c29f48e9857a077c71746af9c321abc35c88e89fab1bfc7ea525d8336173292dc19902cd21963bf87852122219292cc6b905d5495e36c877f0f0a424437c92558d720bb2929d049027149462ff86cea49f077c0ee8b16a49b0fbc25d524b867e0cec154824e9c331b4c70c52498da62d22923c6cb0671491602b83f68fa702943e94e19a3be1ccc35a8e18a1571e0c85552438b1a1454920c059247f015429c523d8db237a291dd091243548e636c873aa46f0b7c1a0519fa33e14fa91ac20b0c6548ce36b902aa46314347ec522f87a640c2916c13b067948ae018824ea4531afc17546c185a61b943604bc18dc22f02913c54b1811285e8a48b7087e3186c30a83f1142d42b61a590aca44b066c1c3522383ae18522bfc57f0d9d3f6636b8fd89cb33964808522185de0bb435f86090a55487e20a853ea43b152c8ef521b85a60baa766cecd0df1485e0ef82ee9bd337a437c521586860b7c1af833aa427407c132520f814a222440c8498a41b0144059520785a647ca42ec19b213d216e42d885d0f9620bc8fb82eaa40b0ad413f52018a9622f28a7c4d30bbd22f645e914ea3f30f4c44486b705da20bc8fbc6bf0a5547d604b8284a3e7075c17551ef8a4605542c151ed89a612028f3c097050d1ade3e487cb105e1be435b852aa3c70dc438d51e1942614aa8efc6d9169114b66f3852ca3bb0efc26d8480a3b31bcc81951d7889e013422b51d58d0e23fa8e6d0790672062c0ac4e5985a6396247fc6f30bde23fa8e4cc811616050467b51c589a6141a8e1c48709a612ea8e0c1991dbd291e0cd8a46a37302542998535077246e28ddc6d30daa303a8d8c0c90bc5273621f89cca35b1b4c36c896aa34b0a7c12a519f8d9218ba89cd1390dd1428e39287169abf428c71846a98dee198e36c903887a30f4435486ab0cc623942b743d19106357c41d83d0a31f0f1c1dc8612a2e3071430a516d8a3e00da8b4c3e510cd453e37488750a531f0c4148528a18f1cf436150b786ca453a84ec19b02d94236517816ca063379c2955025833642927fac03705ce3f1628f86ce9f7b147c0814f8383361b0c7b6ce77070d3da601181ee9e1310548654ee7a13a0e12770cd47214644ba745c3f11cff079c30c4e218df2357c3e586bd05d9386684882ec9b971b4c36b8bfc9b43061406e4d9980b20a1a6c8c05d1d15357e3798d98997715242a58cba9a83424c1774a058daa281269fc19b02cd34ee0e582a704a9349607c811098eb06140d94a058de62812294c52914271afc1764a058bde36621d0c6d70741280e2a4854b17d528062a5854d14e527c60cd8ede93d3137c7c149d781d627c24dcc51b0a81060e02f8182935b130c7b6442583021092139c29904e52696365916c934719fc7b4497b80823b9a498c2a1140122163848884924f05f44bd49218dbe231a47ac2a31ea9237639190c6846f0a5411b488f898e223a445c0611115234e0e69168919b12fc7de432d831a0cb21ccc593073122de1578ee090371b4c81844b78e4a12da3dec67b18e91ea60c68ff484db0aa4136466d831a06ba140c04f050119a6336908c8ccf1c8438c4661854e40922bdc0210046093c06d84808ae318942eb43d18d7615ba187c0890116351a0b2c30f02ca15ec1e8881b0f0a15c44698089010e05aa1e8c571011202342cc86610ada282433383d08cc315c41e887070dfa022404680871082211440b87851a7e125c46e84e70bd2064c466457b82ca0c3c1e8808d010e022c33f867b0af61bd43d48927140619840ef83d304ca19a424c47a9861e05942bd89210cfe0f44244808d010e15f405b8d248f4f0cd41d446618cf619fc043808b124e280c4f481df1b221982334c7b9103515ee18786d9231e1bf4383830f07a205942bd8087011a15c469f88dd092e139c330913b0cfe122408689308cc3023404383d1092e139c24c83cb0ae234fc46e867f0e0e1bf4044808b0bd214ec72f81892182145480a8e210cd238622bdc3d10db21ea42bd867f0cc21be444487b91bae23d2330c57107a21ea42bd867f0f4e)) (q (ReplayFast.packedGroup 6 0x4f865c093e1170a18e45c453e7970a2cb40ef8b16a7cb07640ed8c0e9703194c324864117014f8e0259276a7c319343228d06813f027c06e53cd807a4f329efc22700ed4f7601e8070a7b70ab44bf53d9a16a08329ebc03102114f5601783f6a7a747ec084424d83a60932040c18b066a02029e8c4dd130145ae2b18158a117074c84542c3a2d60b0a9e7c2f702394f36110806ea7971d2441b855ca79300ec03853c781b2140a93ec4d324f94f160528a62a657007c99553c385b20c9a9e0c18d02ad4efe02c803707c23c8a995c03307ed466e01a80332655045e0b9919b022d3dce02581ef03d22bfe341861295db1bac37e87011ee60b32522caff148a067457653bd83960a9c10553bb889641229dcc793080a4326008801721914ede28985408d1f109c34753b5878e161c2c18617258f0ee496353a78cf64e9a9d9c4770e714ec61578210a29f169c8a78580a75f16348534f2380b207c21e3c6c90b06161c1e392c69023137423f480f8d9a15023a7c51f0a85119e36a8f2284771bdc8e0423980d24c9a056c3b3098e018404681790ec2454c40890ff0ea2119c8a681410159002e32d829109961234005825b0012001c234823922b2203a005c48d04b6196c14880f10996002c055874f224a1fd411d814108d510d62458434a75b024c15380dca757131c1d98402a753060408f53a78bea19ca9d2c4f321494e569ca87ea9fcb16347f253a386d20c6a9d0c34b255d4e7e0748072a73b0f9c9cdc68310cd4e663a48070a72f17ec36853958faa4e4e16a832685f70b6417d53918faa0c9a50fc0672195240650f8900a71f0b641a682faa71b019c03286330d960c2a50fcfd30ca6287a6abc3451aad4e2e1b28eb08da319fc368538980ce3ae29c3c3e710cd4d8e3168caa93af13044eb4e8b8d0a3a2a6a8c6811aa1268e1a289a292f7038c4bd535f8b164d7a8ddc68326c5459636c91baa1fb0a748b24e9780be3a5a74ec05d21f912d602e8e9c896712d438384b2a21f189488789d2886f10dc01f8070a70b1e6c3a4806f000e07fa735c0891cd53db67b6907aa4c31cec39987eb212249841c3452d8dae14b29c1c2c501b94e062d781a0a6ff1a6c38c537d80ae0fd29bdd0b126f3424c83d53778e320aac942833d01fe05629bac2bd07094dce1a5909ea6e30db41b580dca6df09a41c7833ca6db19cc3308636a6d7023c04a84b882f728940bd84b0a6d3150c99e8540a6cf32bc7e249c18d9a0c12454c5f707c2184a450c8a90aaa156445048a99152156c4e053658d960c12642c50d0a55308e6118c84a6c717e40f28614a6c308c4130535f8b4a0cba708ce111b194d761f684baa6b70f8428b8538a6b30244049833e9cdb02547365357831e0cea9aaccaf25914d4e14f82a50ce54d461188324a54717d430a92a3269f0164309534d81ae0b1a972c6cb038e4b929a5c18b02bd1d1e01887469cdb0ee401b4c5798ae316c2a78c6298af152c62b4d939d0a364c0918e6ca69300344055347855209529a2d331172d4d0e32d8238a54b0f1423f4c23a54a1554611473d8e7a0baa6e5c6d91b954d061838305267f0ab4106533d89c2106a526c32314994cee17b910c984f4b1c2c34c239846309c2a58c2aa6732d9c5b8854916fd13be5b38b7f09de2da299bccaf0d9d315e2aa8c56a66b07648975333831e1512998cbd30462304a951c5f50cee455430a4caf85c20b8c01b4cab855e0832546ccaf151a15646554caf8aa6152c54745d189de17422a8c551254632bc66c532f89561512996c3ff254f147c17186ce990b4a9c61a4c839906321c64885491935320e641854f0a963212995c2e9077909ee030827aa3f703ec8fd5327a64e3e3410f8dcc879314741e45329987e191459a5327843a089c6de4b1b97a22c6c0fc8bb4a64b2f7c15f8b2ca64716c40d0436386c20d8a990cbb103be30427bccf790c123f8298fc5ef0cb94c761b887e0a637118c8eac6d523aa4662503c50d140e15aa96ad2d511054c66406881ea50b0dcc9428338a62f13ec06e48e591ca406a945d2db2515457636a915ca5031bcc94053158d9e3efe2fe8fbea62718ec604531187be14e2987cfd318154c3635f856aa4230164908530b882a113a984c6cb0c5d4c1e2de8716a60b08ac8055303a5aa1f0291dc1df24754c061a58f16a5270af494952ff8e764bf63f58f0aa5f7454c40688cca5f317bc32f52f785a61bcc8504cef8dea1bcc6774f2390de17bc79152f5a15239dc17652f389ca1c6a978c5bd08221512977c8e50cb9479603391e4a5db104434e515d83be4572975c3cb0715258e4b1871aa5d3118c249506b8de61b5c8358f34a5cf0abc4bf52e58c2601640f44caf8aae32ba3f7c73f0fdd4b8e28280db05954b861558eb0a5bf194c59852dd8a3a10341e452db89ba120a96cc51d0d9d4b5e15e90d6a5ab20ec2b552d389e61a9a968c3ff0c2547ce16891f2a59f0c0419c52cd838618ca965c2bb1659425e1b29096a593146c36752c789ba1202962c6f30e754b0e2f992b2a58307645bc52bf8c5e4af6157820aa577105422b52b985a6428295bc55311791cb639687f707ad4ad61868304a567105431752b18ad64abe2cc871a85fb0b4c17e5293833a0e1a416d2930ad1149e28684630a920f3c27785270926205c416502ba0563ce2956c50d2035) (q (ReplayFast.packedGroup 6 0x174c22b43fb937e25bc89787c10f8644643f583fb0cce26149c9466786460e021fdcee1028234a4508413f923204fc5114229a25e25ba09fd1290d0e1bdc32a89cf10de45a439f92d313cd038e37b819b1c4502b6a2291168077236c00580ad01c604fc01d808f0056024c0488ef91c663d640b08f2b20c63a3209fc095011e00ac0488f631c7a3c0c0b08f3120c63a4a071c08f0056024471d8f011ec2058479790631d2100ee00580ad011e0244218803b1c6a385c68e83231c720e3ca0989be80770ecc263865b046a08c4119805b010a024406f803b01c63c1c77d8eed027e02ac3a98149a2224eaa09fc659012a0244244848d1dfe3c141fd860f0c6609d2071c13d027e437a056c05b012a023c042809301223e6c71b8efd1f323e1406f803b027a04fc26383b3046608d486f400b829208a40568dad045a1c9ca2d86ed019e0334a22869d005a0834047802b003a024c00587a127fa16540f4811101c6199c49747a18d02225a005c02d019a08340678505001624444db8a1913ba0afc2798dd28017002c3d08dc2912f415c1f2936a8017024c44b80951f4e023c04886210c3e002c7804897912e188430f8f86912f3f0c3118f8a8f43188c6f14229829208a405643538126024416f90788453033416686ed045905260568dad019a02442f9863303ea052415a82c9059a1a0c37692151d9624644b789ab03ae08a43d0912e82930524a22809328ae0d4c7e98a39123226ac49b82bb046237121a9d457288a023c049868304fa0a0c0eb87010dd628e44d5896f0de60b720a4d445011e0074049904928b645a451c891913ce1bcc0a494571356225c49b827d06a625ba44bc095011e024c15d82311c7e3ee4247848d1f6e40f47dd4149a8b60074824916913ce4204a228a390de6033416482cd068e22b418683690e4a25bc2cc83a70db2064c0d693a5144502b605681491fb5199e6c486231b1d05260a480a306ca45120a4d0f5015b36b405681490cce225c066802d042600740f483651fa6246418b93ec912f023c049868328c1199e06680cb01460dea0a4d4631b59038e04780931afa038c6bd82591afd038e12d825d1b5d02b66d69445012a023c042809301224f8c7ee8667112e263c51c89bf1a1a26944d58d9f069a36746e38d811bb6373c6cb8233046208d407184c7076605e407a80ad2352437c23190eb014205224d2d445019a024c048833d134a1c24a324d0d9b5a511451c86f3137e263c0668093005a024451982131a1a343c4d58341067a25bc36587090c2a075c6f44d0f9b3e0d343118dbe8ccf36b4066802d0cce17cc91a46678cce511406780cd0d39343668786231a19367e04980911b9237646cf5465929a3b2a7eecfd327c63f744df53e3811e024c8ce80390d060d1c1414fdd9232263c36e837d27c626ac1a68fdca7c7009406580cf019a027c04980910682451418b86cd27c64fb27eec37d004a032c06780cd013e518c51983171fb9518e01280cb019e033404f8a1ca8c30d14141545f819a032c01c837a934b18d404889a50c6551766fa86091c01516e00e8e41210151662a689fea8af024c0488371246d51560b081a2a33b024c048919ca28b024c0489144a33b0d0c19e4dad9fa6446a445c88b233a249a6becd7d1b5a097c6e2540d8bf650326ecc3231bb118fe31f891887f700bc00e89e707f6118c75b8a10a8a7146c2c443f18d020fc2a28c03500660ba2a27c6810c25513608281369de716541f68ef31aa14f0601985210e724f042c0544b868a09ac151833f03160372a24c3452892090c9505449806e055494a47a7868a1e9c14154478bea00cc12382e70da201ec83c84df02aa11faa22c093012a01ea73fc68307e639faa21c247068a51060598284a87f17e40f28d50866f0cdc367543d8b6e1c5aa1bd43717f950ee3248641181950e63288be8a86f0f4c5f954358822150aa19c653164950c60ee8ac0a85f091c46a5045a08a4eaa66bc4a90bcd10de07584369977337c65d8cfc996b153c66b4cad996a32ec6564cd78aaa335254dccd70ab22a6aa16ca7303be2abaa15c54b0aa62a92a14c64914b1509e36e86db27c15096118832aa84719fca10c5fb0ce5507e8c78480a83b062485b541b866e19b494154198bf6505e3498672a82b03e41965205869a403c1c0822b2409504e37b9032a8234ef431b43c5878a15e4243540f82261602a06c6930c5d36d60108db4a8171c1c2995409809e02d29fcd3f91b05501e34190bca80b1a4c25b54038dea1cca9e6c6830c294d9e2ca83ed0a654d5e9b3803680d713940354fab8b7e1c6a7d4c18d26ad3e3e34986308bc3146c95242fb83f20bea005cfa91f563e3c0058e3a8587070c2f04221a79a08841614b058c922c12a00c6df0b1a1c329ffc58b02b14ff6383870b0505011e02380b4a7f711742c893f980ae14ca2bfc57f067d4fde33f8247067a0ce436580ff065a19da9fac6810c353f767ee86231f294fce14c82008ae3133c2b85173873a45ca723c03f0762123c72380df00e54bce979869ca7e30aac12a53ef845604ec191833d18d11d06807834d0e814fb69f6822304323e329f6cf71043a3d727ffc72526e21c6a1e8c6f307a13ece36b873a9f4f3ffc7d3861f1f653ffe31186211ffd4fae0119048a7d338046fb8e03099e06ec1d78421221d) (ReplayFast.packedGroup 6 0x35f67038e091be617249918b7a9af7070c0e580212092073c224861728ba46dc6bccdf91bea37ec13e825904462c526a4c39d1bf934763528dfa9a1f03ac0394d0d9bfa45cc66ac69f1c192d461fe84e716a2113c0418c6f826237f25a8c04d20b237f255ec4271c112ade0bf8dee953301d410f82251bee25346fa4a8d89ba0f12527d3bd14770c046fe4a1987660ec47018e01089208e22b8c08b1bd903c6078829b043610ac2b84a15893a49f23abc57d20f9027631087570006003c04e49ff9bde3c4c8c549e7885e38224eec7151c19273e005869f0d42381c6fd82a3110d272e31283af099e102a0f0c1bd04b207848a689c99a924e4a497c6f3125d15462a88a8d2556156c2aa8a98936f154c2ac8cd4931f325c2a58c8e930f14f485a4967824e04a47324789868a1e224a7ccaf060924be37a86f718dd247648e8eb3091e381a48ec49109163812489c3230479241636e91b491fb43fc11b48f782e60472479d20116f521c606f887091db013c08848df80ae04423abc29b043e1d5a455c31f0609228626890ee91373b0425a801508052186430821f043236c2430cf5d044a36f23c4d07903160ce2333c18d0aea056a251d2e503d50fee10c821f1b6d0b2e16583fb033a066455b43fb96a2065c55e42cb94ae293c0cd8a3a804b0fec01282cb07f600946d743fb8446089410c8dba859708746d54239809a4122116c4a30ae64f4210bd1f7214108560cd90b08287111c309400b8016218411694450286085406688ab07f6199c165945704725114244878900161bd436987332122190432988a10be6085c44d48a18d86261a44dc6f50da61ccc8488883109e20ec2318489005e00743188a1d0d0e197435d86bd0ad20bac2cc81d70c2a185c37e870707960fd422384650bbe24123c4c91d12920af448946678122124e1a1909687f708e437a800b028608b43698883109e22ac32980cd11da0b24005865307f608c446f43fb8472118c04a809320461a847dc422d8286002c00e802d0ca2190411681e90d024fd476583e51391050e005814311fa1a0c10a944504721bd436980cd059a1e248b48867079608b41fd846310de205c249801d0056044404a86a51d410fee6bc800a845b08b4005414391fa085411c83fb0f1245a4341808f01260d1c141828503da17cc2b181430e4a22b41b49127074e17542cb4143819a00b4105814283db0d1c048830d26de07b210ac3fb019e024c016809105b6085434188fd125e199c1f38dc10a0a11644508867025e1b2c83c93410145085647b800b0ca6007401681e9042a226c479492f819a023c04988fd07ce0e2c16693fc922702540478967129e22ec23180a51c9923f600588f70ca623ca47bc651001522ae0058653288a244a11ccfc70471228630b8f7308b10fee00583fb1cf5226e1f3926685b71a0416d47a1832e22243c181668f130854005466787ce397472f43fb87f61abc00543fb8016194c1fd889b0aa623f21fdc00b0c9200ac00e810907f622ac2ac845d14290fee6c185911b82228216dc59507da4daa056c2bd015908e681a800a845b194c47b40ad8da6388a005c0cb04723f4c511800b015a28440d888b31d6e27fc2a6822d1d0a066446d422d9d6e00ac00e810e815b3f4c05688da8453023c04991e8815b3f4c3338fd3001622cc11c8a230332032c0d880ad08c6279c4598a230332032c0d8802b003a042474c94591d0902b604a808f005600740488ee902121e22005cfd3015a28e400580cf04720b6c282400b845a08a47e982db13ce08e45118eb714221bd4231800b1b4e0f2c1f38a2d0daa1192005c22d04523f4c00588db0e161c1c75b8a110472288c04a802d0a621164097812b1e4205044d593590d96184c7b98f79145908a67e9822880173f4c116800b04720b6c1fd89e71d6e284437a8a230f42118c33347a1812a13cc6ba92eb08c918fe1f3838a87f73574223838a85b708e411680cf24f63f4c04a808f0966421c1f18a2d0c96273a116cfd30472002c4ff80ad045a0fec7e982db04523f4c005898f082a28b431f8a3285b708e416d80ad1fa608e400580cf019a1054519869d0c721c5c51686ff0f410fee51c80cf019a24bc34e89e714460fec895492f93ce288c04a8091125e1c5c37f858514220fee29383fa925f279c51180cf012a28cc7e38a1108c6141434484f3200908b67e9892f0459269623192ef0ad1263e04a808f07ca12ca497cfd3015a28e44ff82391446002c0678093012224bc3168715082a273c28385490caa13dc7728fc91e4a3ff499d8fb4925f105451180cf012a024c4e785070a9213dc7e490070cb6400a056cfd30159244612e825b1d1108e6393823891ff0d0c9ac489786d21f82333c0ad14710fee20a89ce858f1b5447f40ad815a246211cc22d00161054114c9cf0caa246209fc0950126272a04fc0a5093500ee42e88da80173f4c0054025843e089c1128f5a8017002c48c8225044e087c066801d012600b4048803b135604fc012923706a60b1c0f48f5b06023dc2012c00b123200ec4d5813f019e03340658025013e0c5c1668238827f0d948ce403b91b624640568a3900160894113821f00d20334016803b041a082c88d85f320be04fc1fd8667126e4d843d990910451199e36e802f003a1a0c1a388c50c26164c2c888ad07ea)))) (q (q (ReplayFast.packedGroup 6 0x37ca216c0d7041a4d8c701820b05e218740b78e09085a37bc08e876d20de20243a4840721a610240048e01098201d4703903d1aed21e66bb816f038637d401e8879112637fc0c3818b1be637bc76780e722e9224e6bb81c310f2072c6fc81cd0696224c6f981851be20d045264893869606446f74879844a37d21adc76d10121022189d0fd1bf509ee34382f101ae082c9de8211038637e46fa808b052e09ec45083131aed09ee17880d70416073c108868701b206440f1862e844305bc14e84cf096a364404580111bf2102c30e8fc0832335dc0738dff02de035c06880cb1a320644706822106b608946fa8dfd038625347d78dc705fe0bc430e86291c061b3c218827b1c1606346f88ecf22fa3ec43b6906f1c0220243a48d7b00e2148c0048879080a381c2638ed086b708840c88e0d1aee039c6ff816f01b2035c02d8d1906b60bc485f8df5007a4ec410593bd00de187431681b91bf21d0c88f90b51c060a546c091250bba13347028e0b078a063432c89131be10d6e6bb80e702de0d6c6fa803d1b5a01ba1adc1911c1a35dc0738dff1b8e380c218827b00ee382c3a1818d21e60a3e8be8df0844306447068d771bfe05bc06b8dfb051e0884178835a844335dc1138dff06fe0a3c073894d1bea00f4110825704b237e40e59019201a093c701861d0cde177470241919b8235dc07381911be2063470584d1112637fc0b780d701a2032c02d8d191bc608946fa8dfd0386253413d8faf05e20bfc701862b0d9e04046bd8e0122ce3ec49a487429bc7382c2688de305e242fc6fa90ef277a022c6fc4de39bfe039c0b791090fca43f21adc0e706fe089c8e5835a9b8f035c3168f9084f7039c0b780d70862133413d828f052a37ec6fc898784d20b220c8c89302de35dc04481911c06187c26784310e6a1d6c11281c31be906460c9813b032234644c380f51126035c6bb875b098a132c7038e051bc60efc0b780d701a2002c6bb8d19129a0bc47d88e0100b240fc7368caf0c563f123adc0f5011205bc06b875a9127036406b80d11aee02ec14b829d052237e46ff8dfb0396224c0c58df31bde37c40918dc71bc737d401e822523a2376e178820a9b8f42fc1b78f4896a3019c00580dd05463702450c187031e37cc4508e0a8627072c0e182ad0bfe0084104908120922d4470184490c2e517409a83131cb635e25a8c5ff07fa18ba527c00b16a237fc6e38a4f1bf137660e5808327792d46147829d16a1371e145829716a337ec70684d92321020e10482a1041a020c84081352102276615091bc810737bc150804d1bfa27648de80831c0e113c3168cd493b30134700861d041237cc1788e09087204948de80830896380c47b907121a524c615784e30d391e76260882122222762104c79d1c0627e4005806316a2381c6fe9059004224c4104820d19560a84576cdc11c190826104932e926337f482c80210f3a380c5a88e07207a469ca2e813113f24ef4498820f24ce35e23cec79d1bfa04c48d38df5044637ec1ce8aed063d1e764fc80630f3a382c0c4800b09c203741578dc51c191e762cc879d1b8d374e22593eb2075371e6e98e0d1b9e27e46e98dc71c19374e4fc84e303c64d8a6e7c4d51b931a7c7034dc7801637168c88dc18d4237ea3cec9f90f3a035c06c81e3041a082c20a880f010604c41824c6f8f3e202486949f99bee27e47068c6f237e020c8408df5009a0864704869f27d235262258e0693f337dc4fc8dfb1a92380c6378083089636fe3528e069a9331bc10e8e0916a2381c81e8e01075e10b4311828d237e37d40dd921893f30a946a482cc8f3b37f4156830113f24162009c41d087a106c1db8e00801f05fc02e82f7001a444c87d91230026080a006c00d001e1e7217cc61d083a1054701806105f136ee14482a1054637dc6ff81c105ee080c3b489769b63383406d84c5099e13442658e071c06382c7028417082a36c42fd8ef71e1d36c620a907d0b4a413a6d7c1731bdd36b686891629b3f346407f86cf00620ab43148a3b0425275621884088f23019c0c784e11db1140631586ce83c30a6c6cf85011c0613540f0862113a9078603187970f3643fc3c8906f023a447417b800501ea3b3c6ff809100fe062c76c8df501ba37e415181e11bf527564ea807f1be9005e00a8017223a1da40ff45019b3e0a6c31284cf1b563dfc4e5840b1c0a38041d684d3093a01342804dab900a201c83790cd223a004c0ff4d9f883a112c2268e031c020ebc26789cb221e201400991fe9b3b018c6f78173001640f47008d970896380c2a2821d139637ec40287a51b39365e6cb90489b3b41bc9e78dfe9b2f012c10c8df49b1f018c06e4d8982ea0a3c4054d8181160a548894d7f851a0a4c6fd91931bf135ee1de8ebc93bb1a8c4ee4d0d8d4637ea47ec1cb038609f470384c100c2095c6868df301de35ec1a388fd1afb0e3c6fe48fd839637e404581cd037200c46ff8339156e0a540ab915311fa37c26bdc1cb038644fc13e43138042072c0e1827d210237e49dd8e091c0e37f40988df31bde172402e8173227e37cc077812106fa0c4c0d28787071e37cc077808b1bfe0a549f0862d10161e3e2628e0c83c700b40e18df50396008482481cf0892185ca2e8d7923223804022844b1bf206e46bd825703c61e3c8928d7d030e06146ff82371be1) (ReplayFast.packedGroup 6 0x37cc6f781731b3a078204ec1171aee034420e809d1c0e382411c84331c01045e068809d1c0e110470440d19c1206446fb809d1c0e03442618e0b031e37fc6f782f7031237cc0c68ecf039e172409281fb022d034604e8e0702de078c6f980d11bfe062c0c78def1d9e382c4ec8e09223a1db43f389ac81a3027470381cf01a207dc6f741fb81ae0df41bf82cd1bf507de0c88df7013a381c0e78299001d078e04e8e07039e06446fb816f13f206140c38d771bde37c47678dff01120a6417b8f131d39073e07580ef03c506e61048df281a318740688e03013a381c0c88df7037235dc1048df303ee11247008e090c42172470681cf01a2380c04e8e07032237dc02f816f03f609cc8d4880b1096207427c84892086158c2dc859d1c1509ce0688e03077e06446fb8299052637fc6fc818b031e27a20fdc09d1c0e06446fb805f02de035c702891d076213e4410881f103a1fec406880b086a11a4149828d1bea19646fc8dfb038a09a412741f7841237cc0688e03013a381c0c88df701b2106c5128023076e0f0470284b310d6023478f81211bde3a5c6ff818b031e37c42c48e0b0aca32920dcc273032237dc14c81fb03ee37fc21e8879037109ce0c88df71c123c4c10f827500060c4a0e7c08b011a37e43978e0481a303446f741cd8b8e16820e5c41f05e90346704809d1c0e13040c88df701a237cc4fc8185030e35dc6f88dff01d62232068c09d1c0e109c26085c9024a07343b68809107210243208560813b06446fb809d1aee08246f980d1043237d403f8e09039637bc402906f0399034604e8d77041237cc70480d10eda37bc0e6c125032237dc47b81cf051d034640480d1039702746bb81911bee1074225844d1c06380431190d281a302746bb90490046007c03f903d28ba380406880cb278e0fc45b084391c1102760c88df7043e02740738df3030a061c6f78df11bfe0bdc78981cb04e61dac8378007219a1d240e6861d27e5027613d81911bee087c0b7809d1c06188c21893b9053237fc21e81cf10f3434403b409d9e26027221ec1871be60bce0918dee813b0274702808d04f6382413ac1911bee087c1798e0b088a01dc3a1911f21e6060c0e78dfe813b06446fb821f04f605bc21e841d088e380401f809d1c1a0c4c149828d1bf237ec337841504e90c4e78981911bee017c0b790c3011237c40c58312813b087c14d809c887b0efc0c88df7043e0bcc06c80d71a32289430e88791c0200fc21e80730e86438c3ca8df910fe41f47be851b02a6074c12a487f8bf619bc318487981b221e213dc1911bee087c06c80bd05e6382c2648e0504f6107421e8e0110f31274281427b817a09ec3adc743076b3c4c03b42f3832237dc0b7818f031237bc1798dfe862727fc6ff428f85ee37fa13dd0f3051e09ec6ff42f39d8a37ca147c187031637cc6f78ecf110109ee05e80c7032237dc0b789fe844303b407481e39be608246bb41cf82de062c1da8dee839b01bc03a80eb087a10c47038e01207e380a0e5c1851bde439c6f841b9830e062c6f9828f1bdd06460c88def037238340e68d7703963c4c13d8312839b073c70182950399073e0e781b91c1a064406c81e305e507360e782f1041237cc0dc8e0d1bde07340418dfb01da0884216ca3b1bfd073601081cc839737bc0c8816f1aee3c4c18980e71c123dd4837874923e106e66f7819101ae072c105842d05e20a546bb81231be637f40c28189030e37c47678e0b1bfe06e49d442959bde096610489d91be5072e01081cb039b0a5484041cb839635dc6f78193024604cc43c41cb8386072c6fc81cd032237cc0c281871be20d046ff8dfd064645cc6fc8df51bf609f412c8b0e83731d943b690ff10121d6c0dc81c3039637d46fc823704ae09647c48dfa8eb708349b1861d1c0613344ea43139be6061c6ff81891c1606146f8819101ae21fc105842d05e2383487384d1053a1dac3ad87e501d20c4a43fcdf3030e37fc0c28df10322345c68d81cd039637e41a08323211a2ad21dacecf22390a5609081cf0322036414a81e3085a3834179c0831b810a561048135024237bc0e782f11be623dc3b2876b21c21f942a281cf05fe0c0417882091be6064406b818d1d9e0a540e58fc113de10b42fd862e852b06346f88dff1bf20d04191835710fe066c2d88b44839f06440b780d901ae345c68d8d190422082c9de861d0042073c0e681e31bf242048248e03024210746f78295031e06346ff8df11d9e0d04191911d165e1db446385b910122d045a184070a1a0ed417942958322035c10580d903c615120c8cdef052a244c6bb8f1303210a5606b820b00420a5409090810e633c4c6bb429581ae082c01082110322412414a862d08963724706429581ae082c0108191209210741048df3277a37e404581c31bea084430e816f1c06088c6fe8dfb0e62381c07784c10812226c402829520de37fc88e818b1d9d1cc606b820b00420844824841d277a37e404581c31bea06e430e805d01b240f470082cd236e0ebc02290d3071e0e5c40082850e621a147678505031a4222489c94d122527660928e08929b081c0418dfb044637d402581ef0be63dcc81e8dbe9227035c7c8820d042237d40109081044637f44ec8dfa91430b246fd41919aee035c11282271bea37f46fd894d060237bc0c88893a08e)) (q (ReplayFast.packedGroup 6 0x46c08a81cf0442046406e8e071bf60bdc26b84d31bfe37f47058e05071e3d4444541158006380c26780c71bee18946f781790112017400c875f0ec2433440481151bf6087421a41159bde031c6fb81151bfa0bdc8ab8dfe822b000c08a8e028237000c70184cf018e37dc3128def02f2022400c80f305e243ec08cc0031c0637bc0798027005602740e780dd1c0e135c2698e0b084a3812063c031018e04641108f531bf5046609d80c7023200c421e80d08233000c7018031099e383415783570425045626780d19bde02240bc80f3003243ea063c13b0006009c015809d018e0abc14e80030276031c15781bb1bde05e4044805d003246a4837859f12ed031e984862f0d92040a003c4d51c0d000e0688d770006187400382f11bde0064013802b03fa37dc17b8dff1bfa046405c818102e605e408a8e0b1be637c427083911d0223d46fc8dfb0382086c0ff90e30e86031a08cc1fd1bee03446bb821f006600ac013801f1bde001c17b8dff0032000c30e811b01a235dc12c82f1013a37f408c8dfb071e0dec94788871c0e073c2b88df91d023ef208ccdef000e37f417b8dff01a235dc001861d003203cc110821b02320e446f9812323fe4e1208cc00303ee189c00c811b0c3a03446bb8def000e0bdc6ff825905e200cc00f8027005600c404e8d190231096615182a91bf637e4110821b0ae107f6001800705e200c4316913515d903460018415052a034428f8540823707f408d8dfe83fb000c00382f11bde00c417b8df70c5a4ef46d8820a823712f400180270056027406e8ed9056236c208ccff506f5031e1f88076801b37bc013802b013a046a001cdef01e600cc006841b018e381c2258d771e26000c06280bd223a43441e240038066003420d80c71c0e112c6bb84471c0200fc789841d1bde03cc013802b013a04647058181223a000c83780e90e9203746fd807505423f5a08cc0c71c0e00340038def004e00ac04e81191bf6046e3d28dff23220bdc6fb41198066003420d80c71c0e112c6bb8def004e00ac04e8221000605fc6ff81c916a23832063c00d1bde009c01580c31c16031c0b9817f1be637fc47a89dd1bf5031e019800d023235dc78981cf083610746f7801901e644740018edd20de38143a480c71fae01da08cc69f1c1a09d468e40c38a3e16642a040038066003420d841d1bde00640798f13223a3b048378003273100366f7801901e612f427084db09aa382c7028e07030202340e78ec11bde096439840079bde00640798007097a138426d84d51c1638147038181011a073c87d4007803e046400390491aed001e0038dfb04423824789811b20de1d2422293de800f001c70380330232106c013802b013a030c4438273232636c2003c0330232106c30e8def0032073c0068e0b1c121d5c6bb81fd02363c4c2208dfb0ed641bc18990cd0e9237dc038800704051d5e10480d1024a37ca0fece09023641bc78984410e921d5a006c1cf0066046420d861d0a3e37bc00c80f31a32060426190fb011200346f88df701fe140208cc41d023241bc3a487771aee07f46fb83131bf63c4c3abc22127bd0f162238f1322ce3802063c0311a3213142618e0d1c1622dc06382e30eae0f1408143138062027406182a1062507f63bb8d77023241bc3a4876b219a107400c877303fa37ec05e80c28eef112c70386a51bf6030c13a878e83fb107400c821f03fa01ca3b9c21b04f607f600381fc823337bc08c81731be608246bb811b9bde03cc789811a823337bc079811e818737bc02e801901e600cc06182a505420a8c14f8e0d1bee37fc6fc817f011645e488981cf1c0e1dcc3108961219a112c3b58d771e2604623b9c41b0c3a24f43b4896086270c4c706862d0419167e0188dda89670064079803121f610f6178820e86af0b8c7de42378eee1f948ac87732246070417b823703fa0ae41ab44359b36274a1f8c4451c110f066be82cc8683027410f8d8f1aed0a7625e80dc852719ac36741bb804e00ac04e81cf01ba136470341b980620832063c031116e19ac953401980320a24018820b0032031c706829d0859031e00c828901e600c406384d909c6139426f8e071c06382c70281b904260bc455e8def275241c49d541b98d32031e14480c3804e00ac04e80dc818318a436740bf93c23e041a04019813a00ac1448019004e037200ccdf70536383426f8e0509c6380c1d984e51c16009c1e08e07052637e41468dfb053237fc06380c3018202fc14480f300621a54127825504d20c8419a8df51be206ec2b289270ee61de400c87e7007a167c6bb85c703710f0614d8e0d013a13646bf4313898a133c2658e071c06381404a8886851f131414e911284f7086c9cf427589c60274152800b1b1d09ce152912c81cf039c094807083f70a5c9a141f78d4238320f0c4b5080503469f584e1267a03446fb862d1c1a1a7c0f08e0683c702740fb41e18016018c04e903d00fe4eb48c8926728ba35e2068c1e101a2381c27082091be602740058d9703c607de1448d8e83c74cf430e8def02e605bc6ff81cf0ae21e446fc41e181a2381c1048df31bde05cc99e861d098a38346cb816f03231c546ff416f85ee3fcc9f940d1841237cc2708def02e64cf430e8063013a034470687151bfe002c17b80dd023a0aac3b58df9022f43344b040d18412) (q (ReplayFast.packedGroup 6 0xdf40e784c1085213941d98e0b080a05dc2e3880522221e3441081a509f2048478f80f1809a4202063c0611c06017c706800b00c602741578cab01ba136470388fd0d4a2282030c05f1c1a09d46fd84e3001608246f98063013a037414482af05560ac46fb8df91bfe08740e080610c3a07fc89187bf0ee237d43528d4900fd018602f8e0d04ea37ec6e98dbe80bf017c30e861f1c06374c6e4405f8d3e381c02f8e03099e40f47008423075e101440390cd00c237dc14d80c70d4237ec6fe8def05ee306c6ff40c78402258410e82191bf237ec6fa829f130d0186078832900be380c267869f1c0e40f47008423075e10144048061041237cc7e08df9052e36bc3b082211bf60a847d7820d018e46ec16440f180be1a1c0058063000618d4078804b038600dc2fe862e81e31a1c02f86350d3e381c81e9267018e37646e040c78d3e381c81e945d1bea017c70184cf1c02108c1d78405100243fc005809d1bf235e40de91910542134c70282c904ae07ea02fcdcf0016018c00180c700be37ec10e82231bee37d402581c3006e0edc1e18f7280bf031c00581e3041237cc031809d2326363c8c88df9054637dc04581c11bfe017c6cb8def02ea112c17b8e070406073c891828e818f002c04e80c71b8a37da063cdc1018e382c1048df302ee134400581e300c602748c98df90f2a15c43cd81cf1096381c22591810a0d031e1048df3013a031c0ba89cf1bfd031e6e0800b03c6018c04e91931b1e37e41518dff018e0bdc6f740c78f2a1e6c3f18797101a000c04e910d06ba37c4190815f0ac615f470284cb14322242008c4c102e6049421380c70022226a063c125084e031a068c4df054a363a063c17303c1030e260841f14c102f60c08dee817702ec2718cd48177027446540b9813a4642041cdef02fe27fa00bc5f50c3100367898def0016073c703809d00d200644438e03086202f405c80bb001a382c8d184d700ca37dc1a08623002e36ac202400d9e2637bc00581cf1c0e02740348019110e380c21880bd0172020c006840900ca188c6fb408388622014404906f0e9a047478a82f1000a2a6200ccd771bde3c4c1108dfb054237dc1518dff043e0a947068621017205ba006c09d039e381c00582211bf609cc706888701ba380c269800d07663812007c7ff275500362188e9a8007346401980031c06031c6f880ff0202003425e84cf099a131c7068e0b1c0a15f41498486801b009c015809d0186382c006800f20c23832007c00d0186382c0078dfb1bde020c6fb81f70032000c70186250235003e0018e03010637dc31280c31c1600340fb8def0032009c015821d01a205cc6f98209095635dc0788e06801b020c6fb80031c0637bc00c8115001a06e47068625001e37fc15182a91bf637e410e86a30f2a381c3cf88091efe272c70290371c01003606d80831bee030c70580031c0637bc07980b9039e08847038dfb001a0a9414f811f1c1a37e43b58625022d06e60418df71bde006407982b1055637fc6fc817f05ee468208ac0831bee030c70580c71be237bc00c80f30afa38140468115037238341588dff02fe461a0dcc115018e37c40618e0b0afa38142b180831bee000c7018def00321894007846d1bfe196c1548df8822b036c0618e0b1bde03cc05c81cf0442381c6fd800d054a0a7c08f8e0d1bf21d9440681b8810706ec6f982091aee045430e8def00ba020c1508dfb044200641538df901160ab46ff817f2226444400189d51c0506ee0418115054e37e40458019054237ec1108def00ba0ab46ff817f2226440c079801f1d8222040908d7705f221aa0dcc0c71be2000c70185630afa223c702411581060a846fd82211bde0ab46ff817f054e37e404584b28107030c70580c71be2040407f8def003203cc0188d1903ee020c70680c1022a084c17890fb02fe367c6ff40838376000c7018def01e600c40418d77085606e430e8409100a41bc10582f1127a10b2041c0310416020c68641bb8186382c013802b013a06ea0fbc027005602740e781bb81ba135c7034123a1463a0208dc00f078237fa08ac0c71be200cc018808b011a37e408a8e048233189410e80d0822b137c337825502aa121a068c7932192102a063c0c7022a3834013802b013a0a940dd80dd022a38346f781790112000c701805d003212f426f84d90ec23814703880901a1031e08a8e0d1bde05e404480031c06017400c8dfb0442046c3b08809018e137c26c8e051c0e03461d98abd0805031e6fd82211bde05e400c808900ba046c3b087e722a643fc0638df701a237f417b8dff05e2046408a8e0d0e2a382c0918df9018e37dc0e08def022a38340bc80190066027468c87110b4616842b185651c0a121c23f86590cca08f4190837b07220e246f9870d0b8e127c70341239bde04547068dfb01a2031c6fb82f71bfe1c54705822102f20064044805d02361d843f380330b46158c2b28e050cde121a08dcdef018e37dc06882f71bfe045470680031c06133438a8e0a81a337ec08c80270056027414e8dfb0442034208cc221022a38340638df71bde05e40018e03003203cc01980db05620aac6ff8df905ee0c8c11b80d1029a131c2b18e050d2e121a08acdc1022a000c70180c71bee18946f7829f1b7637e208ac0031c06031c6fb86251bde03cc013802b013a) (ReplayFast.packedGroup 6 0x10a602a87e8884b0384a2a44238212043402b8e56883f014c1dc84a707ed00660c680f9003110662be906488170aac3378d108813164c34084ff07ca12c2202c2ad04210fee1fd8199033a2bba1fdca4715110fc637b8ee6878b16dc2c690cb23ba243a1e1c58f214d0f06392871b243e14fc1b592ec84371c9410d42fb8dca0bea1dac20d1f5e17e430a42678f6a099a1d2c10707d214da1d1cfc106710e2610381d486bb0f6c29943418b264612189c14125a90c162f98d5085ff10548cf42f9882a386217bc5910bbd0bce3428a5c85831b74721405f89b2017a153cfd31826194c595429d8fc2017c8cc429b814a407c13342998d260e6c33c867f0cc10a5e2ca8532852b1d1c8414293860a0c1c15693d88523118c472865c851f1b5c4fa421b84361c6a146d0b5195509ee1af82df060909d61b2821b216d005e33d801684e716dc85b426d8b6e26e204cc6870d46026438f42598b6e146c518423d8d0e3ac20d1c173034508de2d982218d321c5a10fc3e527e9086e39283a7074a01ac38c42198faa20f4986832682af055c0ae818d0b01084e39588c88413344c38d420389a611fa100c345048e511c8e641ff8cbe448419241fda81e3fe20fdca2f216107de07c818502b1078e02780b283c319dc14284df1315004e83a8012839f11bc30b41c18cfe091c1a28284837b1b6481941bb87f6370c1128f64837323541af81919f820c2a0c1c3ef1e6505fe2898d831c3614cc0838105082e32bc7ef416f8342064c84f411f80663daa08ecbab09e62e9208dd42b1535046604a84dd1e9d045e37e87090749045627f9054820306340af40d19d4e39a40938d8c818f180496c400d80ca0032062c51326cd030e0529212817b3fc417540bb8d06186205cd0db27690276834926e810719fc123867680e711dc3d6406f8dea018636b902a80bf0ac47aa403d81f20562009cff71971003e3758316801b070c6bd400380060034703400380c200f470180670006003c6fb828d00be35dc10d822100b6027426a8013001603741558df9011601bc8898571223e18741d1903f1c0101be009803d1c06019c26a809d001603741588ab71bfd018601e8e0300ce000c0078df7051a017c6bb821b0442027425e80831e2637fc76c8df900c2381c03980b91c1a40fc700803f00de1d0c87186210f2901860308e0b0006003c6fb828d0442017c6bb821b010637fc01e8e0300ce131425f8e0d1c0a02540e440b9813a00f4701806700e638342658e05220a12f4001800f1bee0a34110805f1aee086c0418dff1db236c2039c0611c16000c0078df7051a088402f8d770436020c0c840618006003c6fb828d0442017c6bb821b010637fc01e8e0300ce027426184d10992381c7068e050562441201ec061018a00f2030c00f1bee188c001828d00be35dc10d822113ce175a01ec3fd0006003c6fb828d00be35dc10d82211bde00f430e80611c1a002c2188101099a382c0398dff03923ae4777407384360bdc9f9879b21c641bc3a1893d000a09ea030c003001e37dc146822100c100f6001800f1bee0a34110803d1c1a01862678118807b000c0078df7051a017c6bb821b0442188c21887371c0a1cbc6fc879521c61d6a00cc57502b1003e00782af002738343508002801f019404e800d1c0e44147028013001e380a009c00d1c0e019404e84d50025003e0068e0700ca02740078e0b09ae004e00580dc801f003470380650006017c6bb809d0016037426c8e0d0c3e0a4405e8736801b000c15a8d1c8007000c6fd4007a77a42fc142400380be35dc00580030c3a01840068df701723ebc0688df5007a001c701861f0862383403984df0e86003c7024007854202ec003400d8006002c04e86210c46383470182a523c9000e6fe8003001a034c8ab400d80be35dc0328df7043e00346ff82990105000e005805f1aee000c04e8d19018e004c10f82251bee37d46fe9191054242fc0e190ed097a0bfc0068d7b1c02006470182c105e6224a00cc4e10e3d004e0638e0d0016017c6bb809d002637dc08a919301ba37e400c879521c61d0c1da805f07e235da009c013018e002c04e9191097a106470193090186381c26984d7149e3814705805f1aee023421880bd001a1cd2061c05f1aee10c400580031a32073c08b8df5038635ec70080c3007e20243a68d0e8027002c04e80131bee02e41508faf1bea034408b8e03110e02ec703411780be35dc218803d097a13aa009c0c71c1a002c02f8d77013a0a6c08a919301ba37e400c879521c61d0c0098e03099e0402009c05f1aee004c02f83b51aed045614d800b00be35dc04e80db097a03440808e03110e3722080c4310bad034602f800d1aed031e005805f1aee027413982a51c0e03740e784bd09c6137c2728e031c0a382c8bd808d100e4444866869900c2177401e8df51f5e37dc0c187951bfe37e434a8f4904da0cd4198904c80c3017c6bb821f044a37dc7d78df480bf031c30e805f01a237ea02fc0c70c3a0184701805f1c1a002c031809d0d4a381c26c903d01ba380415782ab08460ebc6fb8df9043a43543ca40c780c2380c0638df70c46017c706800b00c602740688dfb0d4a087470384d9207a037470082ab084637e4637879481a30184701805f1c1a002c1048df300c6027413982a501a20b3470380dd1c0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b023f1c70b0e0a05fa3cfc70104761e7c3e2c6eb15a91e7e3808347068a08ec3e287df15d22b741a686d90dea1e7c81947df8e021baa3e2c6eb15e11d5e28985331c36195c9db45fd8a1a4ac211dc23b0d521d5c1a2829d0bfa1c2c3e2865118b51f1631f864918e51d5e11d8345053a17f431a8c6b0dea1c243ab8c628f2f0f9425947578da61ccc848882b05de085c91081d70796186c63945fd8c6a0d1411d85fd0d5e152c63086f50eae4ae460c4757868a17f411d86af0a961d5c633864716811d5e1a285fd04760a74357854b1332267462b86e70fd22d04327861e8caf0edc99e45fd8c6a0d1411d87050e160d1c2fe8c4f0dea195c35747358a26360c70d85d7076e14ca32bc9951322144c2ac85551b0614cc53e8c4d0c7e0f6c62885d70c764ae46298431182917f62898635068a08ec38587050bfa230c57088bf0dea1abc2ac85551b0614cc51f8adf0c7e0f6c57285d70c764ae4573843115ad17f611d86af0016066c11d86d30bfa0ad41c392550fd517f638583450ab2155432b8e1d033608ec36985fd0f8a1fac3e182ed0d72217232bc51314fe18fc540863b23662a0a2fec34b0a261c2c2998d8304761c143ad925702da025c08283450e0a466c21485d703a609f211dc6d3053a18d41a283470e161c143808657047617f45e68bc5127e2f2c4a1819b0dea1cd45e485131b06041429987970aaa2f1c1ed85d70e761be43f58785070e05b421481d30ead1e5e0cd87df07061fc442a8797276d1f7e4a1893f06961d6c5da901110f61c6c42a87978b32497239ac19b0a96433c4ed925d106216643f989628bfb1b4c37b88830c6a0a7432b85fd0e6a2ffc5fb850d028220ec2b58599252e151420a8c090c8e2c9239ac657053a18d42fe8bff028225741a38bd9120208ec38587050a26360c0828533020e1cd43ef87cf0fd61f8c3cb8bbd05b244c459247e392ba24042378fbf2626301a3efc7d5107a0c9c35f91470a811dae85590b08e6b2574480834b069a1d6c5de45fd8476195c31a83470e161c142fe8bd703361cd444385130a66360c4ac89550dee1b4c31f83db1802175c31d8c03213e10c41a68bba8e6b18d42fe86f70fbe2fd22fec657068e1c040a0887303361cd42fe8bd50a96281a2fec65710e6066c37b85130ed6150c3828513068e252411d870b1b062514299834b0eb60d148cd85d7020a041c8dd8bdb0fc618ec5ee84150bf91f8e4a489451fbe18ec5ee475b820e144c70d8797076e1b2c3ad85d68ed7144c385823b0a66360c0828107068e25244a2876b176e1e5c237864917b51dae32b81410dee1b4c8e94735833616642e2871b06961dac9db8bd48477195c14e8635068e1b4c1a2823b14ca29ac5368a670dee066c0fd423b8cae0d1c14e83450e0208ec5e68bc50e6a15643f187ed10a60e0c9d090b28fc70d1414e823b179a156431a8bcb10ee20ac37491830fc61b845e4846117a108ee32b829d0c6a0d1c36986f704762f645ff819703f508ee32b8635068e1b4c2ac888117ae08ec35280e291030664439c6f70da607ea32bc29d0e162b3c32b85550a962b2c566863f15a2144c31d91b315a5195e1a28ac7068e2acc45c88bb10e6195c3238acb11023982439cac915662b14371834d202221cc43e87cd0fe644549c7488b8d260e6a443cbe50cae2c8a440c7e915a521fe65780370c06248243cc01d27a9209e37b82dc900f066c71445cd90a21fac0ce85cd21511fa638287092376219c2f9932c817717cc05d45cda74217323f2d39507051f8e1a28651178d1efe3298b4e8bbb0c5c09a43cd869a0b641e682ed0f821f0c3e691190fd632348988383024a19042ee4187830e08223d2c1251b091e7e15f8ac08f3730148588ad4853b002c2d7829c8bc71924814429d8e161c042ef85e31dc60a742a247798036009c03187788f2f24843c98cae8f2b4cf475c4793876e386a14ec4d505391e468dd92d08f1f0504981907a8eef1ddc3c54773819a32bc3b94779822204da3bbd10324111dce872894e8ee3059c3bf877b212220ec509459b830e3eaa02fc71b0b36017c46e476ba2fe0504413882f223221ec49683268ed337ac8bf4761a4ae059a316c62d08b91d7e37b8fea8eab42443aa475ba16a0c2a3abc097056a09f23aad07b17bd1b961a693c28a5b0f3c2a4852c8d6f1adc79d86a11ead1ade352869f1e7918d61a286350d6d19ae6038ad103362f6a31ac51b0e161c1438085b7287a1c6c31a83770b02137c33586e50a8d1ade1a283470e161c042db86b7214d1cde9bc81668e6b06740cb8ae28e63066c86346e58c4e1a7235bc71b03160822351c31f052519966c1865b9c3a175a1fdc3fb19322c040cb8aa68c6b146c2db90a70e361b3c0c58d668c5b4d7c2d291b08c4b146c2db943d0992151c44f869323b9187e5e78c6518e6480463e45fd85a2428432494388bbb4f0c19292090ed21e522ebc105020e00da212c17108490a662fd829883730b8c0dc401181de00422e3c12511ed11ce23993c08b470d149fb45a18b16453a2cfc4c71ce9072e26081ca8ae318b449844eb8b2a4c42267c5fb1f1d132e06f93c8846f1c8c11b44c98b1a243a259c67b0ea912ae28993fa893f0dcc9bb44878db22d22236c6d31ae110f636b86b6886b0dac970443185c24942216c6d30db23012215c4471ab9) (ReplayFast.packedGroup 6 0xc6c50f8db91c3a240408789fb00520da49c6864713e5043e2a69201134e1da450640d181a2282c4808e1d0ef2227445192011161035636f85912309034e1b4830a80cf16346ee4029821e00a4032cfd3063d018e2b1847e8053043c47783110c6e019c0148917120e18ec48640298052006c03381ef01a6019403182cd0049019e31b810f11de0c4403389170c822432033c8ef00ca194c478830b0696019c46d810f11de0c448d6806500c6436c0128a35056a4762033c01b005207a49c4868300ca23bc32988f10616043c188843f0dba46b406a80670d9e184c28583e513c6151428d85e10b32283438a8671205e28d231bc8ef00ce01942a28e1f1d721b3431b8715061523c63668e1e887f043c4778311139a10fc47889050c8e271a482c43f1452193c4e148ef9fa623ba47ec7230e3123de3a584ca91df0c5c087c0d1021e23bc70e88a291df38743bc410f821e034444e85250ef1043e377806700ca043c2a18a1f21b228344c688e58dea4ae2087cee3240216bc48040d18242018c013801b1c3a043c06848db91de3f4c32989ba91af19fc1238d3d067a1b1c365870d0e221b4213ac34306ca4a4413a48d3a6e2086a465c6cb0d9a18cc9739308918f0f94a2748c3887a0bb435c86bf206122fe36f91fb0a5e10a245dc5f90386185245ccb910a962e3a449c0492091223e00181611d0521ee0488da08bc7178c80090290c9a2d9a432c0a5000510660258419209115e62bc84dd254912c6338888e86b70d6c88e4419883246fc09788b88833219443d915103864cfc44981c310f63d4c7e09151267e32ac38c86fd009608340f487010506219437f871f03de4e9c066890500c6234c20c80631142112c25848b9838621ec8a8933f10ca224a20cca8d0d9e17dc2378419020512c62588276916f0d1419c48a18a863ae4366889a913f146429c44f587a613d244dd2d926ad1dd6044877491274d947b948919d723dca2ebc5d70a6d223e69d8282911b1c8c9bf45218a461482443d1b30a3a45b2290c521006d21ee43281c3009607bc2f98f72822b1a1408a487787ce07ba432d1bf0016012c48281c300c621948a88e4110ee4f82432c04b0386018c005887b0892221c43283ff0c52241495348878386417c0f7487b8892070c031887a91032c5c15e8b5690f7404c2a148778c1e4cb2439c3b907ca4e9c2404865809646d2429c0fd210520c62f481890bbd1fb62f886891349017e391805e8fd3420c46f8618895f12bc2f347e58106137c36847e380a207ba3efc67f0c06091433941718fbe3b0c0b88ebe8fbf05e40b98eea8f8b0d1412391e88f531b64766433383160cca3cfc0d90a0d1e6e30086030bad1e5636f8d648b730d0c19c432f8f2a41720a8c1510b720cba3bfc91100051dc638c806b0e351d6e83892088eab0b3c7e74635966a2cf42a58b328b3f167c8ca93aa8c3f1b64432816c8bfb28bc69f45cf8f52044c333853487e31b2c318438589be2602193d3670d923542037c1d70e79018611d87df00de0184584829d8c8a2b02037c29d04761f7c0378345064e1aa463b4327847618d43ef832700de0d140cd838507e238ac5bc43858b9e0504193819b04761f7c1a28b4b1c5601bc19383450b9e050411d87df16960e14292819b053a018436182ed05de307416881d703ba187c2fe88310fe61e141c1838702da0d2c15a8097032209f22fec50d0e1214ac1e5861a8b9f01bc1c28327033608ec31a87df068a1c040b3877f0ef61e0c848883b0fe20e0c1a585fd07e341ec6384385847618d43ef806f00c20d141a38705070a0fc463886f50b9e0c7c850851305a20b4c1498c1c8b9f18d41a287df047631c437a89ab134e144c193806f0db21c2c3828d830a66173c1698c1d0eb61ab61a5885c8b9f18d41a287df047631c437a90a100dd0fc6354806e870b0c9c0cd823b0c6a1f7c03783450e02334c63481410fca0d2c38d85990ee10c9e11d829d068e1c0419386eb19350c9e1938635068e1c0411d86eb19290c9e1a3823b0fbe018465083270c72327a193c70b068e08ec03083270fbe3244650863f0c86321a193c7010dd60d1c11d825720a601bc57881410fd24e4c1a58701255e3ce43aa883e84331b547d2406f8fbe0a7431a823b068a0d1c10c8bd315aa30140a08bdf1816066c19388510b9e13dc2798beb17e61e8c0378bfc864f2f4c56a8bdf1816066c3be879a84330d1c14e85990e0208ec31a8c0518161c6c1a58ad517be066c763834517a62b540a087d5064e1ab47d2406184760a7431a8345068e1c043cf87df0f8a302c5ef8c0517a6066c0a080610b321c6c1a5821907e20e1435693910fd508661a3932480c308ec3ef83450f8a2f4c3cf8635180a05041a38bdf053a302c0cd806104323b1a0fdc18d02b501865e98c0502821bd45ef8c0b033625bc4b5870106960d345e18fab02b601845fe87e3036e34dc0fd47e98fae1f6c4158783108645fc0b385c51e711f161a3823b0fbe095c3e290530f3e18d464a814105aa1bdc4dd89bf0db21c044419119064e0d2c38d937f1f5616f406e47c5853a08ec31a87df0f3e0d143548c7718e2066c3e287eb070e0afc5a547c58dea48e23cfc6350f3e08ec3ef8afc8f3f1c041a2823b0f3e1f1437a87ed0dd62ba446d88d70fd22c1ca1882dc8fdb08ec3ef8af70caa)) (q (ReplayFast.packedGroup 6 0x8ea351c653156508ee94c80d394261b74373823b1592144c1f3863f1656421438390670d9617cc55e86a301a632ac25b4ac995c608ec509800b16ba0fac1ee83e512c62b245a44b65855e0c2a564c67b15912d76571823b142612cc5a4cb490fc246641bb92f10d392d265718a7d0ca622f45a44b0f8ca62c3a59ac653158d2b8e11d8a4d94261b7400585f3082a4a9c50e820707fe499c7b984548d67147c9b4423b84762b9a069c0d30d4508ee50986dd001617cc953823b0a2610c435983e115c51ace2f992670c26501c52643bb87da513a11dcb350ca2194c5ad823b16be194444c83cb0a963f64359921c8477284c00587e1112e16bc1b8823b0a82017c38383ba84771b74340834104760d2259aca130be61b4c25992670c26513c37e87070d06274c85e8481036a19443298b6516b62d745ac889916221434231810f0b3222b438d9301166906d62db81b496df075c5954b618d062312564cac921b52d460a18a1c969319045b7400d86164a9c0064b4189f6179259ac65115c92cbe3208b2895ef00d457b4b2b8c2e186c364940a94fb194c3208a7d16f91e46341879094b7190452d4b0f8c822d52580c963060d2bde0198023217a1a0c56b4aef841a0a8413f4ac78c822b1c5be4aed81b61412573c65120b5293636e800b0c261c1c5264ae58ca62d32571c5f307e6299a2d5c5ab0bc92b865c68be10ace2b2a56fc6dd0bea4a9a56bc00b07fe11bc3094ac98dba002c2fa84b3254e1e4436783eb254645542f084df0ce52a961f38abc948b29140cb819b154917460cd85d0958f2ca49008b6e958b258c4904abd9152002c30986c90bf2175a55bc6cb25ca185209bc07f026d2ad62fb832e81b303640d94aa7a11e47ea54dc3790b6a1c6a54cc41908a92a3684792a687470b7c1d14a898b161c321d1c3a3061529f62a58b6e94b332743238b52936f2dec3238cf88237046c323863b136e2962536c6c90b0129ae9fc803694cf1b7c28c89a494cb0ddc06e4a61809e0a1a527c061050925569fc895487bf165429d85350a660f7c32d453b8b2a145c28c865b07de14ea3f1c27f0fc60a0a526c4290a71284e3248a12948f151475c89c10e2a18ba51fc0f902b928ee45684e5096d284e37393e10dce178c5098a35882a16bc2a24633840e18ca517c69b145d086e1b4821a945f1a6406e4a13945e284a518cd6f23bd22de11588b6945f194c3738e631702178c900846116d928a62ac86ae943f15642364a0b9416336a50cc4152819284e3298b7a941b194c5b64a0ba4023032503c51d137527fe07c810a93f713cc2b349f986c626424fac961124102fe16f818d017e0c2a4f9c365068622b425b941b11a927c644c92b9171927be11892f884370c3410d49e9a5e61c624f3c67d0f291d5e28989ba82ff1b7c0bf87568c5b1644391862c93c74a0c38c446d83361b4c23689f10fe61a941c349dd8e021c624edc6930e3d1dc62de80dc87271c941c9877093b327644ed848d0916393a4edcfe1092239424ecce531fce123c7f149d586d2517c4c349d38b7a08820afd34b1f56057a4e7c5b501b9273673b8f0a9397466c1fb488d86ee22324e3c2cd04fd22fe2db85968037006c45f489f8036227a43dc01b10f5228600d88a08a43006c2904275803609d244dc01b1135175e00d85d6910f006c443479b80361e6a39ac01b0e6921fe00d887e8853006c214477180361dc23b9c01b0ee51e4600d87908437006c10d417f803605fa0e7c01b039d046600d81189387006c7df49bb80364c524d6c01b2895269e00d9448934b006c99b446f803611ba4cec01b1fe9266600d8ffe932b006c9df499180364a824c6c01b2705261e00d937080d7006c0354977803639b24b5c01b26a90d8e00d836292cb006c98b4963803632ba4b0c01b251d257600d929492b3006c9324955803646e21ffc01b07fd254600d9192929f006c7a7494d80363b624a4c01b1e5123d600d88f48eb3006c3ac41c98036072206ec01b01b9251600d9016806f006c01b4519803614624a1c01b202524fe09d85fc927b164c02fc01b00bd24e60ef87a89263189c2a3492d8d0a41da493cfd90d66492248bc5b71159093629e824c922709549f882a90e3124462fd936c921f19f4a0b490d9fa6178a469c01b11a5241ea0684cf20860a62482d2a50af231ea480c5fb0d2619e202fc5af00be466246bc34511ad23e636587150ce523c61239247010523be05a8fad00a2005a470c8e1066a4eca470c67d08ee1c5433a408194621b242c7847700e602042c248db8b16236a46ec6cf095b006c25648db803616a4694805f1145233e2c588dc913309b444c48b1857a2c42452c693272d228e2d48eae913b163c8d548998dea3f4c659865316b920a62d98c7a8ef30dcc34b87188ed31a4c38b46258b1a189231bc67f0e1910fe38d871706961a1c19286bd0cbd0a5e2fd869312ca19ca087c6f5205903461ef82968053081c318401b9fa6006a013c3690751006e068891701a2387400d88e111f24adc44c401b8036009c0888029119e23e4480920111c1034650f8a0b021e0344014830d1202387421f896b12a224e44aa854b202221d441490ce887f46b43298a0d232e0344014810f061a194c361898c821f043c505889d1162387445188a51179043e087865312d5043e505812101a2) (q (ReplayFast.packedGroup 6 0x1c62572c09315b7023c8804ad98b164612567c6bb0a552b36049808f050901c60758070956b0d149ac8ab50cb514ee16d943f0a764d9a564c34515692b1e1f68066956b0b94121833f0f1200f254dc515184e3f92182c1d7060929de2f9892093773f144dd4a5b850a469414349c595d62e7c4e28c88949b432c51281b4946b116c0da47718b7e1dc24fcc02b13f1153e2c5854e86df17cc55a40bf86de02fa4eac36513a9073626181cc8d1f03bc34740298bfe00a2478c34511e1287e37982a688e7163c2394a1d8e462a6a275c51709d5283636c926086271bdc18949d38de643720f0c1e10ce526b604789ac893f0d2c9f743b581ae127a150c2a10769119e379846683fb146c0fe40ed81da36220e6c1770399269e33f94428d831b64360468f89821a3a4c8c67b254525268a289a692874a444c84927804602bc02b91c2877b1b3c1de852f26f916ae20b85aa91e70dd41b9894891730dd47d4871a830f061c84448959d6216f44c3487d86ca27a2351c653166d082e0698b3682874bc444a401b8416293410586a30036082c3738e6322d20a9c379814301a61b4c3298b1f14f24c2c7848b0d07962bbc59146358c82194c55f446d8c822c12105c46d0036034c37386410ca618d410593e08c6b11b4230801a8bd34ae459b446d88da194c32080d3170e4bdc59c446d81a61b9c236810d063621f41698d35214111b631a85f308da050c369865310fa22e437c87330fe61f2c415921b03ae3b2c93393cd0dfa1c1c1e586af0bd2064c10b8b131e162d3a45cc6f50de6236c5bb487d8c6a194c06986d316662cec3798de711711abe395913a8c6b034c329864917064bdc59b446d88da18d4526446d88da194c320801b01a618d41058b810c6b006c230846c89ff118c232446d88da18d4236865305f32c942a58b20843b21f42a5855914ed082e1f38b39170e1bcc10e414384160d5417c8a4d05f2082c0a1801b01a6190427f83e7018a395c35786f50de633ca357c6d3043a222456d8c3f185a2e646238c3910321aba27fc6410c92034c27f8d0485f3082c00d87a305f2082a357c463092d082e00d820b00360c6435748b9924e1ea2357c6530c82050c00d846d054e1abc40d88b911e62b342a58ace91e71bcc369888910322c942a58bed092e3c242318bf48d5f11b431ac2a70de6194c0698f1d163111b6320801b08da18d43798cd11e12338231ac0d30ca64ae4599446d8ca6190400d80d30d5e152c31a92b908d918d63798ce91e1233fa236c6e70c690c6627e8a351129087636986f905a61f2c5b782ea8287006c10e84fd0286002c5ae421d8036034c10e8a79166a144c3d1854305971044282421d8286006c373821d27c21c943d189d30a09087637386530c92398c4798a0c8287050c1aa814300361e8c37381430036034c576846d23761a0c9ce8aa5041e2c3c18c81b705960b347968d451e6e087452d864116fa287c55f446d81a611b432086491a0a303427fd2f7188511b60a182f980360be426b85048287006c0a1820b89fe082c8b48b348417192456486e701a61b4c56c873321221b0c73141438036034c10584fd08da46ec34188950dba17cc0a1862f119628744a180c088db006c3738a3527c1082e069801b15da11b48dd86830416194c56385f316a111b637380d31cc611b4329864915924ae431a48958fc222548cc4ad9987a30cc9008bbe88db034c3248ac924921b8c61e8c1f08da2b62564c6f3054e33749008cfa94f310548dd85f3257e05121f8c6cd12fe0fc21aec53506ba196a52cc6e30dc2310a4fcc3450066007c4c8895d047e053c06e48cb8d8e232a4fac0dd0b7e15024f8c6e3178121f653c85531861193e28691888c77296431d864f16a9206e9138bfa8b5714742a1454f835616aa17fc59905fd12c69668942879b0d0c4fc42dd8de61be200dcae713e22b242f993cd0a9e002c341861311520b7400d845c85bb27c456486e701a612c418b86510a9e17cc005868311524f340eb861313ea0b7494c8ae50036486c72c87cb10fa04dc1e6881a93eb17cc73f89f48963002c2a789f115921a0c2f988a91cfe27d42584ae18dbe1a6e2c888c48963034c2a789f1159217cc5c6868323764f34454800b1cfe14641a387252802121439283470016274c2a084b10b7e1a6c06e42dd91322ee416e8c1695970c6c13a49f193e20d542a749f18ca22d244f886510a9e24345c688990da61be43e5888910322b840eb921b054e4a5c5f08acb092e0f142318be495c324345c688990da6499c1e58b91252e4a7c5704b9191324ae25a4c65116912e3e3428794971b17cc1dd44b18c6242fc90684b08eaf1b7c3ab4a7f9bd22cc22a7c54f0ca2194c5ad481b98b6305c40d8a7e96f71b7434083409657261478b492783ae499c1e582168a9f2b24493854f2532226436987331056424459781d724ce0f2c8f049278ca2226456480d3124e3c745dc492791322cac0eb89270796499a5b2c10d00052d764c387e09693034c96f4b2f91321ea2595c8990da61be43e59229051d2bbe231920e95c703740a9935e95931b9c2f14abda74e01ec559c69508fd2a667e08aee84f32a6450e41158d061b741f2834104f20452522c1d7090d08ee23792d881a7034c11d8a4c85970b2c3238a44949b194c5974a1393d22d9438c423b949a) (ReplayFast.packedGroup 6 0x480a040c477010623c436480808c7700cc0ac41fd89d207f400d86e7199217ec34992b3121911ee3298b7288db116c115867683fb006c23d86a3117a034c0fe864909d21b4c236806100ce19fc483863b0ca62d1a31dc6f7176d11b60fe864909d211b431d898f0c82243450c8bac8c7711b432484e90336190431d890c931f0294934490791c219442fd8693256630a2236c4e90c9211b432885fb0d264acc57a48bd8c9213a4a1d85fb0d2619449598be88d470d5423dc01b08f613a43248641121a18ec50c8a0a8c77286467c447b89d21924069847b0d460b4c00590a10dee1f848cc8c3318f20dd4618447b986650ea0fec01b117a11ec14b84e9131e019c0fe89070c7507f633f806700c2144c2c68de51cae07f49fc810517aa25da4c7c4e90c920a5c5ed847b01a6307c92b92b9138a1bd409d93af192522f627482970c922f6c54388bd1452325a45ec35508f7006c4d684e9052e19246478bdb136622f44c78a6d134e19fc4d1847b00461b2c65287e526a62b8a536c29709d2192492b89c501a604ec60f935f25721bd464949ad852e13a432489ad18a1169e39185a6935b1aa45ed45b383c6296a2d3ca1d18621c5c38c85b314c914ae1e9852a88f707044d38d3d1aae268c4d6801f031605649ff87e50b4e11ec5364a3b9aae42b44d149e386e20b7c1c589e31b4e006637f801893c71b7c1b882df0a260e2c37f870b13c50dee452837a91f30dcc38e48e181a62ef2228c2770bce1142359c58d1535153e01986b2871317fc1c444798c0211e228bc72b0a9d11d6300847481a3145c0684759868e234a27ac6d709e9140636f850086630cc447c408191c2020214bc4e9052d1c0e7b3830a86a71c945a842978e4a1b9c069801b27c230e434985fb277a1c6414b86730e064f6a05fca3b115a12dc1b483470e4a50bc1a988d505be485405f821b047e19b44c6875925e60a1c38180c1061532b62d1871a994f0aec14d4c338d2646625e2c69311f9019e12389a718c62f1400f802300ce32943658c331a79329604187e508fd1a6e36f869a993b4ab4153469b8cfe1a6a4bad45112e90f361e68a9895bf511400b8adf113d326628985d687470dc41d149c18e4a27a2184d0b9061227049b18542991b144c1f09368913f0fcc1f0889e991347ec3f4427b861a09ea1c4c2e1071107460f98f8104a607441854c8786d227a263dc4b7143a30c24f9c9f3242910d634186dd20ed094621a825098e70b641954c6f87520b144f44c6d835a06824c0c6831d95228e11b86931116228c4c0426784ce1f1a635c683050d319e1a382c08eb31c941b283a920e650743ac41e1868a091c0f0473988ee01cc12280370a42426c39c4c658e160a1a631c9a700a607021e6cfc1040a271a124c249079931867e092ce98b71cac5444c17a50e0e3c19c44e9a1b6006a229c4e908a62432487c24503c1220660b8880920b17ec487890498af317c2318c7098a71e6422b49058bf60a5c36749018126023c06691408af3241403d4297852e15e44804c4f8d264e9a626d44518610ace1bb82b2988f2bb41664c439542118c54b49d1944a274433a49318d9224c438f4c3fa02a150261ecac116d2029458b4c17857e305a61cc4cf170130ce3c4815893b7322c6518463192900664f080190e35052e833814a82470a5c4ed8693024530c634b869501b930b616c9424984f19345b4491383a6244a1b5c72506d64dfa60dc38f13d1305e15d8ba0982b08ac22d807a97f7152c3708bfa88272d2c3268c7c881f103c2094ac78be2050414840b1958e02c2609c67b1176083a605ccfd160e066c64f4c09889e301e26985049807261c1d44bff8966006a5fdc2bf22712fde66c83d3198d0dee391869328461da447e824106f52fd634489d297db0ad48f34be58daa47f25f0c46307a12f7655e83b900f52ace559867697b3147c84a4bd7974e33040528afa97ab0914a20437b8b6a0dea5e8c6f70de632025e7d02703e61c625e6c8110e2d2f2e33986750c0211fa5e4c15b0316063438d447988f22f1e34a8670978b269c02781c085970b2c22c4bc18efe3a1a5dec64118852dde5bb8bbd033a2c0a2fecca3161617f46814bbf867e2e6401e4bbd95162ddc5784bbb81ae093c5cc4bb9997e329c2318cb2976f1cec37c87eb0fba48125dac0a5129518c62fd8ed30cc218c25ccc33903160cfa5b7cb6f149112e68e284b8960b33945828c68970f32b465a8cba935724dc11889aa966b402459a4b838b1647ba5bbc199032e326a5b7caa903362a2a599c65116652d5699e880e96a31a549834b4f8dea1bdc6384b498dea1bdc63647ad83023c6a23ac4750f59104e20985fb1e1d232e282844e828f051c2a14417882e232a59dcb0d17152cde1b19346940f3f1450380368ab728944e887bc8aaf17ec49043f980660fe22aac55714be155452b45578ab6155c5bf4b35994e13cc65b4b338c962aba592c5950971049e7cf81271d9112b63398675012a12b2590c05707f109767ae8e3704ba3e12085c0330046042a58fc0d7036112c636484b096330fb42844b138d021e52586cb6908c62de2582c231174d2bbe152869c958b4cfc183489f88de2b12058cef305b60fb42ca868126b6470c028889f287e02c254dc51515360ee42c349c39d5a270c4d24aeb8796483a156c2ad055e)))) (q (q (ReplayFast.packedGroup 6 0x28ce28489ad93da0fb41f1890c91af482477e48cf885e23361d984c71c8a132a155c2ab1f0915f6246904482531a7c7d14127a1d226b2076c0ed024e36f2076d1db00923a3a035c4c509863e8c0358fa081d307dc2b1857d119a3e6a02dc12900b605d407680e890b712fc7cd46a39f36158c25f86a311991fbe0b08efc88171a947c6425b90e225ec12b825b1eba102c7c247af8b8a3e820d2c8bb257903a63c380e90b920afc0d2438187021fbc35347ad83ae13a22e6c1bb0b9a0092181c5f117e90836626869c835308346508c6118fe2c2418181a91a02066c60892570ec2427409d8097168e31247c192b9056a1bcc3e28d0a8d67066c3f98785070e2fb484e41a998220c0c3d786830dba06a467186d718c231fc1a2834115b2333467a86f51186220c95c8d0b107631245b992ac83530d543598ccd041a340458481a919ea1bd460886d9060632846308c7f0df221743c2834b0f5a04ec69f47ad81a216541a289e10f5a2572359c20d19422c24680819b035233d437a8c110db213cc8528599276d06a66088303041a32845848c6118fe28cc2c6885b1cae06a468092571a7e04ec46b86b290b70834650830318c231fc60886d9068a2c24342808101aa342c68086f310ba0d2c28a858d01a24fe44a443039762304442d83030f51230e16e8c1f0f51216e1068ca116121bd435c8cf505da1f0c3f5885b0326066c4678d0090b708347858ca08c172834934437f86961c6c38c85990d0e42941bf86a685bb1b5c461420d841a182c608420d90b6083463f82dd0de6342c3928cac90b708341b28c7e841b304442d820d18921bdc39990910d8529b62ef882685bb2c245d8820d18920b7466680a518222e24133c2bb24de076413342dd85ba2b3c6838a6d13d92b3e16e859517621b7c1068c490d021c9460888c90db2318c63f485b8db2304216ecc1105ba342c379860a85bb0b7468386dd16122ec433d85f510b6333447780a51912000a42dc85b0c17083495c8c4885bb083462482d319c61b5c990860b05d633343e582dd1a161be442dc6f504b233d216ec6d705b9182e2448ce31ff60bac42d87c90c1620bc5674c638dee1ccc848926f171108361068c7f18c31aa460847af9a0e19345c4465f83b24aa2181c1d91711098636c86f313a608f635e90a0841b235411e8243047e0b7c1af8261041a0c0a130c2df06be0d0c630830a847b23e468588d504560d7c5d88b8918220aec0ec82610f661ebc848884f24f21af411e865e97832da45f981d91749040e36486cb02052e7e5ef902515a92e0e5238c0e8eff1dfc5e04b5380424f5a58ac46f289d097e7bd8fd104be395247cd4050dda23e436e93e093bb4f9c20b93e5249e2e5a47cd42f13e5105e5c293e5175d00be0178417140d07866af907a80e71a0c2fa8247002e07840398c62911b0d941a18cad0d061c6485b8aef20820ea22e6ccb515dd14a62a685290b9918b60cd8f6c8bbf075c86d45a9857607649b08ff126691686938837113b9132658a8b5305762e7a211c237143a223406e41a98b221c8c2d485151cae3794467862d0bbe2e0c26485a10772108c0d480dd23da30c447c4cdd8d9a151a65cc1e703ca00da381c6cb0e05087665c821d186a15346204cd58e021bf4167916112a20a12668c05900a6296a664c72506ca32b22f7cd3d0d96020a148c5ef20360a4442088170d3e4ba265dc3e7002d085e1e982168f131b7404085f5048e3a2c23a89611a7a1e2480a86ce83b7076c59e4c978e56294a52bd2232041294e36e8c968aa7294c2ac855316d5294e529854b14ad32e610e8a7a8a7b14f48334cb7996e4c644664b6383ae209a3dec6ef16ce006c5b185e30d261ef25b1c6ef16ce2d8c069801b002613a48a887bd09663cb46b586231e7d1ef67a28cb909661ef41dc90db274e071402c85f50016350c4ce8f4899731a8479b4cb7897e122c88549679d32179a3d2cd9312ce1e946c3424184820a1265ac0db05990fe600f83f8995f2eec0ac924a8a33146429b4c978d024072649c6a51fdd2f8ea168a62947313948d744cd9f3213347d049ab935628e258ac2bf057a2c5215cc2b905350e2612183888fdb34046758be30fda340a3b9c3eb07ba1dcc1ff488f911e39e2647c683002e296a628cfc1267e0ce2543c6dd0d9217dc149c96305251dce5438773041930e634185f903ca1862614d0671451081e0a28207082a1b748eb88a097d32fa45314c1f8796075c00b4be9952e043405b886514912f563a383fe977b17c44e94bb78a2a1b7c9219276975b07c4791923e973331549b08ca296e704ec5a3c34524e526ce9f089b30bc52bd62cc8312897312e4284477f80061dfc12f8e9495c705046024a9b82824e4a543c2e3060d13ae08f84ea94db181c1f1801287ef292c1fb8536948f18e46084a3b8c020cba514c1d3288117f65a791c90bf9282e16f83711aad0c2625b83690611206e3738a032366206a141c093011e0a0a4e2c51d006d26ce20a8a4723651eb636693f886bb14641ae45bb8b761eb475d45bb82f205f476a42218b7608824d6c42911e700d47b44675a8324ef426741c18cfa0d1412381c1015e11d4047896112862e644798c3108e219d24d3c22b2831268e168898f83ae28ea318c6930c61241e2fd88bd8d26506420a941087330e6449e46a38fea) (ReplayFast.packedGroup 6 0x1874397825c81d301d46de80fd0002112c024800509a602540048d530a0a1bbc75c944f13664f8488384b1137501d671b807501f23bf407e841d01da132c3a190f30abd01d6000800509a603f40899083083a38dc07684cb0e8a1d447ae8505091221c44bd825704ba3e348bb8950800b3e6c0048f9701fa10747cf8005009e012402a8e371b7a3d7443086091c8d00167648f9b00ea03b407e841d0002112c7cc93ab100a41bc9048efd00123e5c08989ff02563cb40b9911d000a03a4244848f04ee38da074c0fd083a4eac402883710021fe40048f97076203b42cf83d70ac6192401e8561031a1eba03acec900123e5c07e841d022603b46de803f00b61d0c87992090299016e6de80ed00ea132c9938861227a38da004c0010012127460340099f3603f400084471f3211346de841d01da335c4668e3680033b247cf800901fa3e7400085c918a63cb2004cf9d00023e7c2e48f2d09da016a000cf9d00123b2400084bf1f360254035840a800300240748f9700ae044c02d8f99000205e40a64071891a38da02dc1771f4206240748f9700ae3e7407e80ed076e11242708dbd001603ac06e82891cd63bf407c80c918ea092401b40019f3e3e7407e841d01da000400a874300b601c46de405b8f3200260748f971f3e3e7407e841d01da3cb4077800908923e6476484c1002205cc14480150f0e377c352837d02c500563ff90f30806005488e40099f3a3cb40bb8fa101d23e5c02b8f9f01fa10746de80091c6e04e408d400981de03b404790c103c612242538f9b011a12fc27c8821103e447c40680e700ee4f740048f5d08d244f4137822f1f1a072402d8f9482ef3e742618f9f0b8616640748f9701fa05dc7968ec907ea07340be8dbc839b107407681cc87eb060407690f3108e48242ce8efd0ac607da0e6c0eb0b861d0c41980770ca615820bbcf9d09863e7c2e1859901d23e5c02b80fd083a044c07680ef02ee3b2402e81cd114e27fc2a28efd08920fd490441cd8326166409c817d8892151208dc11301da27fc3f78a4281d33e7c7ce80fd083a03a47d0811b02fa3cb20c2c4370e9a2094219910a82fb130c2e181cd01de212c411843309f1046e7ce80e91f42130c7cf85c301da3b2408d81811dfa07dc0c285630362167409588491b7a447c21b411b81d23e847cf8f9d1d92130c2e183cb01fa107408980ed02fa48240e5876d20de3e6441c87e70e9215842ce84370ac615946de8f9b025641f498584b3023503a62358f2d0f3211ac7968ec91f3a03b46de84370e8643cc3fa80e911ad11ae7648f9d1f3e172407780fd083a10cc2358efd01f2063419686a302b111ae7ce80fd1f3e172420e811301da48240e5876d1f3220e420a8a7d0ac1072e3ad81ca886712242488ace87eb36f4076910320de444c3a48289099601dc71b83d5a64e44dc43042b7856e058e1668f8c81fb044c07e8f9f1406044c07e8f9f1aaa428495c82d1060e308a07ec1630dce3e7c07e8f9701da4144394904f1f3a10cc4498dbd086e1d2441b85610b923cb40c481b282c71b9c82886fd0dfe1c04394816304ab224c6de41639f423e7c07e8f9701da354c01f843b02c63cb412a85c31f3a12e43cf804f0f5509560768f9f1f4203f47cb803f0876058c796856110663b244dc90f31359058e2e28ef501cd05366928efc81fb03f40a68f99022603b47cf8ad91b7a10bc1ea825520de0fd47ce84c102c620243a683ad899623b471b416381fa05347cc8057022603b49d584031f360eb42528977164217e40b1841b8abe3bf21fac0ed0952127471b88cf1f350f560a68f99022603b49be83b91f36233c2f38e3681fb053407e854284ab1d24076842f13ae132c7ce84a91c6d053602b81131aa647ac1db83f509120f5477e88df006203cc07d8ec9029a17cc7e2414d82f20edc0768a2508364cf46b5855b1f36036c25e8fa1241215943b290e1101a0534235832104aa08ba1eac11300ae47ac1db83f50d02024407c846f0fd1058e07c87e8822703b429283d51f3a3e7c2458ec916122dcc6de80eb02262a3c09c8be715e6064c2ae8833106e43cc3a4920909964f746a0816282272a947cc8a93076e14c429783d51f3a2dcc6de80eb1f3e122c7648b0901da354c2e485c31e5a3e840c4933d02263bf4904906f0e92132c9ee8e371eba023c29e86650361044e02b809101f225640894a9396e636f41ea8f9d1f3e122c7648b090a4a03b47cb8e57086e1d0c8798b890b922a4a5c4c0ed279610da5b9c48b11252c2621984411f2e36f456cc05720912a9628990ba95273cb44d6d20903ee3bf22afd2091d91122e20e8f9f07aa3e7429280ed0016122c3d186ef03c638dc549840d0cb6157c41b8749099636f4224812b1cae0e2c79687070b922a944d6455f81da354c2ae855f0b8607f429e8fa095271bbc289844f07ce28ce8d993e0935b09dc82189d9198e1924662448b87aa1e8c24583e7135a4aec37793e0935b0f543d180f109173e7c7ce80ed1f2e395c22790431f36122c54985c90b863cb47d0818903611ff631c8641155d10ae303890c87ab26b4284842b14663e6c20e8f9707621494076838b050238dc021848f07aa1fdc3fe87ff0e9a4eac2658f99089636f2519c9ad180d10ae4d68c07146611346de89ad08563e647cf8f9b01da233c567c1e31c6d)) (q (ReplayFast.packedGroup 6 0x432c3678579003501c620c806907ca0f7401f8cb907fe071c22481451fa601c44c890cb070901c6035830b0e2a1512035c2cf00360c5c0d488810002188c7e54069a37e00fc20c814500961b74259806b08de2c5403487910c261bf4384814303d2071c0388aef0d3a141406b844f00ea4a14158853d0616082203ac9d511a6469c1d4407189c61364227406b80961064016809322b6018434188b515b63dcc0f686cb060e23fc0514069896600fc20c814500961b742378b150f22184c37e81430e2e07a42de853d119500fe01f805d88921d3a02dc02b0062228201fc419007e12cc8df802b0a3e05140eb8fd325e209b43a385410e9e000483e877108960a2400d81a90c42016c15889f90c8a2cb44138b4a80b704840798fed1dae3fbc04684bf1d5604ac07c8f4502e23c9a021c64516d100fe28f803300561064025803f0822010c4b185410616063c5324043807e10448d3851f00563f4c2a085bf062e1d1c3928347131a300a01fc031112100f6065818d020600da00ac335268d004657d8653157500060008e8e80130ee4786904280033b240048f9701da005407c8efd007a00046de803f0e96016a000c01100021d9c09593808023005407d8033003e00ac01880111f32354c225903b140e17cc486403d80123e5c21c8f9e802b00247cb8f9f002a107421d8254802b0024000803d1dfa010c00a8dbd0092378408840159e5a00247cb8f9f000217040768069002a04e43a4878d084a43e471b4043807a3bf47cf80010b8203b4904876d20de20e43a4855d0a4a010c3cc8dbc808703b41d6403d80ba00247cb803d1f42060402181f71cae04340958dbd00d63e7426180fc80d7032400481f71cae04340958dbd0642158c0088f9909aa21ec088828900021704076804f00aa38dc7ae80870996037c3a1875d224a134475a82ab1f45010e01e8f9f00223e640048f97000217040768f2d0342010c6de8139002a1d2441b855d0a4a0432021c049277500f6048805d00223e640048f97000213840c6832d0cda00f406e8f9b1cbe158c144808d021a010c796813902e60124824844b1f3a12fc07792fa808700247cb80010b8217640958f9d196e36f200ac03f01cd0046000801100123782008cec9002a004471b90c10d0a0ff40048f97000203b46a985450b4a16c4030803d0ba63bf40e58f9c80230ff400085c101da00447ce8ec90a8a16942d885d9007a3cb40358efc802b00547cd84c703c638dc0048f97091e010c1d78f9f084200042e080ed05ea200440287f9106e0f5c3248560802b078c71b80111f3a0ff400085c101da3b2400a84cd0bb23cb403594151df901ae3bb8424802b3e7c0048f97084200042e080ed05ea201483788372412158477e81fd01f2420a008cf9f00123e5c21080010b82130421980e50f3a13e2004c00101da004425785930b1638dc0358f99002a00247cd9037045a0e147ce8fa1034213347d180e503ee3bf42dd8ec90eea03d4348835a802b01ac7cc8f9f084e10bc0748f9c801300442578e370002162c7cf85c101da131c1d980151b7a1d9c764812b1e5a100c0b980e10012201425a816120de1e3477e85c71bbe00f41a8818b1f29005600884af1c6e3e7c07688ce802300447ce806b1f323e7c81e8dbd085e00447ce903d1b7a335c71b805701da132c3a1874921e620dc00a8525022203e420d40159f3e00042e080ed0ab900460358f991f3e03b426084270022208440e911f00ee3e6c0388e37099636f43b3812b1d923cb40b9801480e3129c0f1401180d63e6403a80711f3e109c26084e7000217040088dbd01d613e4244845726f900460358f991f3e109c26084e700021704076876702563b243578f2d002205cc0778289002a1e1c15b8dde80e33e7c21384c10772042c7cd8077104201f46de823902560f6479685e700e21a3a03ec0010b8203ac055807109f101de7cf8427029101d67cc8f9f084e130400085c100ea0ee40688f9b0bce38dc072857c80eb14bc2928f991f3e109c26080010b8203b42ae8833106a1ffc41093ab1f3614fc2d284dd1022262c2448e3701ca13e2035c06b022636f2035c07d000201ac7ce84470de2237c297807526ce178a035c0771c6e01f4000806b091212347cd809509b6410c09484e70d4a3e3415280dd0a2e4582035c0ed1f3e1104265874d104a1d243c687450ea2037c00085c109f2130c26284bf1f423e8c7cd832d012a096c77e8f8d084a01ac79640779f3e03b466b8f9d022636f407584410156208488f93dd00ee3d7489e93268227015c224904880fb00042e080ed01e603e47648efd00ba02240bc807d1c6e078c66b8f9d022644743b68825015608e46de40ab99ae3e740f18f9f0002170407584410155044e2538f9b097e03b420e84491b7a03ac0558821103a447c405807705120f5203ecec901f23bf4076807d083a112447b8dbc80fb3b2407c8efd02f203cc7cf80010b8203b488e910320de1e2c3a484251e5a01f46de8445099503f600085c101da0612074d03d1b7902ae24484a710b613e203ac4471e9900260b981a3002a1e1a002d0430a7d00060028001001212840f14009800200140048f9701fa107471b80751b7a112c7cc876702563cb407080e91eba18241d78e370086134c282848907ae1fdc3fd87ff0ea63a6c20380ab1f46) (q (ReplayFast.packedGroup 6 0x2d34528819d036e0c7c3de417d8db21ccc0ec892482f317c47af417785a21b3a0bad433261d05ce18b80c881731a4c9c580b882e3030c236920e81430dc416f9283035e49ca04dc46302824dec4e4907b02ea1f1c3e087c910be20ec88c8783203615b46a3816b0d76143c2888233046a028404d865d09a2437a0b1c4730e71031ea2880c68233046414c8a3882bf19b419b414d81b601ca0a4c04713221b742fa867b17fe13a48c780f3094645549648abd120a0f94573414591622d320a1ccb50a0504e609c8fd318ed04e63298b448263144c36e803306de1b3c5aa874e825f0c7c562412ba5723102074c0e9173504a61a3863682372abc089c1dd14bd04461f38bfe81fb03f40898a6e81fb03f408841138c9204467e98a728217164c1794103a6a60b3207ecbff09d218443078651003619040698a69117a29c207bcb0b15fa118c57c40f598862ac2079d34f0c2903c63858339067a0b9c9ff40ef98ae3202076ca97278a2922075c3630b7103a60ed8c4481a3034453540e78e0a1b1c19f40e583560dac11b80dc81c32f745ff40b98e4a1b74349836b01721da206fc6dd16c1036e2fa808303ca079ca23847d006d033e09d834b13d5032e33d88a3096503260fc8000817319ec627824d122102ae5db8d50814f00b4049801d012a07c433f8676800b1784002409da8762e0a03ec67f178d01e65b184e880d73f4c66c865316d501a636c809c808f011c73180d3062e0b3c32484c91ac2192406986530bd1011e167888103d627746a78e6322ca3b32021cb570c9a327a01ec6450351009610f84e921b63f4c0128b8b0de6011c0d480430c361c1c31f8b71007a2c34200885f1c4900f610f84e91fa60094021861b0e0e18fc5b886170d9200f405c813b09d2436c5c586f3187a0e8456040439fa6087c27490db004a2e2c02381a90de600f458b8b6907960f9c5b886d700862b04907845b01ee27ec5bf404387962e2c2f88c3d0085009601280479d96087c00592c30e0e009c34c805f007f141495d4025807a009c03490db0dba00fc28d85b7004a0b3c023807921450096012828d00d500fe343943d0b6e1bf438f8615007e17e499f802480d300f4013807d0d0e029c16780691d61029e7e984e900fa1a1c01e8027004a029c38c840506020da44408dcd044a3dc2053c68721b63f4c274919903521bf437f87010e4a185445d863f0d96372c62886890bf901f686d802700fa00940358571055e1a74272854480fb436c01e8027059e463457781bb096e45ba035c06b044e088c6db40798e4a4ec4157836925e501ae6ea82251eed01a616782a3096e0e3c1088860807f0b3c1508eb1071e218201ecfd3043e13a486d8027237601846a693cd0d060f2c1f583e70be606a454c803d007e5102023c86103761734152839f1835010e5c58b69161a1a24709865c807f025c115826b004a2e2c5b4929d10c6206424c849b08b62c3427980f716fd00f634191bb00c24f342f98a9909d217ac86d8077050a296c115829f007a2dc436b8b8b17ea06a201ec861007a1a1c01f8725059900fe38c887d06e2003a01ec8610b9a0e7c43e4027801600fc86d80270892151475c8615279a1bf43848eb90e9e432c3b8854307fe0ed43668bcf055a0752013c0431fa6009c18f803f1fa6009c30d92670dfa185c2fc85f70d961b2402190db00f204c40978541286a00f42ee80dd06ee284a013c03f0c36353493387090dfa185c364804321b6009c098943513aa0ea45778074804f00fc30d8707043e35340238fd309d21c2437e86170bf21b2c02190db2102345400f802707220e74035801f04a615ec034406b83261b2c19c877f014e2e5c5618b9d078e4dec5d440278636009c16482a31ae501a65dd8caf01ee06c2021c03f0086186c30a84491d71010e0348079007e087c27490db1fa61a0c023807d028a06a40358617039e1b242fb94350e9e120422589d9008501ae7e9803f00fa0514341870900d201e486d844907ba2c0403592f111a501f601f821f0d06011c034807909d2436c7e986dd236e01f4226844907ba1834055862f040e0abc4bf851b090a032c08b80c881974ccc51740ab807e01a403c807d0892113434191b721b63e0410f80471fa602ac0658545040a1dc2065c68309d2084420293b101b6045c43980c991023dc47e68e491f9e12345e040ab8ee6083a03ec61724ce17e403e4069807e01a407886170c36499c2fc86fd19564cfc38c407d950e083a03bc06118d501a68e7803f09d2436c7e981450352420407886170c363534384804900d24fb45c58b170d12097c334877e80d30b3c8c688d2807f10640a2804b00d2184401f809301960334067944522b608340308adb00e3033439284b710fa028a01fc0690c22183c1ee8449007e10640a28fd307fe32e40e280710ce601d4167806b0a8a0acc3b84075912a428a038c069089201c40e4854480e301c403491bf07ca0f7401f8cb91f5a0ffc0e281c70c1e0f9c224844d083205147e986dd00ee469c09780750a8a16640d485b90dba1c9486586cf0fc215e40af804303521fb4279888f053901de038803f00d20ffc0e381c50b7210641f38fd31b9646fc1f2860f0892051436e80770e4a432c36787e10af21c6c49788530b3204d40c981a900864e943f64077838e071436e80758e4a) (ReplayFast.packedGroup 6 0x147c028802500ba04bc2a083951006147c8d98357151a19f4015801f006209e40c682e300ca04cc720804700c20f3418588f500ed0196015801f0a3e00cc8d98065052500960908024825f01441ab851f0a8246cc0dc891703f5014628f85410b5e0142077c2e3006204bc455405181de007c0188051038a21dc08641c5838a03bc028810d07c607f40f98fd3035d07ce3a782e300620da418593631d610716077874f088e147c8d98051021a1b7c0e2874f0a3e07cc171803106d20c2c9b193d9163e1ada0f9c51f0066007c01592a705260e3c38141c58062147c8d982e3038a3f4c09741c58dbe06dc953851f236600c43a782e306161c0c9b186b6835f2ddc5b7410196660812077c90d0dba0144171810d07da0dbc1de4051806600ac018865b00a203bc08081218dba183c95341018062007c0f780ef9c8200ac018801f110e00949f040778d0a25343f140518a3e0b8c1fc90f10a9d012e2fb83c8807726fc01d8a22801b002c006403f8df242843e582d505de2d2c0ec8b9c801b0094006837906ee009e97880dc801b003401386cb0be617d401f838b0dfe284a01fc03f004e17d42f986cb1fa6012c3928a128097372c2fa81d70096014407e8175143e1cec3f580d317be4a4c5cb40519b9606dc08682ef0f961be437983fb1a55012e2f981e7063e2a1a01fc0270bea17dc2f985f90d961b240eb800d1fa64ad464c8541061609b46e585991f8232ac20c85a108b224bc2738ecd1b9605d42e58b9f05f2191c40d4027801a00fc01080551b4e012c25b89171fa6075c36e80271956071436782d105be034c0d4805105d61f2c5a7829e80a31914596404b83ce1b749538fd3083a009c06982cf00aa012c028888100ee09b409980ef0616412c7c840ef82420bc436682df0a8204040018e671ce2362c8e384ca80ef0c7c74f403f807e1b749538791217900fe36e92a712c600dc0e1830a801b1b741ee83eb12c600fc012860f0019016e1f583dd12c61b7420a85f3039e281a01fc3eb07ba258c1f286dd007e25ac44d805b157a19ec8b8405b80b60dc436e803f07d60f744b1889b12d60da41a58fd307ce372c1f2892f035e018434181e500ee09fc2748097045621bc4418817223207cc81993251c6204e4077886d18bd07ce64d89db10da322a0d7c3710dba0fac1ee803f12d624bc1f2925f00b6258c44d836906963f4c1f38dcb03e606bc274928d11020c0481989db1f9906be1b483710dba0fac1ee803f12d624bc1a58fd307ce372c0eb801b110206ba02dc3710dba00fc95383eb07ba258c44d896b06d20d2c7e9805b19720b3a0d7c86f20661ed45cc8ba080b70ad41f38dcb07ca0f2c2748b4f059e01840e390331936276c2328c8a807f183c01240278dba10540d7916900b60f741f581cf004e41b401f428d851a334a14fcdcb0df10a5e1a9899900ea1a5c3b8428d9542153467542898dee1bd4669827318d109e6208874f138a150a12dc3630675094e12d825284ef33bc54a8aa3153e13fc556425f8bf616ac2898e990aae16549fc8b5323f62584174425d8a26369c2a186570a81096e08f810d267a4eda12ac59301bd094e70d810c849b00c400f908f1339092619791fa813f206404f4225844a4caa120c6d923f108e631c81a8846b41ec09c42338c922382117c7fd155608b632481a8844f1c8c4184225806200ac1ef83f884473f4c10fca85043e1924540421f843e2a1400d867b0bea006c3288641040a22f4541421f81a62a12108c7ad2435083e3699403041b13a4104d091240d081607e890d1fa62a443698899040a075c399909101a6486c53a42059fa613a454841f79fa6297ca1481f7040a297c27481d701fa236c52a82078dea1ea2102c72703ef3f4c52f81f7040a15540888144840b297c07e8a4509d107de52f855309d2075c52f848701f907b62a485d1079e392a0a6d445029903ae47f80ea80b7007c02d41eb8cfe09020edc5fb1475075657b88f2839f17fc31941cd87ce32320e5c3c1214507261cb8c16838f19fc48741c58d9a0c2a0a3c51d028d06ee1c58550835f09e4933418f8a1a05043c793a1139100be2f986dd0d0646ec079899d140e0b7c0174145815a22640a28b1d0dda4ae45984145957206bc5a68145024206dc0c78b5f121a02b439081bb064e2d6c2948b1c831f2d7c0cd80ad0e4222645ac850909e6352c42e873b031d05160a28a50831f21a41bf4145831e02b458e8311166206bc5af8ab9169a066c48681bb0d863e0c3e482b5028a1e0c0b6809700ed06ee0eb8b2f163906be39380ac8347463c4ce418f8dde02b20c4cd83030b1bfc3754181a60a4e9a056c0ad00362d9a056cb67015a075c274890c815b02b458e414985be036c10040ad96ce034c598921b1cb21f043e187cd0fd6178c5b380d3015a2cfc27485f50cf603cc65e8125914a455462740ad96ce2cc437180ad062e2d341a6890d05fa0e0c2fa867b03260494079925314a102b658e8b67015a0a5c0eb8149104e2cfa0a4cb6700362d9c0568b1d052e075c369889911f229fa056cb1d16ce24340568b5f240203145ad40ad815a2c7448686810dba22642c982130cc62cfa056c0ad16be24345bd806102922d9a056c5c1015905260a4801a815b06045af8b67169a226455c819b121a2c7490080ad16b614ec588418196be))))) (q (q (q (ReplayFast.packedGroup 6 0x144c36f800707ce01942a1844904da1c941aa805122ca0fa41e587a304ee01c403b87a5163e0e444f44077954e0422038c0650a26072c2df872506aa001c03081b1075501961aa80650c920194028823880cb0144003800f07ce45941f483db009a01946078c9f155e311467e819d05a61d7c63e92f521420d2c37a894919e1019604e89b714b20c745188559045d0146003804d22660c52025c31d036e006c07a81af1e81003e3d180071b4e37843b382cb08a9001e3d180610a261b7c007838b1b4e395c383810500a2019400382830096326461c8ac9024e029a025c70700c2103402588f3050e0a0422840079c3610542088051000e2bbc0388074800f144c1d287a30166003c1c58707009a018400380771c36105472b805100ca006c7e98317035227645b480c9185d01de3d1800f1bc2141462384d909ae428a032d04325b61512028c00f1cae1e8c032803500a1019600780610a260e941c580271932003c6f087a3081a369c0308513074a0e2c013879b18124b72013c02d288a01da007c04d00ca034437f85910a624edc013800f01b2412c4a741178df21f2c119921b2875003e0078134804f0194013867f00c22b92028c67f0c060142068cd83020a1b7c03080270c6e19fc1ed8513074a1e8c068879b0cca0914136811e81a319fc04984ad0e1e4eda032c065004e0f9c28983a500c20a5c016807680cb009c33f86df20ed0146122811e804f144c1d287a300c21b7c03281210016051c01387071451009e6c180610f46144c1d2806502420144068800b028e1b7c013812d2366074ca2086fd18dd009e03087a30a260e94032812100a2034400581470dbe074c030800b28821bf408b83a7058a069c0134147812a0d72090c05107b60f9c28983a500c21b7c948894312c2090c8d98bd9006d034628991b30f46034403283e7074a018436f81d328821bf437593e081a301941ed80d112021992068c06507b60f9c28980610dbe1c1c2988acd03d646cc12680958e0e12bc52d406587ce144c1d286df0ec501461f38513074a1b7c3b187a30a26386c208800b0bce27d415182a904f90136026805100b201546d340518a261b7c0c48763009b06240a5851300a228cc026405180a2019404a80610a261b7c6d38533020e1c1c5669441028e074c32d404d80a201949db8e1b09c2062404a80610a2636d49958879076e1cd432d8037267a1c1c2808053009a0c2c14388f50265014628987a30d0a27b452583ef00a101960e280d10a26019429993f901ed01960e280d10f46019403085130dbe1c1c29889e3014d03463d18189012a019403085130dbe360c0908da712421c1c1f48025159a1d5c06841eb80c2360c6d3870707d22b3401b401586ae0054185405180c22b3404a85130a8615041db933d0a261b7c02889c2814f029c2d941c58312052c2f141b98b2a249a0c4c161012a06161b7892082c3144c1f38e5f0019052e0a586fd0dd5052e03081850dbe1c8438640f780a20422068c6050296029e0108a28812b1b2c04a8aff014d03360b080f6814f025417182e105be019403085130dbe27b46d38533024e1c1c2d94095812a0b8417180a7011e00dc44f83db1219029e289809505c20b8c0538037076e150a053c0d100ca0b7c17082e3014e033443c412f821201dc6c140cd819a01940308513236622d41668725190d0346171800b113d029e03085130b2a1a1406882db21d2296a04ac2e105be019404a80610a261a14057818300aa296a04ac023003a018428993f90e0e334464c8da720fe16ca03bc70703de2b32032c07705c20b8c03280a7012a00dc1df8e1a814f01dc36582e105c6029c032867f00c2144c36f86710cee024c01b812f0a620edc31b870f0a7d04be03b82e30cfe1b2c05385130dbe04bc3098126825f19fc03b86cb0cee024c03282e105c600dc96e8adf12190196053867f00ae013c25580650f46165459284bb08e2141a032c0a700ae019403b82df014e015433f86cb121609b40fe8b4f00460b440c49043025d062633f90a111162e0a053cde51c3601dc16f80a70d9639fc289818308ba19fc03090430ce21a1c6d3805907d2014c0fe828703122d3c59a82b522ca435a097c81119b9047e5598672814f01dc17082e300c219fc0538acd006e1e4c03b82e100c219fc0538acd0a31029e03b86cb014e047a090c3db1b4d029ea2280a6823f01dc170851900ee0b84171889f03dd01de03b89210bea180c33f80610a261b7c6d381db004a0fa40f78acd11b902862ab89210bea004a03bc11f1242180c3008077014217d433f80610a261b7c0938acd11ba013c0f582cc823f248403b811f06ce0482050c0610a261b7c114865b0141048630085f50c0619fc03085130dbe049c566865b0242076a08fc9210c0617d42ab867f023d048633f80610a261b7c0938acd11ba0fa402480a1131a104422a411f80c2047a03bc9210bea180c2ab867f00c201dc1b4811e80ef24842fa8076823f0c2c1618a98814319fc114811f085229840844077806600ac0188513121a00942eb838b23661bfc37580ee80cb06141c5405d96ae2b040cd8b7e804b147c2a08051003e00ac0188279004a0d5c38286fb031a00ac06e826d076a2f22012c51f2366009402883570a820634546805d1b06173c37f870b06e232b4050871880bb) (ReplayFast.packedGroup 6 0x1f6c04789a9048e02bc54480e71a3e05544768d30815f2364044808d010e283c053c7bb092a2112050c8d90112021c04ac78302d502464ad923b0f65012e044808d010e02548998a0f009627f43dd88450f0a0242047c30f12d9012e04a9133141e0224046808712da236402581690ef620ec88c856d061e166485b89a88097023c04a9133141e1c9436f8089011a022c050856f0ada142c2cc85c5009642dc38d8bc921163c42050c08f22661c940b2896d011a021c4208845102e1f7418789a906861e5443689e4812b0224043913312da09cc4d4830f0fb61e0c048c16b11b1023e8998a2080ff091c33f920b11e101de483867f008d019e373804680a70c34184405186c22c7c707403b8db2470201bc0fd20f6088a01ac23502e9004e095817480132be4645819b198d001601a803b0aae014402680070dbe00140638061002608a434987df006e03fc9d7940d0cfe0e6c07d800904be410a004c0370012326201dc061006a004c11486df009a0014063851304da019c029803b00fe196a033c00704a60972009c6df0a26018401a8013000a019c136807f009a031c003803b049201da03fd0670c06071a03bc2e903b61b3a01dc0510dbe013401a8005018e19fc00380610a26292c1fb8c29288a00ea033c013056a014402586df009a00d400280c71fa619fc1aa80070d26506409f8557073617ec3ef822b04d600dc07f91fb00ce00261ef80090e9d019e18e81b710d638446ca822314821d0451e401380a2013400280350dbe012c0638fd30cfe0d5400380131242014c3499419027e1f7c134826b006e326443580ff23f60c740db8e111de236540fe8a4880a7013400380351fa6001436f80c700262484028867f00c2144c4f68da71852092417440138bea17ec0094051800e3f4c01a804d000a008400f82e90141012e01a80610dbe19fc83b8297004f00740134005806a091c452867f000e018428980050b2a279c0e084752482250c4e887131c31001636f8513006a019c83380050b1a4ebc4aa81b4800b00d4123800700c2144c00286ff0a6a14cc5df8bdd248a1b2c1dc8082800b091c33f8b51195a2f2c1ba8715187e00142f7403b8262014201acfd30057006c1aa8061005601d401a8eb712de4a4494486d9069600ea01ac04b0056014c01a83df078a01dc03a8007009a018428985410b7e16f43b883b500fe335418b8107026d01de025802b006a0f7c1e2805300c2144c03b85410b7e1dc403fc373047e019203bc0610a26008c9fc8c990e0e366203ac0610e4a42dc1b285b7252201661da877080a7023c025802b006a014c00386df00b201d4019836f133901d6341808f006a014c454803680a7023c011805319310166003890c806b001c2898021006200d493182e507ee2ad43ab858d149900ae025800700c2144c36f80750056008461480c5121900ae015804d00fe01640478075000e018428986df07be02446d380a700ee2432048c08f07be179a03fc5130dbe024c0e989130dfe14cc8cd866480b301d4003804d0a261b7c527906700fe02446d38e9900b2272c30783171242513417440758d0a01d2048c1070a261b7c83381ef00ef1b7c289804d020a419c083800b00a100ae003804d00c2144c36f8725171e244c03a907700ee293c9fe90670056041c082812701460142015c07f0dbe144c8338da700b2272c307892105d200ac1c9813280ef01843928b8f03c6259c6d34075800e013428986df0e0e1a0c9fc89cb0a65014636f803705d208ea025c355000e01840258725171e1424026851300c2012c3928b8f000e01dc0288021003e0ba436f835500ea0c6c59a8ea480eb1b3c011801d0042018402b8055009e0124647860508a601d203bc04b009a2b2a028c04d06360142032c9430c760cf2028c06100961c945c78355000e144c13a862517924a2c028859b0361014659a850901663c647f38065019a394a025c355000e013418e81b7035e0194026831d06aa06dc0d7804b00a2024400385130dbe165434284eb00ee0254084803702ae3744778906703a6107c527409589d616541aa81af036e144c36f803101f203fc6e88ef10d9e181404a8151219616dc0da8627126228543b786b6812b07ec0ad818b126101de275809112c201dc07c8e9880ef1b7c28986cf0eae11bc009405186aa001c03285950d0a0fbc05784b90975012e1aa81af036e013418e93af009601441aa800700ca1a140dc405180960d540d781b7009a0c74003851303060192025c6df00961b2c9e98355009a0142038cae317a5012e28993af06aa01340038071009613ac00985950d0a0d5400383ed02f6386483285bd0a0e421a025c1af036e0c74945804b1e822ee44358da3167501c60038a77121901962848b351e85001e230800680a30c74007c1b7035e39f2003c0d100ca003c1f483db0f46018428986df000e1c1c6148037052e01c4324805104da4a2400380d1035217b400783db07ce0f2c03086df0062093404a81d717c9001e0328725001e0fa41f3800700c21b7c6c1863700ed034600783e907ce001c030802d005604ba038c06500e21a6c028800f07ce001c3d1826d19922d2411780d919fa2c1c0cc80d081b345940fe81d7022d03466078b0719e203269bd8c7c80e3019402685130e4a01c416281cb10fa028c3b84071801e)) (q (ReplayFast.packedGroup 6 0xf2c1af88d501760642042ca9d01162a5c0638ab1010a03f2045c59301b60224545872b01fa022c10f8343192e2abc07c82f3171e043407340f9818e2ac4045821f01122a2c1a18c9701fa1bcc5f187a881cf044c69640db818e2ac40eb80d18de61ea407e40cd81122a2c1a386dd0e561a0c5448aa1107e031c64b8ae101ea2a74286882c818f031c55780fd019a29b411140cd818e2abc0448a8b199202e406640c7818e03360d4864514bd031e063808915161c9445985fb0d261da438c89871472137414c40c781122a2c39283650c72110c0d440898112031c557408984da2a8437a80fd0db21ccc848803704da2a8437a80fd010e022452487a903ae1b6437c86830dba0d14359834115510226043868301122ac41368aa10dea03f436c80f51106213c20081a901433b2c0eb87a8810f298c1368aa10dea03f43d4808701f902261368aa10dea03f436c80a1152e022410f94032122033411790db03ae0bac168820114c60af414d8a48819b09b40508089043e03f436c8aa10dea1be43dc80c7155e0334a0190911166436c25981d703ee0bac90d865505a229ec5488201039e2f52066c5fb2086436c03d808303ae08ac8058a62811303f40448aaf0226209a050c0fd0142088c4138a490142088c1368aa101fa0df406681af26f503360508223149209b455080fd06fa1c8c066818f06922f8c5898a9c819b0284111872304da2a8452480fd031e001454e40a1819a06a40508639155d02860508a9d0bea0eea066c0a1153a031c5c68aae818f193452f40a184da2a8437a80fd01422abc49c8fb314c61fac059d0a113461ea2050c0fd04da2a8437a88c281231bcc046d0a10d7e0a3a045c6a901f9022653680fc810f076452f400f821a003a042c11320d502065f98ad5014a2e5a025c04b01a6028432c804b0102192432083290bf60214494808709d203cc0924087810a012c32083290c92020405088a51255021602580910c820ca4050837d0dce021403b890c810b012c0488089010e022c46887b3010a0834471408991ce0216329804a8103012c040865311d5020604087cf0142012c04880850dc64e3c0fa84cf0c820ca2042c93b0116022477081d7009613a409540818102075c0908085009607f40e080a0810b02040eb87d5009613a40594081809602143e18081011a031c0028120818f254c90d8978811b048450580a0810b034c3ea87c30122022409686e5061e24ea040c1210a4a047c0468081010902360468089107a1eec29281210f86028406680c71416486c4be4085810a03443e1804b01a603e2042c11f02421f0c05080851416036c07c40d18c0e047c292812101a2045c0734081824e020208fc11f03fa012a08fc11f0a4a048405081c101020332090c12f0f62012c0908649125504be3d880910096021c04584e903ae23443e1804b1236486c069891e825b250490d897081f3012c32480f8825719244c140d9829a0802059c64901b10206050808101a202cc4af412783ce02842fa86dd010a1e240b180cc8243375c048411f89d2012a08bc83d0faa028404280890116257c06386dd0bea079c0f281490a4225040bb832a8143006c02540918096192432989090096194c32886410652238c00d80910112022c09090db03ae3b84025801b0bf603cc86d814503aa23ac8b4811f194a4552048c0910096022c08b80a10d621ad437186e1065216dc851872504e61c6c3b4868712e20d2c0ff89888143012c04886490142022404586530dd22424471865109d21b74090814503ae044477088fb11d6152c1a18c5b12050486025867b0035045e48b809081a31f543be8089010e0c3c06840f99306486c4af40d992be0c3c4d040cd907a1f54044808d018e036418780cc81b320f43ea899b061e031a066c7bb133d031e044808d018d028643a87d50122012c0508649019a036408b843501f23324073c7d50112022c073893b18e6250207cc83d102a023404381211412236c2c780f88243022404687bb000a27da08bca2712be0c3c66489a081f3286c43689de81cf1f5418787c3009608444b840d98de626d402540d182d62302066c04b0c920334495891f09d221d43e181d72436246a066c04b0c9221d43d880870116098c13282bb03ae13a448440c792a61eec4ab40b384322502053c10d0dbe4f4a050c0d30095024602580d3128e25cc0258087011602844918091136208343d987ad04c902864b9804b0036021405389b1041a1f5c0508789029a083c4d740a78c92012a048c08701160242025cfd30095023e36a86f88097029c02589bd11b2021c045808f126a234406687b6811f02cc51b80a7011a021c06387810ef6205c88c808f1352020446d89e510da2882063c0a7009626f406388d88167029c02589bd11b21bcc0598889019b1e0c063c84d11b62882059c6d912d9029e46c8089010e283c0b5804b137a0224046808701161e043bd87b5107623443dd8935000a27f2050c993061e251a025d1330142012c0538a370fb6218c0478d5b13521a1c1b288fc814f029c4b640afa4661eea053c8d90112021c0b280a7068626a41878095812a1f6a053c0af126a02cc46c804b0e56022404680870e1a316c2c88a0f014e27f2059c08701161b744b68a2b01421edc4ad40af80961cac043808b068e1a6c33f89fd0142) (q (ReplayFast.packedGroup 6 0xb403b8a7d09d2075c37380e1225e39643e187eb0c6a021c403932881c31bdc016807714fa27c492440cd819a092c9d3869500f6498c03b85e10bea0492066c5f50cf6511436e80cd00f603cc0d140cd848e19ec2fa810109d101de069801b00ee19ec33a4077921a006c06986e700b201da065c6c9186219c203ec651007900b600d839900fa236c016801b019a17d433d81fd03ae236c3698bff0ca2190406583cb007a2e545f88ad30dea05c2066c64903fa075c02c86d318022e4c5ed8ad117de1bd415e829a805b01f40fe801b019a00b400e944503e1033600d8723019a1de45a887e106ea0372066c1fd03ae01f446d87e123320ac47a3801b186603844138c7880fb034c03e80590dce006c1bd93e080fb006c33f85f5013601643738723062e0dec27494450dba236c0928bff0c6a045403e80cd17ba2f24442826f1b2a18dc2ea8186823304bc39286930e320e441c68365027e1da42fd836b0232234a098cad50d522ba2097d13327c2511414b407d8d2a11e45e6807c825b1c94529859316ba16bc3f0838d168104ae9008c18824f1b743a3915f0a26419c2ed89950a6d04964638ae680b3034c00d805901460a5a02cd0b706ca46741a1872504da0162090c27511f20b7c0e4411f846e0dac1b290b7233a273a08bc1171319046e11b836b12ca045e2da8998822b1a0c2fa9447048e01ec3c8863c82271efc7e98c90820303cc8aa40f983ca0e2202dc05b10cd03d636f90672422426429b40ed8d024d72073c0e701da01ac6488afb033603d467280f901ce32445fe8dcb1e2e1ae439e81d703be436c66f40f981ce3244076806b15f6066c6e582570696031c78586f50fd6334c3be87b104b235a46608bd70e021f4c24f88d081eb039c64880ed00d6066c6e592c50fd6285a076c8db19a61bd43f0834b01ce32446e58f1681cf0a246e5825710de1ed407380ed00cb1c941a190b709260d9413983b50b7e0564915806481db2ff412b8b050cbe2dc2073c0e717fa03b4634933516e103b61448bfd11f230d40348b7081cf1f2c144829e81371b74644404b8096026a06dc04b22a5034602590f6817705140ec8bea814313cc96b886f21b61a1c3da81d70301022e399820921b501e6052909c807b01e401e808b0142034405d8cb12402001465440bb8036194c3208a1916e902867e980db09d2045400d86530c82032c5ba408b80f200f404580a10c92034c00d837b0175028606886490142006c45280bb8c8233b2050c0051692339c667854b24da034c61b408b81160344050864908f5028607684e88117332400d403d80f203447e9803d014231c405d8ceb01164a241a38a11085a2bf439d86f910a21f2c07388ad043616640028037051a42ca073c6c3187502ee0459289263a02ea050cfd301a2209c0eb8b790c8a07740d4898119e1022e073867f0bea18546648b6318e100f67e98cb300f20344045867f16f2193467880a1270e00f2050cc9516f2193467885f50142075c15f867f01ea209c6388345048e511c93887e9062e34d43d440f594221e2408a8c7115fa18b467540a1a1b6039a045cfd300f203440738cf7251210b404581a9060608ac0508c71068a49c405dd2b918750286944866281171a0c94480a080f303447e9842d00f202ec5d48c9501ea022c080928901f24c0447e410197520af421693a70456040486d81d7204103f615e8a56811703f404581a882031ae496080bd817a402a07ecc95175210b43499289165603e69448ba919d6031c57e40f59fa6011a05dc0791fa6036c167804701a6006c2748bff03aa264418b83e504060e1405d40ed96c6194c5a140db8ca602b203cc0d11fa6036c659890d01da01e462c40ed81a2243436e8fd31966226421689f3184a083439940db81b603b400d86530c8202e45ba40ed8dba2ea45bc80ed13e631c42d48cf7017200f2076cb79175230ec0458267035245a466180a515f9036e06d80e796f2193467840db8c92006c3208ced0e4a1a4c267940d0e32103c1b2866081a33f4c6028653164503364ba847e818f066c97f40bb8176324c7e840bb8d3e1a847e7408b8c8a2de2044c6451695021e59e86411671021646d8cfc80cb056c0ac801f00c900de01b80850b1a28d40448a8b0e4a021c0638ab10de603f436c886f10be00dc042858d0dbe10040d4822104e606d448b8975090102160428aa9010e2a5c0638ab1006e1bcc07e86d901ea21bc40b886d005603b2043c037018a022454580370b2a1b7c4968be3011501161e58c84806f03f40638ab10de61b6401b8aaf0df21f2c08982ee806f00dc2448087010a2a7455480c715621bcc07e88af0c0e012c16e87a921420ec402286bf037e0b5c14785490e5900de07e8087018e2ac4379808915161b6407a86f90f9609cc01b4087810e08ac0638ab10de603f436c8e20810f03f405d811b01122a2c04380bb03ae0d1c3418285012e2a740638ab10de603f452490a107421aa4168813b20f2087a05dc089151603f4413821f11aa2b2a045c0c701a22ac2042c08b010a2fa40428a63018e022c46d80f514922a5c55886f301fa1b645758de0810b022454580850176001c08040bb8b22037a042c04b11b62a840458a971492036c0638ab101122a2c07e88af153a0214557809b043e0334848882b0d860bb46428a7b05a2) (ReplayFast.packedGroup 6 0x40074037800200da02ec00100b900260008008807f000401f40138002004a074c00101d106be00081ae8087000402141a9800206a2137c00113b909b600084ee84d700044d5426780024d12132c001148d098e000943684bf0004209425d80022fda129c001166909460008bd0849b0004440411d80020472125c00126490926000896e848f00044b44245800224ca11dc001144508e600089be846b000462a42338002326a117c001185d08b60008ba4845300045f942238002322a110c001198d087e0008ac08433000457c421380022c0a108c0011585083e0008bde841b00045e9420b80022f0a104c00117f908160008c208407000461a420180022dfa0ffc001123107f6000891483f700045d341f580022eaa0f9c001174107c6000893683df000462041ed8002317a0f5c0011739078e0008c1c83bb000463441db80022e6a0eac00115e1074e0008ae8839f00045a541cb80022da20e4c001172d071e0008ad4838b000459641c380022d5a0cec0011679063e0008adc829b00045b8411180020444651814d1902019400081111946053403a8c80829b1aa4153412583121202088c0010222063c1b882df024a278409d8b0b033a340c0cd81670f061fc40a6412580022c2c0ce8d0303360df415386d917660494063419d831e4c7408840c186e223f450e872311b60b7c4f0819d1b66405406089e8831f000415386d918961b0c848818f1a06236c9448732831f00041538b0b18961b0c3e187eb029b201c5c54111800205340888d02829b000464082a71616066c83d937b0e6e1f0c01e813b0fd6429c2db8fd5070504460008c8106aa000446d803d0e460a9c585818f19c9036e28a803c819b0b7c09540a981b602a2000c6530001006e09587e501064a941a28083048e0532000c0cd0002006a02cd3af0079006e02c801b041500060888000837f514c01e41038cfe040c13f40598002001402c40678b2a493202cc05900cd05a62c0803c819350c456a40b1879e00b204ccbd1172e4d1456a8bf325962ed2038cad517a62e5c9988a1f054e00f41288071185a0f443ee8463011e1be45f980791b9634e451f80b0810b0df40234079819206fc6058b0700f233f464f8c0f010a3424379800503722eba042c0c9010a1bd404bc26d007901e60b48ccb037e33f40648c0f193e337c03c8b07181607b43b092570d5200b409d909d18fa02645a380971a1231143e282b51f0501e65838c0f02d2332c0df8cfd0192327c5d7925700f106fe58383550e46303c46d803d038631f437a92b9263a31120b4ca2d127a05a40648c0b160e163c60781a7214d05a60b48c0f19be00f437a80c9010a34240488099170d06e6506926a82d303246058b07007a1bd46078c9f000a182c5d740c9819206e40648baf181e05a40bb8ccb188a2e1413380a5160d03260df8273037e032401e8a2d19fa0d1c607916528064244415800519be460c557821b0d8631120e1cc0f031e337a0dfcc7d181e1bdc8b29038837331f46078417104d06d636c888283630f0c01e40c9823e03220b4cc0f02ee31143928343036205a4472803c8363303c5d78177188a34243798069170905be09d822b07a103260d486451709021664f80850b82303c8b28b071816031c5d7816f019235a42db851b0dfe160c0d3c13b0ec1032601e80c90b46203c6ab416f960e327c04291650d590216607916519fa02141aa87e10e4600f466f834b0dea3c5c5d78b070df242840c787a90fe60b444c78c7c8133327c8b286590de6026467e87e10b5e0c641a5816e81331bcc6079165036231140d388890d7a0b4416a885518fa0dc464f9165258a1fac2e086f3160e302c063838701322ebc45b89d28363303c16981a78de6428460741a38d060d1416f81e504864a3446a83cc828b1a142c98144833b0d141da41918e0e31920c5c8db007901de03b9276831301dc4ba415f80ee057a094c0770251061e03b888c830701dc9ec418180ee18da0bdc07707e105de03b89f282e301dc1a0416980ee22720b2c0771259058e03b889a82b301dc179415780ee084a060c0770181055603b89a482a301dc8c2414d80ee15fa0a5c077254d052603b8430828f01dc52e414580ee231209fc077119104de03b81d2826b01dc83b413380ee419a097c0770ba504ae03b86ce81932c1c60580c9181d049635c86f3054e2ecc6518115939a0bb206cc2df01b1042e2c7803c815b02b401640bb8cf6069405d41018c8600b206dc75101b503ce18b875480fb13c4016403d80fa3f4c01e40678c0e019a067c197213e033c3d040e180ee042a069c655005900f601e865516f10336328802c8037006c5c08001099e0334383867d0cfe07f40e1851317590336178801b0cea2e02001c09b000502ee9de9420815b190c32881a8810f18e41164077a84e1b7436d86c52366178a016cfd3015a194c5f5807705aa00b203bcc5d121a2e44615807717462d1c1b8834524e2282c65f808704560982043c6dd0d0e1a2438f81a90be6057a03bc89901761ea2016c8992141000600d8077000219240168b6d0c8e336a016c001005a19240438077240226da043c02d02ea016400080770c922c9c5fc866b17b62fec606400181a61b9c016805900ee033418b84e9182600040eb8a7d01c2021c58740e182722c6c72c812a810f)))) (q (q (ReplayFast.packedGroup 6 0x2940f64117835a4e02072c645035101f603e822881bf08240fd81d90299036e0c591330b22059406f403b8202034c5be8abf03ee2ca4165803a8197193410040c98ace07d205bc3e716310256038820f016e025427d824916b90256038820f005e025411440b780e2083c395802f016e164c2f287e1071a325c03c82490c7203940d440b78e560bdc04081a1035a02dc5b24095915a082c0e481c7014a025485b820c812b062c0e38141012a4f0a038c02f039201c40648f1700e20d2c84440c98dea062a055c18b0dea1c8c34393010e3901c60ba81c7019200bc055820d00e2032c06381c88197092437a86f302160a9c06d82af0cfa054c065816880e3071c0ba819b005e072411487d30f061fc403840c982ea0df401781c90276032437a86f3054e0af406d8229010213cc02e80b71a45036e08582af056d032601781c9038e05d40cd873b0fd601c2055c1c7005e072437b8fa50df21fac3c286f7064205d40cd804104524dd415e8bb506461f4a017c1c700560834064820f1f4a1fac055802f0dee220c88c82490316050437285a7041502ae0e380c9041e027411482a701b600ac10686f71106446441d81410dca4ab405540db805608340e380c9041e3e943f5818b005f00bc0ba40c9813a00ac10686f70e4a0324399886f0df2215c3e8885f0e7e1f7408b80db034604a41538125115a05a408c829e824b068c06d85cf0a664b1c15a4119a14605a434c8124822f08a40c5817509e61c941be802b041a1bdc0e3824704120a1485188ad0e361a1c105834b0d4e0b649e18325051604ec09e8117054e03cc34c811900f213d479a82c70c9a117c86241198d06507c0df4117915a082c392876903521c94015820d0e360d2c14840c98e4a0274114802b041a071c12481410192037c38385910412098c1538c7b031206a4414824918f6082c015820d02320d1c392811707520d2c9e187d70fa20a4617d81c4831308dc44580638312018a131c3470e4a00ac106824908c64ab4420884510be1f7420081a9046e039408b83a906960da49e1820a81bf00ac10681410e4a04a406f82a700f20014114820904c6143414840c9805608340e381410e4a027411486f7110620ec00282c5041204a464e409d8056083437b81c70d0a220c41d80c90e4a0d1c0b28795021608240a08f390b3222b438d820b06960272064c02b041a03240e38fa50fd605d4107802f833600ba01ec0f7050a00f2064c6850b260322016c43b005901b6036802c859713dc01642c98a9200b2162c5630b2d0b0e2b1848282b7158c0ad415d8ac6057201ec58300790ade2c2803c856b161c01e42b38b1200f2157c4770079054e0a9803c855b11f401e42ab8aee00f212dc575007909662b9803c8367148c01e41a38b1a00f20cfc58b007903de28d803c8127024c59b40c19416030202bc05701ed05c61a1825a817f4c7405f40f981f2068a013c347004d02ee05d8c1281db1654076409d8dee474a017ce29038900ae1a2802b02e205d40cf8a1f0366372c03a81c7041e066c1258e228057067c017807904b205d404e82ab0d0e0ab40158229022200f423184f30412098c286852725d200b4409883b05fe15a2156c09d04b205d4114819f143e0014104852d1e1200b2155c22904b205d40cf8111005e01e4325802d05564c7c431881910b200ac13142ab813a08a40cf811108c63c2401e42a983364e9204ec02f01390966114819f0222236c01e8463005e475403c402f838a092401741b38056067e45280f381a206a2055c209009a082a02dc68300b629e2054c5f3019900be322802f035101c68a481c4808301c4020408f84b200f2020c041253600b2020c0410f2e0272038c04104ae18c2020c257041a1bdc08881b30d0e1a240d480410e4a12dc38c820b06960b649a89119110645946e585f3015601c2020c1b302221a240d4868d0d16095c133820d0dee05d42448247041e0af40478dcb0df240844a587f300823c5c0638f0b069e067c054408f841e0af412b8267041a1bdc047900f0416074407980c7038d023e3ec87dd0f6a023c805830500f106ce12b82670222083437b82ab041e119c15480791b961a040d942ab8dee05d4392846700f20aa46e5888311122ef488c884f10aa06a421f91690b3200b450190ae8553119c03c87a3005a2e3494d41b3857a274c2f58a56832b13cc11440f3859e3562068c645038901a6349938a80bb4d340e38081041e066c05b81b325c6389a014c6d90e76084496b868710de1ed43f582130cb21a240d480d115da00a40c7806900ba3c2a014c029049e1682068c6d904224b5c34481a90d1a1a2c32c8687057a03cc17880290b423c2c11592871f0206540cf865f01a23e4a079c211057a03ca152c6d90102349a151c07905432294043429f88b610040d4429d83b2080214dc29b0445045695c822e801308a41108219044600240dc86b902290a6e1108219053324fc5a342938422066c0f9428d84de2f92144c2d505a6078a143c03d04b20442142c5b700790a0e07381fa85034ae40ed41718d0a05c213fd033044509f642e801084f3002484f8222819301840a840018002032204cc001013101c6000807084ef00046134079800201e2098c00102610226000808884eb000499c40e78002039a040c001010109ce000829c801f) (q (ReplayFast.packedGroup 6 0x14241298e8280b30094289805901f643c402c803301dd01660848033a76e144c018802506de03342e7804d018a02d41aa80591242142412986f505a200cc15290a102fe017404c4033a1420922018c161004b03c437f86eb009a011c01280310042144c078804d0b2a02d4099813700f2068c46a815d01850096026851301ea03c4026916500f2068c37a85910e16144c081813b111204043c180d701fe0b7c08293b7004a3ea48b54025801600cc64c8025044904160d7816681ff199c9db40d78dfe0414028866702ba056c2a380ff02960c2c06b862b0305014613d88d511f20484028824e820b0d7c1b3815a820703c42ca804d02063eb4a048da682030134080410381e2013403c80c3818604060e381010421030e026826f018504060ef82070345030e0788595009a068c37a85910e16030c3d481c88187459403c86f50202040c16f833b242a0cfc1a5822b018609e2081c6f5041a04e408c81ed1c5a040c01b830d039e0ae411a41038332054c84992168203050470a8827010103c67e98d8301e2015c1c540f181e2360c082838b1c360edc083800b10fe094403c842b00f20e2c23081a90bda0f2c026828c81fb3b7c0a781f481e301346c1838b00ae09ec02340ab8e4a1c5c34c8998810b181c04240418c0e07241908249008202ac10793e1046e2d72055c1c90642010436a86f71106213c2d7832100821c8c36a80ab13de04443b48264812b072419080410e4603c42cc80fd1b961c6c1a5809481e30724190804106aa07241908041020206a4340872303161bdc1248dcb01e2040c22d888b0222099c5e7810f041e108c37c820b0fba3b6a087c5f30d02062c2c983210492046c11381c70136056c0a08e6e82030724190804101fa062c0788dcb0206116c20481008207043c0c540fd83920c841aa804081b3003403c40c9841e071c0388599055102866e5870b0e0e067c37a80a1038e08a4107802f00e2220c0e480f10b3220ec15e856b062640bc5da813b041a0444115833d06620cfa050c2d3033e1bd4850408780de01748b280790142067c37a86f9010e1fcc3e5822d20f602cc0f640a180d6097416e4087836a1ccc41d882b010e085c0fd4087810e1bfc383888b0ed2229422d859904b205c41ac81dc80df01748b28079044601bc1198591033e044c37a850d245d01be11181d500ba459403c870709e601bc0f981df014a02840d186f50c72030c4d381a88143044c1e984f5087a4962037c05d00f201bc37b82a1046901be111805d00f20014120811280bb01ec02e81d50446083c11986d901421be486d806f0f9607cc00d8b630469028637a86f703460362037c86f21b6205c0eb8497182a030a02ec07b00de08a40ba816d010623bc0e4808100ba0af46908d230141020e01780051b9501be03d85f50e161bfc53680c901fa01bc0e98083031d03f609c81ef0107478c939815f24e101be064807b00de29b4385819b01fa020c0f581db24ea1d82041c6ff057a3c2c04187f10b32450a07ec11d09e60022064c07b00de1b6437f80fd0206068c37a923d03ae005c65d83cb04a604ac1a580c903364abc85240c981920882095c85d019209e2081c07b00de03f437f81030e360d2c09582bd0e6207d2095c5df1c5d040e03d88be81fb1b6437f821304320844279808b057a1bd414280838e2e1c6c343834b070101be536807b0bea511400282c500de01cea23807301060ab465c406f80f6001416285f50e161bfc0e98139030e066c07b828502561c5c38d82b305a20d2c337806f020501ee2c8819f0312064406c807b008a03c206cc7070bea026c0ea8223046a0364477886503e503662fa80d90da222940d28205035205cc0e1407b832206242c8819f008a01ea00dc5f5003647cc03940459b961bd4399882b0df21f2c2fa90a105de0b440eb801b002e01140ee407b832206242c88dcb033e1bd437c87cb0e0e17d404d86ff00f61c6c1a58f170dfe07ac36191e303b501ee477819f0dea16442fa870b0e0e1664097810f08b601ec11580fd045a07ec48e82dc81fb1c1c07e4191833e1bd42c88dcb005e083c03880f1039202042cc82bd1296305408741898b22372c0cf8a6d005e071c107807101e22bd20c3c6ff0cce0aac38d83330255040e2fa810282e30d642b68141002105b60ca8174822f02c408b4157845a072c11485a903d9053e785823281e3143414140dd80f21bcc36a80f101b9045e164923081e31bcc36a846301e208cc08983d308c903c623186f3058e1a840de40dd81ba09fa075c4630db21bcca01888911064244421884f0cba408c35d86bd0456406c175813b03ae0cf48a589c681bb088c15f81ca81471a249cd81a8812705b408b80ad00164f84341809303ca079c56b8255241a03741a3812f01450376395815701ba0b9c1a3935901d605c413487a6812702b49f0868302da09543958c670c36436c3418347159a0fac1ee85e7288246ec0c88a5b07fe024c4c6814f12b903760d5836301ba08fc0784117822e4f84341834702da02b412a872b030e16bc051416d815a4f8412a8683068e13f42d68c6d115a2b2c051c72b0316035445680a30e2e1c6c158836d128a056c63693a3021a39cc75485651d46137c0314153a16204640b6413d83b6029411740db805e071c06d8dca824b0a24176411983d6) (ReplayFast.packedGroup 6 0x1c8c001802704ae001403080870301009e00187250252009c14b402381b605d2001c023000600ac00d907b0f8200b40d49119130a062c00d8a9b04e500b60c583210d2608dc5e285fb280a0d2c0f0822b00c619e2001c175000630cc9f04003810200140014023804609240ba820f010a01e403d805e805707d414e88270035008e0238a6d0035007e0648228800717d433d88ef0005006e00d8009003607b40e780e5041a07ac0e781d905761b6400f869304be4e9c05c822b046a02f435c9020803f094410681eb039e076436c8ca703a5006e00d801f0046006c00f8fe9039e097c02d80d2804702240d4401f80ea0014088801f00460d14938822b06e200ac1308687050a1c7a011c111003e008c8ee80f7050a14fa012c6c3031d008e379818b002600ac36c86f90f9622243c1802b068a008c0ea820505a603dc14282eb02d20acc0eb86ff0e361c1c09d833523ea05aa011c6c3031e34fc07b82850045007e01586d902221bcc00f802508c60a6c08a402580561b64379886f10be0b141a2802500f20b040198115006200b2019c345168e05bc93840318d0e1c4432e90230d7608ac9169280805b1bcc009802b0db200b42cc886f10be0d1438f834b06e600c4057813b0066408c0bc822b035205ec19f40338de600ac36c88891032028c1e592e90b8648c2018c06b04fa044a016c6f31112210c1ac801302260aa400840258c0e0b1c5028687045603741a58339067a1c7c173818d22d5007e01581110de6030400f868300f24c6c08a401f81820d140888151003e00ac1a291990d0e03aa00fc02d045d006e00f86f5004a00ac45286d90df21f2c00d93e0804b00140f6820d0db2007ca01882b03ba1434022852b00f1007e00f82a304bd007e33f8025039e007c1568030803f00940e7867f003e00c644580e4803f009410686d9031604e40f684f3039e51142fa8031003e06cc0aa80bb03c600cc11a831701160afc6b68c471ac100ce10686d90bea19fc3928135034609643b4808b013606a40fc8d2e8063511465c90da804b51142fa80728033042c0b24015868a0b7c90a88d506be23e41218025017e09c409a90b727161c9445c801904b6057c8b58629002900961af88d5047e23e44e0402382760aca010ce8b02c5002600e80210046009498e800501ce011c00682cf049a011c16e83cb016200249fa81d7052a34cc3d44023804600960bb802080470844010801d263a07d414981a700420dc416f9273246e1c0438c802306161a4c7e04021803a009436c8031006600840ed818f03de081401d86b9018d008600e80250062008410881f503e609347c14021803a008495c80298dea1bcc1434021803a0094018803305a600ec10981d5043213cc01e923d22ba00a40eb802100f100f600e802500660b4c01d86f50de60a1401e8111024609cc0d4403b8062428492b86f50de603dc142803d02d2044409d82af02d602940044033803a009401d82d30066428437a86f3021601bc08840338dfe00c436c8049042207d4361819b0f8642443f58383069600cc38d404985a6428437f86f50de60a1408581110e3601741a588e900f100ee00e80250062063c0f78205033600ec37a86f30216044409e805d01d2187a01dc01d004a081401881ef031e066c0dc81da80631b6400287e103160d2c37a8031005a076c78b82048063062c37a87e106961b640188f1703e2017a018c23900bd00b62c980a0804b0074012828102fa4ae40ce40258dea0a1485b4023803a04443798281000a00740fd86f302ee4c7402381f5011a0034164401d800e019403480f2800f00140e381c91b96083c03885af050a05d437a80c6800b3f4c00280070bc5001600e8005024d007600e8d830e0e001c1b786148043436c088401d800a008400e838b0c22183c55b8920803b0c9c01682d11fa6008c0108007003a0d542848253004a041c1c5880f07c200c436c82ed212200cea01828480633f4c00e81750492082c0e3820f12c2066c106834d0ed60a12016c0070309009618e81b7035e3d0a011c00706de24841aa8fd3101e144c003802107160f849b4850904a6001414280b90dea01941e58fad054a00fc44481310452027c0e440218a621c1c003836f0c25001e28991b31fa64f847e981a9000e007431f81a301a21b648cb82ef0d86076c0ec819c803b009400e804d0a261bac37e86ff156e0e2c87881cc803b0084029801c804300940268513004200b401180310046015c22e403187da0f841f380b704a602b405485f30292074453381e9049207c413581ff03b23dba011cde1004200b4012851300621c1c31f81bb0a72029c2f980228063144c0268025004201dc30c85f31b4e37840108025021200342a7402d804a0134289807715bd00862558025001a00941f98021096600b2010c4ab004a0fcc010801d009a144c02886fd0dfe490430d402d804a0fcc019805527ea12ac026804f02221bcc2848253054a00fc04c402382221bcc01d401d804a01340188021003a008c1f984ab193200dc02c804900aa013c0db81af00ce00b427380ed063e09b40368da480cf009401884ab001900b60d781b707e6005c08886f3005a165434084b900cd00b628482a51e9636a437c802d0fe603f202cc031006700941f98da68063009402c8dd108ba00cc01881b7035e))) (q (ReplayFast.packedGroup 5 0x600080111b9604443798029258a1fac00187a90d5207740a680df100e007c035400182221bcc0188dcb02221bcc37c87cb051e003401287a90016006c00080d8801b372c08886f300520a3c37c87cb0f0a4b143f5800b0036003401a8097100e08540e7400d9b96002c08886f300521be43e586c3258a1fac0068013100e0672006c0090016003414c802a8053083c08886f3047a044401486f3041e00b4018c6bf214100b600480611b96083c00588830226000c147801b005a06a41d186c1040900b68b480428053083c3548234804f00b404a80788047002411a4021801207aa00fc72301c1006e00d80151b96000c37c87cb003e08ec009803505be002407c836f0041007e6e5873b0fd6320c1648011100e09d200dc0790c9a09d200ac0290005002e00185930016017a007c003001e00540a2801b0fc2466444b836d007228bc09693e0802b003c3918003002a03840044015801e00dc0c586f50db21aa40e982350fc2065c9b9400f801e008c00180150dea042c0ac8008802b008c01b801f0db2023495c854d043a002410980cf002a08ca007c023021a00dc00f87010e4a06dc00781af1a560c74939813b011a1d842a68212804700dc00f86a9000604e42a68091011a044437a808e803f00dc035801101ce07ec03080030d52495c0ee925b027649cc10192b90dea06c200dc0030b261c8c09f811f0d024f82001c02300361aa40028dcb041209241148003003e0d1c392801b0dee1ccc44187d11076009c2cc82850b7a16fc93f93a5022e193c4c687591402064c08883a9061a19fc1a5820b038a241c17d81a8804f092400f80ab01e5008e01181c9003e092411480050412006c37b8dcb10de217c4419119004e0a5c0884027800a372c00d86f71112210c00f8725046210fc2cc864f0509008e354801a803f001400d86a900361bdc0018dcb003d000e01880330046000c01380930d060d1c06a818b00361f8444b834b14f241ec4e487c9028220bc10c801101623212001c0310066008c001811100f21934100801b0316072c10f81fd009500ce01880030222009c0c5803300f24c6c13b4033803600cc35482288067062c00d811108c600cc0d48237058600ec017868316c63b2a01dc6d91b96092c9ce8d6300fa050c6ba40338316118c00d86f70d12100442f899710de071c3558ac68063000c088801b006205d40fa85a9040100c600d8111031600c411880330452071c0a08be08067006c118818b064241ec0f087c70696217c47e86872046055a018c18b00360724116824500960842016c085041d00ae06580788007000c013c01b0d5205d2001c0030106) (q (ReplayFast.packedGroup 3 0xd1c7f481250436003a004c00900ea0002003c2570db2001c00a803e800f095c0044001801a000400386a900450006003800d00021aa411a8a0b040a4ae433f86f50dee08d400182af021601fc0a3400d8002001c00682dd0d520f2c00a8fb30f521fac0eb801700f224e432680210166073a006c001001a00440eb80030382037a008c013001a001c00880010036080c50581fb0f521bd435c818b05d601ac3e1819b25f9006e36c8de924361bd43e1818b0fd64894035400d800e00440ee800d00270afc0a6400d8dee1b640de80e306961f84035400784121b5c01780068003000c6e58001005e009c005c01d0419) (ReplayFast.packedGroup 1 0x3f4c00280070002000c0058095008201e2003c0010006372c04e400180021b643548007001207ac00690910006500c00c400d8002001c354800903d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35757 : (runProg 6 (evenMask 217) (s35757,get4 s35757 0) p35757).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h10 h28 h30 h46 h52 h54 h56 h64 h72 h75 h78 h84 h90 h107 h108 h120 h127
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35757 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,(R Z7823 u108 108),(R u1 Z3 1)⟩,⟨Z942,Z4624,Z942,Z942⟩,⟨Z1771,(R Z5391 u90 90),Z1771,Z1771⟩,⟨(R u121 Z2550 121),(R Z6893 u10 10),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R Z191 u84 84),Z3868,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1125,Z4820,Z1125,Z1125⟩,⟨Z1920,Z5582,Z1920,Z1920⟩,⟨(R u126 Z2815 126),(R Z7076 u10 10),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4162 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1372,(R Z5038 u78 78),Z1372,Z1372⟩,⟨(R Z2078 u72 72),Z5845,(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u126 Z3203 126),Z7325,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4344,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5178 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2342 u125 125),Z6722,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3455,(R Z7553 u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3691,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z982,Z4667,Z982,Z982⟩,⟨Z1820,Z5441,Z1820,Z1820⟩,⟨(R u52 Z2620 52),Z6926,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨Z265,Z4004,Z265,Z265⟩,⟨(R u71 Z1161 71),Z4881,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1954,Z5645,Z1954,Z1954⟩,⟨(R u56 (R u52 Z2885 52) 56),(R Z7122 u10 10),(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩⟩,⟨⟨Z546,Z4199,Z546,Z546⟩,⟨Z1447,(R (R Z5078 u84 84) u90 90),Z1447,Z1447⟩,⟨(R u121 Z2126 121),Z6057,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7383,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z779,Z4399,Z779,Z779⟩,⟨Z1651,Z5245,Z1651,Z1651⟩,⟨(R (R Z2426 u43 43) u63 63),Z6773,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3512,(R Z7594 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3738,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1053,(R Z4738 u78 78),Z1053,Z1053⟩,⟨Z1836,Z5492,Z1836,Z1836⟩,⟨(R u56 (R u52 Z2671 52) 56),(R Z6972 u28 28),(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4067 u78 78),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u56 Z1202 56),(R (R Z4919 u78 78) u84 84),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u7 Z1984 7),Z5715,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2948 57),(R Z7196 u75 75),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z609,(R Z4259 u90 90),Z609,Z609⟩,⟨(R Z1499 u125 125),(R Z5105 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),Z6271,(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123)⟩,⟨Z3341,(R Z7447 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z823 1),Z4488,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1700 65),(R Z5322 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2454,Z6812,Z2454,Z2454⟩,⟨Z3563,Z7654,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3806,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4771,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1876,Z5543,Z1876,Z1876⟩,⟨(R Z2743 u54 54),Z7024,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4126 u84 84) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),(R Z4971 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2021 71),Z5779,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3020 57),(R (R Z7279 u75 75) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z654,(R Z4292 u90 90),Z654,Z654⟩,⟨Z1581,(R Z5132 u84 84),Z1581,Z1581⟩,⟨(R Z2267 u43 43),(R Z6495 u28 28),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3390,Z7494,Z3390,Z3390⟩⟩,⟨⟨Z885,Z4540,Z885,Z885⟩,⟨Z1746,(R Z5352 u90 90),Z1746,Z1746⟩,⟨(R Z2502 u108 108),(R Z6865 u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3609,(R Z7742 u28 28),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3651,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z961,Z4635,Z961,Z961⟩,⟨(R Z1790 u43 43),(R Z5398 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u52 Z2576 52),(R (R Z6897 u10 10) u108 108),(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3876,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,Z4834,Z1129,Z1129⟩,⟨Z1924,Z5602,Z1924,Z1924⟩,⟨(R u56 Z2826 56),(R Z7084 u10 10),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4167 u84 84),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R Z1392 u75 75) u123 123),(R Z5049 u78 78),(R (R Z1392 u75 75) u123 123),(R (R Z1392 u75 75) u123 123)⟩,⟨(R (R Z2082 u72 72) u120 120),Z5858,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u126 Z3208 126),Z7332,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z740 71),Z4355,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1633,(R Z5185 u84 84),Z1633,Z1633⟩,⟨(R Z2347 u125 125),(R Z6735 u10 10),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3470,Z7572,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3708,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z991 u28 28),Z4680,(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R u52 Z1824 52),Z5448,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2652,Z6947,Z2652,Z2652⟩⟩,⟨⟨Z269,Z4024,Z269,Z269⟩,⟨(R u71 Z1169 71),Z4887,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1963,Z5664,Z1963,Z1963⟩,⟨(R u57 Z2935 57),(R (R Z7134 u10 10) u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z564,Z4227,Z564,Z564⟩,⟨(R Z1471 u30 30),(R (R Z5083 u84 84) u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2159 u10 10) u46 46),(R Z6106 u10 10),(R (R Z2159 u10 10) u46 46),(R (R Z2159 u10 10) u46 46)⟩,⟨(R u126 Z3303 126),Z7405,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z791,Z4415,Z791,Z791⟩,⟨Z1656,Z5290,Z1656,Z1656⟩,⟨(R u127 Z2430 127),Z6788,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3522,Z7613,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3753,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1060,(R Z4749 u78 78),Z1060,Z1060⟩,⟨Z1848,Z5501,Z1848,Z1848⟩,⟨(R u56 (R u52 Z2677 52) 56),(R Z6982 u28 28),(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4092 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R Z4939 u78 78) u90 90),(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨(R u7 Z1992 7),Z5738,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),(R (R Z7217 u28 28) u75 75),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z621,(R Z4264 u90 90),Z621,Z621⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5111 u84 84),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2253,Z6327,Z2253,Z2253⟩,⟨Z3355,Z7462,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z847 65),Z4496,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1706,(R Z5330 u90 90),Z1706,Z1706⟩,⟨Z2472,Z6822,Z2472,Z2472⟩,⟨Z3569,(R Z7678 u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z141,Z3827,Z141,Z141⟩,⟨Z1103,(R Z4787 u90 90),Z1103,Z1103⟩,⟨Z1894,Z5549,Z1894,Z1894⟩,⟨Z2755,(R (R (R Z7043 u10 10) u28 28) u75 75),Z2755,Z2755⟩⟩,⟨⟨(R u7 Z340 7),(R Z4132 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1282 u90 90),(R Z4977 u78 78),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2032,Z5819,Z2032,Z2032⟩,⟨(R (R Z3094 u28 28) u64 64),Z7301,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4305 u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u127 Z1586 127),(R Z5146 u84 84),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2316 u46 46),(R Z6546 u28 28),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3427,(R Z7502 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4559,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1753,(R Z5357 u90 90),Z1753,Z1753⟩,⟨(R Z2506 u108 108),Z6871,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3614,(R (R Z7755 u28 28) u108 108),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3670,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z968 u84 84),Z4644,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u107 Z1796 107),(R Z5410 u90 90),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2605,(R Z6909 u75 75),Z2605,Z2605⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3881,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),Z4847,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1937,Z5615,Z1937,Z1937⟩,⟨(R u56 Z2832 56),(R Z7100 u10 10),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4172 u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1430,(R Z5061 u84 84),Z1430,Z1430⟩,⟨(R u57 Z2102 57),Z6005,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u127 Z3246 127),(R Z7339 u108 108),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R Z754 u75 75),Z4370,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1638,(R Z5201 u90 90),Z1638,Z1638⟩,⟨(R u126 Z2386 126),(R Z6742 u10 10),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3489,Z7582,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3715,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1032,Z4703,Z1032,Z1032⟩,⟨(R u52 Z1828 52),Z5466,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R Z2661 u116 116) u123 123),Z6953,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4042,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u71 Z1175 71),Z4899,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1971,Z5680,Z1971,Z1971⟩,⟨(R u57 Z2939 57),(R Z7152 u10 10),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z589,Z4239,Z589,Z589⟩,⟨Z1484,(R Z5090 u84 84),Z1484,Z1484⟩,⟨Z2180,(R Z6122 u10 10),Z2180,Z2180⟩,⟨Z3319,Z7417,Z3319,Z3319⟩⟩,⟨⟨(R (R Z806 u72 72) u78 78),Z4447,(R (R Z806 u72 72) u78 78),(R (R Z806 u72 72) u78 78)⟩,⟨(R u1 Z1666 1),Z5305,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2434 107),(R Z6796 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3528,Z7620,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1073,(R Z4756 u84 84),Z1073,Z1073⟩,⟨(R Z1866 u108 108),Z5515,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 (R u52 Z2683 52) 56),(R Z6995 u28 28),(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4103 u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1235,(R (R Z4946 u78 78) u90 90),Z1235,Z1235⟩,⟨(R u7 Z1997 7),Z5764,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2965,(R Z7242 u75 75),Z2965,Z2965⟩⟩,⟨⟨Z638,(R Z4274 u90 90),Z638,Z638⟩,⟨Z1558,(R Z5120 u84 84),Z1558,Z1558⟩,⟨Z2257,Z6378,Z2257,Z2257⟩,⟨Z3373,(R Z7475 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z854 65),Z4516,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1724,(R Z5335 u90 90),Z1724,Z1724⟩,⟨(R (R Z2480 u46 46) u64 64),Z6833,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3575,(R Z7696 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z163,Z3854,Z163,Z163⟩,⟨Z1109,(R Z4794 u90 90),Z1109,Z1109⟩,⟨Z1900,Z5564,Z1900,Z1900⟩,⟨(R Z2766 u125 125),(R Z7057 u10 10),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4142 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1341,(R Z4989 u78 78),Z1341,Z1341⟩,⟨(R u56 Z2042 56),Z5826,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R Z3123 u108 108) u116 116),Z7309,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u7 Z707 7),Z4315,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1592 127),(R Z5155 u84 84),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2321,Z6577,Z2321,Z2321⟩,⟨Z3443,(R Z7512 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z915 u90 90),Z4568,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1757,(R Z5368 u90 90),Z1757,Z1757⟩,⟨(R u57 Z2518 57),(R Z6885 u10 10),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3618,Z7770,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3677,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u52 Z974 52),Z4656,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u107 Z1808 107),Z5421,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2611,Z6920,Z2611,Z2611⟩⟩,⟨⟨Z261,(R Z3978 u84 84),Z261,Z261⟩,⟨(R u7 Z1146 7),Z4861,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5634,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u127 Z2868 127),(R Z7109 u10 10),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4184 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1443 u90 90),(R (R Z5073 u84 84) u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u121 Z2119 121),(R Z6030 u10 10),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),(R Z7357 u28 28),(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨Z771,Z4382,Z771,Z771⟩,⟨Z1644,Z5217,Z1644,Z1644⟩,⟨Z2401,(R Z6758 u75 75),Z2401,Z2401⟩,⟨Z3501,(R Z7590 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3732,Z35,Z35⟩,⟨Z1046,Z4716,Z1046,Z1046⟩,⟨(R u52 Z1832 52),Z5483,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u56 (R u52 Z2667 52) 56),Z6962,(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4058 u78 78) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1193,(R (R Z4909 u78 78) u84 84),Z1193,Z1193⟩,⟨Z1975,Z5693,Z1975,Z1975⟩,⟨(R u57 Z2944 57),(R Z7176 u75 75),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z597 u75 75) u108 108),(R Z4254 u90 90),(R (R Z597 u75 75) u108 108),(R (R Z597 u75 75) u108 108)⟩,⟨(R Z1495 u125 125),(R Z5097 u84 84),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2187,Z6245,Z2187,Z2187⟩,⟨Z3328,Z7438,Z3328,Z3328⟩⟩,⟨⟨Z811,Z4455,Z811,Z811⟩,⟨(R u65 Z1692 65),(R Z5315 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2440 107),Z6806,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3534,Z7637,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3778,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,(R Z4762 u84 84),Z1077,Z1077⟩,⟨(R (R Z1870 u108 108) u116 116),Z5524,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2719,Z7010,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z331 71),(R Z4115 u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),(R Z4960 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2013 71),Z5772,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7259 u75 75),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4284 u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1577 u63 63),(R Z5127 u84 84),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2261,Z6449,Z2261,Z2261⟩,⟨Z3384,Z7489,Z3384,Z3384⟩⟩,⟨⟨Z875,Z4532,Z875,Z875⟩,⟨Z1739,(R Z5345 u90 90),Z1739,Z1739⟩,⟨Z2489,Z6849,Z2489,Z2489⟩,⟨Z3594,Z7718,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z182,Z3861,Z182,Z182⟩,⟨Z1119,Z4806,Z1119,Z1119⟩,⟨Z1909,Z5572,Z1909,Z1909⟩,⟨(R Z2771 u125 125),(R Z7063 u10 10),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4150 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1360,(R Z5010 u78 78),Z1360,Z1360⟩,⟨Z2052,Z5838,Z2052,Z2052⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),Z7320,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4331,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1598 127),(R Z5170 u84 84),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2332,Z6715,Z2332,Z2332⟩,⟨Z3449,(R Z7525 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z926,Z4576,Z926,Z926⟩,⟨Z1762,(R Z5376 u90 90),Z1762,Z1762⟩,⟨(R u121 Z2542 121),(R Z6889 u10 10),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3633,Z7784,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,(R Z7833 u108 108),(R u1 Z4 1)⟩,⟨Z943,Z4627,Z943,Z943⟩,⟨(R Z1787 u43 43),(R Z5392 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2551 121),(R Z6894 u10 10),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3873,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1126,Z4821,Z1126,Z1126⟩,⟨Z1921,Z5588,Z1921,Z1921⟩,⟨(R u126 Z2816 126),(R Z7077 u10 10),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4163 u84 84),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R Z1389 u123 123),(R Z5040 u78 78),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R (R Z2079 u72 72) u120 120),Z5848,(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨(R u126 Z3204 126),Z7326,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4347,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5179 u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2344 u125 125),Z6725,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3456,Z7567,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3692,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u52 Z983 52),Z4668,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u52 Z1821 52),Z5444,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2623 52),(R Z6928 u108 108),(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨Z266,Z4010,Z266,Z266⟩,⟨(R u71 Z1163 71),Z4883,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1955,Z5648,Z1955,Z1955⟩,⟨(R u56 Z2888 56),(R (R Z7131 u10 10) u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z551,Z4203,Z551,Z551⟩,⟨Z1461,(R (R Z5080 u84 84) u90 90),Z1461,Z1461⟩,⟨(R u121 Z2128 121),Z6059,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7384 u108 108),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z780,Z4403,Z780,Z780⟩,⟨Z1652,Z5256,Z1652,Z1652⟩,⟨(R (R Z2427 u43 43) u63 63),Z6781,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3517,(R Z7596 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1054,(R Z4744 u78 78),Z1054,Z1054⟩,⟨(R u52 Z1837 52),Z5494,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u56 (R u52 Z2672 52) 56),Z6973,(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4068 u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1203,(R Z4935 u78 78),Z1203,Z1203⟩,⟨(R u7 Z1986 7),Z5730,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2951 121),(R Z7201 u75 75),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z615,(R Z4260 u90 90),Z615,Z615⟩,⟨(R u126 Z1530 126),(R Z5107 u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R Z6310 u28 28),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123)⟩,⟨Z3351,(R Z7448 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z840 65),Z4490,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1701 65),(R Z5325 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2459,Z6817,Z2459,Z2459⟩,⟨Z3564,Z7672,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3808,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4782,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1879,Z5544,Z1879,Z1879⟩,⟨(R Z2744 u54 54),Z7026,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4127 u84 84) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),(R Z4972 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2022 71),Z5781,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3022 57),(R Z7280 u75 75),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z673 u10 10) u30 30),(R Z4295 u90 90),(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,⟨Z1582,(R Z5133 u84 84),Z1582,Z1582⟩,⟨Z2295,Z6509,Z2295,Z2295⟩,⟨Z3422,Z7495,Z3422,Z3422⟩⟩,⟨⟨Z887,Z4546,Z887,Z887⟩,⟨Z1749,(R Z5353 u90 90),Z1749,Z1749⟩,⟨(R Z2503 u108 108),Z6868,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3610,(R Z7743 u28 28),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3661,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z964 u84 84),Z4636,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1791 u43 43),(R Z5401 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2585 u54 54),(R Z6898 u10 10),(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3877,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),Z4836,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1925,Z5606,Z1925,Z1925⟩,⟨(R u56 Z2828 56),(R Z7089 u10 10),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4168 u84 84),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R Z1393 u75 75) u123 123),(R Z5052 u78 78),(R (R Z1393 u75 75) u123 123),(R (R Z1393 u75 75) u123 123)⟩,⟨Z2083,Z5864,Z2083,Z2083⟩,⟨(R u126 Z3209 126),(R Z7333 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4356,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1634,(R Z5188 u84 84),Z1634,Z1634⟩,⟨(R u126 Z2377 126),(R Z6737 u10 10),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3471,Z7577,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3710,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,Z4687,Z1023,Z1023⟩,⟨Z1825,Z5452,Z1825,Z1825⟩,⟨Z2655,Z6948,Z2655,Z2655⟩⟩,⟨⟨Z270,Z4028,Z270,Z270⟩,⟨(R u71 Z1171 71),Z4889,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1965,Z5665,Z1965,Z1965⟩,⟨(R u57 Z2936 57),(R (R Z7136 u10 10) u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z583,Z4231,Z583,Z583⟩,⟨(R Z1472 u30 30),(R (R Z5084 u84 84) u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2161 u10 10) u46 46),(R Z6111 u10 10),(R (R Z2161 u10 10) u46 46),(R (R Z2161 u10 10) u46 46)⟩,⟨(R u126 Z3306 126),Z7411,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z794,Z4416,Z794,Z794⟩,⟨Z1658,Z5296,Z1658,Z1658⟩,⟨Z2431,Z6793,Z2431,Z2431⟩,⟨Z3524,Z7617,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3754,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1067,(R Z4751 u84 84),Z1067,Z1067⟩,⟨Z1851,Z5504,Z1851,Z1851⟩,⟨(R u56 (R u52 Z2678 52) 56),Z6983,(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4096 u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1232 u72 72) u120 120),(R (R Z4940 u78 78) u90 90),(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,⟨(R u7 Z1993 7),Z5741,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),(R Z7221 u75 75),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z623,(R Z4267 u90 90),Z623,Z623⟩,⟨Z1553,(R Z5113 u84 84),Z1553,Z1553⟩,⟨Z2254,Z6329,Z2254,Z2254⟩,⟨Z3357,Z7463,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z849 65),Z4500,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,(R Z5332 u90 90),Z1712,Z1712⟩,⟨(R (R Z2475 u46 46) u64 64),Z6823,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3570,(R Z7690 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z158,Z3829,Z158,Z158⟩,⟨Z1105,(R Z4791 u90 90),Z1105,Z1105⟩,⟨Z1895,Z5559,Z1895,Z1895⟩,⟨Z2757,(R (R Z7047 u10 10) u75 75),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z341 7),(R Z4135 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z4985 u78 78),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u56 Z2036 56),Z5821,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u123 123),Z7306,(R (R (R Z3118 u108 108) u116 116) u123 123),(R (R (R Z3118 u108 108) u116 116) u123 123)⟩⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R Z4306 u90 90),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨(R u127 Z1588 127),(R Z5150 u84 84),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2318 u46 46),(R Z6547 u28 28),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3428,Z7503,Z3428,Z3428⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4560,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1754,(R Z5361 u90 90),Z1754,Z1754⟩,⟨Z2507,Z6873,Z2507,Z2507⟩,⟨Z3615,(R Z7756 u28 28),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3671,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z969,Z4651,Z969,Z969⟩,⟨Z1797,(R Z5413 u90 90),Z1797,Z1797⟩,⟨(R Z2607 u116 116),(R Z6911 u75 75),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3914,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),Z4852,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5626,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u127 Z2862 127),(R Z7101 u10 10),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4176 u84 84),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1439,(R Z5063 u84 84),Z1439,Z1439⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6006,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u127 Z3247 127),Z7347,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z758,Z4371,Z758,Z758⟩,⟨Z1640,(R Z5202 u90 90),Z1640,Z1640⟩,⟨(R u126 Z2388 126),(R (R Z6744 u10 10) u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3491,Z7583,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3725,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1038,Z4704,Z1038,Z1038⟩,⟨Z1829,Z5467,Z1829,Z1829⟩,⟨(R (R Z2663 u116 116) u123 123),Z6959,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4044,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1177,(R (R (R Z4905 u78 78) u84 84) u90 90),Z1177,Z1177⟩,⟨Z1972,Z5685,Z1972,Z1972⟩,⟨(R u57 Z2940 57),(R Z7158 u10 10),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z594 u75 75) u108 108),Z4245,(R (R Z594 u75 75) u108 108),(R (R Z594 u75 75) u108 108)⟩,⟨Z1485,(R Z5092 u84 84),Z1485,Z1485⟩,⟨(R Z2183 u108 108),(R Z6127 u10 10),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3321,(R Z7424 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R (R Z808 u72 72) u78 78),Z4448,(R (R Z808 u72 72) u78 78),(R (R Z808 u72 72) u78 78)⟩,⟨(R u1 Z1672 1),Z5308,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u127 Z2435 127),Z6797,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3530,Z7622,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1074,(R Z4758 u84 84),Z1074,Z1074⟩,⟨(R Z1867 u116 116),Z5516,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u56 (R u52 Z2684 52) 56),(R Z6996 u28 28),(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4107 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1239 57),(R (R Z4947 u78 78) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2007 71),Z5766,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7251 u28 28) u75 75),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z641,(R Z4275 u90 90),Z641,Z641⟩,⟨Z1564,(R Z5121 u84 84),Z1564,Z1564⟩,⟨Z2258,(R Z6410 u28 28),Z2258,Z2258⟩,⟨Z3375,Z7476,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z856 65),Z4524,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1729,(R Z5338 u90 90),Z1729,Z1729⟩,⟨Z2482,Z6834,Z2482,Z2482⟩,⟨Z3589,Z7699,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z164,Z3858,Z164,Z164⟩,⟨Z1114,(R Z4797 u90 90),Z1114,Z1114⟩,⟨Z1902,Z5566,Z1902,Z1902⟩,⟨(R Z2767 u125 125),(R (R Z7058 u10 10) u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z387,(R Z4144 u84 84),Z387,Z387⟩,⟨Z1353,(R Z4995 u78 78),Z1353,Z1353⟩,⟨(R u56 Z2044 56),Z5828,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7310 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z710 7),Z4319,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1594 127),(R Z5166 u84 84),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2323,Z6579,Z2323,Z2323⟩,⟨Z3445,Z7513,Z3445,Z3445⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z4570,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1758,(R Z5371 u90 90),Z1758,Z1758⟩,⟨(R u121 Z2535 121),(R Z6886 u10 10),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3619,Z7776,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3679,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z976,Z4659,Z976,Z976⟩,⟨Z1814,Z5427,Z1814,Z1814⟩,⟨(R Z2612 u116 116),Z6921,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z262,(R Z3980 u84 84),Z262,Z262⟩,⟨(R u7 Z1148 7),Z4863,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5636,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u127 Z2869 127),(R Z7112 u10 10),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4191 u90 90),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5074 u84 84) u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6031 u10 10),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),(R Z7359 u28 28),(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨Z774,Z4383,Z774,Z774⟩,⟨Z1646,Z5220,Z1646,Z1646⟩,⟨Z2403,Z6767,Z2403,Z2403⟩,⟨Z3503,(R Z7591 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1047,(R (R Z4733 u78 78) u84 84),Z1047,Z1047⟩,⟨Z1833,Z5486,Z1833,Z1833⟩,⟨(R u52 Z2668 52),Z6964,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4060 u78 78) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u56 Z1195 56),(R (R Z4911 u78 78) u84 84),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z1976,Z5696,Z1976,Z1976⟩,⟨(R u57 Z2945 57),(R (R Z7178 u28 28) u75 75),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z599,(R Z4255 u90 90),Z599,Z599⟩,⟨(R Z1496 u125 125),(R Z5098 u84 84),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2188 u108 108),Z6247,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3331,Z7439,Z3331,Z3331⟩⟩,⟨⟨(R u1 Z814 1),Z4462,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),(R Z5319 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u127 Z2441 127),Z6807,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3545,Z7638,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3782,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,(R Z4763 u84 84),Z1079,Z1079⟩,⟨Z1871,Z5525,Z1871,Z1871⟩,⟨Z2735,Z7016,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z332 71),(R Z4116 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1253 57),(R Z4961 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u71 Z2016 71),Z5774,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7266 u75 75),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4287 u90 90),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R Z1578 u63 63),(R Z5128 u84 84),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2262,Z6469,Z2262,Z2262⟩,⟨Z3385,Z7490,Z3385,Z3385⟩⟩,⟨⟨Z877,Z4535,Z877,Z877⟩,⟨Z1740,(R Z5346 u90 90),Z1740,Z1740⟩,⟨Z2495,Z6850,Z2495,Z2495⟩,⟨Z3595,(R Z7719 u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3863,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1121,Z4811,Z1121,Z1121⟩,⟨Z1911,Z5573,Z1911,Z1911⟩,⟨(R u126 Z2803 126),(R Z7070 u10 10),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4151 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),(R Z5019 u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2058,Z5839,Z2058,Z2058⟩,⟨(R u126 Z3200 126),Z7321,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4332,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1600,(R Z5172 u84 84),Z1600,Z1600⟩,⟨Z2334,Z6717,Z2334,Z2334⟩,⟨Z3451,(R Z7530 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z935,Z4582,Z935,Z935⟩,⟨Z1763,(R Z5377 u90 90),Z1763,Z1763⟩,⟨(R u121 Z2544 121),(R Z6890 u10 10),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3635,Z7786,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,Z7836,(R u1 Z5 1)⟩,⟨Z954,Z4628,Z954,Z954⟩,⟨Z1788,(R Z5395 u90 90),Z1788,Z1788⟩,⟨Z2556,(R Z6895 u10 10),Z2556,Z2556⟩⟩,⟨⟨Z194,Z3874,Z194,Z194⟩,⟨Z1127,Z4824,Z1127,Z1127⟩,⟨Z1922,Z5591,Z1922,Z1922⟩,⟨(R u126 Z2818 126),(R (R Z7078 u10 10) u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z470,(R Z4164 u84 84),Z470,Z470⟩,⟨(R (R Z1390 u75 75) u123 123),(R Z5042 u78 78),(R (R Z1390 u75 75) u123 123),(R (R Z1390 u75 75) u123 123)⟩,⟨(R (R Z2080 u72 72) u120 120),Z5853,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u126 Z3206 126),Z7327,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z733 71),Z4348,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5181 u84 84),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2345 u125 125),(R (R Z6731 u10 10) u75 75),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3458,(R Z7568 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3696,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u52 Z986 52),Z4675,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1822,Z5446,Z1822,Z1822⟩,⟨Z2632,Z6940,Z2632,Z2632⟩⟩,⟨⟨Z267,Z4022,Z267,Z267⟩,⟨(R u71 Z1165 71),Z4884,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1956,Z5655,Z1956,Z1956⟩,⟨(R u56 (R u52 Z2897 52) 56),(R (R Z7132 u10 10) u28 28),(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩⟩,⟨⟨Z553,Z4211,Z553,Z553⟩,⟨(R Z1469 u30 30),(R (R Z5081 u84 84) u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2136,Z6079,Z2136,Z2136⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7388 u108 108),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z783,Z4407,Z783,Z783⟩,⟨Z1654,Z5266,Z1654,Z1654⟩,⟨(R u107 Z2428 107),(R Z6783 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3519,Z7599,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3741,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1056,(R Z4746 u78 78),Z1056,Z1056⟩,⟨(R u52 Z1838 52),Z5497,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u56 (R u52 Z2673 52) 56),Z6974,(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4080 u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1210,(R (R Z4937 u78 78) u90 90),Z1210,Z1210⟩,⟨(R u7 Z1987 7),Z5732,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2952 121),(R Z7203 u75 75),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z618,(R Z4262 u90 90),Z618,Z618⟩,⟨(R u126 Z1535 126),(R Z5108 u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R Z6311 u28 28),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123)⟩,⟨Z3352,(R Z7452 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z843 65),Z4492,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),(R Z5327 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2461,Z6818,Z2461,Z2461⟩,⟨Z3566,Z7673,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3809,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4785 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1888,Z5545,Z1888,Z1888⟩,⟨Z2748,(R (R Z7038 u10 10) u75 75),Z2748,Z2748⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4128 u84 84) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1279 121),(R Z4973 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2023 71),Z5784,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),(R (R Z7283 u75 75) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z674 u10 10) u46 46),(R Z4299 u90 90),(R (R Z674 u10 10) u46 46),(R (R Z674 u10 10) u46 46)⟩,⟨(R u127 Z1583 127),(R Z5134 u84 84),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2310,Z6510,Z2310,Z2310⟩,⟨Z3424,Z7500,Z3424,Z3424⟩⟩,⟨⟨Z897,Z4547,Z897,Z897⟩,⟨Z1750,(R Z5355 u90 90),Z1750,Z1750⟩,⟨Z2504,Z6869,Z2504,Z2504⟩,⟨Z3611,(R Z7748 u28 28),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3663,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z966 u84 84),Z4642,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u107 Z1793 107),(R Z5403 u90 90),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2592,(R Z6900 u10 10),Z2592,Z2592⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3878,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),Z4839,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1928,Z5610,Z1928,Z1928⟩,⟨(R u56 Z2829 56),(R Z7095 u10 10),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4170 u84 84),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1426,(R (R Z5057 u84 84) u90 90),Z1426,Z1426⟩,⟨(R u57 Z2089 57),Z5977,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7334,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4362,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1635,(R Z5196 u90 90),Z1635,Z1635⟩,⟨(R u126 Z2380 126),(R (R Z6738 u10 10) u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3472,(R Z7578 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3712,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1025,Z4688,Z1025,Z1025⟩,⟨(R u52 Z1826 52),Z5459,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2658,(R Z6949 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z271,Z4036,Z271,Z271⟩,⟨(R u71 Z1172 71),Z4890,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1966,Z5666,Z1966,Z1966⟩,⟨(R u57 Z2937 57),(R Z7139 u10 10),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z584,Z4235,Z584,Z584⟩,⟨Z1475,(R (R Z5086 u84 84) u90 90),Z1475,Z1475⟩,⟨(R (R Z2162 u10 10) u46 46),(R Z6114 u10 10),(R (R Z2162 u10 10) u46 46),(R (R Z2162 u10 10) u46 46)⟩,⟨Z3317,(R Z7413 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z803,Z4427,Z803,Z803⟩,⟨Z1659,Z5298,Z1659,Z1659⟩,⟨(R u107 Z2432 107),Z6794,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3525,Z7618,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1070,(R Z4754 u84 84),Z1070,Z1070⟩,⟨Z1857,Z5509,Z1857,Z1857⟩,⟨(R u56 (R u52 Z2679 52) 56),Z6986,(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4099 u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R Z4942 u78 78) u90 90),(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,⟨(R u7 Z1995 7),Z5745,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),(R (R Z7228 u28 28) u75 75),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z625,(R Z4271 u90 90),Z625,Z625⟩,⟨Z1554,(R Z5115 u84 84),Z1554,Z1554⟩,⟨Z2255,Z6354,Z2255,Z2255⟩,⟨Z3359,Z7468,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z851 65),Z4506,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1713,(R Z5333 u90 90),Z1713,Z1713⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6829 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3572,(R Z7691 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z161,Z3830,Z161,Z161⟩,⟨Z1107,(R Z4792 u90 90),Z1107,Z1107⟩,⟨Z1897,Z5560,Z1897,Z1897⟩,⟨Z2758,(R (R (R Z7049 u10 10) u75 75) u108 108),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z342 7),(R Z4136 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1311 u10 10) u28 28) u30 30),(R Z4986 u78 78),(R (R (R Z1311 u10 10) u28 28) u30 30),(R (R (R Z1311 u10 10) u28 28) u30 30)⟩,⟨(R u56 Z2038 56),Z5823,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R Z3120 u108 108) u123 123),Z7307,(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),(R Z4307 u90 90),(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨(R u127 Z1589 127),(R Z5151 u84 84),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2319 u46 46),(R Z6551 u28 28),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3430,Z7506,Z3430,Z3430⟩⟩,⟨⟨(R Z913 u84 84),Z4562,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1755,(R Z5363 u90 90),Z1755,Z1755⟩,⟨(R u57 Z2509 57),(R Z6874 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3616,(R Z7758 u28 28),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3672,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z971,Z4652,Z971,Z971⟩,⟨(R u107 Z1799 107),Z5418,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2608 u116 116),Z6918,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3955,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),Z4853,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1947 u54 54),Z5630,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u127 Z2865 127),(R Z7107 u10 10),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z499,(R Z4181 u84 84),Z499,Z499⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5067 u84 84),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u121 Z2115 121),Z6007,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 Z3257 127),(R Z7349 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z768,Z4372,Z768,Z768⟩,⟨Z1641,(R Z5203 u90 90),Z1641,Z1641⟩,⟨(R u126 Z2391 126),(R Z6752 u75 75),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3498,(R Z7588 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3727,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1041,Z4714,Z1041,Z1041⟩,⟨(R u52 Z1830 52),Z5471,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R (R Z2664 u116 116) u123 123),Z6960,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4052 u78 78) u84 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1182,(R (R Z4907 u78 78) u84 84),Z1182,Z1182⟩,⟨Z1973,Z5687,Z1973,Z1973⟩,⟨(R u57 Z2941 57),(R (R Z7159 u10 10) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z595 u75 75) u108 108),Z4247,(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨Z1487,(R Z5095 u84 84),Z1487,Z1487⟩,⟨(R Z2185 u108 108),(R (R Z6131 u10 10) u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3322,Z7428,Z3322,Z3322⟩⟩,⟨⟨(R Z809 u72 72),Z4451,(R Z809 u72 72),(R Z809 u72 72)⟩,⟨(R u1 Z1675 1),(R Z5313 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u127 Z2437 127),Z6800,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3531,(R Z7623 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1075,(R Z4760 u84 84),Z1075,Z1075⟩,⟨(R (R Z1868 u108 108) u116 116),Z5519,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u56 (R u52 Z2685 52) 56),(R Z7000 u28 28),(R u56 (R u52 Z2685 52) 56),(R u56 (R u52 Z2685 52) 56)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4108 u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1242 57),(R (R Z4950 u78 78) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2010 71),Z5768,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7254 u28 28) u75 75),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z644,(R Z4282 u90 90),Z644,Z644⟩,⟨Z1565,(R Z5122 u84 84),Z1565,Z1565⟩,⟨Z2259,(R Z6411 u28 28),Z2259,Z2259⟩,⟨Z3378,Z7478,Z3378,Z3378⟩⟩,⟨⟨Z859,Z4528,Z859,Z859⟩,⟨Z1734,(R Z5342 u90 90),Z1734,Z1734⟩,⟨Z2484,Z6838,Z2484,Z2484⟩,⟨Z3591,Z7706,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z165,Z3859,Z165,Z165⟩,⟨Z1116,Z4801,Z1116,Z1116⟩,⟨Z1903,Z5568,Z1903,Z1903⟩,⟨(R Z2769 u125 125),(R Z7059 u10 10),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4147 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1355,(R Z4996 u78 78),Z1355,Z1355⟩,⟨(R u56 Z2046 56),Z5830,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7314,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z713 7),Z4324,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1595 127),(R Z5167 u84 84),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2325,Z6653,Z2325,Z2325⟩,⟨Z3446,Z7516,Z3446,Z3446⟩⟩,⟨⟨Z917,Z4571,Z917,Z917⟩,⟨Z1760,(R Z5374 u90 90),Z1760,Z1760⟩,⟨(R u121 Z2538 121),(R Z6887 u10 10),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3620,Z7782,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u52 Z977 52),Z4660,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1818,Z5429,Z1818,Z1818⟩,⟨Z2613,(R Z6922 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z263,(R Z3986 u90 90),Z263,Z263⟩,⟨(R u7 Z1149 7),Z4866,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1951,Z5638,Z1951,Z1951⟩,⟨(R Z2874 u120 120),(R (R Z7114 u10 10) u108 108),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4192 u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1445 u84 84),(R (R Z5076 u84 84) u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6049,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7364,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z777,Z4384,Z777,Z777⟩,⟨Z1649,Z5233,Z1649,Z1649⟩,⟨(R Z2423 u43 43),Z6770,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3505,(R Z7592 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1049,(R Z4736 u78 78),Z1049,Z1049⟩,⟨(R u52 Z1834 52),Z5488,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2669 52),Z6965,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4064 u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u56 Z1197 56),(R (R Z4914 u78 78) u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z1977,Z5700,Z1977,Z1977⟩,⟨(R u57 Z2946 57),(R Z7182 u75 75),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z602,(R Z4256 u90 90),Z602,Z602⟩,⟨(R Z1497 u125 125),(R Z5100 u84 84),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u107 Z2226 107),Z6269,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3333,Z7443,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z817 1),Z4463,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),(R Z5320 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z6808 u28 28),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3546,(R Z7646 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3783,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R Z4764 u84 84),Z1082,Z1082⟩,⟨Z1873,Z5530,Z1873,Z1873⟩,⟨(R Z2740 u54 54),Z7022,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R Z4123 u84 84),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u57 Z1254 57),(R Z4964 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u71 Z2018 71),Z5775,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7272 u75 75),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4288 u90 90),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1579 u63 63),(R Z5130 u84 84),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2264 u43 43),Z6470,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3386,(R Z7491 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z879,Z4536,Z879,Z879⟩,⟨Z1741,(R Z5347 u90 90),Z1741,Z1741⟩,⟨Z2500,Z6863,Z2500,Z2500⟩,⟨Z3596,(R Z7734 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3864,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1123,Z4813,Z1123,Z1123⟩,⟨Z1914,Z5575,Z1914,Z1914⟩,⟨(R u126 Z2806 126),(R (R Z7072 u10 10) u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4152 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),(R Z5034 u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2061,Z5841,Z2061,Z2061⟩,⟨(R u126 Z3201 126),(R Z7322 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4339,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1606,(R Z5173 u84 84),Z1606,Z1606⟩,⟨Z2336,Z6719,Z2336,Z2336⟩,⟨Z3452,Z7533,Z3452,Z3452⟩⟩,⟨⟨Z938,Z4583,Z938,Z938⟩,⟨Z1765,(R Z5380 u90 90),Z1765,Z1765⟩,⟨(R u121 Z2547 121),(R (R Z6891 u10 10) u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3641,(R Z7787 u108 108),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,(R Z7845 u108 108),(R u1 Z6 1)⟩,⟨Z958,Z4631,Z958,Z958⟩,⟨(R Z1789 u43 43),(R Z5397 u90 90),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2560,(R Z6896 u10 10),Z2560,Z2560⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3875,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1128,Z4832,Z1128,Z1128⟩,⟨Z1923,Z5596,Z1923,Z1923⟩,⟨Z2825,(R Z7083 u10 10),Z2825,Z2825⟩⟩,⟨⟨Z481,(R Z4166 u84 84),Z481,Z481⟩,⟨(R (R Z1391 u75 75) u123 123),(R Z5045 u78 78),(R (R Z1391 u75 75) u123 123),(R (R Z1391 u75 75) u123 123)⟩,⟨(R (R Z2081 u72 72) u120 120),Z5855,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u126 Z3207 126),Z7331,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z739 71),Z4352,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5183 u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2346 u125 125),(R Z6733 u10 10),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3469,Z7571,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3707,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u52 Z989 52),Z4679,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1823,Z5447,Z1823,Z1823⟩,⟨Z2651,Z6941,Z2651,Z2651⟩⟩,⟨⟨Z268,Z4023,Z268,Z268⟩,⟨(R u71 Z1167 71),Z4885,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1957,Z5661,Z1957,Z1957⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R (R Z7133 u10 10) u28 28) u108 108),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨Z555,Z4223,Z555,Z555⟩,⟨(R Z1470 u30 30),(R (R Z5082 u84 84) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2157 u46 46),Z6081,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3302 126),Z7399,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z790,Z4414,Z790,Z790⟩,⟨Z1655,Z5275,Z1655,Z1655⟩,⟨Z2429,Z6787,Z2429,Z2429⟩,⟨Z3521,Z7612,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3750,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1058,(R Z4747 u78 78),Z1058,Z1058⟩,⟨Z1845,Z5499,Z1845,Z1845⟩,⟨(R u52 Z2675 52),Z6976,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4084 u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R Z4938 u78 78) u90 90),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u7 Z1990 7),Z5736,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),(R Z7209 u75 75),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z620,(R Z4263 u90 90),Z620,Z620⟩,⟨(R u126 Z1541 126),(R Z5109 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u123 123),Z6325,(R (R u107 (R Z2241 u75 75) 107) u123 123),(R (R u107 (R Z2241 u75 75) 107) u123 123)⟩,⟨Z3353,Z7455,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z845 65),Z4494,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),(R Z5328 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2463,Z6820,Z2463,Z2463⟩,⟨Z3568,(R Z7674 u108 108),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3823,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4786 u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1893,Z5546,Z1893,Z1893⟩,⟨Z2749,(R (R Z7042 u10 10) u75 75),Z2749,Z2749⟩⟩,⟨⟨(R u7 Z339 7),(R Z4131 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1280 121),(R Z4974 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2030,Z5817,Z2030,Z2030⟩,⟨Z3071,(R Z7297 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),(R Z4300 u90 90),(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨Z1585,(R Z5136 u84 84),Z1585,Z1585⟩,⟨Z2313,(R Z6545 u28 28),Z2313,Z2313⟩,⟨Z3425,Z7501,Z3425,Z3425⟩⟩,⟨⟨Z909,Z4548,Z909,Z909⟩,⟨Z1752,(R Z5356 u90 90),Z1752,Z1752⟩,⟨(R Z2505 u108 108),(R Z6870 u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3613,(R Z7754 u28 28),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3668,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z967 u84 84),Z4643,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1794,(R Z5406 u90 90),Z1794,Z1794⟩,⟨Z2596,(R Z6905 u75 75),Z2596,Z2596⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3879,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),Z4842,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1931,Z5611,Z1931,Z1931⟩,⟨(R u56 Z2831 56),(R (R Z7097 u10 10) u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4171 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1427,(R Z5059 u84 84),Z1427,Z1427⟩,⟨(R u57 Z2100 57),Z6001,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 Z3245 127),Z7337,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u71 Z751 71),Z4364,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1637,(R Z5198 u90 90),Z1637,Z1637⟩,⟨(R u126 Z2382 126),(R Z6741 u10 10),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3488,Z7581,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3713,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1028,Z4695,Z1028,Z1028⟩,⟨Z1827,Z5462,Z1827,Z1827⟩,⟨(R (R Z2660 u116 116) u123 123),Z6950,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨Z292,Z4041,Z292,Z292⟩,⟨(R u71 Z1174 71),Z4892,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1968,Z5670,Z1968,Z1968⟩,⟨(R u57 Z2938 57),(R Z7146 u10 10),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z586,Z4236,Z586,Z586⟩,⟨Z1476,(R Z5088 u84 84),Z1476,Z1476⟩,⟨Z2171,(R Z6119 u10 10),Z2171,Z2171⟩,⟨Z3318,Z7416,Z3318,Z3318⟩⟩,⟨⟨(R (R Z805 u72 72) u78 78),Z4439,(R (R Z805 u72 72) u78 78),(R (R Z805 u72 72) u78 78)⟩,⟨(R u1 Z1663 1),Z5301,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z6795,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3527,(R Z7619 u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3757,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1072,(R Z4755 u84 84),Z1072,Z1072⟩,⟨(R (R Z1865 u108 108) u116 116),Z5513,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u52 Z2681 52),(R Z6993 u28 28),(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4100 u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R Z4945 u78 78) u90 90),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u7 Z1996 7),Z5762,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7232 u75 75),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z637,(R Z4272 u90 90),Z637,Z637⟩,⟨Z1556,(R Z5117 u84 84),Z1556,Z1556⟩,⟨Z2256,Z6359,Z2256,Z2256⟩,⟨Z3372,Z7474,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z853 65),Z4508,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1723,(R Z5334 u90 90),Z1723,Z1723⟩,⟨(R (R Z2478 u46 46) u64 64),Z6830,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3574,(R Z7692 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z162,Z3833,Z162,Z162⟩,⟨Z1108,(R Z4793 u90 90),Z1108,Z1108⟩,⟨Z1899,Z5562,Z1899,Z1899⟩,⟨Z2761,(R Z7056 u10 10),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z343 7),(R Z4138 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1314 u10 10) u28 28) u30 30),(R Z4987 u78 78),(R (R (R Z1314 u10 10) u28 28) u30 30),(R (R (R Z1314 u10 10) u28 28) u30 30)⟩,⟨Z2041,Z5824,Z2041,Z2041⟩,⟨(R (R (R Z3121 u108 108) u116 116) u123 123),Z7308,(R (R (R Z3121 u108 108) u116 116) u123 123),(R (R (R Z3121 u108 108) u116 116) u123 123)⟩⟩,⟨⟨Z705,(R Z4308 u90 90),Z705,Z705⟩,⟨Z1591,(R Z5152 u84 84),Z1591,Z1591⟩,⟨(R Z2320 u46 46),(R (R Z6555 u28 28) u108 108),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3441,Z7507,Z3441,Z3441⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4564,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1756,(R Z5367 u90 90),Z1756,Z1756⟩,⟨(R u57 Z2512 57),(R (R Z6884 u10 10) u75 75),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3617,(R Z7762 u28 28),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3675,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z973,Z4655,Z973,Z973⟩,⟨(R u107 Z1805 107),Z5419,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2610 u116 116),Z6919,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z247,Z3966,Z247,Z247⟩,⟨(R u7 Z1145 7),Z4857,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5632,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u127 Z2866 127),(R (R Z7108 u10 10) u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z514,(R Z4182 u84 84),Z514,Z514⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5071 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2117 121),(R Z6029 u10 10),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),(R Z7356 u28 28),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨Z770,Z4379,Z770,Z770⟩,⟨Z1643,(R Z5206 u90 90),Z1643,Z1643⟩,⟨(R Z2396 u78 78),(R Z6755 u75 75),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3500,(R Z7589 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3729,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1044,Z4715,Z1044,Z1044⟩,⟨Z1831,Z5482,Z1831,Z1831⟩,⟨(R Z2665 u123 123),(R Z6961 u28 28),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4055 u78 78),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u56 Z1191 56),(R (R Z4908 u78 78) u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z1974,Z5691,Z1974,Z1974⟩,⟨(R u57 Z2943 57),(R Z7174 u75 75),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),Z4248,(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1490,(R Z5096 u84 84),Z1490,Z1490⟩,⟨(R Z2186 u108 108),Z6233,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3326,(R Z7434 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R Z810 u72 72) u78 78),Z4452,(R (R Z810 u72 72) u78 78),(R (R Z810 u72 72) u78 78)⟩,⟨(R u65 Z1689 65),(R Z5314 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z6805,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3533,Z7635,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,(R Z4761 u84 84),Z1076,Z1076⟩,⟨(R (R Z1869 u108 108) u116 116),Z5522,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u52 Z2686 52),Z7003,(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4114 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1245 57),(R Z4952 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2012 71),Z5769,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7256 u28 28) u75 75),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4283 u90 90),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1574,(R Z5125 u84 84),Z1574,Z1574⟩,⟨Z2260,Z6426,Z2260,Z2260⟩,⟨Z3382,Z7482,Z3382,Z3382⟩⟩,⟨⟨Z864,Z4531,Z864,Z864⟩,⟨Z1735,(R Z5344 u90 90),Z1735,Z1735⟩,⟨Z2488,(R Z6842 u28 28),Z2488,Z2488⟩,⟨Z3593,Z7712,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z166,Z3860,Z166,Z166⟩,⟨Z1118,Z4803,Z1118,Z1118⟩,⟨Z1905,Z5570,Z1905,Z1905⟩,⟨(R Z2770 u125 125),(R Z7062 u10 10),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4148 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1358,(R Z5000 u78 78),Z1358,Z1358⟩,⟨(R u56 Z2047 56),Z5833,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7316 u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z714 7),Z4328,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1597 127),(R Z5168 u84 84),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2328,(R Z6713 u10 10),Z2328,Z2328⟩,⟨Z3447,Z7521,Z3447,Z3447⟩⟩,⟨⟨Z924,Z4575,Z924,Z924⟩,⟨Z1761,(R Z5375 u90 90),Z1761,Z1761⟩,⟨(R u121 Z2541 121),(R Z6888 u10 10),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3632,(R Z7783 u108 108),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u52 Z980 52),Z4666,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1819,Z5437,Z1819,Z1819⟩,⟨(R u52 Z2619 52),Z6924,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨Z264,Z3992,Z264,Z264⟩,⟨(R u71 Z1158 71),Z4877,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1952,Z5641,Z1952,Z1952⟩,⟨(R u56 (R u52 Z2884 52) 56),(R (R Z7118 u10 10) u28 28),(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩⟩,⟨⟨(R Z519 u43 43),Z4195,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5077 u84 84) u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6054,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7371,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z778,Z4391,Z778,Z778⟩,⟨Z1650,Z5241,Z1650,Z1650⟩,⟨(R Z2425 u63 63),Z6772,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3506,(R (R Z7593 u28 28) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3737,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1051,(R Z4737 u78 78),Z1051,Z1051⟩,⟨(R u52 Z1835 52),Z5489,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 Z2670 52),Z6971,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4066 u78 78),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u56 Z1200 56),(R (R Z4916 u78 78) u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u7 Z1981 7),Z5703,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),(R Z7187 u75 75),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z605,(R Z4258 u90 90),Z605,Z605⟩,⟨(R Z1498 u125 125),(R Z5103 u84 84),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6270,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3335,(R Z7446 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u1 Z819 1),Z4464,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1698 65),(R Z5321 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 (R u107 Z2446 107) 127),Z6809,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3547,(R Z7647 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3801,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R Z4766 u84 84),Z1088,Z1088⟩,⟨Z1874,Z5540,Z1874,Z1874⟩,⟨(R Z2741 u54 54),(R Z7023 u108 108),(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4124 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1274 121),(R Z4967 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2019 71),Z5777,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7278 u75 75),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z651,(R Z4291 u90 90),Z651,Z651⟩,⟨Z1580,(R Z5131 u84 84),Z1580,Z1580⟩,⟨(R Z2266 u43 43),Z6471,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3388,Z7492,Z3388,Z3388⟩⟩,⟨⟨Z882,Z4539,Z882,Z882⟩,⟨Z1743,(R Z5350 u90 90),Z1743,Z1743⟩,⟨(R Z2501 u108 108),Z6864,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3608,(R Z7735 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3866,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1124,Z4814,Z1124,Z1124⟩,⟨Z1919,Z5579,Z1919,Z1919⟩,⟨(R u126 Z2807 126),(R Z7073 u10 10),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4160 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1369,(R Z5037 u78 78),Z1369,Z1369⟩,⟨Z2067,Z5843,Z2067,Z2067⟩,⟨(R u126 Z3202 126),Z7324,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4340,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1614,(R Z5176 u84 84),Z1614,Z1614⟩,⟨Z2339,Z6720,Z2339,Z2339⟩,⟨Z3454,Z7552,Z3454,Z3454⟩⟩,⟨⟨Z940,Z4584,Z940,Z940⟩,⟨Z1766,(R Z5390 u90 90),Z1766,Z1766⟩,⟨(R u121 Z2548 121),(R Z6892 u10 10),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3642,Z7822,Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35757 ok35757)
