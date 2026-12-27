import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s39124 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94567328989228) (lf 57349) (lf 57349)) (node (lf 125355869642914) (lf 12214681654) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388872717) (lf 134702523645972) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175186096) (lf 6124985642184786214924) (lf 16175186096) (lf 16175186096))) (node (node (lf 221195) (lf 963875882433953856) (lf 221195) (lf 221195)) (node (lf 1062946280693858444) (lf 136354877866086) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9003002018649834406084) (lf 138001058676774) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 210014640521278) (lf 972878684514615316) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1543675923) (lf 6040272920) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 7896161332227578953792) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832804045) (lf 1130525565414785092) (lf 14832804045) (lf 14832804045)) (node (lf 3424567) (lf 7969786163542802956324) (lf 3424567) (lf 3424567))) (node (node (lf 85772310036618) (lf 8265096193911231774748) (lf 85772310036618) (lf 85772310036618)) (node (lf 1613893) (lf 8855473106447699329120) (lf 1613893) (lf 1613893)) (node (lf 131407143526567) (lf 7010456377123196321800) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408231) (lf 8781623053369664536624) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1138823) (lf 14362001415) (lf 1138823) (lf 1138823)) (node (lf 1035927981531652230) (lf 12885639232) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436465223) (lf 1130500273559961622) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 828744804203675660) (lf 2023603) (lf 2023603))) (node (node (lf 86321394720901) (lf 117656804606038) (lf 86321394720901) (lf 86321394720901)) (node (lf 11745452199) (lf 864791190053584950) (lf 11745452199) (lf 11745452199)) (node (lf 119311441649815) (lf 1130514568553513002) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211529) (lf 6493992586751244533782) (lf 3211529) (lf 3211529))) (node (node (lf 46731190509573) (lf 1026937269984591896) (lf 46731190509573) (lf 46731190509573)) (node (lf 4228341787) (lf 963882476483821644) (lf 4228341787) (lf 4228341787)) (node (lf 123160269340830) (lf 138003608223824) (lf 123160269340830) (lf 123160269340830)) (node (lf 3211591) (lf 8781415882289246978086) (lf 3211591) (lf 3211591))) (node (node (lf 6375596059) (lf 136350985551916) (lf 6375596059) (lf 6375596059)) (node (lf 15369543813) (lf 1130493675550572552) (lf 15369543813) (lf 15369543813)) (node (lf 7584161895) (lf 6272640657369000624136) (lf 7584161895) (lf 7584161895)) (node (lf 3391859) (lf 111063023288394) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1409392645) (lf 868363) (lf 1409392645) (lf 1409392645)) (node (lf 58827831877675) (lf 117661971955796) (lf 58827831877675) (lf 58827831877675)) (node (lf 62128917192781) (lf 1130500273828397082) (lf 62128917192781) (lf 62128917192781)) (node (lf 974951) (lf 909828289194442764) (lf 974951) (lf 974951))) (node (node (lf 385035) (lf 1117019160485757030) (lf 385035) (lf 385035)) (node (lf 132503030849709) (lf 1035927976967716918) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769431) (lf 1130525564072607792) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178773) (lf 999900282413105174) (lf 3178773) (lf 3178773))) (node (node (lf 47832447000599) (lf 1035953265466703896) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341807) (lf 1026937270387376212) (lf 4228341807) (lf 4228341807)) (node (lf 7181475939) (lf 6051162634893771505672) (lf 7181475939) (lf 7181475939)) (node (lf 3391829) (lf 7969849215037097885734) (lf 3391829) (lf 3391829))) (node (node (lf 15101075615) (lf 7896125292435443646508) (lf 15101075615) (lf 15101075615)) (node (lf 15503843527) (lf 134699302060040) (lf 15503843527) (lf 15503843527)) (node (lf 15906676909) (lf 7305703361494888349704) (lf 15906676909) (lf 15906676909)) (node (lf 3441023) (lf 8781650087062056714310) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1105927) (lf 100064887128118) (lf 1105927) (lf 1105927)) (node (lf 3020251149) (lf 15301640282) (lf 3020251149) (lf 3020251149)) (node (lf 14430134419) (lf 138001058660388) (lf 14430134419) (lf 14430134419)) (node (lf 206716307161176) (lf 7305649324896429572116) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695919) (lf 12885426200) (lf 1695919) (lf 1695919)) (node (lf 12282388627) (lf 117654858416186) (lf 12282388627) (lf 12282388627)) (node (lf 16711885015) (lf 16443179112) (lf 16711885015) (lf 16711885015)) (node (lf 3293467) (lf 8191210137324945391642) (lf 3293467) (lf 3293467))) (node (node (lf 48929945346069) (lf 10469720092) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953575601) (lf 1008923971389489238) (lf 12953575601) (lf 12953575601)) (node (lf 125909316706469) (lf 666607518621007880) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490139) (lf 101166479114282) (lf 3490139) (lf 3490139))) (node (node (lf 11476967587) (lf 8412724198492798189612) (lf 11476967587) (lf 11476967587)) (node (lf 58829979639883) (lf 1130511268005314572) (lf 58829979639883) (lf 58829979639883)) (node (lf 1080995317645164718) (lf 8781505937789120135176) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 126452897726488)))) (node (node (node (node (lf 155655) (lf 12214951990) (lf 155655) (lf 155655)) (node (lf 125355869642884) (lf 14227767354) (lf 125355869642884) (lf 125355869642884)) (node (lf 121509793849485) (lf 1130514567077117972) (lf 121509793849485) (lf 121509793849485)) (node (lf 811091) (lf 7010429357724455305228) (lf 811091) (lf 811091))) (node (node (lf 1269899) (lf 1035933476740448320) (lf 1269899) (lf 1269899)) (node (lf 4228259887) (lf 918834384642457654) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834291348) (lf 137999850012710) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3219847) (lf 7453367392674450538516) (lf 3219847) (lf 3219847))) (node (node (lf 10403094675) (lf 963875879145439256) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 8486466149786613104704) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 138001997496390) (lf 1826911) (lf 1826911)) (node (lf 3244351) (lf 891813892295540772) (lf 3244351) (lf 3244351))) (node (node (lf 1946329101) (lf 100067101294636) (lf 1946329101) (lf 1946329101)) (node (lf 11953940561512599404548) (lf 1080989262411546724) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131407143297191) (lf 8191047997842755108872) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391851) (lf 972881985465417790) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1204363) (lf 1106010) (lf 1204363) (lf 1204363)) (node (lf 7046750245) (lf 12885770304) (lf 7046750245) (lf 7046750245)) (node (lf 6375989323) (lf 1130512368188047382) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 7969732107153134878732) (lf 1859795) (lf 1859795))) (node (node (lf 95118293049477) (lf 1080981567642140758) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452263) (lf 864791191127326774) (lf 16040452263) (lf 16040452263)) (node (lf 118211661586583) (lf 138000118644778) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178765) (lf 828753600967917590) (lf 3178765) (lf 3178765))) (node (node (lf 117108525670533) (lf 117653784674328) (lf 117108525670533) (lf 117108525670533)) (node (lf 532539) (lf 963886874530332756) (lf 532539) (lf 532539)) (node (lf 1843297) (lf 1103503968992739416) (lf 1843297) (lf 1843297)) (node (lf 3342663) (lf 8191147093527231856678) (lf 3342663) (lf 3342663))) (node (node (lf 1302683) (lf 8264961094718503436332) (lf 1302683) (lf 1302683)) (node (lf 125908377182341) (lf 1103478674856214536) (lf 125908377182341) (lf 125908377182341)) (node (lf 8121032805) (lf 7305658325498614562824) (lf 8121032805) (lf 8121032805)) (node (lf 3408249) (lf 130854232637520) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630814725) (lf 16644104312) (lf 4630814725) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 126458065109076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553901350691461298487312) (lf 1130511268944838682) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7986798647) (lf 6051207677487115059220) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187975) (lf 1117024658312331376) (lf 1187975) (lf 1187975)) (node (lf 132503030833297) (lf 105559156588602) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287332377) (lf 134702926594110) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162391) (lf 7969849206241004863510) (lf 3162391) (lf 3162391))) (node (node (lf 84023517546408279848181766) (lf 1117024657037197336) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 106115691372719) (lf 8855473099850629562452) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504023779) (lf 7010393326728413020168) (lf 15504023779) (lf 15504023779)) (node (lf 3539285) (lf 8781541983078813581350) (lf 3539285) (lf 3539285))) (node (node (lf 15101075601) (lf 9150503889449974857772) (lf 15101075601) (lf 15101075601)) (node (lf 14564253893) (lf 1130484879725854732) (lf 14564253893) (lf 14564253893)) (node (lf 7584211051) (lf 792708308187611144) (lf 7584211051) (lf 7584211051)) (node (lf 136348502523915) (lf 999917870841004112) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 581639) (lf 112159514787898) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 16643981402) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972254741) (lf 1130514568150859812) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905708437688) (lf 8191093040436098662420) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 3288473613) (lf 737304) (lf 3288473613) (lf 3288473613)) (node (lf 65425170161703) (lf 7114276922) (lf 65425170161703) (lf 65425170161703)) (node (lf 16711950553) (lf 1130511271360757822) (lf 16711950553) (lf 16711950553)) (node (lf 3260711) (lf 7010510435711887654948) (lf 3260711) (lf 3260711))) (node (node (lf 1261056275853246472) (lf 10469851164) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 4765294659) (lf 9150666042126304673878) (lf 4765294659) (lf 4765294659)) (node (lf 1099004218327990436) (lf 6272568599774962565128) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3318163) (lf 972870984980430890) (lf 3318163) (lf 3318163))) (node (node (lf 12013854883) (lf 1035922479409578028) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385855918090) (lf 1130525561656688652) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1974385) (lf 7969903241739952013320) (lf 1974385) (lf 1974385)) (lf 131950455947288)))) (node (node (node (node (lf 548883) (lf 12885426183) (lf 548883) (lf 548883)) (node (lf 6912663591) (lf 15301640250) (lf 6912663591) (lf 6912663591)) (node (lf 1062970472097464516) (lf 134700107366420) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2023669) (lf 666609716033650700) (lf 2023669) (lf 2023669))) (node (node (lf 24740152582149) (lf 1035940073810214988) (lf 24740152582149) (lf 24740152582149)) (node (lf 7449468971) (lf 1026920777309962294) (lf 7449468971) (lf 7449468971)) (node (lf 48934106488855) (lf 137999850209318) (lf 48934106488855) (lf 48934106488855)) (node (lf 3318163) (lf 81370840432660) (lf 3318163) (lf 3318163))) (node (node (lf 12013723795) (lf 1008918473160097816) (lf 12013723795) (lf 12013723795)) (node (lf 12886417590) (lf 8486529200181396406336) (lf 12886417590) (lf 12886417590)) (node (lf 6510338127) (lf 1130534361642156102) (lf 6510338127) (lf 6510338127)) (node (lf 3506497) (lf 101166076461092) (lf 3506497) (lf 3506497))) (node (node (lf 86322065875085) (lf 116559775957036) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747289283) (lf 9150666050922397696102) (lf 117111747289283) (lf 117111747289283)) (node (lf 1071983720075411622) (lf 828752500516749320) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3539307) (lf 909834889216999492) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1597587) (lf 15033171979) (lf 1597587) (lf 1597587)) (node (lf 3288637449) (lf 117661435084876) (lf 3288637449) (lf 3288637449)) (node (lf 7449862223) (lf 1130522263792844822) (lf 7449862223) (lf 7449862223)) (node (lf 2040053) (lf 7305658327697637818380) (lf 2040053) (lf 2040053))) (node (node (lf 6346382602072256233604) (lf 131950724382810) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719405) (lf 9150503894947532996662) (lf 3288719405) (lf 3288719405)) (node (lf 9076798002144061571222) (lf 1130507971886301232) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293453) (lf 6494019608349008805910) (lf 3293453) (lf 3293453))) (node (node (lf 116558232961156) (lf 1080981565829988376) (lf 116558232961156) (lf 116558232961156)) (node (lf 532509) (lf 8855401042256591503444) (lf 532509) (lf 532509)) (node (lf 193520556769360) (lf 1130534362850115672) (lf 193520556769360) (lf 193520556769360)) (node (lf 3293515) (lf 882806693175001126) (lf 3293515) (lf 3293515))) (node (node (lf 10671579287) (lf 918828887084318764) (lf 10671579287) (lf 10671579287)) (node (lf 56630687948871) (lf 1130507969201946632) (lf 56630687948871) (lf 56630687948871)) (node (lf 1630363545429098570) (lf 747672311913824264) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3506553) (lf 122058139566174) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13221568645) (lf 100064886734902) (lf 13221568645) (lf 13221568645)) (node (lf 95669055742090) (lf 14362034262) (lf 95669055742090) (lf 95669055742090)) (node (lf 6107603027) (lf 1130525562596212762) (lf 6107603027) (lf 6107603027)) (node (lf 16712130743) (lf 7969669061156398088212) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302667) (lf 85767946993688) (lf 1302667) (lf 1302667)) (node (lf 1080961229026328720) (lf 1116998268757737530) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12691900403601495457816) (lf 138001998348358) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3293463) (lf 972859989864153110) (lf 3293463) (lf 3293463))) (node (node (lf 118209782145171) (lf 7822194192156302082076) (lf 118209782145171) (lf 118209782145171)) (node (lf 105565935485086) (lf 1008923970718351446) (lf 105565935485086) (lf 105565935485086)) (node (lf 15504007331) (lf 6051198663690790535176) (lf 15504007331) (lf 15504007331)) (node (lf 3490135) (lf 8191327237512327004198) (lf 3490135) (lf 3490135))) (node (node (lf 1008911880251736208) (lf 9150539918246993887276) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 14497136836) (lf 1130493675819008012) (lf 14497136836) (lf 14497136836)) (node (lf 7584210991) (lf 101164197216264) (lf 7584210991) (lf 7584210991)) (node (lf 196619) (lf 1071975465952804952) (lf 196619) (lf 196619)))) (node (node (node (lf 1630343) (lf 125353654517818) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 131956428636256) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531272257522401300) (lf 1130525563267301412) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056413) (lf 7969741118750436147220) (lf 2056413) (lf 2056413))) (node (node (lf 5436219409) (lf 868376) (lf 5436219409) (lf 5436219409)) (node (lf 101717107957911) (lf 1080989262411497530) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558297154224275530) (lf 1130522266477199422) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195179) (lf 8781397866791225835556) (lf 3195179) (lf 3195179))) (node (node (lf 50031738724379) (lf 7084369465202851627036) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624713411) (lf 1117015860944044122) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616135) (lf 7231799291609604079624) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490145) (lf 101166881570864) (lf 3490145) (lf 3490145))) (node (node (lf 8338730055520019054755) (lf 105565330604086) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 927853687049044106) (lf 1130485979774369812) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129454063665) (lf 8191327221019652587528) (lf 62129454063665) (lf 62129454063665)) (lf 10470121500)))) (node (node (node (node (lf 1138821) (lf 13691347020) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 16643981370) (lf 127005875364007) (lf 127005875364007)) (node (lf 8707854107422429315212) (lf 1130488178931875862) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007219) (lf 8781316788803793485836) (lf 2007219) (lf 2007219))) (node (node (lf 80999653353768227677749252) (lf 1026937272601968724) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 1116992771199549494) (lf 11879702699) (lf 11879702699)) (node (lf 103367511432038939215151126) (lf 138001058709546) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3514795) (lf 7010456384819777716246) (lf 3514795) (lf 3514795))) (node (node (lf 7748434236364146507923) (lf 1117004865827602456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261814) (lf 8855473088855513284672) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025162959) (lf 138002266128458) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227973) (lf 1071946878650482724) (lf 3227973) (lf 3227973))) (node (node (lf 990878240020267148) (lf 125355869110316) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15369609413) (lf 1130484879457419272) (lf 15369609413) (lf 15369609413)) (node (lf 62129454243941) (lf 7969732104954111623176) (lf 62129454243941) (lf 62129454243941)) (node (lf 3441009) (lf 108864000032838) (lf 3441009) (lf 3441009)))) (node (node (node (lf 872488965) (lf 15301959780) (lf 872488965) (lf 872488965)) (node (lf 1333122667527847972) (lf 126457528238156) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 14966972615) (lf 1130534358420930582) (lf 14966972615) (lf 14966972615)) (node (lf 991351) (lf 7969786150348663422988) (lf 991351) (lf 991351))) (node (node (lf 7527046286980775231620) (lf 1117015862219309152) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7583834161) (lf 1035927976699183158) (lf 7583834161) (lf 7583834161)) (node (lf 1777753) (lf 134701986218032) (lf 1777753) (lf 1777753)) (node (lf 3244303) (lf 891813891356016662) (lf 3244303) (lf 3244303))) (node (node (lf 30238247673875) (lf 1035951066443415576) (lf 30238247673875) (lf 30238247673875)) (node (lf 35738356244535) (lf 8486511196778003169364) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305049) (lf 138004682096744) (lf 15101305049) (lf 15101305049)) (node (lf 3211601) (lf 972878685722574886) (lf 3211601) (lf 3211601))) (node (node (lf 14966579351) (lf 1080958476085575724) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768159698950) (lf 134699301863432) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177957) (lf 7305676339897124077576) (lf 16175177957) (lf 16175177957)) (node (lf 3416479) (lf 972881980096708670) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074183301) (lf 100064618561590) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 14362165334) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430150867) (lf 1130496975964553252) (lf 14430150867) (lf 14430150867)) (node (lf 1117028512710705334) (lf 6272631656766815633428) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1433735) (lf 1008900880973791256) (lf 1433735) (lf 1433735)) (node (lf 3959873587) (lf 963886874261880890) (lf 3959873587) (lf 3959873587)) (node (lf 14564384981) (lf 134704671424600) (lf 14564384981) (lf 14564384981)) (node (lf 3162395) (lf 6493992588950267789338) (lf 3162395) (lf 3162395))) (node (node (lf 963870385950048390) (lf 105563585773596) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592305) (lf 1080981565830021206) (lf 4362592305) (lf 4362592305)) (node (lf 1603338648727339076) (lf 7010429355525432049672) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3359067) (lf 7453277332776530870314) (lf 3359067) (lf 3359067))) (node (node (lf 2885984291) (lf 9150548925446248644652) (lf 2885984291) (lf 2885984291)) (node (lf 14497120392) (lf 1130500272888872972) (lf 14497120392) (lf 14497120392)) (node (lf 132507192058063) (lf 1071957875511640072) (lf 132507192058063) (lf 132507192058063)) (lf 117656804573208))) (node (node (node (lf 9739988966106397196292) (lf 9329000506) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 792728653582860428) (lf 131956697071716) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 117112149942421) (lf 1130496976098770982) (lf 117112149942421) (lf 117112149942421)) (node (lf 137455329968348) (lf 828759098391920660) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1187977) (lf 864791188308672536) (lf 1187977) (lf 1187977)) (node (lf 135802102669479) (lf 7896125303430559924288) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765570287405265141786) (lf 1103512763341062206) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3522861) (lf 828759099465662500) (lf 3522861) (lf 3522861))) (node (node (lf 85232590957989897477251082) (lf 8412535038512355262492) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14161600707) (lf 131948912394330) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798918) (lf 8191029983444245594120) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424613) (lf 7969903263730184568880) (lf 3424613) (lf 3424613))) (node (node (lf 10773348923200854310916) (lf 12214550582) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1679437) (lf 1130494775867523092) (lf 1679437) (lf 1679437)) (node (lf 132507192107185) (lf 1071931485487693832) (lf 132507192107185) (lf 132507192107185)) (lf 11543085067))))) (node (node (node (node (node (lf 155653) (lf 1080958477897957420) (lf 155653) (lf 155653)) (node (lf 1026915284114751620) (lf 131953610063926) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1495239061920104460) (lf 138001058529300) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16175169712) (lf 6272559594774731063308) (lf 16175169712) (lf 16175169712))) (node (node (lf 352267) (lf 1026926274868150279) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 16107044970) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834406036) (lf 1130507971215212582) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3162371) (lf 999900282278887444) (lf 3162371) (lf 3162371))) (node (node (lf 1812111379) (lf 123151745237016) (lf 1812111379) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 8265096213702441074752) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832803997) (lf 134703328591940) (lf 14832803997) (lf 14832803997)) (node (lf 3522871) (lf 792723701350400036) (lf 3522871) (lf 3522871))) (node (node (lf 86871821664394) (lf 8265105201110486532124) (lf 86871821664394) (lf 86871821664394)) (node (lf 55530505150531) (lf 9150666047623862812768) (lf 55530505150531) (lf 55530505150531)) (node (lf 127008828350631) (lf 7305604282303086018568) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424615) (lf 891817192172601406) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1204359) (lf 14362402902) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 123158187999296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6376005711) (lf 134702523662358) (lf 6376005711) (lf 6376005711)) (node (lf 2056419) (lf 6051225687487578062860) (lf 2056419) (lf 2056419))) (node (node (lf 95117487743109) (lf 1035945571099918422) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819226795) (lf 8265006136212335362102) (lf 12819226795) (lf 12819226795)) (node (lf 135804250415255) (lf 138000118448170) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227913) (lf 738672809240461334) (lf 3227913) (lf 3227913))) (node (node (lf 10182728842672787832836) (lf 1035944469373550616) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3959775259) (lf 1026932872340865100) (lf 3959775259) (lf 3959775259)) (node (lf 123160269275294) (lf 16442523728) (lf 123160269275294) (lf 123160269275294)) (node (lf 3227975) (lf 828759099599880230) (lf 3227975) (lf 3227975))) (node (node (lf 4228112407) (lf 819749694074175532) (lf 4228112407) (lf 4228112407)) (node (lf 125908377247941) (lf 1103473177297993736) (lf 125908377247941) (lf 125908377247941)) (node (lf 8121032807) (lf 6494001586253917896712) (lf 8121032807) (lf 8121032807)) (node (lf 3424627) (lf 118759604551760) (lf 3424627) (lf 3424627)))) (node (node (node (lf 2483134469) (lf 1138794) (lf 2483134469) (lf 2483134469)) (node (lf 58827831894059) (lf 14227816532) (lf 58827831894059) (lf 58827831894059)) (node (lf 62128917192721) (lf 134702523695130) (lf 62128917192721) (lf 62128917192721)) (node (lf 974935) (lf 101164465651724) (lf 974935) (lf 974935))) (node (node (lf 647199) (lf 1117019160754192486) (lf 647199) (lf 647199)) (node (lf 132504104607919) (lf 8855473083357955145782) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332287348761) (lf 134701986414640) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195157) (lf 101165136936982) (lf 3195157) (lf 3195157))) (node (node (lf 84022336846697872777953286) (lf 1080989262411497496) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228341791) (lf 8855464092651374805076) (lf 4228341791) (lf 4228341791)) (node (lf 7181492323) (lf 6124949611188743929864) (lf 7181492323) (lf 7181492323)) (node (lf 3424597) (lf 855775195645329446) (lf 3424597) (lf 3424597))) (node (node (lf 12953297041) (lf 918828888023990316) (lf 12953297041) (lf 12953297041)) (node (lf 15503909063) (lf 137997836943368) (lf 15503909063) (lf 15503909063)) (node (lf 15906480301) (lf 792708306576998408) (lf 15906480301) (lf 15906480301)) (node (lf 3473791) (lf 8191327257303536304202) (lf 3473791) (lf 3473791)))) (node (node (node (lf 73735) (lf 1080963975456096310) (lf 73735) (lf 73735)) (node (lf 3288703013) (lf 15435874394) (lf 3288703013) (lf 3288703013)) (node (lf 963886882651390098) (lf 1130507971080994852) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 206716307046488) (lf 7453223277486374420500) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 7600842271574581133446) (lf 13690830872) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1499191) (lf 123151745499194) (lf 1499191) (lf 1499191)) (node (lf 15101272277) (lf 16845832296) (lf 15101272277) (lf 15101272277)) (node (lf 3227941) (lf 6272640672762163413028) (lf 3227941) (lf 3227941))) (node (node (lf 48929945346057) (lf 123155772080156) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953526449) (lf 8855446079352376918102) (lf 12953526449) (lf 12953526449)) (node (lf 130307497435301) (lf 5682272789415183171592) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211615) (lf 882798990822244394) (lf 3211615) (lf 3211615))) (node (node (lf 12013838499) (lf 8486511174787770613804) (lf 12013838499) (lf 12013838499)) (node (lf 58829979607107) (lf 1130512367516958732) (lf 58829979607107) (lf 58829979607107)) (node (lf 131957436039342) (lf 7453376393276635529224) (lf 131957436039342) (lf 131957436039342)) (lf 126453166161944)))) (node (node (node (node (lf 286727) (lf 1105978) (lf 286727) (lf 286727)) (node (lf 1368103) (lf 14362001466) (lf 1368103) (lf 1368103)) (node (lf 130305886871693) (lf 134700107169812) (lf 130305886871693) (lf 130305886871693)) (node (lf 811059) (lf 7231790286609372577804) (lf 811059) (lf 811059))) (node (node (lf 1400971) (lf 1116998269764829248) (lf 1400971) (lf 1400971)) (node (lf 7449485359) (lf 963870381587251254) (lf 7449485359) (lf 7449485359)) (node (lf 1761367) (lf 1130522264866586662) (lf 1761367) (lf 1761367)) (node (lf 3227907) (lf 882786896194338836) (lf 3227907) (lf 3227907))) (node (node (lf 12013707411) (lf 105560230330392) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 963875880487796800) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690034775) (lf 1130525565549002822) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277119) (lf 101166076264484) (lf 3277119) (lf 3277119))) (node (node (lf 10537361557) (lf 11543199788) (lf 10537361557) (lf 10537361557)) (node (lf 11953940565911115702276) (lf 1117018059967381604) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 135805189808295) (lf 6125057697579801018376) (lf 135805189808295) (lf 135805189808295)) (node (lf 3441003) (lf 999903583229689918) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1335435) (lf 737291) (lf 1335435) (lf 1335435)) (node (lf 3288653833) (lf 131954281152576) (lf 3288653833) (lf 3288653833)) (node (lf 7449731147) (lf 1130514567211335702) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 738667311682322444) (lf 1859763) (lf 1859763))) (node (node (lf 112710479093893) (lf 1117010364392734806) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040583343) (lf 9150449851752004452406) (lf 16040583343) (lf 16040583343)) (node (lf 122609976533143) (lf 1130534359763107882) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195149) (lf 7969741119849947774998) (lf 3195149) (lf 3195149))) (node (node (lf 85771907383428) (lf 1008923970718318616) (lf 85771907383428) (lf 85771907383428)) (node (lf 483373) (lf 8265105231896812109908) (lf 483373) (lf 483373)) (node (lf 53332690018385) (lf 1130525566756962392) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162443) (lf 792724800862027814) (lf 3162443) (lf 3162443))) (node (node (lf 1302679) (lf 8486322023603420708908) (lf 1302679) (lf 1302679)) (node (lf 8412670172895966150788) (lf 1130500272620437512) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8121098345) (lf 7453232278088559411208) (lf 8121098345) (lf 8121098345)) (node (lf 3424633) (lf 999917876880851032) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9463472261) (lf 16643981323) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532267570048622602) (lf 14227947604) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12396716473473078771728) (lf 1130512368456482842) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7986667575) (lf 6124994653782087483412) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302673) (lf 10469212184) (lf 1302673) (lf 1302673)) (node (lf 132504104607889) (lf 1026926274868150330) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526426865689) (lf 138001461477438) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211543) (lf 8191210135125922136086) (lf 3211543) (lf 3211543))) (node (node (lf 84023517546408279781031942) (lf 94568469331996) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691372703) (lf 9150621005030519259220) (lf 106115691372703) (lf 106115691372703)) (node (lf 15369789635) (lf 7453115184498247565320) (lf 15369789635) (lf 15369789635)) (node (lf 3359063) (lf 7969903258232626429990) (lf 3359063) (lf 3359063))) (node (node (lf 105563720745104) (lf 7896161321232462676012) (lf 105563720745104) (lf 105563720745104)) (node (lf 13356277897) (lf 1130485979237498892) (lf 13356277897) (lf 13356277897)) (node (lf 7584211047) (lf 855785093397463048) (lf 7584211047) (lf 7584211047)) (node (lf 85770966892568) (lf 118754235842640) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 1122439) (lf 9060433978) (lf 1122439) (lf 1122439)) (node (lf 97318390292621) (lf 125359358771296) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531272257522516036) (lf 134701180911652) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1121531563521802424) (lf 738671709728833556) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5435957261) (lf 15033171992) (lf 5435957261) (lf 5435957261)) (node (lf 11437512784544503578662) (lf 131948912263226) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1117015867454570708) (lf 1130512370872401982) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3309863) (lf 7305658340891777351716) (lf 3309863) (lf 3309863))) (node (node (lf 1269787) (lf 131951865233436) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 1026943867054456922) (lf 5033730115) (lf 5033730115)) (node (lf 9003074083391570215076) (lf 6493929528659879837704) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375457) (lf 999892582744703018) (lf 3375457) (lf 3375457))) (node (node (lf 15235080355) (lf 1080958476085968940) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 134699570495500) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856913489) (lf 8191264170624869285896) (lf 62129856913489) (lf 62129856913489)) (lf 136348502523928)))) (node (node (node (node (lf 548899) (lf 12885426187) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 15435874362) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 990904631520952460) (lf 137998642249748) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056437) (lf 7969660049559096819724) (lf 2056437) (lf 2056437))) (node (node (lf 42333143965709) (lf 1117004867103031372) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228243495) (lf 1035927976698921014) (lf 4228243495) (lf 4228243495)) (node (lf 52232641372183) (lf 1130534359494672422) (lf 52232641372183) (lf 52232641372183)) (node (lf 3350935) (lf 8191327227616722354196) (lf 3350935) (lf 3350935))) (node (node (lf 14161207443) (lf 1026932871938015256) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261814) (lf 1026926275271098432) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510338079) (lf 138002265931850) (lf 6510338079) (lf 6510338079)) (node (lf 3547567) (lf 7969849213937586257956) (lf 3547567) (lf 3547567))) (node (node (lf 10537312397) (lf 117659287601196) (lf 10537312397) (lf 10537312397)) (node (lf 125907840311491) (lf 1117024657037197418) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108012517094375590) (lf 7010501413119470108680) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3285391) (lf 107764488208452) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597603) (lf 15033524320) (lf 1597603) (lf 1597603)) (node (lf 7046832165) (lf 13690945612) (lf 7046832165) (lf 7046832165)) (node (lf 13893198023) (lf 1130525562327777302) (lf 13893198023) (lf 13893198023)) (node (lf 2007269) (lf 747674510937079820) (lf 2007269) (lf 2007269))) (node (node (lf 7526974222789667537028) (lf 136348770959450) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7583703087) (lf 963870381855916086) (lf 7583703087) (lf 7583703087)) (node (lf 9076770979996205891734) (lf 1103489672657010736) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326221) (lf 7969786155846221561878) (lf 3326221) (lf 3326221))) (node (node (lf 954848892909928580) (lf 1117010363385823256) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 368669) (lf 9150548947436481200212) (lf 368669) (lf 368669)) (node (lf 123710025212121) (lf 138003608305758) (lf 123710025212121) (lf 123710025212121)) (node (lf 3457357) (lf 891813892429758502) (lf 3457357) (lf 3457357))) (node (node (lf 12819095707) (lf 94564040261676) (lf 12819095707) (lf 12819095707)) (node (lf 12027664488512300269574) (lf 1103489669972656136) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1630363545429098538) (lf 8781397851398063046664) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3539321) (lf 1071978769453793374) (lf 3539321) (lf 3539321)))) (node (node (node (lf 10000375941) (lf 864791193073483830) (lf 10000375941) (lf 10000375941)) (node (lf 94569476931722) (lf 123159664394326) (lf 94569476931722) (lf 94569476931722)) (node (lf 5704933443) (lf 137999044902938) (lf 5704933443) (lf 5704933443)) (node (lf 16577781975) (lf 675621314945531924) (lf 16577781975) (lf 16577781975))) (node (node (lf 1433739) (lf 11543085080) (lf 1433739) (lf 1433739)) (node (lf 8855301943827497320592) (lf 112156226453562) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12691900407449987498008) (lf 138002266783818) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3326231) (lf 999881587628425238) (lf 3326231) (lf 3326231))) (node (node (lf 118209782210711) (lf 8412490002516081475612) (lf 118209782210711) (lf 118209782210711)) (node (lf 864796144030826654) (lf 1026938369496268886) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1035953273856082082) (lf 6124985639985762959368) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3178841) (lf 972868785957175334) (lf 3178841) (lf 3178841))) (node (node (lf 123158188507280) (lf 8265105209906579554348) (lf 123158188507280) (lf 123158188507280)) (node (lf 118760544960648) (lf 1130494775330652172) (lf 118760544960648) (lf 118760544960648)) (node (lf 7449960551) (lf 972878683709308936) (lf 7449960551) (lf 7449960551)) (node (lf 1138712) (lf 1071978764487688286) (lf 1138712) (lf 1138712)))) (node (node (node (lf 1122313) (lf 126452897726522) (lf 1122313) (lf 1122313)) (node (lf 130304007577765) (lf 136354475212896) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510599237843) (lf 134701181108260) (lf 121510599237843) (lf 121510599237843)) (node (lf 2007277) (lf 8191102047635353419796) (lf 2007277) (lf 2007277))) (node (node (lf 9731940489) (lf 16107044888) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091751) (lf 126450951569466) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224275482) (lf 1130525565012131902) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244331) (lf 6494019616045590200356) (lf 3244331) (lf 3244331))) (node (node (lf 50031738740763) (lf 7822239228152575868956) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161584323) (lf 1117018059967332442) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616103) (lf 7453160220494521352200) (lf 61029942616103) (lf 61029942616103)) (node (lf 3514795) (lf 972878686393663536) (lf 3514795) (lf 3514795))) (node (node (lf 1351717) (lf 112162400469046) (lf 1351717) (lf 1351717)) (node (lf 113263389532298) (lf 1130488178797658132) (lf 113263389532298) (lf 113263389532298)) (node (lf 1657386792662138960) (lf 972852293282758664) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 819740903148535836)))) (node (node (node (node (lf 1204357) (lf 14228185172) (lf 1204357) (lf 1204357)) (node (lf 819750800901554310) (lf 112163071557696) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1062970472097415308) (lf 1130493676490096662) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056439) (lf 6051207673089068548108) (lf 2056439) (lf 2056439))) (node (node (lf 81000833945388945089052676) (lf 1035944471588290644) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 7527136373262611120182) (lf 11879702695) (lf 11879702695)) (node (lf 119311441748119) (lf 1130507971483648042) (lf 119311441748119) (lf 119311441748119)) (node (lf 3547567) (lf 8191048005539336503318) (lf 3547567) (lf 3547567))) (node (node (lf 1220629) (lf 963886874261880856) (lf 1220629) (lf 1220629)) (node (lf 16644571321) (lf 1080969471202246720) (lf 16644571321) (lf 16644571321)) (node (lf 123710025162911) (lf 1130534361910591562) (lf 123710025162911) (lf 123710025162911)) (node (lf 3260741) (lf 828755801064947750) (lf 3260741) (lf 3260741))) (node (node (lf 1302559) (lf 126455380754476) (lf 1302559) (lf 1302559)) (node (lf 13758931077) (lf 1130485978969063432) (lf 13758931077) (lf 13758931077)) (node (lf 66527500755045) (lf 8191093033839028895752) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457393) (lf 1071965575314260038) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1409359877) (lf 15436144742) (lf 1409359877) (lf 1409359877)) (node (lf 1333122666856742920) (lf 13691076684) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 16040714439) (lf 1130493676758532122) (lf 16040714439) (lf 16040714439)) (node (lf 8121147495) (lf 792710507210866700) (lf 8121147495) (lf 8121147495))) (node (node (lf 253969) (lf 1117018061242564708) (lf 253969) (lf 253969)) (node (lf 7583703057) (lf 8412724203990356328502) (lf 7583703057) (lf 7583703057)) (node (lf 53332287348821) (lf 138000521101360) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260687) (lf 909828289865531414) (lf 3260687) (lf 3260687))) (node (node (lf 47830433718291) (lf 123152416636952) (lf 47830433718291) (lf 47830433718291)) (node (lf 4362592315) (lf 8855446078252865290324) (lf 4362592315) (lf 4362592315)) (node (lf 123709958095064) (lf 5460866824533992112136) (lf 123709958095064) (lf 123709958095064)) (node (lf 3244369) (lf 999900283486847014) (lf 3244369) (lf 3244369))) (node (node (lf 14966841503) (lf 8486367059599694495788) (lf 14966841503) (lf 14966841503)) (node (lf 13893165251) (lf 137997836746760) (lf 13893165251) (lf 13893165251)) (node (lf 16175177933) (lf 7453250292487068925960) (lf 16175177933) (lf 16175177933)) (node (lf 3359103) (lf 107759119499332) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13221666949) (lf 100064886997046) (lf 13221666949) (lf 13221666949)) (node (lf 3288703019) (lf 131955757547606) (lf 3288703019) (lf 3288703019)) (node (lf 14295916739) (lf 1103478676735262756) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 6493992585651732906004) (lf 2039929) (lf 2039929))) (node (node (lf 1695879) (lf 1116987273641295896) (lf 1695879) (lf 1695879)) (node (lf 3691405347) (lf 1008922871206674490) (lf 3691405347) (lf 3691405347)) (node (lf 136903762043093) (lf 138003206307928) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195163) (lf 828753601236353050) (lf 3195163) (lf 3195163))) (node (node (lf 963870386419851398) (lf 112160655638556) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 175926223028272) (lf 1117010363385856086) (lf 175926223028272) (lf 175926223028272)) (node (lf 1603338648727339044) (lf 7453151213295266594824) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3391835) (lf 792726998274670634) (lf 3391835) (lf 3391835))) (node (node (lf 2886000675) (lf 1035922479141044268) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 134702523580428) (lf 1663051) (lf 1663051)) (node (lf 132507192058031) (lf 7453340364479616499720) (lf 132507192058031) (lf 132507192058031)) (lf 9060433944))) (node (node (node (lf 79174032212100) (lf 131948912001031) (lf 79174032212100) (lf 79174032212100)) (node (lf 1062946280693907620) (lf 136354743648356) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510599237781) (lf 1103478676869480486) (lf 121510599237781) (lf 121510599237781)) (node (lf 7449862207) (lf 7969786154746709934100) (lf 7449862207) (lf 7449862207))) (node (node (lf 11879456905) (lf 105557411708952) (lf 11879456905) (lf 11879456905)) (node (lf 105015642841255) (lf 8486421113790339317824) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305045) (lf 1130534361105285182) (lf 15101305045) (lf 15101305045)) (node (lf 3178801) (lf 7010555471708161441828) (lf 3178801) (lf 3178801))) (node (node (lf 85232590957989897410068490) (lf 864776894657544220) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235342531) (lf 1026943867457142880) (lf 15235342531) (lf 15235342531)) (node (lf 108203214782563847118798886) (lf 675614717875765256) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457381) (lf 972874282441506864) (lf 3457381) (lf 3457381))) (node (node (lf 125905692565667) (lf 123157516910646) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388921925) (lf 1130496974890811412) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175186156) (lf 5534689831825006821388) (lf 16175186156) (lf 16175186156)) (lf 11543863340))))) (node (node (node (node (node (lf 286725) (lf 1116987274916986924) (lf 286725) (lf 286725)) (node (lf 125355399856260) (lf 12885426234) (lf 125355399856260) (lf 125355399856260)) (node (lf 1495237412451287052) (lf 1130507970007253012) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974947) (lf 6493920523659648335884) (lf 974947) (lf 974947))) (node (node (lf 614411) (lf 1026926277485690944) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 16643981418) (lf 3288719403) (lf 3288719403)) (node (lf 9002984002601856041108) (lf 1130512369261789222) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3187075) (lf 101165002719252) (lf 3187075) (lf 3187075))) (node (node (lf 1812127763) (lf 7114014744) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 9150539929242110165056) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832738461) (lf 1130534361507938372) (lf 14832738461) (lf 14832738461)) (node (lf 3178813) (lf 855785095276511268) (lf 3178813) (lf 3178813))) (node (node (lf 1286173) (lf 1035913683316555804) (lf 1286173) (lf 1286173)) (node (lf 55531042086981) (lf 8855473108646722584676) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941383) (lf 7453178234893030866952) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457383) (lf 909831590682116158) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1335431) (lf 14362001419) (lf 1335431) (lf 1335431)) (node (lf 3288653861) (lf 125357211287616) (lf 3288653861) (lf 3288653861)) (node (lf 7449747535) (lf 138001058545686) (lf 7449747535) (lf 7449747535)) (node (lf 2056403) (lf 6493992581253686394892) (lf 2056403) (lf 2056403))) (node (node (lf 95118293082253) (lf 1035945568885194763) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452267) (lf 8412580088802280210486) (lf 16040452267) (lf 16040452267)) (node (lf 122609976631495) (lf 1130522265135022122) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260681) (lf 8781388851895389683734) (lf 3260681) (lf 3260681))) (node (node (lf 83418980732527781374738436) (lf 1080980466318344216) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638576115755) (lf 9150611993433217990732) (lf 34638576115755) (lf 34638576115755)) (node (lf 1008928926440472734) (lf 16845176912) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3260743) (lf 7305703377987562766374) (lf 3260743) (lf 3260743))) (node (node (lf 6375596055) (lf 7527091331768779194412) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289221) (lf 1130494775062216712) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642341) (lf 828753600028393480) (lf 66528037642341) (lf 66528037642341)) (node (lf 3252619) (lf 122058139484240) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 16107044875) (lf 4630618117) (lf 4630618117)) (node (lf 58827831861283) (lf 123159530176596) (lf 58827831861283) (lf 58827831861283)) (node (lf 12396644407632502292496) (lf 138001058578458) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 974903) (lf 101164465848332) (lf 974903) (lf 974903))) (node (node (lf 81605370723245044590002182) (lf 131950724382826) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 1080963973644107830) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426882073) (lf 138000521297968) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227925) (lf 1071957876451164182) (lf 3227925) (lf 3227925))) (node (node (lf 84023517438318590189256710) (lf 1117018059967332376) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228309039) (lf 9150611997831264501844) (lf 4228309039) (lf 4228309039)) (node (lf 6913024067) (lf 6272523563778688778248) (lf 6913024067) (lf 6913024067)) (node (lf 3473749) (lf 7453376409769309945894) (lf 3473749) (lf 3473749))) (node (node (lf 15100780689) (lf 8486421102795223040044) (lf 15100780689) (lf 15100780689)) (node (lf 127008023044291) (lf 1130534357481406472) (lf 127008023044291) (lf 127008023044291)) (node (lf 1957999) (lf 7969786148149640167432) (lf 1957999) (lf 1957999)) (node (lf 3506559) (lf 972888577166475338) (lf 3506559) (lf 3506559)))) (node (node (node (lf 188423) (lf 1116992772206690358) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 868442) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 1103489671851704356) (lf 1744981) (lf 1744981)) (node (lf 136905775325369) (lf 738671708118220820) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1187857) (lf 14227767320) (lf 1187857) (lf 1187857)) (node (lf 34638307680295) (lf 125351037190202) (lf 34638307680295) (lf 34638307680295)) (node (lf 136904298930389) (lf 134706147819630) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211559) (lf 6494001601647080685604) (lf 3211559) (lf 3211559))) (node (node (lf 48929945329673) (lf 125354795368476) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115624272048) (lf 9150593984532266614870) (lf 106115624272048) (lf 106115624272048)) (node (lf 1099008066820260036) (lf 6051207670890045292552) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3244383) (lf 8781541985277836836906) (lf 3244383) (lf 3244383))) (node (node (lf 15235063971) (lf 8855446056262632734764) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 1130514566540247052) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1080995317645164718) (lf 8191246156226359771144) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 9060565016)))) (node (node (node (node (lf 548871) (lf 475147) (lf 548871) (lf 548871)) (node (lf 6912532515) (lf 737338) (lf 6912532515) (lf 6912532515)) (node (lf 121509793800333) (lf 137998642053140) (lf 121509793800333) (lf 121509793800333)) (node (lf 679987) (lf 7305577262904345001996) (lf 679987) (lf 679987))) (node (node (lf 1663115) (lf 1116998270033264704) (lf 1663115) (lf 1663115)) (node (lf 3154468903) (lf 100061598400566) (lf 3154468903) (lf 3154468903)) (node (lf 52232775721031) (lf 1130525563401519142) (lf 52232775721031) (lf 52232775721031)) (node (lf 3252619) (lf 891794097059708948) (lf 3252619) (lf 3252619))) (node (node (lf 14161191059) (lf 1080969471201902616) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 8855401031261475225664) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338139) (lf 134703462809670) (lf 6510338139) (lf 6510338139)) (node (lf 3309887) (lf 972878685588357156) (lf 3309887) (lf 3309887))) (node (node (lf 10537361549) (lf 105564659515436) (lf 10537361549) (lf 10537361549)) (node (lf 14295802051) (lf 9150666049822886068324) (lf 14295802051) (lf 14295802051)) (node (lf 1108016365720846534) (lf 6272631650169745866760) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3457387) (lf 104465953521726) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597579) (lf 1138778) (lf 1597579) (lf 1597579)) (node (lf 7046832167) (lf 136352327729216) (lf 7046832167) (lf 7046832167)) (node (lf 6375989319) (lf 137998776270870) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 6494001588452941152268) (lf 1728691) (lf 1728691))) (node (node (lf 112711552835717) (lf 1117010364661170262) (lf 112711552835717) (lf 112711552835717)) (node (lf 8781505959783715651750) (lf 918834385582129206) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9076798002144061571270) (lf 134702523875376) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3244301) (lf 8191102048734865047574) (lf 3244301) (lf 3244301))) (node (node (lf 954848892909928580) (lf 1026938369496236056) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 483357) (lf 8412679184486756958292) (lf 483357) (lf 483357)) (node (lf 1585320401457315920) (lf 134704670769240) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195211) (lf 8781442903887011250214) (lf 3195211) (lf 3195211))) (node (node (lf 1564831) (lf 819749697295401004) (lf 1564831) (lf 1564831)) (node (lf 1630279) (lf 134702523547656) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044900) (lf 7969741112153366380552) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3449251) (lf 118759604682840) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000343173) (lf 16644137080) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 131955623329876) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728595) (lf 1130514567479771162) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 828744804740546580) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433745) (lf 954848888546885656) (lf 1433745) (lf 1433745)) (node (lf 864788446912544912) (lf 1035933474257109050) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769369) (lf 134703329247300) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227927) (lf 82470352060438) (lf 3227927) (lf 3227927))) (node (node (lf 100615985488019) (lf 774704901707366428) (lf 100615985488019) (lf 100615985488019)) (node (lf 105565935550638) (lf 1080980466318524500) (lf 105565935550638) (lf 105565935550638)) (node (lf 15369789603) (lf 8190984947447971807240) (lf 15369789603) (lf 15369789603)) (node (lf 3408215) (lf 8781559997477323096102) (lf 3408215) (lf 3408215))) (node (node (lf 123155906789520) (lf 8265096202707324796972) (lf 123155906789520) (lf 123155906789520)) (node (lf 14564253833) (lf 1130488178260787212) (lf 14564253833) (lf 14564253833)) (node (lf 62129856897071) (lf 891813890416492552) (lf 62129856897071) (lf 62129856897071)) (node (lf 196615) (lf 1071975465952673872) (lf 196615) (lf 196615)))) (node (node (node (lf 1237127) (lf 9328869434) (lf 1237127) (lf 1237127)) (node (lf 130304007577771) (lf 126458870415456) (lf 130304007577771) (lf 130304007577771)) (node (lf 1531272257522515988) (lf 137999715794980) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 136905573990584) (lf 6494001592850987663380) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 3288473609) (lf 15301640216) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578646) (lf 1026943867054456890) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909905995) (lf 1130514569895690302) (lf 52232909905995) (lf 52232909905995)) (node (lf 3457321) (lf 7969741127546529169444) (lf 3457321) (lf 3457321))) (node (node (lf 32437673631771) (lf 136349911810076) (lf 32437673631771) (lf 32437673631771)) (node (lf 5033746499) (lf 1035951066443415642) (lf 5033746499) (lf 5033746499)) (node (lf 1099008066820014244) (lf 828744803935240200) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3408225) (lf 855785096081817648) (lf 3408225) (lf 3408225))) (node (node (lf 12013887651) (lf 1116987273641803820) (lf 12013887651) (lf 12013887651)) (node (lf 113263389532354) (lf 137998105378828) (lf 113263389532354) (lf 113263389532354)) (node (lf 62129856913457) (lf 972852292208951304) (lf 62129856913457) (lf 62129856913457)) (lf 10470088732)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13690830855) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617059360931) (lf 868410) (lf 100617059360931) (lf 100617059360931)) (node (lf 1062962225558880396) (lf 1103512760522489876) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007267) (lf 8191020978444014092300) (lf 2007267) (lf 2007267))) (node (node (lf 42333143932933) (lf 963886877550231636) (lf 42333143932933) (lf 42333143932933)) (node (lf 7449468967) (lf 100062672142390) (lf 7449468967) (lf 7449468967)) (node (lf 65426780905495) (lf 1130500274902138922) (lf 65426780905495) (lf 65426780905495)) (node (lf 3449251) (lf 972858890352525332) (lf 3449251) (lf 3449251))) (node (node (lf 12013756563) (lf 1035940071326973976) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261814) (lf 8855464081656258527296) (lf 136352328261814) (lf 136352328261814)) (node (lf 6376087639) (lf 1130522267282505802) (lf 6376087639) (lf 6376087639)) (node (lf 3178821) (lf 8191327236412815376420) (lf 3178821) (lf 3178821))) (node (node (lf 14832345237) (lf 11543461932) (lf 14832345237) (lf 14832345237)) (node (lf 125908377182403) (lf 1103458883646619656) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365720617126) (lf 7305649318299359805448) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3375473) (lf 107764488405060) (lf 3375473) (lf 3375473)))) (node (node (node (lf 7158066364012550996100) (lf 15301927012) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046733833) (lf 123158993305676) (lf 7046733833) (lf 7046733833)) (node (lf 14966972619) (lf 134700241584150) (lf 14966972619) (lf 14966972619)) (node (lf 2007253) (lf 7453250294686092181516) (lf 2007253) (lf 2007253))) (node (node (lf 7527046280383705464964) (lf 1035951068926492768) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362477613) (lf 8265105215404137693238) (lf 4362477613) (lf 4362477613)) (node (lf 9076798002144061472918) (lf 1130512369932877872) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162383) (lf 792716004769005590) (lf 3162383) (lf 3162383))) (node (node (lf 116558702747780) (lf 123151745499160) (lf 116558702747780) (lf 116558702747780)) (node (lf 1423172670513840156) (lf 1008922871206723668) (lf 1423172670513840156) (lf 1423172670513840156)) (node (lf 15101321437) (lf 1130534363252768862) (lf 15101321437) (lf 15101321437)) (node (lf 3490125) (lf 909828290939273254) (lf 3490125) (lf 3490125))) (node (node (lf 14966579355) (lf 1035922479140782124) (lf 14966579355) (lf 14966579355)) (node (lf 12027736546106338197510) (lf 1130512367248523272) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1630363545428901930) (lf 6494019600652427411464) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3187075) (lf 130854232637544) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 918834388870463542) (lf 11074117765) (lf 11074117765)) (node (lf 95668988559498) (lf 125358687682646) (lf 95668988559498) (lf 95668988559498)) (node (lf 5704933395) (lf 1130534358689366042) (lf 5704933395) (lf 5704933395)) (node (lf 16577781943) (lf 6051225691885624573972) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695883) (lf 918828887084204056) (lf 1695883) (lf 1695883)) (node (lf 1080969475564880016) (lf 1035940071326974010) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 12691900407449987481624) (lf 16443179088) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3490073) (lf 1071939182069088278) (lf 3490073) (lf 3490073))) (node (node (lf 819742003734659206) (lf 100066027552796) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015575691422) (lf 1035945568885227606) (lf 105015575691422) (lf 105015575691422)) (node (lf 1876069) (lf 6493920521460625080328) (lf 1876069) (lf 1876069)) (node (lf 3277145) (lf 999890383721447462) (lf 3277145) (lf 3277145))) (node (node (lf 123158188490896) (lf 8486466138791496826924) (lf 123158188490896) (lf 123158188490896)) (node (lf 13289160840) (lf 1130496974353940492) (lf 13289160840) (lf 13289160840)) (node (lf 7449960527) (lf 999900281473581064) (lf 7449960527) (lf 7449960527)) (lf 112159246352408))) (node (node (node (lf 1677795333) (lf 126453166161978) (lf 1677795333) (lf 1677795333)) (node (lf 130304007577741) (lf 126459138850916) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311307530437) (lf 137999715991588) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007261) (lf 747678908983590932) (lf 2007261) (lf 2007261))) (node (node (lf 1187981) (lf 16643981336) (lf 1187981) (lf 1187981)) (node (lf 105015777091735) (lf 1080990361923141690) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558297154224209946) (lf 134702925938750) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260715) (lf 7010528450110397169700) (lf 3260715) (lf 3260715))) (node (node (lf 85231410240267290920763402) (lf 7896026204447548293148) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235326147) (lf 126450951569498) (lf 15235326147) (lf 15235326147)) (node (lf 57731273252903) (lf 675614716265152520) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375461) (lf 101166881767472) (lf 3375461) (lf 3375461))) (node (node (lf 6778298403) (lf 116560447045686) (lf 6778298403) (lf 6778298403)) (node (lf 112163810721930) (lf 1103472078591655956) (lf 112163810721930) (lf 112163810721930)) (node (lf 1657386792662138928) (lf 999873891047030792) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 963856091224653852)))) (node (node (node (node (lf 1335429) (lf 14227767307) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 116561118134336) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 1130494776001740822) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 6272568601973985820684) (lf 2023651) (lf 2023651))) (node (node (lf 81000834017446539126980612) (lf 1117009264881107028) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 7822284278442500816950) (lf 12819243183) (lf 12819243183)) (node (lf 122610110881991) (lf 1130511270018580522) (lf 122610110881991) (lf 122610110881991)) (node (lf 3383707) (lf 6125057705276382412822) (lf 3383707) (lf 3383707))) (node (node (lf 46731190509587) (lf 116554273030168) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228341811) (lf 954875278302806092) (lf 4228341811) (lf 4228341811)) (node (lf 123160269340878) (lf 134704670638160) (lf 123160269340878) (lf 123160269340878)) (node (lf 3342661) (lf 7305676356389798494246) (lf 3342661) (lf 3342661))) (node (node (lf 2080595991) (lf 11543593004) (lf 2080595991) (lf 2080595991)) (node (lf 15369674949) (lf 1130488177992351752) (lf 15369674949) (lf 15369674949)) (node (lf 7047274597) (lf 738665112659066888) (lf 7047274597) (lf 7047274597)) (node (lf 3482023) (lf 111063023091786) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 15435874315) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 131955086458956) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 1130494776270176282) (lf 16040845519) (lf 16040845519)) (node (lf 8121147479) (lf 855785093665898508) (lf 8121147479) (lf 8121147479))) (node (node (lf 385041) (lf 126453166194790) (lf 385041) (lf 385041)) (node (lf 91882494649641645491191824) (lf 8486511180285328752694) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526426882133) (lf 1103500667773452336) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293455) (lf 101165136740374) (lf 3293455) (lf 3293455))) (node (node (lf 30238650343447) (lf 1080987063388209176) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362592311) (lf 9150593983432754987092) (lf 4362592311) (lf 4362592311)) (node (lf 1859683) (lf 5534653800828964536328) (lf 1859683) (lf 1859683)) (node (lf 3342673) (lf 101166210678822) (lf 3342673) (lf 3342673))) (node (node (lf 12953313437) (lf 864785693569187884) (lf 12953313437) (lf 12953313437)) (node (lf 15503777987) (lf 1130522262853320712) (lf 15503777987) (lf 15503777987)) (node (lf 16175177901) (lf 8191120055436793167880) (lf 16175177901) (lf 16175177901)) (node (lf 3383707) (lf 8781560015069509140550) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221798021) (lf 1035927978913873974) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 136353804124246) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 1130500274499485732) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264484952) (lf 828752501322055700) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1433759) (lf 12214255640) (lf 1433759) (lf 1433759)) (node (lf 3691405331) (lf 1035944469373550650) (lf 3691405331) (lf 3691405331)) (node (lf 15101272279) (lf 134705074077790) (lf 15101272279) (lf 15101272279)) (node (lf 3244315) (lf 7305658335394219212826) (lf 3244315) (lf 3244315))) (node (node (lf 7896026205551422750854) (lf 116558702215196) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115691389105) (lf 8412724221582542372950) (lf 106115691389105) (lf 106115691389105)) (node (lf 1603338648727093284) (lf 7969660047360073564168) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3440987) (lf 7969786166841337839658) (lf 3440987) (lf 3440987))) (node (node (lf 3422904355) (lf 1080958476085837868) (lf 3422904355) (lf 3422904355)) (node (lf 50032947060803) (lf 138001058463756) (lf 50032947060803) (lf 50032947060803)) (node (lf 131957436235982) (lf 7969849198544423469064) (lf 131957436235982) (lf 131957436235982)) (lf 123154362794008))) (node (node (node (lf 1138699) (lf 136348770959418) (lf 1138699) (lf 1138699)) (node (lf 1062946280693907596) (lf 15435907174) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311307415701) (lf 1130500274633703462) (lf 119311307415701) (lf 119311307415701)) (node (lf 210014640652382) (lf 792714905257377812) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1450129) (lf 116553870163992) (lf 1450129) (lf 1450129)) (node (lf 105015642841239) (lf 918839884214009920) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101305037) (lf 1130512371275055172) (lf 15101305037) (lf 15101305037)) (node (lf 3309873) (lf 7305703376888051138596) (lf 3309873) (lf 3309873))) (node (node (lf 711654513434574986) (lf 1026906483658801180) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14161633475) (lf 8855464099248444571744) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118569510) (lf 6125012661583527231496) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3506533) (lf 8191327243009885143088) (lf 3506533) (lf 3506533))) (node (node (lf 125905692565637) (lf 125356540198966) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921869) (lf 1103478675661520916) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507124990128) (lf 5682263784414951669772) (lf 132507124990128) (lf 132507124990128)) (lf 94561892663303))))) (node (node (node (node (node (lf 548869) (lf 12214919222) (lf 548869) (lf 548869)) (node (lf 1026915284114751620) (lf 13690830906) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713566560397) (lf 1130512368053829652) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 828743704692031500) (lf 974931) (lf 974931))) (node (node (lf 1155211) (lf 1035933476472012864) (lf 1155211) (lf 1155211)) (node (lf 3288719399) (lf 136355548954736) (lf 3288719399) (lf 3288719399)) (node (lf 9003002017000365523092) (lf 1130514568285077542) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195139) (lf 7969849205141493235732) (lf 3195139) (lf 3195139))) (node (node (lf 10134659219) (lf 954868679756480536) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 8265105220901695832128) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008927826794610844) (lf 1130514570432561222) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3211583) (lf 882806693040783396) (lf 3211583) (lf 3211583))) (node (node (lf 15944730714125) (lf 8855473069064303984668) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953868503918561476612) (lf 9150621013826612281444) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 135805726941351) (lf 693629114774667272) (lf 135805726941351) (lf 135805726941351)) (node (lf 3309929) (lf 104465953325118) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1597575) (lf 14362435670) (lf 1597575) (lf 1597575)) (node (lf 2617548809) (lf 126456722931776) (lf 2617548809) (lf 2617548809)) (node (lf 5302214727) (lf 1130507970141470742) (lf 5302214727) (lf 5302214727)) (node (lf 2056371) (lf 828752500785184780) (lf 2056371) (lf 2056371))) (node (node (lf 112710479126669) (lf 1035945571368353878) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226791) (lf 8486367065097252634678) (lf 12819226791) (lf 12819226791)) (node (lf 122609976631447) (lf 1130525563669954602) (lf 122609976631447) (lf 122609976631447)) (node (lf 3326217) (lf 6494001593950499291158) (lf 3326217) (lf 3326217))) (node (node (lf 117108525670547) (lf 1117009263874179096) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638576050203) (lf 9150666036628746534988) (lf 34638576050203) (lf 34638576050203)) (node (lf 122609909481630) (lf 138004682096720) (lf 122609909481630) (lf 122609909481630)) (node (lf 3293511) (lf 7969786164642314584102) (lf 3293511) (lf 3293511))) (node (node (lf 6375858207) (lf 7822239236948668891180) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311429) (lf 1130496974085505032) (lf 125907840311429) (lf 125907840311429)) (node (lf 7584161893) (lf 7010510420318724866056) (lf 7584161893) (lf 7584161893)) (node (lf 3375481) (lf 12348883024) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630683653) (lf 16107266160) (lf 4630683653) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 125358553464916) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396716465226540220432) (lf 1130507970409906202) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7986798679) (lf 8191327223218675843084) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187979) (lf 136348770959466) (lf 1187979) (lf 1187979)) (node (lf 132504104607917) (lf 963875879145439290) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526963769429) (lf 1130534360165761072) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326229) (lf 7305766419586253045782) (lf 3326229) (lf 3326229))) (node (node (lf 84023517546404981246148614) (lf 1080990361923141656) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 96111964126363120197550110) (lf 1035944469642133588) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6913024035) (lf 6493884492663606050824) (lf 6913024035) (lf 6913024035)) (node (lf 3490133) (lf 891803991053746214) (lf 3490133) (lf 3490133))) (node (node (lf 15101075613) (lf 8855355984270085161004) (lf 15101075613) (lf 15101075613)) (node (lf 8486466157489704943750) (lf 1103463281961631756) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856929895) (lf 8191147077034557440008) (lf 62129856929895) (lf 62129856929895)) (node (lf 3539327) (lf 999910174930747466) (lf 3539327) (lf 3539327)))) (node (node (node (lf 319495) (lf 1116992772475125814) (lf 319495) (lf 319495)) (node (lf 11068262641749675245580) (lf 16107044954) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 48933972369429) (lf 1130512369127571492) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905708437720) (lf 7969732111551181389844) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1140957193) (lf 14362001432) (lf 1140957193) (lf 1140957193)) (node (lf 34638307581975) (lf 126450683035706) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885013) (lf 138004682702958) (lf 16711885013) (lf 16711885013)) (node (lf 3227943) (lf 828753601907441700) (lf 3227943) (lf 3227943))) (node (node (lf 1261056275853262868) (lf 126454307012636) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1597507) (lf 1026938369899003990) (lf 1597507) (lf 1597507)) (node (lf 1099008066820260004) (lf 6124994647185017716744) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3277151) (lf 8191327239711350259754) (lf 3277151) (lf 3277151))) (node (node (lf 11476983971) (lf 9150593961442522431532) (lf 11476983971) (lf 11476983971)) (node (lf 99740291179273090748661770) (lf 137998105182220) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407076245678) (lf 8781541966586139164680) (lf 131407076245678) (lf 131407076245678)) (lf 9329000472)))) (node (node (node (node (lf 286739) (lf 1138746) (lf 286739) (lf 286739)) (node (lf 6912598055) (lf 15033172026) (lf 6912598055) (lf 6912598055)) (node (lf 130305886822541) (lf 1130525562193559572) (lf 130305886822541) (lf 130305886822541)) (node (lf 1666396739890462770) (lf 7453151215494289850380) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1155085) (lf 112159514902604) (lf 1155085) (lf 1155085)) (node (lf 4228243499) (lf 1008906378532044854) (lf 4228243499) (lf 4228243499)) (node (lf 52232775720983) (lf 134701315325990) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260675) (lf 909808493958610964) (lf 3260675) (lf 3260675))) (node (node (lf 10403111059) (lf 1116998268757737496) (lf 10403111059) (lf 10403111059)) (node (lf 136902151184567) (lf 9150548936441364922432) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510338135) (lf 138001997692998) (lf 6510338135) (lf 6510338135)) (node (lf 3350935) (lf 999900283352629284) (lf 3350935) (lf 3350935))) (node (node (lf 14832345243) (lf 112161729380396) (lf 14832345243) (lf 14832345243)) (node (lf 15369543875) (lf 1117019159479009382) (lf 15369543875) (lf 15369543875)) (node (lf 1108016365720846502) (lf 6493992579054663139336) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3506539) (lf 1071961177267748926) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1335443) (lf 15033491552) (lf 1335443) (lf 1335443)) (node (lf 7046750217) (lf 116561923440716) (lf 7046750217) (lf 7046750217)) (node (lf 7449731143) (lf 1103500666028621846) (lf 7449731143) (lf 7449731143)) (node (lf 9224480056518695862450) (lf 828753600296828940) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 112711552966797) (lf 9329000538) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 8486421108292781178934) (lf 1450033) (lf 1450033)) (node (lf 8191327264458147414166) (lf 138001058758704) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260685) (lf 747680008495218710) (lf 3260685) (lf 3260685))) (node (node (lf 116558702747794) (lf 117654858416152) (lf 116558702747794) (lf 116558702747794)) (node (lf 532525) (lf 8486466160781729382484) (lf 532525) (lf 532525)) (node (lf 193520556818520) (lf 1103512765085892696) (lf 193520556818520) (lf 193520556818520)) (node (lf 3244363) (lf 855785095410728998) (lf 3244363) (lf 3244363))) (node (node (lf 1826975) (lf 8855256905078282829868) (lf 1826975) (lf 1826975)) (node (lf 56630687883331) (lf 138001058430984) (lf 56630687883331) (lf 56630687883331)) (node (lf 61030076604459) (lf 8191102041038283653128) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473785) (lf 1071975470918910040) (lf 3473785) (lf 3473785)))) (node (node (node (lf 11074084997) (lf 100059450884103) (lf 11074084997) (lf 11074084997)) (node (lf 783720904639398026) (lf 136353669906516) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5839167571) (lf 137999044706330) (lf 5839167571) (lf 5839167571)) (node (lf 16712130775) (lf 7010438369321756573716) (lf 16712130775) (lf 16712130775))) (node (node (lf 1695889) (lf 963856087935844376) (lf 1695889) (lf 1695889)) (node (lf 1080969475564880044) (lf 105560230330426) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12691792317210438565912) (lf 134703463465030) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3277079) (lf 8191327228716233981974) (lf 3277079) (lf 3277079))) (node (node (lf 118208171532435) (lf 7527046286976412385308) (lf 118208171532435) (lf 118208171532435)) (node (lf 105565935550622) (lf 9150666041026793046100) (lf 105565935550622) (lf 105565935550622)) (node (lf 15504007363) (lf 630578721601978376) (lf 15504007363) (lf 15504007363)) (node (lf 3424599) (lf 972868784883367974) (lf 3424599) (lf 3424599))) (node (node (lf 123158188507292) (lf 8486457131592242069548) (lf 123158188507292) (lf 123158188507292)) (node (lf 14564237449) (lf 1103472078054785036) (lf 14564237449) (lf 14564237449)) (node (lf 7584211023) (lf 909828288926007304) (lf 7584211023) (lf 7584211023)) (node (lf 1105944) (lf 999917871512141912) (lf 1105944) (lf 1105944)))) (node (node (node (lf 1368199) (lf 125351036928007) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 15033253984) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544182333624451366932) (lf 1103500666968145956) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056429) (lf 828753600833699860) (lf 2056429) (lf 2056429))) (node (node (lf 5435957257) (lf 15435874328) (lf 5435957257) (lf 5435957257)) (node (lf 101717107957927) (lf 1035953265466703930) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909840411) (lf 138001460625470) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162411) (lf 747687705076613156) (lf 3162411) (lf 3162411))) (node (node (lf 50029725442067) (lf 819740897981153308) (lf 50029725442067) (lf 50029725442067)) (node (lf 13356277955) (lf 1080987063388209242) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 7010438362724686807048) (lf 1892455) (lf 1892455)) (node (lf 3440993) (lf 891813893100847152) (lf 3440993) (lf 3440993))) (node (node (lf 15235113123) (lf 12214288438) (lf 15235113123) (lf 15235113123)) (node (lf 927853687049044106) (lf 1130534357749841932) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129856716849) (lf 74773770665992) (lf 62129856716849) (lf 62129856716849)) (lf 10469212171)))) (node (node (node (node (lf 1106053) (lf 13690830859) (lf 1106053) (lf 1106053)) (node (lf 127005875298467) (lf 16107044922) (lf 127005875298467) (lf 127005875298467)) (node (lf 1062970472097464460) (lf 1130534358286712852) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007251) (lf 666609717644263436) (lf 2007251) (lf 2007251))) (node (node (lf 42334217805837) (lf 1026937272333533268) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449600047) (lf 1080963973643714614) (lf 7449600047) (lf 7449600047)) (node (lf 103367511432038939215151174) (lf 134702523826218) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3482023) (lf 999880488116797460) (lf 3482023) (lf 3482023))) (node (node (lf 14161240211) (lf 1080976068271767576) (lf 14161240211) (lf 14161240211)) (node (lf 16644513974) (lf 1035933474525855808) (lf 16644513974) (lf 16644513974)) (node (lf 105784551419033653416149022) (lf 1130525565817438282) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195205) (lf 999889284209819684) (lf 3195205) (lf 3195205))) (node (node (lf 14832345229) (lf 123156845821996) (lf 14832345229) (lf 14832345229)) (node (lf 14295867589) (lf 1130480481410842632) (lf 14295867589) (lf 14295867589)) (node (lf 9076870067985174806694) (lf 7453223270889304653832) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408241) (lf 999907981276201030) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1089541) (lf 15301640203) (lf 1089541) (lf 1089541)) (node (lf 7046832137) (lf 125358016593996) (lf 7046832137) (lf 7046832137)) (node (lf 16040714443) (lf 137998776467478) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 7969759128750899150860) (lf 2023543) (lf 2023543))) (node (node (lf 7527046286980976582794) (lf 1080987065200279648) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7583703085) (lf 8855401025763917086774) (lf 7583703085) (lf 7583703085)) (node (lf 9076798001593970114710) (lf 1130514568956166192) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211535) (lf 855785094336987158) (lf 3211535) (lf 3211535))) (node (node (lf 1237015) (lf 1026943867054456856) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 8412724220483030745172) (lf 1564735) (lf 1564735)) (node (lf 15101321433) (lf 134706147213416) (lf 15101321433) (lf 15101321433)) (node (lf 3178833) (lf 101166210482214) (lf 3178833) (lf 3178833))) (node (node (lf 12819095703) (lf 94565114003500) (lf 12819095703) (lf 12819095703)) (node (lf 12027736550504854511622) (lf 1130514566271811592) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1630361895557480490) (lf 7010528434717234380808) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3219847) (lf 7969876249829001691198) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221601413) (lf 954863185621057590) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 126458199326806) (lf 1417261) (lf 1417261)) (node (lf 6107619411) (lf 1130494776941264932) (lf 6107619411) (lf 6107619411)) (node (lf 16577650871) (lf 6125057704176870785044) (lf 16577650871) (lf 16577650871))) (node (node (lf 1302663) (lf 954857684640038936) (lf 1302663) (lf 1302663)) (node (lf 1080969475564863632) (lf 112157300195386) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 123709622509781) (lf 16845832272) (lf 123709622509781) (lf 123709622509781)) (node (lf 3522841) (lf 6272631660065350516762) (lf 3522841) (lf 3522841))) (node (node (lf 963857191810515078) (lf 10469457948) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1581121) (lf 117654858448982) (lf 1581121) (lf 1581121)) (node (lf 57731139018789) (lf 828743704423596040) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342681) (lf 1071947978162110502) (lf 3342681) (lf 3342681))) (node (node (lf 1335331) (lf 8855401020266358947884) (lf 1335331) (lf 1335331)) (node (lf 14497136776) (lf 1103478675124649996) (lf 14497136776) (lf 14497136776)) (node (lf 7449927759) (lf 101164197412872) (lf 7449927759) (lf 7449927759)) (lf 116557292929048))) (node (node (node (lf 1677860873) (lf 7114014727) (lf 1677860873) (lf 1677860873)) (node (lf 130303739076749) (lf 15301689444) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311307530389) (lf 1130534359360454692) (lf 119311307530389) (lf 119311307530389)) (node (lf 1941725) (lf 6494019607249497178132) (lf 1941725) (lf 1941725))) (node (node (lf 11879456909) (lf 100059450884120) (lf 11879456909) (lf 11879456909)) (node (lf 101717107859607) (lf 131948912394298) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558295504352788506) (lf 138001460822078) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309867) (lf 7969759141945038684196) (lf 3309867) (lf 3309867))) (node (node (lf 85232590831888008332066826) (lf 8264961085922410414108) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624729795) (lf 1080990361923141722) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 7969669054559328321544) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391845) (lf 1071957878195994672) (lf 3391845) (lf 3391845))) (node (node (lf 6778363941) (lf 117659958689846) (lf 6778363941) (lf 6778363941)) (node (lf 113263322349706) (lf 1130493676355878932) (lf 113263322349706) (lf 113263322349706)) (node (lf 1657386792259289136) (lf 8781650052977196253192) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 11543830572)))) (node (node (node (node (lf 1597573) (lf 14228217940) (lf 1597573) (lf 1597573)) (node (lf 1035927981061849222) (lf 117660629778496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465227) (lf 1130496975025029142) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 6493929530858903093260) (lf 2023635) (lf 2023635))) (node (node (lf 81000834017453136398098442) (lf 1117009265149542484) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040468655) (lf 7896071254737473241142) (lf 16040468655) (lf 16040468655)) (node (lf 122610110881943) (lf 1130512369530224682) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178761) (lf 6272631657866327261206) (lf 3178761) (lf 3178761))) (node (node (lf 46731190542357) (lf 1008922871206674456) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228341803) (lf 8855392030659290234956) (lf 4228341803) (lf 4228341803)) (node (lf 1008928926440472734) (lf 138003205521488) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3162439) (lf 765703203097755686) (lf 3162439) (lf 3162439))) (node (node (lf 4228112411) (lf 131952938975276) (lf 4228112411) (lf 4228112411)) (node (lf 14295801989) (lf 1103472077786349576) (lf 14295801989) (lf 14295801989)) (node (lf 66528037642343) (lf 8781388844198808289288) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359091) (lf 972888582535184458) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630585349) (lf 1106026) (lf 4630585349) (lf 4630585349)) (node (lf 58827026571307) (lf 136353133035596) (lf 58827026571307) (lf 58827026571307)) (node (lf 1071978770998051014) (lf 1130496975293464602) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147447) (lf 882806691430170636) (lf 8121147447) (lf 8121147447))) (node (node (lf 647185) (lf 1080990363735162982) (lf 647185) (lf 647185)) (node (lf 106114751783085) (lf 8855464076158700388406) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106603545) (lf 1130522265537675312) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326223) (lf 972878684648833046) (lf 3326223) (lf 3326223))) (node (node (lf 47830836387863) (lf 1117015860944044056) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341815) (lf 8486529211176512684116) (lf 4228341815) (lf 4228341815)) (node (lf 6913040483) (lf 5682227753418909384712) (lf 6913040483) (lf 6913040483)) (node (lf 3375445) (lf 1071957877524906022) (lf 3375445) (lf 3375445))) (node (node (lf 15100797085) (lf 7822338316140471222316) (lf 15100797085) (lf 15100797085)) (node (lf 14430101703) (lf 1130525561388253192) (lf 14430101703) (lf 14430101703)) (node (lf 15906676941) (lf 828759097586614280) (lf 15906676941) (lf 15906676941)) (node (lf 3408255) (lf 999907975907491910) (lf 3408255) (lf 3408255)))) (node (node (node (lf 7231862348606289805445) (lf 1035927979182309430) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 24741897609229) (lf 15033172058) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134467) (lf 134702523777060) (lf 14430134467) (lf 14430134467)) (node (lf 206716307161192) (lf 7231862348601457147924) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1695903) (lf 475160) (lf 1695903) (lf 1695903)) (node (lf 12282388643) (lf 117653784674362) (lf 12282388643) (lf 12282388643)) (node (lf 136904298930391) (lf 138003608961118) (lf 136904298930391) (lf 136904298930391)) (node (lf 3277083) (lf 101165405372442) (lf 3277083) (lf 3277083))) (node (node (lf 13745439023113) (lf 117658213859356) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575609) (lf 8486511197877514797142) (lf 12953575609) (lf 12953575609)) (node (lf 130307497681061) (lf 8191020976244990836744) (lf 130307497681061) (lf 130307497681061)) (node (lf 3473755) (lf 855785095679164458) (lf 3473755) (lf 3473755))) (node (node (lf 11208532131) (lf 1116987273641672748) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 1130507969470382092) (lf 58829979623499) (lf 58829979623499)) (node (lf 131957436235950) (lf 8191210127429340741640) (lf 131957436235950) (lf 131957436235950)) (lf 125353386082328))) (node (node (node (lf 106507) (lf 954868683179196480) (lf 106507) (lf 106507)) (node (lf 1062944631225090188) (lf 131956831289446) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510330671253) (lf 134702523793446) (lf 121510330671253) (lf 121510330671253)) (node (lf 210014640652350) (lf 101165002522644) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1204243) (lf 117653516009496) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 8855355995265201438784) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101304989) (lf 1130514570298343492) (lf 15101304989) (lf 15101304989)) (node (lf 3359031) (lf 7453277329477995986980) (lf 3359031) (lf 3359031))) (node (node (lf 86871888846986) (lf 8412634117704157593628) (lf 86871888846986) (lf 86871888846986)) (node (lf 15235375299) (lf 9150612004428334268512) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526599) (lf 6272586614173472079880) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359079) (lf 972874283515314224) (lf 3359079) (lf 3359079))) (node (node (lf 94569074278532) (lf 126456051843126) (lf 94569074278532) (lf 94569074278532)) (node (lf 42336231399437) (lf 1130500273425743892) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507124990128) (lf 6051198665889813790732) (lf 132507124990128) (lf 132507124990128)) (lf 1035922481624170540))))))
set_option maxRecDepth 524288 in
private def p39124 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x67415e4685a1d210945dd42bd80ca03a412e83570522020c40089dd01c6107406286b50d0a1bec86782bc93bb19bc06781c90bfe335c29185ef19be277428689e49003023440085af19a543260378c4520ea429c00d802f038601ec0ff90c8a1eb43c465750f3809a01ea878c2a7214542fe0d690bea1db43b40624b1b8f4a1b3258ccb1b0ba62c62877c6cd0f4a1ae2876c6bb21d7409c0a150cba1d62eba85fc2a701ea432c0ef808700de038c10e86230c3642fa875c23719c543a614590df17761bf606285ef0d231af415e86910df9439e8728c51034a3062872c19d034230ca871c5af185543860408083187d437e07880ed1775432e0d690caa1bb174c4cd50db9882067461050d9987e067460f50d7810e064c84346c98f6a1b22865c2a706aa0bcc865804b21914356037807aa1a70314844d0890d3d4346249814aa19f17bc66b50cd854e01bc179821a8dbf1e4c36f50cb854e01bc1aa82f301ea01ec864cc61195e08c45d750c783ce0952860c56f077142661ae82f306990d3e1a790a9198d0d3e84c834f0cde0abc13d82a32146339a84cc1ad213142f61538308a13342f41a78271198e43045e2909906a20a9c862c22b1925430e0c690a6a18342f402a900ea17f0f042c650bd869e42ee85490b6a1731edc36d50b78cde09f4140808b054642ca85ac2812167078412a500387f240cc2038d111a0a349c034842106d242bc69a84350a46149c294848b200542c63da871ea15f108403481a1018a1ad435c86850d1a1cdc39184450a160eca856c6db21571edc35b50a9835a0a741b08350869f0d3c67350a7811205fa83fc6270c3601b4037830920fd0d3e1a790a2a14b032c16650a3835a0d7c1a850a181e601ea84ec1b320e9426e0838154869f0824655834f053a331c12c8c7704ba2fbc1538c9300aa403c1158bc48d871edc361434fa13a339c1ae8cc7035a0d3c1008c77044a324c84d909f85e60d5284ec1ad06a2426e1a782a7053a324c6638225040231da84cc35f19cd425e3de879e8413022c104501f811a407a84ac6910dd5424e81984b6a123012c03d508f8f721e22846c2f502a9082615182508403080400e8208a1170bd41af834c93db0224845434f869e41fc4f6508b821e060a844c7b50d69421e02980b0a10b10b421490839a2240cc68d507f81ae03641aa49ed869e27b484182a7053a324c663822b20fe2f12841c34f035a0d52840c7ff18ed41fe4ea807a93db032c066835493b701bc15387ff83be086a1a7c66f0c46184c1a787ff178a0f3c2b247ff8ffe186c3098d390cd20bcc1178c928f3701bc15381df04391a5e34b879a93ab19bc3118613009e01442b549c98c7219fc401cfe50cb91ffe1a7866f0c46184c2b289c90ffe17ec40147ff9a72184c33786230aca186c2cf87ff07921632401c80313d627741cc838f13aa271a3ffc7ff13d2276c1cc838f13aa27124e4c6230c2619bc4e48564869f0d3c4f6507d803e00cc0ff49ed8cde188c30d86130aca199c4e4c399071e27b44ef8805139227561fa83df1a350d3e1a789d4a0f319c4312861320f141ee07c807aa0f30e7424050758112060a4ead0751a6219bc31386250c46186c3098c390612159c2b28d390b1e01744ea84b1096606ec8198d1b1a4e17ec1cc835f06a20334069829d016a331c5f785f107fa271a4eac9d5091e124469a8d11037641de21c852693ab168c4ea4fe98c723fa283ac2f319cd0d3e17a8ce6869b0d3c06e834ca0e718d41cb850109011a6e34d8702a0e307a40f5862ea0df18c42738666a0db11b434cc7470cc21a643d8469d8d3a1eea835c0a7083541a631c86808d3b1a743d38660a0cf1944318830f0cd5419631c8660a0c7408c01a50618a5e113c3b7874308d9417e3228680a0bb1ef437f505b8e821ee43b6505988a211b2176c14105d91e8e327863109c2199a3acc7a30c1d1d0e3d687428dab1a6436a473f8e7e1ef43ac505781fa0b3282ac6310ccd1a5634a870105d9414e39f874b8f7a1d2a828c2cb0586038a827c02f0062154a826c64b0986412e0a08498a093188c30a8ff6a08f0a8412750458a0216fc1d184108f2b19f42f987bb0f7a1e52821c65d208314b481fc7ab0f5a1dba81ec6330aca19dc240503b889e11aa81cc06b206f03ec03d5035821604aa1f7c37707dd40ce046843306ee0fda818c107025540be095802f040940b606780df039940ae00380030002108424883b3028a40a639290278f261b3a812c0d501b600d2811c1e303ca18ba810c08d177e407e21a83f6a03b01c4333864d0c9e0f1a80dc0f90356072a80cc5fb0c060a7c80bc43d01c540560d7851ea02703e4808c1ab0399403e07c900d80d601ea805c1070259075627e841a839f075406581ce8cdb13a433650098b8619e2803c6310cd9401607e836305a9400e1d99001888a3ffe38f8ffd8f6a1cda25ac29f0bc90fbe046843307dd12be25a861f095d14865db84ef177d147629080df0a393fee31f84cd0cc13fe631286171fef141433c4ff5854a09427f9c3df0b693fc632f855b1fdf1ea43bbc7b90eed3fb627e86789fd70f7c27b4fe98cbe3f9e33f8fe58f4e3f8e3de87ba9fc318f426286609fbf3f7c59d84bd16c53f7e26084c716613f7631f86609fb7116c22e80349fb3079c15082229faf142c7eac45709e1) (ReplayFast.packedGroup 6 0x13c807517ba2f61bfc50a8a2911e20cec0af8c4705ea30628c2cc3d045e314a485c9050676242a8c1c06b0ce2066488390a0a2ff45ec37f8a151452311419d8c4705e630f41148c52a2f731148bd8c3b06c631041198c52a2f745fc8bd8b9ca303079c1508254a2f745ec807517f8dfe3114478815f18320bdc1b1917d987a08ac620517b823619c4309862500ba0154243819922f323c4525811f12d145de619867b187145d614d821a8ddb1e743765173818a422684480788dff280450a833f0dfd45c606580d721e545be391916d86da0eca8b5c1ab02a941b622884cb20d945a614d87fe8dff285437f8a00a1eb18e432f46ff865228a437f90f5199631148b3c1ad21524274861802f003642dc0ff50f586be1bfc62390f506c632c287ac0890cde0abc0d4818302fe430c01780230036070c0ff807b04fa2ec412a822b0542320a3e3d0f518f91bfe19486ff14511d6e3df87038f721d6a37fc64505b21c0c17586ff045a08a46308c6306ba317237fc6ff150a184c30d8cf706be19a2381ca650c8a1c0c38987c70d020cb42868969038e29ba37fc64505b2188c30d91671fd2197c2e287a70f7a1bfc175820b0422163c53e51678c26188c33785a90ace29da81fc52f207e19823d5c7ad0f55459635e80c4a2c7311c6878c26a2c330948afcd0f18891d463a887730f891d063dc8740a2af095464d515586ae455c8aa515d8bde2bda8adcc3d188e189c30d8c19061a0b9c8ab8a94a2b30d746225157867e0cec5545155867a2a528a9c6430a1e1a02873cb1919d9435e676842b19f541fe044907ea19706cc1aa507f84a6094401780dd20e941a62cd8ff09a1f06c44f64191811206424efc089007200ec5ef8c05032304240c8818093b303d486b47bb8f7a1eec83449d7987e16bc6264689855e275c15e8689190208b467149d78d120abc15589d7190208941158c61175e013c8a345218a422e724ebc2ab035a0d54344907f04120cdc18089d70bbe179c10e85e9083a10f4017909d21c2439c1aa830106a20d5c61280651932335c14280f10d21275e2c48c25055e454466f90cb0c4a186c25b86130cd217148a985d913ae277c28a89d893af337c68785ab19a2124c4eb4d0f8ce2343c69289c9092612e4295853b13a5454e07c80e30032451a8a8c66f087a4512875c285050e31e2868c43d0a451bf60328ca7193e1bf40d290d08d131a2415790eb21e944d621684292269453e0db82f506a945361188c56a29703cc885514982124272843c0cb01a2421a8a3c06b0cde01ec06791458c06178a846c06d036e423289bc5df0bce17a420e86908d131a24875c2ab21451a26344819b21d601ac89b90752287006c83d51378336403c883913386be03e40e550eb845644ca344c2af0d11175e87580670d761ba406285d704251bbe3da86eea24b44dc8928bd4a26708b45e150d9994240cc64f4689a1ea0d3c89981ad21460d7c06681cb0d121094346c42b085e2c64689468986be0d3417190a305460384069806705161a241ed83f721be00c484e90e1018a1ae434686e704562e9c895908b83b615dc10946898d1208ac5db4689830a0d7c1a682e321460a8c07081ad21160a2c04290d92186437c1158b9b173a041403380c522621adc115848b0d122e7429386db0a4205da86cc085030a06b4033828b227a031435b86b90d121a3437886cd2286307c37e90d9031645028a1c0850516076c2d7822b049209745cb5141983e2fec5d3913f82be050a89ec0ed01d22e5a89dc22504562e8289bc26504ba3162899c06b035a0d7c07c81cb00f6441c00d90748d471e94351512b976e40cc5da50f5a1160af487a911b069e19bc60e912b0336067461e90a3011241d486180e1054600c485b8bd30bfe322463c83f704ba17bc64385af13d543d603e8081010630f463c81b321e944ae15e8c1d22560d3c899828b0cde44dc63c81ad21460d7c070834d05c644c4245912f0a4e32146469033190e16bc2ff8c890bde14545bc51398b5e321a89bc08b0546094412a90b7003a00940f08c57046242845d25135990e40cc6425133884a3222898c065018a43bc0a5512b81fe0414895512f8916124c2938c8ca25b03c4062512ba13a30f2894c0df06a92c668198d08962f2c5c2e58b18a1b3021486c8c3f018a1adc35c86890d1a1b6c3668177029613bc2458527194d449e0c28176a24b09645e84ac5958a172c56051238c4e186c0d690a306120d52890cc870aee341a88fc7b70d55447661e8c4d0aee40cc625511b81e2322288ccd092222348288bcbe322222fa284bc55b0c1e425c3ba511580aa02c2889c7b70de1444621c90e8a21f1ad43da86a8a21b015c05a510b810e012c05851098b922bca4c3cb7715ea05c44c351078ce2012c0268198a20b10ac2178d068d271ca406286930d7d440e34691018d72031287fc0c5076a1ae487ec7a50e4543ee0338069190943e61b68493077143de2bb83b4a1eb41d415190f1805e0952867c2e3219e0d32874c4ab0a4d433e1af8caea19310ac21790bf996e40cc65a4bdd8b5e0db427783ea93cb40cc68549dd87fa245a15ed0bf216e082487882bd1931200636681428dfb03fc082909d187d0af687a834f217e43c485b82a7035a0d441aa8301057a2f7237dc0f1084a1bf2348c69101890af6612806f2192)) (q (ReplayFast.packedGroup 6 0x32dc8f08cc7210316bc126824b001e0ccc0ba4cc5851e0c9c008801302f60f8c12647ff83522a3c8d390e108623254147819b00c6031435c87a50e46037c0688cc50ffe0ed41b3836d23811ffe06f80dd0ade15c48f4443181be0374337914503522a3c8d390e10336018c15e920b0ffe06bc6238cfb193633cc0d58431184e031408286b721821edc27786db064605ea3ffd0e7151e469c15e920b21021ffc218c42b08611ffe0d78a8f057a469c90590e7210206a4870819b00c6031435d87930e1619ec8e88ca7064e0d1c17187ff046231c2840c1a9151e469c870819b00c6470c0d78d35210a031435d87930e160d1c1189080a1cf018c0d48a8f057a469c905835921cd485606f80d100c6345c81983f71a160d9c1da4431886210bc0d789e4a3ff40cc68b50e7a34e43840cd81af188e33cc0d590e7184e031408286b70f6e1b6c86084ef23fd43060cd90e7018a1ae43d2872319da430481982e319d6484e249913090031e944005105a20a34442138d1aa42333cc0dc8c26a41f1ad4062520d8cde180a905d1e50512326a547c1ab151d48269048295052e320a904cc93052633ea4f2c9e51a2d481e33d8c9a958f16bc5744a8f951e2b1c60e520181de30b289ac5af06462ba2563c22f186d2a3e313861b026e2b1c89a9201066e0c3454752058cf632aa547c1a9045e314c113822b05ce06bc8fe80dd151e0c9c62e8c6106c6424c0b8850d12e206fc5514c61993246946304a8f951e2a32901c5af193544d689a9201958e04dc06e822f224633da8ffc33102ed1e863dc87a10c1d44d656381370c4e186c19b830d226a06bc8fec22f1a6547ee0ed832723ef095c12351d1835e314289ac2e723a20cec547c509026e186c312850d0a2a2a3c54584dd09612b1e09b81a901be037406886270c36189461e9123035e0c346418c8d158e44542778c8720660fdc64284b70066124c12a8c79064e0cf45455115867a4742563c1af191a44d406e81372246320c313861b061a06a461e80810336037c068806323ee324c2f185e9158e31e412a82510066095c1fb8c8709de424c1638c7d01da0a24348509395420cfc5644ac7835e323406e81372246320c0d48c3d0c3618941939115159213bc28a8c8721262b1a88ac0dd026e448c641828f01be47dc64985e30bd206bc6469135037a445463e91f986c6320288ac1a9187a02040cd80cb01a2018c076869104ae097412c8bd3222a315a8fbc1af191a037409b91230cf6320a8fac22b045e33128f9c059025547c61938346a2af037406881d703b6455a8f7c48b0a5214728f6c56f0bcd47ae65591a518ed47a62f38cc6a31f463c62051e780c601e28f2c28f050a32c28f1c0df01ba109c2158d0b1a6a47862c485e6a3bf16bc68b4191807200ec5e9819117f14776031803f00f1476e2f385891a11476614b8caaa3af037c068806318d240cc1fb8c6706ce124c1d950c181be037406b80d119da40cc1fb8ceb00660d9c24990c104451ffe06e80d70ffd420617180dd01ae42028eac56f0439474e2189084a3a30cec54651cf8f261c2a8e6c22f19ed472e1ab82570599439e2148423085a439a8e4ccb105ce3082859d155159d42ae00a80c521561a1a35ec6bd048e1bde3b486f698bb317464a808b2165471e1ae831aa38b0a7c2f351c3a38631528d2c1e12349470e1938caaa3830fdc65b51b7833e02048db47198f4a1c628dfc1e104f946f63878728a377021c1358250a373064c81851b7868e05d438687690dc146d688780c4a3671adc06250ad864e03148568174a35b03148d68444a3630d8c18d51af818a112c8d6cffd0d6946ae14f85faa35332541938cb0a34f022c8c051a5811609a412950cd83be43328d1c65b062d467e03180e7233d46860af8c02a33f026403c919d8d461ab28cdc327048d42ee07e90baa2d301bc8b45195853a0d4285dc1a920ea008c0178d0f0112189c30d90a9232a0c3284ec45108d52fde041824682ff1bfc570817f17ee427485d5199865228528cbd0f5047308e437687aea177343c04486270c3619bc0d490752186008c85d8307061a460413e80fd06c6465614d82d501c608748c8c5d922b719bc2fd4bf782fe2b8404481a920ea430c017915882ff2b84687915b2322306c04481a902fe062c5fb815f11e1464657086ff232207fc84ecd0f0c4e186c01781df213a0c328c9c16502c62fc28c8c089003606a40c1515ba2b645ee1958a14a2b72b8404481f30352430c83a802f133a4566337828104fe2fce14c825495c345ec5f98ae1173a40de035804d20f52b865708c41046e314a570d17b17e62b84035804d206d2b865ce8ae122b2456a8c5c7230769456e57086ff0c4e186c8ad8363060d2b86570915ba30a1bfc17b8c4495c3462c854919100ea01dc623806322f62fcc8ad829b01fa0b5416685e904ae2b840e981cb0a5214dc0c28193189e31445e68423089601fc04c90c78e7a2c2e38786b295c330640d1861b0c4a03440d790c718a230fc870828f2326312c25b849316160cec57051938dfe0b8c8198c4d0852031435b86b90f6e1e94378872d0d9a0924009800f07d614540a551919216311a358c6f70ed21ac28c7cc3b231b03dc13882cca317184c30d8667063631128c4c08701ee09c488a517fa15231028bdcc4522fe30ec8bd8b9d230f) (q (ReplayFast.packedGroup 6 0x3d490080e3054a328a927cca1011646041528bdca497164c2f35201810242be07790ae97e30a0c14480e304aa03dc64a4bdd84aa321c0f08a8f844e31a2218c1a9086203bc627843101de2a3c06f80dd035a06bc5ee8b192402476c9258bf119e6345c69a8327158d2fc69259201086203bc5ee8b19035a493c57492530cf62fc2929c0dd01be2a3c21880ef17ba476c693524f835a10c4077924b064e33ba925ca8f086203bc911d1a7194548065ee843101de2c6468984ef086203bc0d78d20a3ef34d42498c3897bb18940d7861b03560eb425b81ad086203bc54791a72402328c5ee8cef1a420c9c8e0c49315bd2f7621880df035e0eb407780e701a201cc6908be709de344c1f9840707a910c654781a901be03742188bdd189640cc8f0922297bb10c40d48a8f234e43840cd80df01ba018c8fb81ab035a06bc8f491c1018a1adc3db86db0de21cb492891e1249e05dc9258bdca49f49448199255249e494c923524f9872493c67d5255983e494e082832d02f549466148c9f19d6493e082924d864e05ea925c17702f204141938c26a493109458c5247984e30ac662921ca48b426464c524380c6001c03c51df8cf6477a91fd241193548d635f80c4a3ef10c40d48a8f234e43840cd80df01ba018c0d581ad035e45dc8f490c923820c9c06286b70f6e1b6c37891f723fe40cc908921b246a04140ba5235a45e48ce33d8d16a45f0c9c2d783330495486e61984ef1855484669a84ef210547fe688867b1a1547de0d48a8f234e438406e80df086206b48f4819b00c606bc8e080c50d6a1ed439b80d10bc647842f48d0b1a1213bc223923d1a0d475e8d38c9f23c2475a8f4d1e9051e0a4467591e119f547a68d38c9b193e47848ec51e3883e349a8ebd0d9085632aa843d1d9210d470606f80dd2382474c68591e323fd47068f08d0b084634228bbcceb19e640cc2778ceca19343642778ca6886306a454791a721c2066c03190c923d210c462a8c3f247e0a440624bf18b5e33b25eec105183d10c65ee843121920eb454791a70c3618940d681af2182326c67d8bf1184e12dc2498ced0b5e13bc5ab508799360a4467d4bdd886247a486481a9151e469c870819b00c604dc0db9211193633ec14880c50d6e1edc3968bf117ba33b25f8c1a9151e469c87091e90336018c21890c919f6326c14880c501be037406b80d1242d10c68f490c9075a06a454791a721c2066c06e80d700c6476406286b70f6e1b6c378923f035606bc5f08431210e05d4920800f020604141238bf104ae48bc4ec8c1b04be2f2a843ca8f234e06a48e1832724352f868708be102f604148bb4be1a3860c9c90c4431830a06a454791a721c247a40cd806321924764062923f035e06ac35c87a50e461adc3db86f10db610c40b8924117c2421c8fb91c12462095c12391d703b2306a918c0df01960344338866f016202dc00f805707ee10428fbd1892383489c33d8beea10f023c0c392270cf6305a5f0c0d701ba032c0cd8a8f0352469c870843123d243248ec8063018a48fc0d581af2482472c35c87a50e461adc3db86f1075a037c06886710cde48bc8e0923323ee48d48eb8257210e2f849188416a3af06a454791a721c2091c12581d918ee31c42d791d6a383035c06e8a8f08620eb486491a7245e032c337808f04fe47040e082cca383035c06e8a8f075a43248d3922f0cde023c13f81a9151e469c87091e90336018c86491d9018a1aec3c9870b0d721e9439184310196037406b922b0ade0edc28a91c0a4834864655523fa3d2432454780df01ba035c0689223242f485c1fb523d87f20fca91dc15f00f148e61fc8444a46f057c0a251f7983e2f2c60d908703b247da91ac0df019603441f980b317ca13bc5f45233951e469c86491d923d210c40d490e10336032c06e80d700b6014c5ea91cb17c148c61b883f6a45f188c30d81df0b1a0872916c56f2457088416682e306ae0d1a8e5c063018a1aec3c9870b0d721e9439186b70f6e1bc41b483b50ade087411081d705c6091c8e58346a453007410e52279866303c5f48105030e05d2912c4931855488e54791a7035248860bf921f93ae315290ec5af07d5486e0d792198cf6329a8ecc28f23b1485e35c87a50e460d9c019806323aa0ed290ac2e3043547a686491d1885e108469350c9875a037c06880732192109c2108d13224f0fdc1b883d4a193432406f80dd0bce15bc0d48a8f234e0344031912723a20edc1da849306ce0db41fb81ab18554746870819b0e461c943d287930d721b3c062828f187e06ac60f810509260d140a5512780c6034406f819b151e469c0d490e101ba179c2b790c9224e178c2f481af194e3484147844b018a14a435f91bd2383018c1db83b509160db428e9214a24f1cec39e87a50e1e1c8c35f83b5018a0d9c1b6828f21cf0fdc65050c988622a3c0d490c9188e426462250c98862037c06e85e30bd2179c2b781a9151e469c870819b01a2018c86081ad19de06ac613810509260edc38f87210f6a1edc39b86db088e112c1fc852907e6332c676836309de449c0e750c1835e06b46795085a132337a3ffc6a30e7510c621887ff035a32c23ffc43101be037433787ff2192451466347ff951e469c2188c95051e06a4620832721c2066c06f80dd00c6031435b87b70db61bc43ff8cb52066) (ReplayFast.packedGroup 6 0x42a465d528588922fc493f8cfb0522428c81991d30342020403180c50d6a1ae43da87a50e6e4a3c942925a8f8f1f1c64052858dce1c8c8019284a51f2fc48e980810342112493f8cfb0522018c06286b90f4a1b9c39186b50f6a1cdc8519033251e4a56819843120064a4e675835125230d74668528fa50a3422946c431130f320c4c38350a5170b8c1aa5285852210c40318c8919de076c2bb835505c6084a93fcbf121461124881c1a1010219ec881527b86e203dc20d5103a20603bc6935103851e474c03180c50d6a1ae43da87a50e6e1c8c8198d1123a6349c801c063011a145428683b3088a0d9c1fc83f488932fc48018449234e49e464d4449a006440c22482a305324806641822b196111268818bf1200633ec851843124fe1124904828b052a0d4463e898786ba3202224c08d04aa00cc1fa83f903c2094412b861b2066188c2cb91d303420204031866f018a1ad43da86a90e6e49f493d91bb015e17fc2869201130e112464485771a1148062e485cb221205c44c24cfb869e33ea881d003214640cc5f891d3034202040318cab18f2326c14a920124fe440c942520197e232ac63c82952192428c04680e107e60fdc1fc836724014a16366843106aa0b8c37e8c1f229e3262801d0a3011a400c070828307e60fdc1fc8367250a469c8649201a402328a942d003250a0a645f8867b2513324c943c22b198d4a165f89204a0072fc493f90032507469c90252818bf60b5293fc0ed01ce03bc6518cbb23762f9a801cbf1066e482485191d30342020403180c50d6a1ed4354867b200549f601c809ca4f72f4c1138bd0a007023404084311956094412a8257006607841fa8c7707f2400c01e809d17dd49de1b18cd2a1472fc42779277214633b4153829d24a949de2778bf11a3649dc6808ced24f342a415e52778862321c33d8ced06a247f61158cd306ba32da851c4ef1a0319ec68d4bf197e234040469033086e0fcc1fb8d0b07f20d9c69090a3084203bc2f185e70bd215bc2238fff221934065f88d0121470a7c15492629a032fc469084311a02428c65391fd033e4394679835521520c04931ccc1045632328fec5e70ade2fc468b926519e6498c8fe9275883e018c1b683b4a4cb179c2b7841f01de0204031828f018a1adc35c87b70f4a1b6c3788723198a44348fecd0b23c247f4646510d80c60ed2851cbf10116497a680cbf11a2e348406a80cf0876342c8868cf324be329c680926521c93406218835117e2345c1b6841f01de428c040806324c60ed42b785df0bd234041428cc124e70d7466f4d01883e031435a86b70f6a1edc39b86f11a01498e68b841f01de020403187230f4a1ae4062828524c544365f8843b1a160db406780d5083e03bc851808100c6067c92f8ca7051e031435a86b70d721ed43db87a50e6e1bc439183b50ade177c2f48d01888e0fe41ef83fb07fa092c6808be904ae443292fd18124bd462e031842d2206462a938c0ed01ce2f628c5c0632315497612d824697e32fc4154829f0506038406984ef24aa40cc1f983f707f20d9c92e526f818a1ad43da926d8e6e111a92ed25d24d73224934c22b19754976900925b990a49661158cb4a4ab32dc857c22b190d2fc621886710cde49542f18bf1011a0fcc85783f697e349542f18bf109de33b4854920ca4ab2fc492d84ef03420204218841d087610dc6838ced24aa344c1aa921b01de0b8c082849322620a1492c525b89de10c4337925b0bc64974046925707ee326c013835120a2180a92ec43119da32841a8808b2302094464382c7045632da92dc0d5086e2f76650918117b949668548cb697e310c4338866f17e2023421b83f307ee178c857c02706e249640714bf197e20a3c92d84ef0342428c04080632436344c08280ef0846031435a86b70d721ed43db87a50e6e1b6c37887230dce05d485785e30bce17a42b792611a0e478464382e703b6084a857cd13084603bc06a80db019e10ec68390e7215e091a5f8c4ef249e2fc40468437004e0fda92dc06d214610c4338866f17e20a3c92e925aa4b3496420d525b89de068404080631a2603bc21180c50d6a1ae43da87a50e6e1c8c92d85e30bce17a42b792611a0e4784643822f1a31498621180ef00c6112c28583b6a4b702042778d1301de06840318423018a1ae43d287230d6e1edc37886db0d6a1ed439b806d08620354067843b1a0e439c12390af02ea03fc0089253876647562458156a1cf018c0eb801303b60ed48ea8c86a15f0614338866f04ae42bc05880b700ae1042857cd1308462f9404b850d08892fc6277924f24ae2fc486c50a3a15e428c155926119e5428e9308cf32146337a857d0e70102494c046843707e60fdc1fc836724b60a0c1558cef215e45da92dc66f24a6023421b83f30ce20fdc1b8841b004e496a933c2590d11494e87384ef19da0aac8518cd2a1cf13bc1939253004a008401380d901b609548735265a29e337a931d0a9198149861938ca701164604152925f84aa32340f0822718e14976046843707e60fdc071837101ea106a92dc4310bc6038c92cc0f70c05495667682ab229e334a929c4ef064e494c864808b23020a9412a81e124aa495e04582a504aa00cc21b83f6a4ab2a3c6435253864e2fc627784310ce219bc927808d086e0fcc1fb83f900660d9c1b8841b17e2)))) (q (q (ReplayFast.packedGroup 6 0x1ed439b92a9245a4432954c0cf01c202040088175030a0b442f49287205948a63dc85c5075a32fc1478081033e018c06286b90f4a1b9c35b87b70de21b6c19386230c36165c8408c872242076c109822b067a32dc669836315994206193828f033e020484047b9889219bc95a87b92452346c21e92a785524512914ccbf051e02040cf8063018a1ae43d287230d6e1edc37886db089210c466292a924511ee695a92a724a91e263c487b90f7e19f295accbf051e02040cf8063018a1ad43da8737089210c495a829b2452346c21e85e30a4617a468992878a52112a914c06f197e0a3c040819f00c6031435c87a50e461adc3db86f10db61ad43da8737064e11242188cc5250e49d48e883b30ade0fe41ef83fd091648a443c824b0a4e095c067843d016a2fba95ac3ad0892188c30d92a71a3610f4959c29f24954a9e65f828f0102067c03180c50d721e9439186b70f6e1bc436d86b50f6a1cdc1938449198a4a1c218806323a20ecc1ef848b049a149c0ed843d19254a1e2188063254e47be21e8d26a3a3018c1d991ef088932fe0cf8449010232fc1ed92872566495c8e89249a492420a959c3db21b210846515287886210d4293848b011a0fdc1b3803320660cdc03192872302495c12a92090532031435c87a50e46496c958c06307654a1e21884350a4614a404683f706ce0fcc1fc83db21b24abc38f87b50e6e11146514cbfa50e32fc212842b1a2532fe9438297033e1124040843100c6031435a86b90f6a1e9439b87230d9a32fc8d38ca12556327c8888439183e149c082848b093a05140b18ca4a55f10c403192a6a5570db48d38063194649d41d9848b0a3a14a42e5844a997f4a1c14b819f089247ac0b792ab0892067c14b808100c6031435c87a50d9a32fc645c43100c632148888439183a149c082848b093a05140b18c8a997f0a5c03180c50d721e94366833708624abc070852709164964888849d0456052603191c9197e30840b18148a55f022c218866f04a2095401281e10502496421c92ad81ea038a955c297033e49a692a808100c6031435c87a50e4610c41b683dd18fa49a4954c0e1254f149c24583b2a4d3022c12a81e122990f7603180c50d721e94391857724ea49a20b7c08b0102018c062844908620a648d2918b04a2095412b802503ae05bc95283dd1a0d4a9621c8bd181fa038a1eec6b70f6e1a1c35a87b50d5202040318c6717c600f41ee416f8102018c06286b70f6e1a1c35a87b50d522f4401e8227190e2f4c1b6816e97a31adc3db86870d6a1ed4354808100c631a45e8836d007205be0b78098a3d70a5c040819f00c6031435c87a50e4610c46508c79254a327c888843923d6307a952c57724ea328a943c449214632ac04591811926440c94351eb8a4e0414173848b2261440e655808b2302324c11391eaa14710c421e85230a52440c8d382a923c2178c64f92a10bd2428c38f87b50e6e112c6515103886210f48429103254731e41158c94a5434a54683929f883e342294ac4270842344a93cc289052631f28b6c43d0a4e122c0cf80812222440c63c9003183d440e33782a52289428e218843d0a4e122c031916d249d421621e85270916067c04086230c360a7c2f3859300e2444407e80e30116328463c8ca3183e0a4c20f9003820a2fc6173913088932fc42249003214621cc6799103210921ce93c8081033e0c9c439929519814a7633785ef0bfe174c57b5295846e34ca439d0331a6a342c217829100c6031435a87b50d721e9439186e710e601bc35b87b70de21cdc14d8d21252a44342b7821d03ae174c1265295852202341b3801307ea09341fc85c9088d21ce69a82911a1610bc21880630c46186c646859703b615dc1098873076e0b8c173848b02b630ca851c4492006329c0469181191a428c046829924bd400e224900324f303bc6905273991a34d4311861b1a1648be2cb91bb8aee2bca8c5c2992375400e5f884491a2e400c679918b210b323484282bca3171124881d0a308620a749398350a0072fc42248d3508560204031819f052e031435b87b70db61bc480191a7194e16bc193922f049a003c0ba500397e2112469a842b0102067c0318297018a1adc3db86f1191a400c65385af064e076c1265003889232345f88d35085602040cf8063052e031480190a384563302801c08b0d6e1edc34386b50f6a1aa4224808100c60a648dd825104aa2fa412b81d700720f7693e809907ba05be0b7801488932fc485184492316440c80180ef24f233ba801c44917e2428c8c5910319f60a448e981a10102018c06286b50d721ed43d287370e464a5415e9177200633ba94acbf123a602040d084492146462c8818cfb0522018c06286b90f4a1c8c35a87b50e6e0a6c94a929aa50b0234031927f0b8e4a1293fc08d00c649fa94dccef2533426466b52858896111c28583f907660d9c1fa527fa21a0edc1b3850b247348e41fa518ba1462fc493f9285231603b40778cef053a32ea8c5cbf1214649fc9428cfb011a03841fb8367050640cc8e981a10102018c06286b90f4a1c8c94c829d24b6462c2bb87c6a5332fc467d806322ee43dc6415285811a03841fb8367050640cc8e981a10102018c94280c501de4a5e33d8d26a50b19ec35c87a50e46474c0318d110a2a0eca93fd27f250a4a3e07680ef19de) (ReplayFast.packedGroup 6 0xc041aa45d1852a10c4224816f0a46241405e85d1215233b22e8c0bd00c605bc22484310a4e122c2918529052a0a6c9458cfb084202041b683b30e3e1c8c3da87a50e6e1ae4225844507be1744062817310f24a3607e9080a51710842f185e70bd23ffe2b78ffe852b02f414a9287a15233ba92cc42f075a10c4293848b00c649641b3836d24d244841db5269811a0fda92cc42f255d0a5605e83ad02de02fc67d82950aee42a4641429580c605bc22484310a4e122c2918529017a0eb405f8cfb24b20fb4217861b0c46165c0408295221310bc8848fff876e3ffc22543ed885e0eb435a86b90f6a1e9439b8723088a0ecc1db83f906ce0fb48905259817a0eb40b780bf19f610bc30d86230b2e112421885230a52149c245808100c60db41d9871f0e461ed43d287370d72112c4c3829582e6031414182952519261e2f485cb15e905be05e8449087210f40b78ceb130e32d415e9249845632124c3c43101c202f42248439252605be05e8449087a05bc677898719760af4922c22b1911261e21880e1017a05bc677835106ba335a0b7c0bd089210f467d84350cde05bc4c385ff248a0af46768cb10b5e17bc1918af6a48b112421e866f130e17fc05e8cfb02de0a4421a8439083a020403186230c36165c92a85af213203140b98af50b962bda84cc6b90f4a1c8c35a87b50e6e018c1b69275076615dc2458c7d0a3a17bc9434987817a112421a8987248a33b484c8cd2a48b491405e8449087a33ec0b784390cde16bc9248af30b9617ec57b52498c46186c2c65245864605ba4c3c0bd089205bc21a80e1086249144c38ced06a20d746694987889210f430d84390c46165c05e8cfb01c210c42d78af30aee261a922c0bd089210f467d816f052210d420e80e1010210c40318173018a1ae43d287230dce4a340ed857724ea084c9458cec82df112421e80bd02de49148d382bd19354916224843d0cde05bc2ff80bd19f610d421c841d0c46186c2cb92a3163205cc57a91198aee4a7463e4af5a2122bd258cd2690f730a2c14a8c7c8bab08ac63c416f817a05bc8d39245193505be05e8449087a33ec21a843901c2035421886230c36165c0b787b90baa2c648c590a919352c6605e90a917bd1756338866f011e0ff420b85d48f7332848908ced04a244241a882c715e9175656b85d315a905be05e8449083a0384040843102e605c42ea80e502de462c64d835106ba32620b7c0bd089210f467d8435083a2f540b78bd28bab02f4224843d19f610d420e8ca1190e05be14a816e81cb00e41b683fd01361ab435587a50f6e1c8c39c91d0817b112421885d501ca03b407380ef197634541938be7010e02f43dc908116324462917c2e70b5e2a5288cc7b9066e1424313861b1a12344c88c92b9191201c418682e725522a542d78d268f7310e468440bd8892175407380ef17ce021c0768cbb1a2a0c9c072843100e60eb405e852321021ee41f984070a6e0f4a840c06f0536038a05ec449086a02f23dcc3ad017e344c69385af0f7134565f3918b1945242e655918b17dd02fe311861b256502f62ea80ef01ce03b405f80bd01ca067c224806301b6038421e91ef1a2632ec5f3836d2316328c19385af0f7232fc3db87210e0e0ed42b785cb15ee48ac1638077121532fe36d86f121011ee61d686230c3648bc64445d5889210c42ea83db086a148c3dc8cbf1a2a241458c91e18cde109495390829a2b0234224843507ee40cc2188027190a345495492589a2b0f6c9244cbf8f72112421885d5086a148c337842f0842349c65f82a9120a451265fc08d086a0fdc0138431255249aa482c08d07ee0dc401383f30cde0a6c07180f703a91ee62ea808d089210d41fb84310a460fcc1fc83670a4e122c65f828f0102067c03180c50d6a1ed439b86b90f4a1c8c9588529088a2c622eaccbf064e067c22480810862018c3dc841d0a4e122c94a89051a0e01c4888849d185634540828163028a1b3c3c986f50baa347c68d84251a25347e15491e08bab30ac20e828f066e10c4313861b190e0c340ed82e7049a21442ea822b1a364aa465b4905889232fc3dc9295064e107c1f08431083a149c28484311a12127448292b902c6347a954c6230c360a7c2f392a50b251ee665f828f033e1124040843100c6031435b86b90f6e1e9436d86f10d9a1ee495490811a0e444421c8c2b0a4e0414245849d028a058c68a52a98f7232fc1478081033e018c06286b90f4a1b3435a87b50e6e112421892290a4e122c69892b719164aa48018d07222230aa95bc4310a4614a415492bb22a134c621892290a4e122c0318d11256e1274082814502c634c295dc29b23b6178c2f4844aa553112465f828f0102067c03180c50d721e9436686b70f6e1bc41938c8b03b609341ef92a8a573446461652b79a22444461c5003833e020480152a980c6031435a87b50e6e4aa495ac22f1a494aa621892290a4648b62948444a45310e421e8d108f7332fc1478081033e018c06286b90f4a1c8c35b87b7064e112421887b90a4e122c1d986f10db60204008801302ea439e19982468f7332fc1478081033e018c06286b70f6e1b6c37887b9210248a403786b90f4a1c8c19380e11a26439c1238257245a096c65b522d819e03840378081033e018c06286bb0f261c2c35c87a50e461adc3db86db0d6a)) (q (ReplayFast.packedGroup 6 0x21b2547c19f0e5202f40408063087210f421a9209018a1ad435b86b90f6a1edc3d287370e5a1c8c5478c85190e324c1b6911923a12a3e040819f00c6031435b87b70e5a1bc436d861b087a188c21c8597086a036c05e8a8f1a0e30dc5f083e4951f02040cf8063018a1ae43d287230d6e1edc36d80bd08622a3c193817b15ce03fc00881050aee0ecc8ea8c38951f02040cf8063018a1ae43d28723220647ac2bb91a524ea2a3a394c72918ea31848e68c8298eb108c20f89e498c333f43948c75241247fc9278081033e018c06290330d6e1edc39686db033e02f40408c6124b60c9c0bc818521ae487491950d78862435c673525ba0661adc3db872d017a0204881867b24b5318635b87b70db6067c05e8081086200440bd8177044e0c9c0c28c6121af03f486b4c75833e02f4040843100c602fc14f85e30bce01c481985e9252231d46468c79051e0c9c06286b507861ed456f87370a1e112a63ac19f01020a4c5f6c063018a1ad43da8737088e08bc1138d1919c631d41fe8bed06c64632948c08b04a24a3e16480e2a4bf03f40e64cfd8e5202f40408063083a33f46798ceb034240cc21d8ced241233ec06286b70f6e1b6c39691af002205ec1968176a35f48741f28c9b07fa462c5ef4cfd883a1ca405e808100c6067c67e9209018a47fc8d7924ea4b7345c65383e523160ff45f452398d6e1edc37886db033e02048419103198a48e2927cc8d23f719ec64951afa0661adc3db872d235e48e433d841d01c2035405e808123f548e635b87b70e5a1b6c0cf841d019e035405e80812106440c1f2832707f20fec1fe81791a0a2fbc0c28057016547ee92f8d17243a329a8d7c6b70f6e1b6c0cf80cf017a0204218801102f605dc1138327030a318486bc363039533f60cf841d01c2035404084370876341c6428293018a1ad435b87b50f6e1aa436d86f10e5a30dc1f28007198a327c8c5825117c6095c04e4c378526033c06a808107f20fec1fe8cfd17c6462c02b8c9f23f602d25f0c19f0102331464f8227234a319a394c0bd0102018c311861b075a108439480bf2412165c5f08cf3190633ec0d08577018a2dd435a86b90b921ed43d287370e46112c2878c1a97c30eb439480bf2412108405e808102d610c4031819f018a1adc35c87b70f4a1b6c3918c1b091603f461b808d07ee009c01880e30532055c5f04c378d721e9439186b70f6e1cb41d68421017a020461b910d21ae44842bb83e5223348741fe8c7923162f4a86bc6b90f4a1c8c2108c37221a433e6498d018aea34e261bc36d1a02345a60dc3ad07660edc1b3836d24d2448468d472988420eb405e808100c6188c30d872919e6320c0d08c1b19f648242cb8577018a2dd435a86b90b921ed43d287370e46112c28783b69837108405e808100c610dc676836d183649d42ba8cf698371c8439187b70f4a1cb435c83e5018a0ff41468b0b97be462c64d472988420eb4040843100c6067c3949209087e031435a87b50e6e30dc2458c1b01b603540ab8b0b006214a491c4c1b8102067c03180c50d6e1edc36d80e101aa02f40b58be124be46942498c1b044e307261bc6b90f4a1c8c35b87b70db61ad43da8737033e033c06a8421017a0204218806307660d9c00883f502ee0fe40c284450a520732394c19f01c2036c06a8421010210c40318729091630dc062828f0526323463c849304aa30740178156986f1ca4245843701c2108421886b50d6e1ae43da87b70f4a1cdc36d872302de44342b785df0bd2112c14a85291617033c06d86270c36056c0e9836306091ca621b819f01c20354210808100c61124062828f0526493c63c836d231609441d98bd304ae1ca41fe8b0b24f9112603186b70d721edc3d286db0e4605bc1d94295852a15d4646849318390a566998493186d05be0cf80bd010200441b6817b064e493a05ec0bd251e11240b7829522320a9c8a882bc852b433c05e928682df433c93590a902de171414a80bd19d64a6c81990d682df433c0b780bd19f64a1c92c9119817a33bc867c29502de02f4867911919f610948d782bd19620a2c94a51afa19e0a6c85480bd02de0a54867911919f610948f49294a23310c433782a91a3e178c67583512522180a867c295089210c40b785230a52149c24580bd223233ec212929b21521ee492d9111219e46bc0ce822b183946be2f784250102018c8d750db8e6e112a867c08102d6436c6108105219e44c294dd209252b0a54224843102de149c24580bd0102018c678cceb222212746138cf1020a06740b1928b818a43bc0a25119889205bc1f6911924b319bc8a2c2ab2289446605e920087db10c429380bf053e0f0c2f3429582de02f414a83ed2232492c15e8ceea49719bc953511987da0a540b780bd08920204031911919f610bc92c87b90e461e9435c80c502e6186c1d686230b2e19bc64485ff0aee2bd288cc3ed075a05bc05e9119055633ba88cc6230c36492a1f6c295089210c40b785230a52149c24580bd0102018c21083ed234e442467d82bd193632c414885ef08961cec39e87a50e1e1c8c35f83b7018a05cc94e510985524a2a1f6c421052a1124218816f0a4614a4293848b017a020403185d119f61ee48848173018a42641f651098c360eb43118597223244222e8c06325160aac9004295817a0a542e8929aa527) (q (ReplayFast.packedGroup 6 0xeb40408063018a1ad43da873718ba342421f8b19218934261fa83f9088e17bc9444caf82da10f465781a124c532be21e816d24c605b4881823d195e43ac1468c7c995f440c21880e11a120d441ab843702da020403180c50d721e943918caf1a0a47f46434d058102018c06286b90f4a1c8c35b87b70e5a1ad43da8737017a0db493a83eb076615bc24585df226e17a41208d05089532be0708063196e0db41d98caf0926453c610510381c2342406a816d01024a8c12a81e122064464143914ca23303840b68c5ca207038406a843106a20d5c951825104ae10dc03180c50d721e9439190db226e15bc1159275190d436e0708c5d98fa089c62e4d09886e03840b69201120b05b404080630cde49e41f6c0c502de15bc30185de82db10c41f6806f234e0a6c0b6841d0892436c8eb91db23a6342467d842b120934268e980bd08622b1c1938d0910da4a9286dc449083a109c21689059a42344c4828522889310742108425083e31d484185231a3e2414683416d82da11240cf928699ef10ec684444982da0fb494c844890e710f4690444982da0fb48d380bd00c602046778cf7194505b61f6829b00de02f40408431089221cc0cf819d215203f464c8c2701c6149c2558087011a21b46758bdf19da05b40724873a15221ca698c5270a4622be26e84b290e711241f6829b00de02f4040843100c621cc8f480c50d6a1ae43da87a50e6e1b3486d91031a6233ec6798ceb20664a944578cec9a630a6c8d3806f017a10c456385270a4634c44828ca5064e2ba443685af254a341a652c48b00c6327c255849d183e3294082816302892b1e6858ca71a6a40cc1938ac71a2d440e68f92b71a15436e1f68873234e02f486d91352205436e22483ed0536469c03780bd0862347c6758c9f064e21b45e8487388920fb48d380bd010210c403191272232421c06286b70f6e1cb44398c9b19f633cc8868523120a33b2439c6b90f4a1c8c35b87b70e5a1b6c1f691a7017a0204218806310e6149c291848b120a0ecc86d8011249921ce05e80811a6a329c439910d1a2d44661d683ed0536469c884911919e5442621880630a4e148c24585292211446605e8073194e499419391191a2d449e22483ed0536469c03780bd0102018c8939087018a1adc3db872d226a326c67d910d19da023490b513588920fb414d91a700de02f40b5843101fa038c436867b2385449e22483ed053601bc05e84310ce219bc89380fd01c6021c0468bdf082e33b4447c3fd111d449e1f6829b0892179c2b7806f017a0204218806301fa038c046886d02de0d04062511990da449a224d0a90891334621d8cd0a21b0db490e50e7876600441b6814b18552b8e5718d058a1e2b7a224cd050892067c64c843919d5112668283ed234e112405e90e72207326c6758cfb206644d467650e787da469c22490870102018c0628d05017a19bc91c867b21ae0c9c57485c90bf62baa86bcca70872327a682c44907da02f4040843100c634140cf819d193233ec613843519da0db48d7872f0f4a1c8c86b4d0587da469c2249087017a020403180c51a0a1adc3db872d21ce33cc67d843519da0db48d750e787da469c22490870102018c06286bb0f261c2c35c87a50e461adc3db86f10db63414067829b00de02f4873832702f60044007910d048e15bc12b922aa1cf469c653843521b71ae43d287230d6a1ed439b91a722064aac6504d0588920fb405e80810862018c06286b90f4a1c8c6828cfb21b6435e86b8ccaa1b714241d6861b0c4a12dc613849316ae174c1db4d058102018c06286b70f6e1b6c1d68509087e033c06a83ed053601bc05e90db064e472c0bc817b0cf634140c280ff02060dc460b83f500b60e5c09650dba5060fb286bc29b00de0bdc8ba8221005e15bc0ae848b076d11261f691a7017a0204031843d087632642248ceb193e33de193828f018a1adc3db86db0de205e40bd800f21cd32660cf81a119e5112604080630892031467b8c99051e332a64cc3ed234e33dc64c444999ee10dc21e83ed05361ad40b787b50ade1cdc2ef85e90896337c21b8ccb0a1e112267bc437019e0fb414d91a700de020403190d7018a0d8c16a85d9043a077c86d828f19ee08d463150db995208d462c50d787da0a6c21886b502de1ed42b787370bbe17a4225852906c6074a0b7c6b90f4a1c8c35b87b70db649d4886816f19d90fb685483ec915f022c90188aea10b0b1c12843ed87da4ad46444cf1a52e3482547d0e702f11ca62ba8d2487db1ca4547841d0842109420f83ed21052a3e5478c830e5202f4040843100c64214293852307da122c294920919f633c4311861b075a306c2bb85970e3e2dd43da85c921b5421605e8081087210f421a8ceb19f633b42bb836d24ea46bc630c72117c31edc3964a8f8e5202f42188a8f083a1084212841f18c2420a547c19f0e5202f4040843100c62a3c293848b18c2482406286b70d721edc3d286db0de21cb439186cd18362f846988c8b00e240cc8889003248e47ac07e8cfd81160a640714be18862149c24580bd18c202040cf8063018a1ae43d2872318361adc3db872d0de21b6c35a87b50e6e148c2948c851a2211141fc8be11a0e2f8e04683f297c302f40408be107fa48745f1918b193d306e0318c1a98c302fc14f807120664a948428c37864e) (ReplayFast.packedGroup 6 0x69c6198d0f18a11a360428063029203142b786b50bbe1ed42f4926c850f32848d28c688293018c042869324e902f60a480ed01de32ec85480bc82f3320c67d86230c36165c675857716e905b685c8720817b052407780e701da32ec6778d15064e052405e807712010526143816d029205e420e8cbb249649122e8c25d13650c8e88a9092850f05e40a4868d1a4d05e60b6832302f2174415e82868bab40cc2cb45d182f20c8c0a4816d08620aac1aa85d1050a1b9c171808119120c049258c2d19ee21cc082819d242505e60a48cef0ba205e40a4816d017a0c9c574866f0bfe2d5c69345d18ba2469c0a48ca282f305242ea808100c60c8c0b685d1234e482c06286b70f6e1bc436d922319de05240b680bd01020c9c436817b02f2003c0818185048e095c12e8259181a2f9c636924b00b2033c05846fda272324a373c22b064517560cf8cee8ba30c8c0a49244864705240b68cba829305b405e84310c4e186c0a4841d0842109420f8c752106478492c90bf0ba240cc8888ced190e0c8c85145d188424922191c30d185605be19382e7151905260b685d102920af40b7828784561f1a0b7c16d0ba2052415e8322829305b433785d10bfe05bc05e80810862018c0a485d5050e469c84386fd033e031435c87a50d9a1b9c2f7867b15d62b1c1938ca50a4d1b9e2e88287234e421c0408063017a05bc0b6866f0bfe052437e819f018a1adc3db86f10db605ac45842878baa05240b6866f0ba217fc0b780bd08620a1c373819f033a241464c46e782921b9c2e892090102018c06286b90f4a1b340a4816f10d619ec1158c8b191921ae2e890c5029117560a4816d0cde17442ff816f017a17548d390870dfa067c43546fd99f633ac64d85ef20661bf2435c08100c6031435b87b70de21b6c8d3816d0cde17442ff816f017a05ac4358439158e19ec458ccab23863172435cd11193e17bc1938aea8bab052437380bd02de17440b6866f0bfe0a1c21c822b249d0a1e311861b1a22165c435414982da19bc2e885ff02de02f40408063196232d46638b77033e0a5c0459181018a31f435c87a50d9a175414384310a4e12ac245849d029117560b68439050d17460b7816d0862174415583550baa492c1798cd08bab05b42ea88b124b1175665a843b24b117460b7816d017a020403185d10baa469c925920b087a10ec64c8ceb193e031419386b70f6e1b6c378817b001e49722eac16f0ba210c445885d5033e067464c8ceb120b43a461345d582de1744373816d0cde180c040806302de174414480c50d6e1edc37886db16f205bc2e888b10bc60a942ea48b1887649222e8c16d196a10ec68f8323a3ea31f20b7c16d017a188c30d866f075a05bc2ff8323057a0d3c2cb886b0f7231f42bb85c916e90c8e0b6866f02de17fc19180bd0862018c2e891a716ee22c40cf8c9919f6149c29185ef10d6122c2948ffe916305bc2e891a7210e02f40b6866f0bfe2ddc191808100c6031435a86b70f6a1edc39b872d120a33ec64d85ef221a22c4223923d19d924160b785d1234e421c0408063018a1adc3db86f10db61ad43da8737017a05b433785ff16ee0c8c218890516f30c9c62e4905995617bc225867b0a52148c65345d182da19bc0b785ff06460eb405e808100c6188c30d92090b2e1744062819f19f621ac65845d1875a186c31185970cde17fc21886b90f4a1c8c60d848b0a4e1744862886b8bde1ee22e8ccb107db331c143c67b198105be191816d0cde45140b68323249610c40b7819f1932149c291848b0a5217420b7c16d0102018c0b791e5018a1adc3db86db0de20a1c1f683270dcf08ac64143ed82da19bc3018c5c850f0204031816d23ca031435c87a50e461adc3db86db047a02f421891a910d605ec07f8011020a0ecc8ea8c2082df05b41f6816f24f20a1c641416f87da0c8c0408063018a175492b82a523da05ba1f6c16d1962325492b82a512090c8e0b680bd0cde1b9c8d383ed057a17fc5bb8323033e326467d8c9b086a17bc37ecced0b5e2de2191c0bd02da1b9c8d383ed057a19bc2ff8b77210e020403180c50d6e1ae43db87a50db61bc439186fd0646317605e808102f62bac00782b7048d2dde8d48cc715d22d5e2e48aea8dfb19bc2ff8c9b192a32ac2f78b790cf6174c6539275086a32821f6c6e701c210c421e83ed19324a4c87243ed886e10f437391a701c20eb40b680bd0862018c30d862507da0d441aa835705c60bcc18084b70dfa2ddc1428b1916ae090c56f4b7782da020403180c50d721e9439186cd21ce2c6466f8d0524492c66660849318411bf61d68ca71942307c1b686fd09261b4c8de83b287db10dc070816d0102018c3378b1923ca0fb258cc4370dce469c070816d0102018c3378c9b192a0a241f646e7875a05b405e86230c3619bc65785ff0b2e1b9c0cf81a119f61ee42f78c7d1982436c2bb843516ea16bc92a47b996f2174c5bb46e782da32bc3dc80e1010210c403180c516321ae43d286e718ba0d541a782e321161f1a62ec16d195e1ee458c823d0102018c06283ad0c36188c2cb866f0bfe02f462e8d09045632346418c93086a0c9c84c912115e934261d6861b0c46165c63e91a9198e15dc5734c5d82da317411591fb19053176658867b198d1ee690487b9069d2c660b680e101aa32bc95182550066))))) (q (q (q (ReplayFast.packedGroup 6 0x10d448285af1a0d33de077841d01c20354218806313ae343c0c1802f01fe042412a8cd107b640cc86c8c851852301c04182e702be43b2668c41d017a05fc0318b790106031435c87a50d9a32bc2d78c871856303c6044caf80c630e460b8c0f19252de620e80e101aa018c0398bdd18f2307c04282e7018a43bc8a049d781de107407080d5017a05fc0318c4b18aa40cc4eb8c4d234a462c128808518762f3412b80c5007a0ff4887809c8baf038406d80d500f202f40bf843116f2343c0c1802f021209548ec8295043a15bc2eb843518ba3296077841d01c20354031814917ba322e6158c0918eb020c01d815f22e5175e313861b00f22de4687829501b603542188183005e0eb40709175060e09548ec803101de107405e80630dce10fc1fa83f9247e020c06286b50f6a1cdc22385e920090a5607080d50862060c0178255021203fc68780bd02fe0a5421a85d718bb068c61c8c2b0dfb16bc60f45d7a3b203bc20e80bd02fe018c2eb8bed0106031435c87a50d9a1bf403185771872305c607c2e7227d175e077841d01c2035403181491a36321c5ee8c2b0bae302214acd0f0c360eb4311859701c203542188183005e09548ec810901fe00c4853818501de107405e817f00c61894373843f096e0fd41fc8bf1052a48fc04180c50d6a1ed43548737088e11142948ae30482027c60785c71867430c5f74c0f8a1e2d525f8c0bd0dce47640318d35194e32346198c0f0baf020c0ed82e702be175a14ad1d901de02f40bf8063052a2fb404180c50d6a1ae43da87a50e6e1c8c22292850a1630e45f88c9297db32ac2bb8c78852b47640778063240a020c14a4b79817a05fc62a8b79234e2fb25bcc0bd18aa05fc61e8b7917db275c5e8c43506812de605e8873a34a089c61d444998aa0d0633d8c50852b031435a86b90f6a1e9439b872324fd01e605e8431053e2ddc14a8c470112060c0118bd1017a458c62380890862060c0848c0502be277c031841d086e10f421d8ced19e633ac1b68078852b0a7c05e8431052a2fb414a8449017a1ca41a0829f052a178c22480bd0862189c30d80bf00e24144191830d1a1e4612394c6710cde0224043808d179a105c4478c4c868310c4946429588922ddc05e84310c36189406a841d086e10f421d86e716f20a5462788731a26343c0c18085185a12dc07f849315be0d043944b79817a10f4373843b083a036c06a8b77053e10c403189051896020c1478d0f0306031461480ff02121ae460387a502be1b340a18b7905ce321214ac0bd087a1b9c21d8437083a03542248b77053e10c430d8625052a2f746268d1701060a3c6878183185612dc07f849315be1ca619f9130852b0a548d380bd087a1b9c20e80db01aa2ddc14f843100c61ca46878183005e03fc084821d0ade49d40a48725051e1e4c6538c1f17f61b3c458c493246d1ca614a91a7017a10f4373841d019e03545bb829f055e30fc147868d02920fe41fd83fd0ade31245e685df00ae02d41638c53046a463a14ac0bd087a1b9c21b841d01aa2ddc14f8431052a321c5ee8c4d1a2e0a4c04188b0852b02f421e86e7083a035414f84310e52343c0c1802f04aa0a541478b75852631e214ac36d010a2ddc0318149018a1ae43d28723052a0eca394c0bd087a1b9c20e8b77187a0a4c0a4857518a511265bb829f017a10c42248c470112060c0118bd1017a458c62380890862060c0848c0502be277c0bf8063083a10dc21e843b19da33cc5ba8cea88932ddc14f80bd08621ca42248bed989e1f1e044818300462f42224cb770e5202f421887c70892347c62580892519112605e844901124612224cb770e5202fc81980710f8e0a7c2f185e908920a3c04180bd0862018c95486e718ea031435a87b50e6e31745f68c8698bb17a45bb80bd02fe0f7c22347c7853e2ddc39485e30bd2179c2b78449051e020c05e8063075a108405f91090dce03143e386b50d721ed43d287370e4649842238c511a2e0fe404483f296ef02f421880e701de2f9c8618c4e8e5302f421e86e7087610dc20e80db01aa11241478083053e10c403180c50d721e94366872916f22ddc62788731a1e060c61680ff02123036249923718192de605e843100c6312c6878183185200bc07f8109180e057c0a182e322e92dde05e843100c61f1c6268d171a1e060c61580ff0212124c91b8c088e531124041828f017a10f4373841d00c6031435b87b70d0e10ec21b80d5053e2ddc5758c890e52344a5bbc083017a05fc218806318963214683818303b60f8c07f8109002a00ec6034aeb817a10f43738437083a035421887c7189a345c64388b19a1e060c61580ff05ce484a224c29f017a10c457588b1234e328c61f844901124a3405e8c3f1a1e307c0448431030604245fd815f007605fc0318437087a10ec5ee8ca7120a2dd61f18079892601e41d98b57a1621a7a435c0bd0862311c64d808910d522c6575829f017a10c445880bf0bc601c41d690330bd24a4486c8ca3187e31e4042841f01120a4c95286e717d922c6575829f017a035421b843d087622c44828bdd0dce0a4c3944aeb81ce03bc68a4729810a107414f80bd00c6031435c87a50e461f1c62788730e52343c87c8c2c920b02f42188c4b10d6327a458c0bd086230f463c886ba1e2060a3e3c0bd02fe0f7c34646e78346) (ReplayFast.packedGroup 6 0x9be05e8bd118a9064621b924a829301e4072903307b6052492490be829301e40728149011a10c4172818300620fdc14a843519e1052605e8431086e49a4018907522f9039605e817f029206448d389d71a1e31740a48191234e275c04484310306042403c86e91a1e4764072806304de30ac6048ca10076057c04182e9018a10748f08d1285d3018c844426f829206448d389d7011210c40c1810900f21ba468791d900c60214174826f01890ba605e817f234e1bf403186b50f6a1a7c1a085af05d22fea1a0c6b50f6a1a7c03182e9182d0646072814900f202f421886710cde0b940448d0f030604240c881a30dce308461c8c29185610e429390c3093a17fc6168417179630c42f783fd2326245a0c8c07901ca064485790be83230524904807905ca0d040c8826f8856478a0c8d07f04ae021404484310306042407f90a7030a1ba46878063018a1ad435c87b50f4a1aa436683430456064404c8bd304de45321a1c06318422ffc6078c7c8683115443940e5829201e405e817f0686469c4eb8d0f0dd231744eb80890862060c0848d0f23b20eb488280630bae03946458ca081cb10c468783ad0c36189469891d900c6021406286b50f6a1a7c05e817f1a1e022421881830212429c0c28905068203942d78c328baf275c04484310306042407f8d0f075a441405e817f00c6175c04280c50d721e9436686fd114a16bc8fb9237182d22960318bfb1162329a37ec6fd1871175e0318ca11856302468b808302be124c94543dd996e32542d78cc686870eb40a48079017a48241a18d0f07ba1b9c3e3829512090f7603c814924120d0c04484310306042407f802f0c36343c37483ad0c4a0f746988149241201e41a180891a1e1ba42188183005e03fc08483dd075a441403188a5018a1ae43d286cd0bae052403c92090686343c0448431030603fc37483ad220a08ac4ef48a58c4a186c1d684b70c46165c0428d1b1856345c89084931149277e65b91c918422c64042913087bb038412a8cd086870eb430d86230b2e441405e866f18aa313461e857707ba17fc1a18af487bb021405e8c4101da0f720a4c0790292492c03c88af18fa08dc64848af80f247d23e3c0bd0862186c3128d310dcd1ba621890c324e1175e60e8bf9225e48da172c0bd22f9052603c80bd0862018c06a80db01c2107421e843b16ee1b9c0a48d0f030600bc07f810904aa1a341728cb51a0e30a4603808502be031435c87a50d9a08ac0a1921519090b9603c80e101aa10c40a48183005e095434681091a1e02f421e86e701b60b9410e856f0bad1a368f2920b1929175e6528d25046e32ea1a0cb7700c62fec60f82e9807648ea172c07924d649541b6841d00f249e405e843d0dce2ddc03180e101aa10c40a48183005e095468780ff02122de404180c50d721e9439186270c360c34312843b096e429c0bf8ca515d61a341d9856f222a0c8c1fe8b19226e090486181c715c62fa20a4c0bd087a1b9c5bb843b083a033c07080d50862018c6208c4d189e312c14480850d1a052406283f907f60ff42b786b518922f342ef87b500ae02d42f4873704ae112c89b852906ae074a03cc0bd02fe10c4031807905ca311c8b18cfb0112060c4ef8031021230140af82e901060a442d78ced07ee107421a8b7719e606948b942e985ca21ac14c8c9a85cb01e421886710cde175c17291a705361f1c4eb808d07e60fdc93d908085cb175c05e843105ca0ba4046903307ee312c018818285d30b9403c92090bae02f40bf843100c60ba40448d0f03061f1c07f810905320d04293848b10e622bc2d78c87185630240ed82e702be051c36787930dd2084c2b98d18915f343c6508c1f03461152439cc93045e34e21a0c299017a1b9c1a08455100319ec4f24455811210c40c1810901fe343c05e817f00c6021421585af18f22fec60f815f05ce050c36787930d7603140738449a1862f521a0c0bd0dce02242188183021203fc6878063195634d4657808323a61b3c3c986bb18360312174c0bd0862312c62a89d700e2022c14c92a506810b9603c92090bae02f421880630892149c245880107b602341f983f707f200cc018836706e241d46248c55187a447401f842f07721c7c39087270f6a1edc3b487150d0e1bac1c4838717e602f40bf854100c6438461f81db21160054117822705d20b9422a90969003175c21884490a4e148c1d680790c3618944008d0f115d200605e8c3d10e6275a224c0790bae02f42188801011a0fdc01890750891200603c83ad2412175c05e817f086244145f888010f8e0a64920808323be0224218818301fe343c05e86e7187247dc64982e72262306e0738c3297e301e41d69105017a1b9c90485d702fe10c403180ef19ee022468781830f8e03fc084829924822fc404180c50d721e9439186cd183632bc24990e299ef03bc1d69105017a315461e8c4d0aee05224ebc0bd2441200605e8c4e8baf175c400890581c2035405e817f086247bc21a8c4f1a26060c2d7802f04aa328a400c07919e2175e20e80e101b6035403c80bd0862018c07785d7120a1b9c67b91a723b2275c6878183005e03fc084821d1a0a0f6c81990d91852301c041815f018a45d435c82e3100134161e0843e99ef02f42eb89050dce01e49048cf6920b038406d80d5017a05fc2189229254a)) (q (ReplayFast.packedGroup 6 0x1bf48dd43ed8c36188c2cb8a95152616bc6498d011a2105fe03c8ba5173648bc5e2416f82860b94313861b017a0c340768c9b194231e460f8cab05ce10ac0b792190872149c245900300f22e9c338866f194603ac5ea817f05630f2c208417f8096021c07d80b30326460a0b7c6230c36327c2cb8bed06422a4a0a1c6270c3602f418680790ce219bc14f814315c2311c6268b9d187a30fc60c8c4f00d603ec173816f0876038c043817f0e5105be61e8c1905ce186c31280c1189612dc6288493063e2a2a0a1c29f017a050c1588071075a10ec2f3816f0786149a0b7c29f0c4e186c18686710cde05bc07d80e3010e105c1f68ced22ee33bc4478bde87db0c9c428886d10f221a490d83df05ce321a158c29f0c4e186c1868625017e030425b816f056233b46418ceb19e6309c24984ef1566332c1088b550bb24012158c6250c36030425b832707da486c1588c871a0e345c173849315150fb61918a8d15be0d8c480814118490ac6312861b096e19c4337921b09de323468582e7152a2a2c1ef8491151234ac1e7841082df189c30d830d00f22e945cd8bb10a4205ba0a1c29f0c4e186c18680790ce219bc5d38c9b194231e460f806b01f60b9c0a1843b01c6021c430885b02ff105c1ef88548287307c30d86250182327c25b8ca7092613bc55940bd828602f4172817f00da0ac411fc23f20350ac603686270c360ac21a1caf302e226141a0d10700f50af619382bd0b5e19ec93942bd8c36188c2cb8d111a6a13bc15e42e5a43e2b8215ec3270cf6433c573417f80f2188c30d8ba517622edc5e283270b5e2ba429091110b2e46ec5da40bd828601b403c829f01fa02f405f85e701c6444415e817f17390af61e1819082ff01e42908c37176102f607e806d00f2189c30d8625087a10ec05e8b9d032212b40bf82b186c60c1414ad14302a902f621d843d01fa01e430d8625052a02f45df8191095a05fc1b18cde852b03f403c861b0c4a2edc0c884ad24ee05fe26e81d2817b10740a1806d01da438427780bd0f6e1c84372876302fe064424585170a52404c11fd10720f50646036914302ad05fe277843b21f610740368079174a2ed40ed836d02fe145c245815b05c6084c2ba8bc282ff143c1d940bd89de10ec21e841d00da1cb405e817f19de33ac1b683e507fa05245ef417f887a05fa05ec6f10db613bc03c80bd176105fe37886db09de02f619380bd151d050e03680ed21c201e45d38ca118f2019c0a18cab085606440bf823f1941064603c8ba7194232ac2158c7900ce01b4076819102ff03140bf8ca2847f32ac2158c7900ce1ae43d28723247e44442938c9f09160db45f683b8832332ac2158c7900ce1ae43d28723240e435c1b68bed0769050e03c8ba701f601b414f8143017e179c07180290786055a0a1cca11946107c63c806700f22e9c07690e1087a10ec0a180c502ff03ac5ea8149809642820a1cca1193e0db461f8ca709de107c03c8ba721c21adc3db872d07ca0fec1fe8c9d17aa014485040ed81da0a3c1468c8281db2dd464d40e599a613bc66f40bd801e076c0bd8c8709de323203cc079215202f4072814300f102f603c80e50862469c14a82e5218642dc05e868922ce449205ec0e500f20b9415e8431052a0224153806f214e0d441aa81c301c610f418080bd1842069466040e580f210c4072808d01da343c0c1803107ee038489140c1887a02fa05ec079017a0304172814383220af2060c0bd011a10c4076818300620fdc0708148817b2ddc03c80e508620a9c1aa8301234e050c1a090a72292061417290c3216e0d0c05e82b10d1102f606080bd02fe2ffc64a8bd90076057c11f919e868730841428c1e868301e405e8c3f050a45fa0a1c07901ca10c4153835100de018c14a8089214e060c8a480ff0386038c20e8143018a020c0428bdc828701e421882a706aa0bcc17180630d721e9436683412342050a1a0c07908620a9c1aa82f3017a4582172d0a900f10a5603c80e508620a9c1aa82f3017a3112072c0bd02fe039403c80ed02920a8c15583dd069e4a8c2d790ae8293343c891807881db0b94072c079017a10c4313861b053a0d441aa835d22be0c2203cc0bd0862018c03c80e5188e32c48b180891a1e060c374802f006203fc08480ed19da40cc1fb83f519d6038420e8437086a0fe44358255210e33ec6798083034a0d0406240ed817a03948b18c47011210c40c18109180a057c07f8023005e01e4374817f010a22bc64191a719361a342d78cfb0552052407681a519e609be21e924a81db018c07680c4829310742138d1f19d503b603186b90f4a1b3490a814281cb01e405e843100c603940469033029201bc8d3868d032203b405d80c30dce10d4293926907e61f1c245836707f2343c6208c4b18aa0ecc627871f1ffa0ba2076d033011a0f6c05e843101da420c625818300620fdc21a880081db02342188063052a03b40c186e9006203fc08483f707ea107421a83f907da09bc1a080c5010601fc224434180c61ad435c87b50f4a1cdc36682e9185a303469042e98bde111a137c063195630e463a8c1681db02f42188063188230648708c5501da10bc06286b90f4a1c8c137926906ce0ecc24584930a4e314214ac0bd0862018c6878c4121c23154076842f018a1ae43d2872304de49a4018836724a5) (q (ReplayFast.packedGroup 6 0x5bc129434380f20d0a366c28700f22f1435ed1870d790a1e0458079175603e48c3828708ab0074025915904a50a1e03c900d175505fe05e817f056211520bfc0910d9a01e40bf8287174d1b3603c828717551af6649822518ed1aee045866f216a094235ac32701021bc465f824704ba2fba2e8d2790c4e186c1ee8c7d192a46a46638877159e19ec19e8cbf22aa33043db830d0dca44448458cb4817b19bc04880bd01160a94128825503c20a04012801d0ba24284152808b04aa07842ebc07922762e922e8c07921422eaa05ec0bd01be03742f18091241902f60489279033e020403c80bd176e321c650806703b60c9c15883e1994232dc03c8bb70ce219bc13e8be504ba03a412386f10f6e1adc0628d13082e10844d88d0708020f2c67f417f864e024493c819f010219bc13e85d102fe097407489b30ffa26dc27783e1191a03140ed86bc8ba301e429085d1172d0fb635d80c4817b024405e83ed18f20c9c1588c7d18f23224338866f04fa105c5e983fd04ba26c21f6c091017a0a1c15883ec87ef107c89643ed887a149c24585230a52142403392790ce219bc13e841707da0c9c1fb8cbb17ce09744db89b308930f7c4d843f780ce067c040841f07ee2f6407880c520061ae45e587a522de445a1fbc41f00ce067c04080eb07fa46b21f6c43d0a4e122c93c819f010232545ea8ca301d2107c062916d0d72327c3d2916e850f0ac414342bd820605d2158c04b00d64282143c6710cde09f420b8287064e05fc1588cbb1a42097427789b282ff19bc13e8bd917d213bc0bf89b285630ff44d88ad304ba13bc66042878cde09f464a8bd5194e328c27783fd138605fe8c39124817b49e40cf808100f22e945dd8ba71756019c078841f064e076c06286b70f6e1b6c378824704ae097412c8b971742021c02a89d901ea2e640588103030a05d2048c09118a630f403c8b9d045202fc61d4091812202f40d586270c360c346658363062102fe0279038817b189c30d80bd017e321c0bf830d18560b9c15882871a310ac668d86230c360c9c54a85d30b1e2a4a0bfc0bd017e346c35a8090817f02440d780be82f316bc85940bf8c4e186c0bc830d017a02fc1d6817f047a462c1d686230c36163c2eb417fa4820c9c2248a95151a16bc90840bd8122066c06f80dd0c4e186c2f3856f017a321c68c81ab061a30ac143817f035e345a143c229050d05fe17381050526019c19381db151a084c28a817f0dd502f604880df01ba178c06886270c3605e418680bd234a09441638323035e13bc6388c8d045234ca05ec091035e189c30d8179061a02fc1d6809100f219c433780bd057a0c8c29090c907da0c9c1588142857b037c06e85e3037a0b1c91840bd8ce219bc1fb8417057a0c9c0a183ed05ce02f215ecca318f22f5486483fd05ce2ab20bcc1ab0121050e54a8a8d07be2a2205fc0810122037c87d80bf220a050c6768c8319f633ac8ab836d0aee06ac613810502f216bc64d8b0b234a318c02180150d0e1edc39090f9218105e606f80bf02f213bc0d78cf28287186c04880df017e188c2cb80dd01a2189c15e8c871a3644840a180df017e346c35ac1b924650af604881af0122037c05f80cb01ba035c06882bd08aa48fc0b7825482870c3461582e715262b04193833b0b9232845539085158502f68fc83228123024403c86b51739024604880790d6a2ec2048c081017a0244045829904a2095c8c591a5033e1ad40a145d78cde17ec338841707ee1b342eb83ed05ce1ee464485eb1921175e2eb85d315891b3664982e71a4e242c90883fd1559050e03c8143176d1ad6048808b05320d0412a414380f22f142158ba500ce050a2ebcab915820f7c557434181f60d0222ac079178a0d0e33d8bbe817b0244045829904aa01e41a180cf017a0d045ce40bd81220d0c21d80cf01160a6412a8079017a0d045d8443189262c821a1c08b0532095401292910bc502f604080bd0122022c14c825104ae462c8d290fb25420d0c05f80cf01160a641a0825487ef19bc3388417243630b45e583fd15a60cfc556434380f2050c5db4341804a05be00e807a828701e45d28bbb17422e5c149804307fa03ac060d1b501390246311861b012202f4172819f033a32646768c83193633ec61391110b5e165c67581790aee05cc57940bd8182311c0d186e7017a3062060c19f033a326461380bda2220302048d0e100f202f40a182e502de0d0c03880911762332c07d836301db0d040e540918c4e186c18680ed064e02446438c2b1a36019c0ed810505ce2a5433d85d31a2e084c21c85270dd6122c0bfc7690da2052a048c6270c360c3407683ad064e05fc07d809108620c9c17386fd184a45541fb444987da2b1c191867b06c6339a1f6c4ef24360b9c6464091864e213c4288a8d152a0f8427786fd0b5e0f8c0828c931a6a48a40ed85270916400c0a586cf0d9a1e4c3d2868f0dea1b7400a824702ea00dc0488257030a02c45f7434382de050c172861b00f2188c2cb83ed176233b46418ceb19f601ac07d85770b5e0d0c0bc43ed8c36050c311859702de0b9431380bd061a0c9c1f68c871856346c89082e715250fb60b7814305ca189c30d80bd061a0fb21f9c96f067a25ea1f6c32707da186c311859707e610c664985af22aa32041fbc363159d0fce1738c291872) (ReplayFast.packedGroup 6 0x1bc7ec46b980f22f1235bc079177d1ad603c8bbc8d5701e45dd468d80f22eda342c0791755199e03c8ba68ba301e45d0452180f22e6a224c07917310fde03c8b9687c301e45ce43dd80f22ec21e3c07917850c8e6ad81871a950b96036909a855b01b48b5429580da06ac14a4287809601b4850426f8b86104211fc1af0a6e07320c1c071078d05e60d7852682df11ec09a41498ed21c320a1cf3505ce3aea072d0a9006d0306354807b8f6a1b6201bc07b006e022403c81a90306008c00d907b176e2ec404281a9214e062c0c290c31a1e01e45d58b9b227a2e5c5cc828900ca068c02080c101321aac3db86b707ee2eea060c07904ae097483f8ba680f701ec03780371a1e0224313861b0352060c0179175060e0d8c85d409180620eaa03dc037011206a40c1801b004603f468786270c360c3403c809100f62ec2048c0890352060c00d802301fa430c0b586ff1a1e024403d80bd80f22eba048c0fd06c601ec19180790ce219bc5d28bb717360b9c1ef841702862a6a01bc091234e039462682e501da312c0348427017a31046238c4500f22e7407c91a7187e0a3c870806f230e01ec61d801b006e012c028825907ba2f346248c1901d20ffc0d180c0817b03940488079017a2e72072c0e5012205246588079176203e48d38c9b19da01bc338866f230e01ec631827b009a012c883805104b230145ef828719d1052603c8bb1017b03e48d3806f0cde02f2072c2ad02de024403786270c3609bc0a483e1047e0c1c072817919cd039615486270c360c1c191915101c90f8607c86130c3601ec88381cf063613a4333414984de03e415683270122469c0b7868d033e01bc337835706ca461c03d827b003a0134025910702920f8417191f10e0e1edc2248cb718122f9489281871299112665f8cc718ee076435a43e180de184c311861b062e087c33383cd0b190f7603781ab05ee05520a4c26f012201bc07c816f06ca01ec4ea804b009a007433791a7230e09ec1ab82ad064e1a340cf90e1055203b410e821b029215bc17182f722a247c4384870d0e161e943b487930e461b8437a922707ba31a40ec83e087bb067c662842909de0ed4928426f855a0c9c0b78091234e01e43378bab07ba11241378ac9056a26cc5d7827b03be1742137c07904de1482224c09106ca174400e844887bb01e45d58bb70cde2f142ff83dc8893469c22480f5010e01e45d5806f0cde0aa42e881df174209ec12c80b1136606f480b85208ba301e40768bb5055201bc30d862504360bdc8a88b9b0a422efc25b91c0889301e45d58bb70ce219bc13e8b9704ba26dc4d9841708910ab604891a702de01bc03c8ba701f2328464a86710cde461c03d827b009a012c883805117f62f548928c9d050f10640c383ff129d05be04891a700de19bc07e816f055a02f615e80bd050d05e60bc8cd2850f03f414d806f0c4e186c16882cd050e0d8c2e842ad81fa0a6c3378343250105be07e809100de01e40b78685176d05be04880fd00de0ab40b78685a12203f414d91a70cde1a141b1918704fe0b32342c0fd0536469c03786270c3619bc15e827f05a20a1c2e8c01d003245d410e8307232211560d580e2857b01bc027907a82df0c9c076816f00f22ed415e836d01da01e45da8bc300d20c9c14780fd0536469c87086130c4619bc1a182cd231a095c5d0856703b2466c37987a50e460ed42b785e7087a14842ce8ae4868701e41b18bae857b01e45dd80fd0ce219bc5cb841707fa21a45698521035e10f484042ad8122469c03c86710cde2e9c65182ad009a013c025910713aa01445fd8c59082e2f5464e83fd030e32a42ab897e855b01e48d38ba7050f03f486a424783be08120bfc3c3096505be213929e829301a443787fd03ee319a076c43b1a3d02f6848827e812302f40488c3d188201e45ce9187044a30ea062c08b1fe902f604880bd190632c403c8bb1230e089463140bd812202f46438cb700f20d0c5db40bd812202f40bf81af029205bc1238287085619bc2ff9279033e020403c82ad018a2e9488d8c8901f217bc0e9852908961cf438786bf07ee0cec43d40c58102067c0489279017a05fc33785ff029206bc0b78247050e0ab40768067085601e4313861b21be2eec06285ef0d721e9439182bd061a2e6c173833b152d0af603c8067085606bc8888bb506da43da156c4550d09050e19d8142848f024405e817f035e052412385d082f30c9c0bc42478cde17fc0d7816f07ba03b607c806b01d905be93c819f0102331c6498d2700ce107c07880c50d6e1edc36d86f102de01e422a8bc482df01e45e280f9033e020465591c303b6091c12b825d17de442c4ec8185057a305a0a4c19f01020d5c35d82ad050e1a140358149230e03e4035808b0cde05ba342c08b00f22e94033868504ae094c0f0913a855b49e435d866f0bfe0ab41ee918704f61af463c8c5719120c9c12c85ef13711af61ee918700d60d5c0cf80810292019c89286fb044a31b21eec079174e2eec19385af22b90ab6156866f0bfe06bc03c86230c362eac1ee91a900d603e443c8af701c6261c21c859688ab03e4035808b230e115403d46bb80f22f1435e8cc682ff024403c817f176e321c65b8343a30e0894634417f812202f40bf86cd0d760ac41a146bb811619bc35d80d9019a0d0c8c3816f8502)))) (q (q (ReplayFast.packedGroup 6 0x2ab413f4c678b7a09f2631c27f0f67006401582048d2b1a543e0469b8d361eca630c50d09e5317601c91e7233a1d3a446c3291119316601480d102a9315e327866a98ab0a840f3821c98a70a6c6264c5180ae02d20f6c1ed03de18ba627c083050a4592626c1df0439312e213836d077231841f54c498a6e1492623c0fd06c60b3260dc1051835311611b8f3c988303dc13580b4987f03f461ec1ad01c530ee07e8c39835e038a61bc299049d30ce0d68bf2986339140208e848f771eec3d34c2d8a823fc2615cfef0cbd2b1e0368ac698530ff41fd8e0a984f2b8c2d94c218bea307e34b87ae8eb71d6c2794ac780e212ba358c03907fa026a0b9c25d02e5093602c813082e702643588bf6802706740828174801b10ac2d7829101d60ff404d86a90dde1c4c1f383e9001a004c563817304991e7e023879e983b04040828dfc983701949454c1980ba00d260bc1d904be2fda607c54f181b19543174c09885e15c41da4c078e3e1f143af870f0b9216c4302867c85af09d407b80b4859f0b5c06682ce980b065433c4bff84f609f48c38197031a09dc1f08667064e0f725fdcbfb0b56169c53d4bfb950e16a453c4bf9816609f25f9c29d06a92fc67f1867c97df08447974bed897641825f4c53f0ab52f9e22784bb08d91dd6382877497cb12ec5efc50f22a62f7629787230f892f6627d848097ab1944334412f826a006c0974bd38b9219fa5e8c63120aa2f3630d8678979718a42b24bc58ab22f0e395878a977f16e43014bbd8c4619e25ddd0550c3a159a5dbc50d0a5d2ed63a087770ab218242354bb1889e2ebe3a0846a975718cc33c4ba7815e106a5d2c5c50cf92e8632b84b6973b195c1834b9b873a2e6622c8484972f143c260852e96f30e742444b7781fa14ec0d7901896eb11642414b21874615aa2dac5c90b692c661ce903c9617143427a4af58252121a575c54d0a9600d20e2c2c1251d06fe0e281bf01c52ba6271853a95cf0b1c2ff4ae5854a07841274ae1810a01fc5704ad3810a020c5694ae38f561e2a570c44108052b7e3ae87ab0cc12b4e2a085b6959f114427b4ac98546432a563c08508561ca2562c08725592b0e00d81fe9583015c0594ab99582067455c4ac195823a640d28ee09583068c0cf81a71d352ae60d0819f1d952ace88f8720955f019424987612052052a556c63304092a3e02580b2855b043c1564a8d8362043c0be4a8b8b861062544c0cf019a178a4f2c1090352062c0be49df81d60114200809c93af06ac1b081d293ab14e433c49c38062042c0868183136715fc2c2862e930f154c317498581fa27640c9805304ea02cc09a897f8a0225ee31a867892df021c0cc494d8a0619e248bc5050169242e1bd83790c5d2416041828f2159050e0a18f849203114427848b18872060a457c06d036e038a452c0390802479c447d19d013521ee37e844a90ef0164818487383720552435c29f05991156036845490b709cc33c485585224402428c5bb0cf1213e16a88018b7a09fa3dcc1bb0f711ff626c845920e51f1e1b483b28f7b122c0ab47b98556405a3bfc03901ce1dfa3dbc6c502451ed6200809a802b051481380148f5b18c433c47a58926052a3cfc46902491e761b7818284ef09dc33c47938a0219e2103d023040d1e36027900c8f0f0da41da47858876038a3c1c3990b7e41242b2477f81321ac4124477b832e19e21bac37506e618ba3bcc05504ee103c05a4773809a40323b8c7230a591da60ab830b8cae0c12181c3030c420c2a37ac6f5239e0d1a3b3c08323351d8e07784448ec310a487c475980fe467a3abc63120391d5602c902e8e9f01fc93e474780b207fa336c6310cd905d60408174813b01fc04e4249810609220bbc08102ed05ee040817a876b01a41da409980fe02621f3c08507cd0ece03483b2877301a41dc43b780d20eda109c0670425052e032814a828b01940a2414780ca051a1f2c08507c90fa604283e8813701fc04d409f80fe027a126c08304990fae04283ea8497020c125473d80da43ca39ac7ad0eb11cce3d687828e5b1eb43a747018f5a1c02395c7ad0ef11a2e3d2868a8dc71e9437146c58f4a1b12394c7b5241d1a0e3da86828e271ed439546f98e261be236bc7130dad1c8e3b987708e3f1dcc3b0471d8ee61d1a38bc7730e691c3e3ce878c8e1b1e743c2470b8f3a1cca383c79d0ef5183e3de860e8e0b1ef43bf46ff8e1e1d5a37ec70f0e791bee387871c8de71da43c346f18f261d9a375c7930ea91a1e3db86868d1f1edc38b460f8f3e183a19ac7050669005634780148d171a2c00a46878d0e0052341c68300291ba603791748dcf06b489946e58c9a41ba36dc08b208d1b6602c90348173021c05c40b5810e02d22b3c6330acd086e037821a87e302341f843f5811a0fd2111c06f0445087e037821e843b01bc10e422180de088212ac08b04a9093e045824e84a3022c12842538116094a241c63509050556036815482b701b40ad415d80da0572059c087016502c604380b0816f021c05b415980da05620abc06d02ad159631985648adb18cc2b645698c6615a22b5c6330ad5122631a8488890b18d424244818c6a1202243c635090d19a631886688cd718c4335417d811205f20c0c08903011b461ed80e48d9f022c5f946cd833e1b9a35fc07922551af632690548d77) (q (ReplayFast.packedGroup 6 0x3cc5474951809a402a4a7c94f12a60e144a850358aa200d2401c639100619f27dfc36b07f60f9236dc1e70db53b5e76b822b1f7d40be0248557071140a64a581f712c93bae16685bd05a91c0607e81cb03a60b3416a85df89fe3baa2eec5dd01c2177a305c5cb0cfe1f04380873305d6182c2bd501d8536087273cce791aae02fc72e4b3d897e130c2628b3c998b18ec29f8cc50cbd245e0648017122e02c280bc501090d401630b8611096d400e0c680b28d3b1a7433e4fff83fe15aa627cbf70dee313a7fec7230e213fd630f8fd98c5a0c327e0c1a5092605127dfc2271df9030602380c090a313f44284f8f8c52121a7b7c07100de194c2c94f5f84ca0272699c40d1a653d6e3168621096d3d6631e86609deb1eec87a4eeb8b7a19e2765d2670ccd388e368868c9b6315242b348358c5218742594595906a36c22c8c5950c3a1642699c40f0cf1342e3298d0a9a4b18e433e4ba78b862e9a60dc19d18352176391852e8fbb035c6998ee1097201c4035885d0fba138427383d50fb21f5c1c0844f08d6347e3a0876d0a5d34662dc85649a2b00fc8f383890d1e1a82451c53f0ab104e609e81392155226e559809a90bb3b8406d80d709c2139c42e851f1a3d21767748ee109c2139c038806b07aa0e0442e86651136036c06b83630a4a349244dc06d045e08ac44d83631d69226e01180170262226c037806b1cea057c6d8489b8046005c098806b004a3b2c68582051136367411283631b91226e0af82271cd501d603a90aa90bb3b8425c86690c6e19347118d191a3e21742ba8fb090bb217444d88a3089e050468a4ee98ca20c3c3344ee3840a170433c4ee180e201ac1eb4e9d89223a7276bceeb04623c92765c807042220ea756c225044e371274dc33706193a6611581651cb539ce6b581611aa938d6038806d08b212ca711c0db01ae193c2924d5b8f46149269cc68f070d34d606b8d338192074a698c07100da01ac6f88d7909223792693c5e30b2934960358df5045a371a690cdd51d82057c7414d1f80de01b40358023002e36bc756815f026239ca68dcd1b1f7e15cc7e04d1b8aea15dc7e94bf197e21daa68cc0711f2d1f1634087718ee21f1241ac2251b91206e40d87ce8fef20d43fb4d179cfa35541178e6c9a2b1264829846a9a2708ac1138ef89a2317042b64d0b80e201bc684c5490b25341e038806b1b9a08ac7b74d01802e009410247938b761e4a67fd00d19f7007410d4cf78d4a1c9492183b299e718a431681f082e706c42508156818303ac0d0818709de1ed4060817299e3140c2404767883e0fec1f283870e321cba370c0df019e074a36fc0cf019a179a357c40702eb0dc41f841738206061c0bb400fa0e2086a001c32704ba1abc0ba8003001e05ca357c6e10dbe1bdc3578767000a02620bdc4ef02f505ce142817282970674082814a99df0dfc3174ced803a04aa109c28d042533ae26e853a99d310dc1bf83f099cf1c3c3af4cdf91da259408f8a4690371fb408f881a906b07dc41a4cd19cc2399c2488e48998f01b40ab802901c533163d487770ab1330631d865c997f116432b862e9977139c8394cb78a8215623c4c50d196e182430387890b6132de2868c07194132d631c865c996315242b24caf8b922f162a08bc50b61328628684f0918b171c2a185b0916f170c057827c90cf0e3c1d080348123006c04840b980ae02e2431cf1b1e6a16bc79f41438286034c015821b1936319c404886710c6203c45f48678286326c633880901aa034c046808b10ce3d847d085e1117a16bc7da48678286034c64d8c67101203542f080d30056086c40788671f691cae395879890cf171c430480f84223cf20a1cc9b18ce20240a1880f0cd2219c2d588a98b42230a433c8bf0b462322407c14301a6203c64d8c671012035406888c510c622fc2d188c90c9e19b44548355116e149443348c58b56050c407880901aa034c06885a11186217c3d1866d114e0d5429288b510cf143c6504143901e326c633880918b2035406980d1195e19341aa81430b56219c19f88c70bc617247c7414381a600ac10d80d5011a022c4318143067e3d7c46285e30b5e3e3a657cc9b18ce211c2d588090cd2213264dcc9b101d32ae7b08e4504ba3dd2654c11f18f9329e0fb855c994b138462b4ca38c9a19a2650c33f1f15327e015821a993b137c62b4c9b86561fea646c4fd1919326638e846a992b021c0148019011204c40cc4c938b7219e2648c505082d20264048316991b16ec63b4c8b810e022c13e82790b821eca644c4e30901319e043808b058e319a643c67704f905fe329817e990b13ec26b8b7499070cfc7f44c77811a021c20b4c7583ee2ffe2a0855a905b16ac32f480998b2034c063808d010e0064045802b0c62403410d8c8306c60d7c0e380371012203c5ff81ff0ff631d40fb88391086090463b86790a0a206441683df1c6a09947ac4c779066022c2df85b91032211c22082b71eb531d60458c7697ff0d7c1b1808b17fe00640158c750b82081263bcc77190a0c9c7748d9304563bea642cef51d3e0b9c771481f87be13c23f8c7f10fa6047c40f4c838fe20cb440742ed8c960bb263ec44f097e11b263cc64b028212fc08f849920a611b263bc087011602247118ed704ba3b6263ac08701160d8c13c4c71803231b601581fe98d3) (ReplayFast.packedGroup 6 0x17ca895c5bf225548162df83a30ac9301e22b8515180e13c2901c5150cf9480681181fe89ef05ac27b5061897641828ffc37107e947f6396875c8a5b19843d887230a1a14b28fdc053016147e62dd87aca2c714348b151f7867a454a8fac29b0bf947468e88a2ca3e319542a8862ea3df14542868b64a3db140405583a5083547ae33b85faa3d33cdc1158dd0a3cb14545ae51e39fde19728f0c5b91961477e329862e8f171e2c399857aa3b7017402c84869fff16e42fd4ae78b722f8c1fa843715ce3ffa8ecc5bb0bf546862de8ae6a33716f42fd4eeb8bf63bac3005041a08232d28a4d149095930ae6158cb6993346844ce477d99321df28c1d183233541ae282906a9faf3f5c32e51d78ba6190433e51d5870a2ed25d2cba50bf5474e0fb8ff0a3a30cbc4d051cd94420cbc4ca51cb81ea02c28e4c6110c2a16328e2c99106662572644c0fb1911470e1998954a383143c33e51bb866625928d7c67721d11c1638287a6a0d314fc31d9068a35746ac30151ada38a180a8d4c655061146963279054a3430cbc51441698e921b5c0b4519f82821d2436b8166a33b194c1e184aca337252c1978958a32713a482a4cef86fa33ba8c7cdb10b22180481e9168a31712f42638b5c9fff00cc00f8ffea30b150c2e985b0a3070cc4199898c9fff0dfc1b88ffea3030154059517f8ba6289a8bec5c50bf544de89b83f0a2ef219c2b251758b8a17f2830c50f20c145ce1c2903aa2df0f4402883d6a2db102433c516b86c6403405e4fd78f521c0c7eb516781be0d4a8b1c50f16a5458628083a515e9457e017803104aa0384934513581ba037c89a515d865228328abc3291425455650783291445454612690750331453e3c587ab105945361cc8830a29318a42c651458636317a8a1c645067a19fa8a0c031003e04c289fc37f24d144f627e87aca27713f429d5139865a258238ec71d0ef944de1bf83710ac907be0f781e10acd44d612a803324d12b8e31d8ae311892b7e31c84c715be3282899c59f224642ae85587c09983167c660512f8ca61632896c6290c3a12b2895c3991961449e1c08cb0a24b1ea433151218a9244823cbd08f0f2e17ca891c6410b9619f23fcc7f90bea08942bd4b47968e2d32890c64d0b192d1e2e58b46a23b17242e98b48a23714342878b28a23317248565117886e17ea650c45119414456230862e8e7f1144567873f08d5444628a8b5ea21f11840a88ba0a21b143477a510b80ba0812884d00d07a94416078926ea207047c83650fb803e081287cc2c70c0543de21b85fea1e70b1414050f194120ca450e50ef81ba074a3ddc7bb0cc143b6287852ea1d71c743d88cb4a1d313a429d49c98b922722873c05d083543964b583311455438e0fe856aa1c30e641ea50db8352038a86cc2c7174d0e9e1d3841aa1af258c1988a2297872f0c2ad50d58c723fc2867c29905a9432e3d4865ca19328941988964a18b25741988a1ca18725a41988a28a1830a942fe50bf942e0cb44b550bb821204ca48dc4c1123542d650790b3865a258a857c95d065a2822856c5d314fd425e508832d12c933fe67f905f86620ca44ab5021862633627dfca151ebf0cb44b44cff92b20cb45024cf7898e132447a40038512000a482c19f120933162cd8cc498d319cc6344cbf81de33da3b3c36b0ecd203e2d1880e955f069455749c38876270a4ebc0fd13ad010e0218f5e99130a6c67f47898b921e220bdc1a102f531e631a8cbe8f6b03ac3da4c3f853a30fa624c44f18f12fa60d78c48974f16ec30148a581d622923b0c0690ec11d6601c875895c313ec64441e983d2425a422c41f1f7d21060da817c906314145d348178356055a0b9c10f02e51fe62cc8be88fdf0cf482f474f81ce1d3a3c8c07920411e3e0c08031214e037c93481b3006d1c2e06c806d004e036c934806f224600da27cc5430b6d13d621e82a501c51016220852c8807077c10d4267880a2114133808500fe020c41584f9102e13d43af870b080617bc38787f889eb20ac3f788310f22207427186770102021427a871f8a1214ea27cc7ef106220ac3c8881d09c619dc04080850b7e41cc41b8841089a14ec56985090f1e1c7c27c479181020214567875f0e1e1e440408085159e1d7c387870b080a2114133807f0106100c2f787f99fe621023f7c82b010202143f7875f16151fbe20288450e161c3c5708791902e16fc38bc83715a62102202c6770102021403f85bb0b72210440b883715a61e3c38b871f080a0e041c2881d215a20c441584f71fae113441286f989b21202133c07f01061fbc42285bd0b721fe4420883715a61e4437c81f704cd42b6040808507020e1440e84e3215a1202851c61f20a91fbe42085c921461fbc3fc50ad889a13dc41550ab8f5643d23f7c07f010642ac2da87910f1e1be438b8267066607dc3f788370b7e205c57081c7106116d604280830b6942ae1978812a14717042de8837108a210456985a7211e1e5c2fa50a18b3a07dc5f4509b8536088284cc02f0036081284bc2ef043d424e0ef821e95c72b8c33050918caa0c24845c62b0b2542262fb9087983e198a842c62d0611420e1b18700a0ff10f40dd85228427076c109507b8652238283bc0590265414e7d08fb50b5e3d82823c4fb090540f632a85490b192a3e32b84ab06111296252907692a7))) (q (ReplayFast.packedGroup 6 0x140474d40e98b7e2c82021c0e9008547be2e091ee9d33041c40b413980ca04e220ac2271d31104e20a86770825306e0408c1aa62f013c8315315858a0afc0715313a1fa0ed2988c45702e213ca61dc29f187546b68d685faa61f3a046e9815f1d7d4c36140827f057e0952879c0a521e54c2e06e80df0bc51066043808d08314c260a88308a5c3446c97053078bb61802079c0f301690e562a583950ac9000e0748002a60b18ac30e8306a60742e435045878b0e18ba47bc33b11ed4c0632a8592a3df15340fd856683df07bc12a50ef819a43ba5b8c1a920e92d6e8f78b5b16e110fe28e843ea5fb153471c52638cae498a88ac27f05020b0412a47438e8632827aec3291315199e7888e4504be3d821fbc6850cce0fda77bc3a308353b2e32991149c7316e42b346df8dbe180271bc08d25f938a67148f5d1c72097c7804e299c5209641328e369c5338a412e8ef68ba31a1401b8ecb0ba14bfe06380d305991a260708688836306c40ab515180ba1592852c0dd214944d636f886a8d13033c166466784121a2412e86668f6b01143da4f79a26a457c8a84f4b83c2094a561c02f158537a67a58de904563de297ec37100694bee1fa854b06e215aa97cc10102894bde163828085470a8c12a4ecb84123b2a97ad269006d4bce1848305036e055a978c6250cf14bbe6e98f7304563ce2953c0cb254d46de14791b6a5db0a9c10e51b7864e46da975c2ab0bcd1da63b48302a1ef3e247d5867b1f5d3a1e87b8be29bbb37747434aab8caa446c3174a9995322aaa6dfc03b23cd344e6df8d911a263b9a974c30925cf044c31752e5819a032c1a852e18cae445288dc2df2235128e251849b0c5d36fe9708dbea2370b8401a4f298bce18026e3cdc71e5208dc6d74dc7845a08bc6e34fe785520872568c6391fcd1a7631c869c95572b4419f8aaa96b7143c5ad4b35a2362cd2971c1b706a12aa655485d3154d45fe8bf8a28a5c308c41128da4a5bf401c484c6510621241e4838908a5bb375c7ba822b1e794b6e32b846105c218ba944c5031fb600d40938482992302bc6484ec991d214544734ddd9bba3b2259acb2b0a2a2cd26eec15f1bb924d694489350a2a24aa6dfcf231a2636fa96cc05b026128b6516832914312a6619e833b15314b5e0a98ba0a5ab194496a410b8216043431752d585c20c12969c1ad06a12c165828f23045e36fa545c50515154b4618d8304a59f222c966c5a3110d42ae18d9228960b08b411b8da4925342ac692490f89fe19e2484c90f1609241e48384bd120e132c484491d923a12f42658928a5970a641684b6988720f5a594c4c51249241e58084c5120d247648e84c516512c3e5a78949097e2da2487cb0f097e243a8fec64b08ae0f7c28a904b23fa13c2439c4b310e612b2964c3d7258f45bc80652c589fe0e5c839848908b613fc29d8193203e104a2dbc23d0b6d4b0e3289054a58340dc1e945b787b616da95fc31b06054af618d8308a57715042d844998c861262825c51520952d66228844f16b14ae60a08ebea56f19542c752b58b92308465a504b88ae412a959c3811989137e32784df20a94ac60fb8990a55f19448c952ada23e027a955cbe10e714aa63269192a54f033c29352a58a06120a951c4c116594a8614b91b7820646da94fc3c50b194a76329862f206b153c81a4e9b8b760e5c20844998e963f8c22b851509321a0409b8e9aa53743442c652998722121a3a8c75109314a5e2d290ab24214a3e0fb928ea3a715048e9485d90ba1ec23ddc6390f75272e26084c713954a5626c8b74a3a716a48e9529387860f42948c5bb0835098e2e48262989f0a14627528f8b523fbe32e8fef17fd1d6e26584bd12551bc61f686f10a2d1cae32184570a2a1d6c340426383ee169c5ff872b04c547e625d9172978714148fc42638a8217d412d826317864a1a759c15f1d654a3632185c917e32fc4297528b8a1a143c5ac52898a1a143c49452878a8216ca942c5430c92171c941c2110af54a0621a851ea4ff10dc677926899cf339c2d8478580e21e1293ec03308c532961888ca4a4f7180c93cc0bf07a9242e4858182a4ef12c425984390a45003e154800ea4e701740ff4fe79fce19828a7c63b229e2312844c5ab05724222938c43d0a3d49be1de858ca4db0f6c208526b8b3e172c91552678f7e2e92932c43517c5498e22f862ea4c31724904525d8b56482292dc3db0702104292cc6c30e411d0e3ae874321392e96321850f1749495691d80570331494e1c0909ca4a30e842b4524f886a0fc2926c5492481492689792478552086a46dc4c911b549161e183d68d071a0c38a8388a48715242b45241878644ba91fc5b91b6148f62dc856ca477066407a80b4a473110491bc5c90be530363198549181948ce1ef8ade98c311446304c27984e197a918d033095948be322867e874f14142df80ab074d48ae15b92088c171914305522982ae0c0a913c50d14c948962a185c70b65488e4c9832f143d4886287850d14a1301e1ef8c06a43b487447584c514a5487e4cf832f1455487626684c111cd486e2d585a314fd486606380d103a5485e067851e92df02244b7521581c2033c1685213833203d40e94c938c66324a908c5c91a491be622c85030df1483e1ef8788a41b116437c520b8c3e11d482a5209984243d2903c5cb0b3e) (q (ReplayFast.packedGroup 6 0xff444d533b83464be299cc0ef23b94cde3188a5ca66b18c42648a7299d7184430b81af035612c228cc51919d5250e2cf894296ef2ce42668922969718c431a8a4e9273131c2658938913f046c33a8635113d2d0e26384cb12792cb6308861700da01c4259496f8cea19cc4b7492d987617ea44bc897125925be5bb8602925b24b43188635165a2cca496c6330c6229742d484cb1259225e25c86330c62225c2ce85a916862fec30886150786163430b84ad087a12cc0dc86730bb64cdc4b74b438c622a0259fc5db0bf9225e319863114f62cfc25c88970996168c31983c312812cfe25c889c92df01b408d86750c6a038c44fc96f0fe122761eb8899a2de403a44bc6330c2a184431886350ce6185c44e8899168a225c2d185ab167e4cd499c8b42913b185430886310c6a19cc30b859d0b52169c5a5889d113e2d3c1e193398966163425681b9087a176c07193378c0603ec1eb53358c6618d41e18b3e965b18cc31a85a9165904ee023813aa667195418652838c924a0a998c9e7213617f2970cf3d1d860b9c7c64c278a86171c2cf8c269e9306a492f4f47814a0a02795c2af0aed253631a894c86fb0df49344bb5976a432a792c5c10acd3c0e07c81cc9ddf14041d184809c634b8401a4c3b887a30ea34dc33f0c7e168c107869b21e9083e108820e9b3b18cc3bd840f0b8231422cace310b2a3672718ce310456089c7814e319dde08c479540059e8e3d2479280051c613cb627183aa8ba319bc13d85d0850b0a4414682851e59410e2868d248ea318f428590428d03190c3a8868082fb13fc0be46f58a061bd2079c04b01e54ca697a8371006d4c9631c8c2aa643016c240481f88ae207a981c5c90b6548c631f882ca42716fc2b64acd8a06121a3cac5990b9619043ca4aa7959a0cfc55342a5854a09527decfbd1e223dd41128f3c9f7b3ef411982291e453ef677c822d1dcd3d3628084889e8b139482a4b87970e3d142b88f4c970f15d42b98fbc970b2e145c34c1f83ee29ea2fbcc1f0bed48064fe81f713112e162d185a90b562e128ebc04f24012e1e8eb8b8d0b422e1a8ebc59d0b4e2e4264fcc9f01c538ce1158e32a34700f48f350eb8556178a81fc221043a0be4838502f805e04aa7cbc105028925ee27d897a9bcb37942778de29d2f3a5c2498e8c87c31e3c1f04f5986da109c1da4f558072479a760c1b902b534c679982e71f051bee37d86b29a37013c10281ff054317042b241e783ce0a8410d4bf78356484a0d8c10f03612fbe026903097630134098437788660ddc0c1467d86e2493a2e7c5bd04f514462e785110cf92ba6083815893cf0aa411049d1836e056a485c50b0a5d236e20f844691b3193c26d905491af13ec57443c58a9e0f142c948c1889e12f4875846c8f2f18ec2e9867c82d305a423847078e0e236426388d68e63274446d89e68e0f133426589cc8def172c2cf8c828deb3f6c24046ef88c212ca0edc5c90c72150c87a8fe9125248ac3d487af034e423c38686970b6615e4034831f03b50c9619281dd0dea2fda2bbc5410e0e1c3c990855a87d31e5c2d8424ba03e48c2124c05d1c6d003625e8bb0800f15dc2b98f98800b16bc145842b07fa003412e8007000a0f9c12486f70e6100361fe825d0b5e0a2c078842b001a027435486ef0e26092c0b883e8914305dc98191e690770fec81741e983d2060c485803305f2087a411c1a5091e4be2403c42d0f8d1e9621084910f8d165e213836d076508360878840827f06943d2413b86d211a41c3407780c220bc038806f00da01dc25c813b10463d643d38fe30a1e454c34e83370b8a04fc403830d0c56165c41d91d7107d04fe41780db01ae149403b813b104612e47ac87a71fc6083409f47dd873a1704658420d82760b8c8d1413f80de143c1069152827704ec424813f105d1a56321869522a504ee09d88aa80ef01dc411420d841a3cea03bc0771142036c06b85251a621f7441780c900de23043f584c31ea2074c1b1822b1ef92306038806d1d823eac2488f96914320bc3e4c4c1075f190c81f42eb905e222c3ee864f0a1e2202030cd35075e0bac41780610c6e40fa1d7cbef00c20ebc41743b1866e1eea1d7c4c1099a1f62175cbef00ed083e16c82ea841b01b41738ec0827f143c3ee413b8fba01de03b882e80c32fbc41780610fba01de287850d114101865f780db01ae01bc03688ab00ee018475485252649018603b87eb17de01b4035806100eb35b41178ec280c322ac3e4882f01b6035c038806b00c2050409d813f10ca19544608525265208341078dd500ea3e5a03bcbef105e036c06b806f00d601dc29293291eaa0d8c6e3407797de20bc06d80d901ae01c418b86551182149499485e71a3501d61d783b100ee01d2997c2e3062d4cb62e58fb2a6570e7468c53298a1e22aa993c4c7207d2fbe32986570c9e036406b806f100e20ec1aa880b067e0c5c5f74e3589b238d260fcc1f0cbd4c96038806f1e66124c79d53238c5618741845321a50e07cc11e827a976341945d887a8a63f1954980862b06191fe629f87bf0f821f0c3bb87330d2e1fe2903c5c11f1e15aa0edc5cb0c7623142a185b3240e4824214857b03b6313a915c5ab2455313e0788c4ea63b16e498dc39d19614c660f68254a1d316247f34e9b89fa43a265fc421197d2a2e0578a8a9643) (ReplayFast.packedGroup 6 0x22465186690c9e057429385e7045e3c6c79d8ea91e6a38bc76d8f331e7e15c404941399dd220246518142812b08bc11b82351dc9001604a8243177e05ec1218139012a0c8c328919302da3ba406a80d30bc20344063800506aa14140e843558b7e0ee2002c02b01a6087400288bf111222d444882b90882370a002c00506aa36ca1dcc3990831001604583b9011a2e1c04380890ae615c40028edc87730ee42b985711e390ee67b285751e410d562ba8de6848704e404a863301a60344046884d1dd205b4711870082f704e404a80d3018e40f40bd824305aa3ba44264243812a0064015923f03fe025409c903d02f6213463385492602195431980d501a60344016866905e64bd4380417b810e022c0bd85b9247e09f4638417b81aa034c2f14139812a04e406a80d301a200840638c9f1a12164432682430bc504e604a816d01aa034c09c85e702f64d42191c8a911910bd66a282f51a8209646a342f584ba097c6c7417b81a603542f3802b04464d542ba817a848b1884845424390fa4cd444642139bfe155c7054095812a05b60638019201902560b6809501a6034410988c310ea3ba41a888890676034c00c802b043a08146d382291b25084e0b68095109e15d42ce80d301a200ac45d88711dd20d44442833b043a369a0b6c095109e03440148019005605ec2ba88c310be1f8c0aa820502da05041148d6482f7034c06a85e701a600ac111808d1b56022c0bd8db30ae222f20b6c5750f46229a09cc0d30056088c06883550272218445e88790aea0cfc6d3413998b2034c015822301aa022c2f3813902da05ec2ba885f067e21d20bdcda10b5e36ca0b6cdb70b5e378209cc0d30056088c0468ddb1ae636ac5c382e710bd025606980d1012a04e432a8354827304e40b680951b72084a0b6c0d501a6349a09cc16d027204dc04a8337109e034c06882430c5212dc1aa817b1dd20d420bdc56f011a021c03e808b011222cc46388ad092212542498deb1a9a36246de842706da16bc1ef819d1bee224c2c08c8d1b5e22e4146817b0f89090e2c980951b7219a40b688b31bca22e42868dd4842719a46c64139827205b606a80d10a46149c26e83d682730254046808b011204e46bf8dbb1ad236f42778242827304e404a80d1005205b40aa808d05ea373a0b6c0950486213c068802902da0f7c109815d0caa0bd433488c68427084c121c0d10052055432a82f50cd222ca109c36d084e15bc06980d10112122c1dc8727212a084c1aa416d909e0db421380950ade0344014808902da0ed4393909502aa084e1718301042635f42778dae82db0db421380d100520f9439790fd0f7a0ee209cc84f1af202346b9836d0112358c21684ef0ade05b41f583e507f204e49ab416d885a4c4c39741398c9a02346b980871a7a00b400c83f907fe35c483783aa812b15bc427808d010e01f40458089109a36d462c8139012a2ae40b68d3d1ad235e46b9828f085a0db46ba817b80d203ac87f416d9b6a316409c856f010e00a4045808902da35346c48dbd064e0a3c0bd8721222642e460b80131b3606140c391f31abd05ee0468f591bd505b62b7808d01160224216849302da36146dd8327051e0edc044808d1b0a022c6dd80871a961c8488990b9182e004c6cb81850eaa0c8a0b6c56f010e02243b08721217205b41218d3f064e04140bd416d8ec21c948138493011602246bf810502960cfc0b642438ade1d8487e842d034601a403e8089051e024c88080eb1b0d04e62b7808d010e01f404580891a92376c6c08db7012a35bc0498dde812b4aa406a80d11ab5024e0ce810506da109c24984ef155e1d8462587210e4a42e45f0902702f605dc1f28145048609140498095027136d677480d1018e4aa40e94d8d9b1a22ea0b6c08b011235fc6b48dbd0ec205b40bd4d8d8b4e23226a2cd451b1a09946da4d8387560f52427c84f1b06231a6dcc0d301a2427a6c1c08b1b7202346f185af1bce03540698d831bca178a427c08701a6031c00c808b00564d4c77482051b2a4d644278278a6b34bfc1198dc0a6a7034c015821b1b5200649a9535791260f7c4594de5805a006464683d71e5a0f526c1c0d501a2148c0448d83011a379445953559bce15cc6d45353845208146ca5351811636e40468de31bce16bc463912111794d3e2e4922aa69b16fc2b251e38b7a1eb27c7c50107463e3c0744cafa3c632da20bc41b082e0e041ed8caea6970e5c20d4bab8b822eaa871c5c10752438a9a4c27f268b03dc0595343a3d614ea44bc633112d4cde1c28cb6a66b319c64d5081820206940a24cf78056022c00c808718d2326a675d0810b1d051e080814696974ac45234b2d8662257a44fca6b03ee265a44bc2710401119e25c8467112e2d2c2658b2d099a227c31986350ce64cd4158918701f24d0c9a48cf719be4cdc6759345039603849a5931505014d2e31a92b0a69318d4522533588ce059444b8bc0969718c431a8b4b19ee4cd45275343a30e31ca5a5d343169533de31881c706363382233c4670c6223d2233c897097218c431a88e519ee23ac233934711d2142487a8ef50f521c0c46f832109e54d1e33a853a96af2d5c2cb4b2d8c6a2cb444a53458cea146407153438c62132c08f896ca66f18d44739337099629029a0d0b10e294cfe2109001a002165a99ec0eb0b2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x236e03583cf2511232620391fe892b125419e833f11f510c6277843091870a6c0ef8c5305a2080493991e0915b14dc456468783be1a1a453c6a523b91e1626084c7160104fe4538e05027e385a109c29f0f0904fe1098d3b027e2f245e3822f1c02381c14d9082917f41c410e48bd80a24032393c437053e1c9a3c3c4210f0d22b621a9014822b045408b858b8b06162c31745878b02161a448c425052e440209fc13f1c02224469d822f1c2d226633b8602827f04fc6fd80cb01ba226469d900d003a22b410d4899827e37ec06e8e0711320bdc201413f81ba22fc17182131a7622f470c8899035206bc0ef8c4d183a3854874856f1c1a04fc249842d0da646f41db48bf8196037410d801d03be403469d8899913237fa45ec1ad1c1206bc33d8e14917710ec0c142f981fa1152109c2f91c1a385c8c38dff0426384217cc8911c2e381c8c38dff079a08cc7028c8906c60be482a831a9123380444882291c2d22e62f79104913308d470b489382224b9a41dc56f076d1c9e03580fb01c51bce041828f22011a1e1ba8c188b5b06b4380419183560642109c235046634ec7028e071132384c1e78e0b017e37fc024821300d6001461d8e15053e0da4210806917922f1c1b18701035206ac6fe8dfb0102041424983b30e421a3c343883b03b2383c92b8e028427226470983cf1c160da470c88930ae230242f58e050e4e02fc37982130b5a196c8d88e0691330eb425c8898916b014480748b381e217c422548ad85ee381a1bec43506f922a61fc83ee914f385c449c237046634ec448d1871bfd223626584cd166d2226195832f140922164428aa5067e2b2a442c33d06762a4243ecaa7067a0cec549487b98d631942008bce8e631cc412f82591c3d1cc670d825d1d411c1e383873090eb446c5ce48718cae12c242fc8d31296047c4c8484d88ae0572400d07b11bd1f8e6148e8a84d309a474783ff1c2109a620083fb1c1d06ce0728700807b0b1c13488010c620b1c01e83131912461c41c87e3045231fa01ec631058e0c6c33a8633058e16f405f8c5f007a33641e782b110ea21346708cd50836155c2008a36807b217c600806b007a119c24588170c22186461183070922123c0d68ccf19ba10e40d9485f807a217a436c3691811218621d8860848f18cc1234861a1d21624019818290bf18d45d847bd832604ca134c2690c620b1c18d823519c109a642f82c704d221d23a7c05d075509a6436885f10c209a43de86330f6600f416482c1058e095c2f4887b0e9e1004426c63110e11d3e07786310c6a31743a786b306360934426487b81de18cc318863500ba0eac1fc8c5d0e9e1acc18d92d9109b213437e815f088e308c20e845490f3039c62e48758c620c6c5ed486d858e21b2438c31b199921b6318831b19a904ce029813290c30b1c41c485f858e09c441cc6312289184e1fd88da836718cc16485bd038a33f40438c62807b18c4163831b107200f40778cd4807b008c014885f038a06cc41c86332132317c01e82c9058e095c20e86130c6a17a4097898503a606145ed85290132335443d86b290bf20e4319909918be06cc0838023005200bc30886190582037c61f83070436089c63f41b3804600a401786110c3218c430b82c905820b1c18d886d10c20464611885f01c606cc1838cc9043623741738c7e90bf21b441c82c70c620c6c319909918be3354077885e90c3043c0d580230052071420e82c70c620c6c621883919aa03bc03180ff0cea0b24160886090db20e416386310636213466a80ef00c603fc014867505920b040af8c23021e11540d58c43083a21860e58185033209ac64b8351120a332242fc839007a10740398031003618cc31a85bd0bd2217c8f386a70dfa111c1fc8d8290bf10ec2fd484f8c624082426c63106363002423c0ef08961ffc8f3483980360b24163900d100120268638446900318c418d8bac8fc718c41898ce08f7b00cc00f8c688ec300441d945e18bc23c4479e872f844e375a2f0c5e1045e08a46c845e19dce08d46d245958b2a17846a3822d1a85178611782371c59165671d8e331a9d13c658292dc892b23dc47c446d845208bc6cf41439a2e050c6b0822b1ce9050e0a1822d1aa502562ca8495012a11b42ca8495012a363a24ac595046608d41148da288db08b46c5413180b6041c0984093812622421f5c45923bd0f9622085308773113c25e846c86ab16fc1aa43b5873a2f2c57043558a020e8c20c4323873a4832179c4fb09c62de20bdc86d10d20f7c43c400582f600142d588468487021c045880082f705ec00285a910710746271904682f74cd42dc863301a20354069802d06a24bd4380860282db163c5c24005800a21320aec3df19ce13c2049c08d010e0e642094005800a035401680930f46060a0a1c22f046e39b2049c0931dd2202465140938126486209cc25f04ba396a049c00501aa00b442684df2552060a03cc5c31fed0086310862b0b190016002807901a603444268631027200843808c8a8043008409c80c701a60b3411a823700c60234043807d0032022c015808903fe024c77c8eff1db23bf47128ef3043a0bdc179842706da039c2b78ea11df60ed40ce828f0d25008601081390621024e06980c7003200ac16681ff0129008601080d101aa031c0698c9f011a021c03e80290116) (ReplayFast.packedGroup 6 0x25c243ac657217a21d24b8c33f12e12cce59988e8885710ac8984d7f91be047c5044d7d88b22f626bcc8f512da047c5274b8385aa09e25a7c62b117d2c465c184c9169d2bbe577832916210a4e149828f1e3535d618d88be9ae7188430c86270c5a4c626b8c62b0c42189c31681ed234e0a942c74d699f863f247238df107fa21e224bc4570a2a125a6a3c33f22a53516505832d12bd1e4e31a87929977190c8e043eb8c6a0faa65ac4e32589000e0cf8002988b08ac6224c9788421f1a2a7c6530a9d1c9e0468726990f140494c43f7a16e0fda625c0e71ea9173e16385ce878b194c1e2482382c2208a403c48d100d2e6e26c8b9a976b16f497b4a858326312a541c06b262d29f617092e894ef16f488a4a6f8c86412a532c2df23e10de61b78379090d2966100820503c2321a525c0f5158128ee07a9002945301648314a15833a3e5a47bc27111ed280630f908492d316e42ec83c1231d23c60948127206920fe2df839908211f1615382208ea30e142638bb48e67133441f457d8afa351a340c50f0f890ce62de894c85db0ce417646499976187c837457d8afa29bc3248a5914961a043a88a848d0323c43248a5914ca115c399830f0d022802399cca30c9229642be8a6f0c86143c3998a29150629f42ee932c8d03192452c81410afa29bc2878681067e2852485d31904f11d463248a590c7a15f453784c114522a0c5328751147629dc3d8872312151d462be8a6f14522a0c22087508a8f14fc2a386828ea315f4537864914b213045148a651a8a1d42324c57d14de25a43248c97150919264b484b92349083e324820e92d328a46b489690ede1eac6a28cb49ad315f453792270a5d358e10e8c530a9a159a6afc2cb177d35360a086949a9707841524cc18b7a0b1c64f92f6979319348908d091b620aa42014b9187b21e741eb4a77998219746a58a7c9497130c47847338afa1ccc3ddc48b0a391a5619f82d90d291cce47887330f7628a661e8b908f7729643d18a290afa29bc54284cd1ad21eea399ca590e6629dc3d18a85150615f45378a4b14fa2f242e58803192f13344784a4b8ca60f0c3e0c5491a121f042c648c1899214ba3e0c2a9192d1cce54185a714b22a0c3278a7d0f82292c2be8a6f0ffa28ec22087330afa29bc47884cd0dca2a1242ec21703e11f062be8a6f0f821e8c542883f90ba32d23e0c57d14de132447847338afa29bc82089688c9f16646b8457d9abe2a148c9883f150623042848d5f150a193453e91230f821ccc2e585dd0c9e358c52c8651140218dc6a684e9042215f476a84911fa135366af8a85107e2a0c6a68d5f23262a126b8c5cb0ff2448a176c2d905d935a619d8a149ac723040dc8d6302b6357c9618a849ac714dc4604c219842197a6afc83f150616ac46085091dea285419d8a29038e3d7a6adc653078645226a7c3c30ca611642564d4d8c9a168453e4909a00e242482a4d4b8b4a44ac53b48c19182235c52548c1918214ec27f8fbe9a9314fc94149698f462a12460c8f1107e13a426e8a8514b223044b481c71a8f466451448c19506047c2d588c09a8b16ac5414b93898a4ae241fc83f17262a1238ec38522e61c742ac483f907e46bc6a24b939726351c2fd84b909ba171452c8a650a2a1a726a3cd45107e14ec53284ff12d213ec5258a850c72440c4784d45907e13a433686030a7613fc1b190c2972716f45c8484389721a7241fcb93107e210c4964c99a65219e25c9c5bd193216f44ce81c7066625a25c8d17b13392e3e5c78b910ba62e4a5c7c5c90b962e3a6a1c65309651da63b481549a830e6468c492d925a180a634c50109011cc663487311c3934fe56190769a7b03f40e94d3b8966041c4394d278b424a1245fc30706120a9c45f4d17869a3e22676c2b91ee91e663cc87332505339e21084468df701141c386fb01351a4e0348692999f23ec2c74c9f840208142de91be992f10f42f145f98bf219e2648c49f1d81323631582e105be219c68c4c8996ee154c8278cec98d70e649094c69811e1cc474f82651d61226e0758039113649d2633c9671492047c4774c6581ea02da631d269082531762e4928698b30fbc1e94c4b81ea310e02980b297e34bd4317486d8a1a2fc2349c86d085e1a4a5eec64317ba4702416c4410be50dfe1bf83f488db11b47ab8f19044e37e2236c46d1b6608d477842398b5620b415c8238987b16f487c4c39870a1562614c3a5202d30762a492508a9f153c94f4c199f1a3d841938ede982f0f0c6844c098b860a025edc5bd0c052dde018801f02552cf6526811f12d52cce521811f12c12cae59e8b3309961334595493992722dda5b2c08d086a30e2599cb3d16ca2cf42648b3296df073407e836496db3af473f815f1ba12d565aa850f16d924fe9458b6e926706a4781491b923624fc49384bb12652f3e0da9280923f4c3c48f8e4d02ca35b248fc16302c2355a48dc91b0eb6247a48dc4c712352f3630f862d060d1e2e8c285430f152f2e1638364979329f42cf8a828d0f01bc3434bc7872e3d325d6c5c10ad52e1e30e861f16312bb6362812493c32bb419589e096f312f48b94b01866e2b42565c61117992ae61c0800c955f0cac5074aa7817e180a549c1bb0a492a462e18c9091f718ac30e830491f3108c0d3872885570aac61e48f781ee015405a8ff72311)) (q (ReplayFast.packedGroup 6 0x5c71b47cf802e4a223e5c01722351ee600b88668f03005c67e477d802e30fa0e2c01703891d9e00b8ac4837f005c0df470b802e1ee236ac01720a1191600b901881c7005c0714035802e00d2305c0171fb5142e8478780875f142c1d746078ece17ca2fbce971ca516b62e187ac8ab30e143a886050c0e1df42ac4547a3aa432a175c4cb05d513de0578a8b03320f6c27b45338b8602bc13f44538d2e3cac2fa443187be2f121c8c02f24f90bae8ea9124840716ec0ea417d8352062c0e540db802e021c09980351fb60e4463440d986c216b206bc4931565032607e90ce80ef085c95b4075820e055a038c89302ad005e0388971002d01c600b87a300ed01861b48386804f3c546f882271ea1005e013801700c238d403b406f84563aba035d027197d009e00b806b01b6035c291882f004e215c432885900db18e4286932680d7212400b882f00d613347fd87b10e462edc414406b8c8a1fac3eb93270a1a1f6a013c2eb00e201bc03680771402195c5d0835f1fb1009610885a10c15008e7978dcb045e3e3200bc2eb00ea30f403a8017004a01ac33b802303fe036c91f91ac8047008c03584fd09f63b8426e853309fe245c06b817d002e009c1d580250406008c09680db07e201c4036881b0fee39247308e5f1cca398c72a813f1cd21004218406b80ea1c2c038806b004e008c00b802503fe1b540958ee107aa138c40d8c930fee3cb45fa885080eb17dc229807500de01ac012801703fe036406482d10129114e27f87ec80eb0bac03a836308a601bc035809488a71c2c00b8025155a3b8a03ac0750e1601bc0358017004a1f543ec84530cf217043e7885288a71f6403a85f709fe1f2c2a384528fb30364064806f00d6005c01282d103fe344a3eac06f00da186430883088f9f01bc03582730bc101d603a85f70fe61b560e382ea8bef0cb44054547804a005c556870b00da01ac011812b040a247c2e089d488a7151c03782eb00da0d84181413d9cda35541138e5a80eb4cbc037806d00d617dc26e87cf0a6e04f4455814100ea3aa209ec4e309ba12e4037806d00d63f7409e845302823aa41178d6c88a712e47ee84e309ba01b409e82e782823b0a09ec7b10daa1ea43a0852900e201b444a87d50fbe04f42298eb905ce1f6209ec13d02cd1f7e175811f038e1fd2229c52905d6008c00b84531c023a0a3ecc2eb10fe0d8468347d580e201bc036806b1d523ccc6d28f3b027a057c229c42d08a517de7048e070fd217dc5638509226634c43f045f78fb21fa42d582eb00de01ac0e38e0d111618d427d8e0b0fbe17dc6808d128bef1fa431f82eb0e160364064806d055e0b441b086790bee170c13a88810fca1f54710840118553836175806f00da01ac9778ebf06c22202705c023002e04ac1794e098fd6381e175801700da01ac48f80231a69381627490669117222c3ec84bd0fad38060e3812c9a6b071c0954d0b9d6639ea3b2cd67044a359228bc2271d4d0bd617a8e2902c61cc2272cf4509ca187c823446f8b3e342a229d0590a2e1d9487e87c70766114c2374d3180e201b441a8f6e9a1718ec2e38c20981302bc6044ab99ffa0d6a05dc0bb23cd0bae175832910152806038806f00da28045d0488b8996131444a488788fa4b62440c88100e201bc69882e709223ce2440c06d10fe3adc2488f8890ff01c4037806d1a623b1a429c2051a250bae1758d3501b20324037806b05aa13c22a3c06f00d6344a175c547110e214c1758017004a081498e8d0b23c221fc55c888090a734d4037806b0bc1151e2b782eb0cb64b3c69a854700e201bc6cb454785d601b469a806f11160cdc181854710a5222e2e2888b1c01380e27d853a9c033fa4175488b8ade4b3417545479a6a01bc40742eb911634d433682eb0cd115162a285469bff08c46d64d359a6a0c6c4b8c06b09d225c26fed1bb1331260e28a850d02e2260a007c62b0c42189c3168593001e00826fdc3992699045e08b923a9bf3140c24445b18b6217ca58cc61d0c3e139c58c43b9823e0ee24e9c69b135127362a681df0acd272e4e589d3097a27326fbc6730bf537ae2f585f11f01379e4a9914b09fa09ba6f2c08921b5368e9108da314bd378e27d84629bc3100402283690f0e4d041c44ced8b5633b2217c42f076d377e32b84b3106a18943168b2a964f2c9c2d38b24813b107c1fe8445218e02726edc4e309f612226eacfdb090d2cae9318e3092372cac48d478996fe2e345c5878916e5373e8d3827c9b873ebc2f78f72822b0ef408a80349b7b4ab439c4dbb873a08126dcc10722e2055a169c0fd06c20b4a6dbc1af0a7505762a185c702b936d632f87a9211e308412c85b2984f18ec6134db380aa08126d7c32d12d92ca625e8b289b5710dc1f84ab3992e2acc4ef44f5811613d26d3c48f1429368e28a8a528b630fec2d84da19fba3f948a14d9f9e0e08a47984d9b80a20eaa6cbcfb5000e3cf26c9cb3d11e522e621288b8827304e409f4d919f9a17b47bd4d838b82360c8f788669b1f1884315858e9b1b10dc0ba4d8b88ba04aa6c4ceef0c5203a20dac1b5214d361e26c812e9ab335640b18e4e84f3021c13c4d839b0615926c2c1510231360e57581fd0ad936068f7917692e301c41eb4875979a0a9c50046f181a6446c43a43f392e20fca214c08109de10a437849718676) (q (ReplayFast.packedGroup 6 0x121c25c84d90cee17ec2e2858101b10466315862915d6008432a8005073e0e5c3f4837f0232160c241830d0cee053418ec6d50c050466575839f0caa0e5c1bf88d7097213641e48aeb004200143f481190c5618a432a8305060e08644d9814d0596331a08cc62b0a7a18a418e811905ee16442e280d9a0ca1a743d380d91052143417f431d8c7241943d8872302d60c74910852e88af074424284d90a390fde31a862f0ce2120a06cc655122e126406c431d81b20bfc22b872b0a2a13cc3ae87ab0e6a3f8418e890285ff16a45ae42459c460fda06cc5a916d5008632d8aeb004203642ed85c5063618d40028245066e0bfc3f2821705f60d442c3860b0fb645ba2c3c5d9000a26cc2c390a5017a0ac405f91588fcb0bfc0028aeb0042196c54780d90bb2176c12283370b8a0c6c98090910c5206dc4578157020e1f6c1eb848301f6226217fc00515d61954010865b151e03642ec85db048a0c6c1de886125ca22bc5638308848b001457580210cb62a3c06c85d916ca091443082170b8a0bfc30587e522dd0bfe57586550042196c54780d90bb22d94122831b10c216042e282ff060e189c5ce87e589721f925cec635000a0f448b7838d0fc10bfe31a82ff0b0e19c499480bd1b72121a122c65b00420c6c32a8005060a09141de8ac7958e153a5a9c4e30a392cae31a860b0fc12c061cf83d9009a1222547c0050786116426c831b1a86054c54785d90bb6038c07c9244951f116426c919d0786350c67e8a8e95270af41ea454fa0be153a4d9cd7d0c011f966d1869c86ff17641e087e506fe1632414c5a916a51f962ec8d04837306e42d492a3166d129e1948a0887632cd469241b98b52462a010caeb136620a43f29015037220a428483c3076218b417f80211a86171442143b1878606e441487e50caa2bac1d8858d094e195432d831b20fe0c1a253c219000a054c253849f01c635f407d9244876320a40dc8aeb0b0612e444e85090caa196c18d83b1060d06e641487e50cb62c04549852503724afa580c6550cb60f0c9808245257a22761e1800502a2127c8b787e890531f9432a8aeb0cb620a4275889d0bb20f0459585830b1929f61ec82b118c5227641487e50cb6246c275831b14fa2c04430889c96032bac00286010efa43da2c1c5830b020f5c8b790390c0129f63f2865b105213ac18d891b19b6336457586551602163c53e85db25a60c0c0d590aa96033ce432a862b11f60c240db8157213208a4786482995d620a44d9c0e1019e17647754829878619544d98829155718b417f84b6905326cc10b8aeb155616042e2865b06360f0c41484b91b02126c5808b9c9b070ac413f4d818432195400284b705f235f692585871a6319cc3014829878600148ce86170c4a20a2555c9b304322bac1e18655000a44bc69882f90c0126ce1e18245260244b425c865b063619542c883050b8a2c02414d16f105120be33883bd1366044c6f147e595d60f1406c85c50fca2184417850910860f141eb916f254e4032417caeb078a03643f288610bb617644178aab0a7231a664992c8955718643138aeb000a06fc2fc8bdb230520be57580d90bb61f942c083c510c2196c18d8655105e19c433a862f15564b4c1834aab80e2044c0658463003e0dcc884482f95d6001406c85d90bb606fc1e287e510c2196c18d85c50caa20bc18382f92036205c5d3809107a920be19b87db0a751f9657580d9078a176c32d831b0fca0b84969881706051f9632d831b15d603642ed85d90b8a0f1432a8005060a0c2445792a7066e324c3edc4b915a1036657585fb1bee456c2de8601214a036410c87008a9f16a451240d995d6196c18d86011bee456c32a858f11f62aac06c43c5800a0f0c26e83d707a21f6c8b78c691b3602448068033078a117c2a780cd01f620bc8a382ff0fc925f62d4897c9adb09ec6d9827c9aab00f48524d318c52160c25b4d0789420c22680c151025533f610b854f08b200140a8803523d6333a547c5911b1e2a3a5f8c65505fe0c042c18bf0999f4c842414c9381fa323644c853a98d300142dd87f3227514b631c852c987f18a425493009877206c2434bf78bb6038a5e2cb6516e32dc447284c514812dc625e84cb11cd2d960bc88d6965717641e0859095eb10f414f80e295d7196c5fd4ac78a0618b43e5839f15e924f65638b63098a24f2563c4cd098224c2562c12710352aae32a829d053e333a514c217260128061e18655000a140c22c84d9252a350c8ce87f502a64a6a00bc127002d25c65e98b1292df29f4979492d8696038a48bc50f09821a72478c45f0fc922ae6e18fa2912b0e04449c4d71af9114e2e4845289ef141427b43af89820eba445c4590fc922060d5815a81af3e647228fb11f4e3b0c06b8f9490ff033c06f81ca87ff0ffc43f83fd07f638fa43fcf91080239021ffce431f3a0ffc7c9486796e20662432c27b04fe03dc16a4859a046442a42bc2ad17ed214e2e18452802f005c6ea44f5802e13d2424c0171bc920be00b8dde822b005c08a4829802e2caa40dc0171451202e00b8d828de3005c37847f7802e36023fac01711e11fce00b892c8fdb005c64647eb802e2d923f4c01720691f9600b929c8493005c12442ab802e0aaa3f0c01715551f7e00b8aea8deb005c37a47db802e25ba3ecc01726291f5e00b8c3a8fab) (ReplayFast.packedGroup 6 0x24d47d5472b804216e44b480050fda357c0bc834b187a16e46588d5f074248fc0ff89cd20224cca36dcad909822b6a2e8ce23177d162e32a85db0432163a2c3c3cb057a34222c1c785160e12f45814581a0ca1a743d48baf166915fe05891890dbd13ce6a0861d0c4618a4635912b0b7218cc61e85fb235a475c21d90e0895b22ec2fd4499820e04ac02c8474892f460413e44738cae11641fb445f800a117c68c805d0f9611cc186445f8b7218ac22f44578c56115a23ac0050ada159c1d487de88e716e44e68fe7234207fa22fc54d061a3f9c62985fc88af18741bf43eb98c6445c209437f86120dfc18343c5853640fa1bfc9cd25d903ce2a486550c66001460692db0d0e30fc95e40b9817203cc1ec43738652284218ec937098e248217fc38d0f9d0bbe00285bd038a180a062c5a90b462bba010c021018907468f28b6a823313641df92c8818b16a42d18a748143168c49c40218232008406280a1038e04ba08cc0c5004207040108aeb018a046400283eb11ad04665758021018a07440e3811883a300148ec8ba70bb21b5208cc021014203145bb84fb0c6a001427188d716020724818924f02561f2c9649333006e11742c540c595d604642dd80210142180c2fd82cb0b8a17640bc834b03a204bc7fc850522824bd42fc8619018a054c999858905de350c2848842818b00845758c3d014204642dd85fb0bb2180c165817903a20d2c100865b018907462dd85fb0bb2180c1658179069630f428081d113b2106a0e8c5010c6a326208cc021023206f45758021187a05aa08cc0a102320f0c0e882ff0036024488783d50a46033c80642ffa5b22ec41ea41d1878613645008459248a2fbc6a141198142196c08c84eb03a2024417dd03707b1074696c8bb107b1046628e8aeb00421954002837f0daa18042ed80e301f2070c57580210c0619bc30085c5187a080418e84b907b20f5c2bf811882f3001436a8b3f01c5028657581790b76008400291ab0c0617ec16585d901c607040108aeb02f216ec8d58603059600142fd85d901c60d2c61e82010142195432d80c50786054c98f81af06c62aac18340c58caa001427592c9077a218453e839b0f960314186814d006905e617f8aeb01420f14575802105fe0bec1b981d107a20f040bc4373800a4d0c64981c10bb22fda17dc2ff0a6e2bac01082ff0caa0dfc17d80050c02070436a42ff83a22bac01080a105fe4a4c05081d115d6008417f83c307aa0dcc22b81af21a1115e15886010bf60b2c33b900d0036219c11f4373814207445758021187a0bfc1e183d5056212e4887816b10ce19dc2fd85c50d3a16a4530850d13c10bfe32d84eb07a20f641e08c3d000a05ac07c81bd05fd0bee0e085db05f50bfe07186d5260d0746575802103a230f40e3816a85f700140e480e283a3074417d81af0a450bee050809103a22bac0108c3d000a033c06f8c510c8a19dc433816a83a3028432a81d107860bec92284ad08be366a17dc1d107862bac32a802106fe30f400282fb0b224c042ed862925ae038c0e1816a85f702840e883c30caa2bac010837f05de18a42c685c5089a12e41c086390b52198434e87a914c21d04286846b166d0bbe32a8aab000a4b5c36a89b283a32bac32a80a100420dfc8ff8091187a080432d891b09d607441de83cb0756118c02b82ef05fe205c17d42ff800a0d2c1a486d501c618042e281c306390bee5758021187a0c0c0b588670cee0d8c30142ef8d6a218436d8df717e2162c177891f126a35a478a8e4704be3d9a0e8c0910caa00141eb916f2592366c3f480cb05960dcc980858d02ae074417d8d7c8413032c90b41d1a63e0d9417789b2818b154406240a1814207446ed845708b214720e8c005071a0e7c3e580a100422bac61e82010412074417f83eb83920d84385860085ff147483f915b05fd07461cb867d000a0e341cf87cb006e0bfc28e81190c52074217fc3c307d6227441a4209814213645a9416b8b5237f206cc655060a0c1c10c814d198d02860108aeb0caa001461e820101b202841a5816b178e0dfc10486d50c0619dc2418b010c5a2174305416b814203640108aeb187a080431a865505fe05ac5758021014212e41a583370caa00141bf86d50c02171456842ff869618d4002838d073e11d41e787e1232249a410486d50ba1028606c802115d630f410088d70caa02846a78bc706fe2f8c01b8119090a0f442448df90c5a19dc30185fb05962184808830c823300141c6839f0f962cac062c21700ee03140f840a181b218d45758655023202840b5cb21202e4764312862d24fd028657580d911ae19541bf84d915d604642c0863908e61174316844d15d6046426c84b9004230f4002849910ce0ac41ea83ad05fe05ac91d80a1037a205c071821926650bfe2d490650f4e1d2c3d4870314c2125c279916305fd12660108aeb187a136425c8201093230f432a80050c0201dc2c682cb0c160f3405b805e8b0312e45758acd090e19dc2fd84998b8a0c7634e92212169046631a8655000a0e341cf84750f9618bc8c8932881b32bac0108655000a18a408c834b09320e5c06c837f063a120a24cc005202e121c1bf831d8cee0c7206ccaeb09b212e40108119069618ac31488d70caa00141cb837f0daa18046be85c50c56036208cc62b0c522bac46b8119090a)))) (q (q (ReplayFast.packedGroup 6 0xcfc4fa451b896e05ac45785bd0fee17ec2e2865b15a2146c48348af987a05aa44ec16b0b7a46b23edc0210b4621f22c1d1e107021f6c82f85828fb718e43ed90c48a370ca4198897c896f05ac2de8021000a12dc405801b235a47bc3c2912b03ce1ba45fc44b782d616f48d68021187a0f0c25b851b039d003e30c800e911300843fb8d16896f16f400281c501c6176c89785910aa2079c6b6445f89620f2425b437f8b720014281932b073a0dfc314845f0fbd20d65aa850d222120be1958a108db740cc1ea457f80aa15fa18ec88d063905ae0b585a305f51a7628183b08b0327bc19589888763194c1e184d908b234ec94a416b82d64c74444416b82d60ec400285810b7225a48d581be8b0305ac1d881c710690ec641788890b72478491f8381074207fc4e687850bf617141d889cb0656281c36d8a0f141a48cc2be43b18c7219843d38fe30b021a741d88451089e48845a8488ba2d21642444c5a910ff2844195899890c322247ae898c905f20bc8958835911216a44cc482f82d600148ec85d9174e06f436a47f7804216a4442451b8786137428d8c688ef712e43bd81b88f830ccc196898a82d705ac98e91e1247e0e041d081ff03be1e143e08991001a264a3e0c33312be00344ae47858ca6305a3bdc3c32591125e24b827a8e6b03d413e46d18b8625fa35ac63511151a264d7832b152d182619e8bd28b67267c199896a8ad30ccc4ab439387264d3207bc0f71885044e62a811286bb22244c6832f065216ac4dc42fb93360cac50940f396862cec2668924816f28f42be83df14cd008601080f3016e0bcc1ce84e305f502de05b921b0b5602dc010835d0b8213ce4cf832b142d0d7605b80210a9216ac2b28381149a0d7424dc00d14b504563e581ff042e152432a86331a12163c1e0811488eb043496c43bd8b56168c5c084c716910ea62e087f681e702dc079921a84c3037406582d082271e1410e40f3816e008432a854901e60e742b483a9004202dc079931b0cde15241ce856906ba195431983d507820ef4089858f022a18b4170826082270084079839d07aa0ef42a48569263619dc33780b7000a085c595801b00aa0164433849881e702dc01084750742044c80683cb01e5044e0108633016e15241ae800508ea0e841c787cb0936196c27586b507ae0f0408986550b1e045632a930b21d601c49994113804218cc23a83a1000a15241c780b706ba126c32d84eb0d6a1f848958655042e00d40858113022a170439a831b06c6373c3bd8a4a822b008405b835d0cb613ac1eb912b0caa15243198475074200141c7821709361ad401a810b022a2b0c2b3867724aa126224dc5ab1fbd12662d590be88eb008405b835d0a92195432d856909d60f641d4c04f201a0af4544858e86bb152432a80050786342410b835d0f721f04887435d952615a2130c633000a15943378677187503ce544903c816f00842dc8261235a03cc01085b9016e18cc002880b0036180c164900d0cb630f418d80bd0bbe21fa130c0210b7203cc30180b7059230f4002880b0bf61fb432d8cb10caa48fc4b4858702f20c6c15580d882f3137492240b7804216e48d5860320ae00842dc80f30bf6357c0bc872b08760ea480680b707aa0e3c1ae40b7804216e407985fb1abe13cc0bc872b087a10ec63483a90972071c05b85c5000a0ed45618d3f0fbe34641c082610c1241943d485a30e8211ac524435d804203cc27985b90bf6357c0bc81c7016e17141da856d0ace20d424c83810a7a0d742e88107097209868328fbf0f52168c3a0908f18ce16cc09f847104c2273a1d4c5b90c06006c1d09279106905e66af85b90bf6180c00287ed0c6632c432a923f12d205e41c7834b25ea230c6849333078620bc33c437f80360ea423a83950c6600142b286290c46187461d435d8b72153444c861d0c560dfc1868bbf06ba1a248d6445f824e2b32079c0210b7218cc002845f01e6126c1ce932b072a18a4311861d158a2b322e8c4ad259103ce079865b004216e42b6839d0ba21b4428e8861063613ac6d18faa90c316e42b6839d1abe13ac3f2d1ad0bf6191621d92c88ba320d424cc5b90c8a1caa22fc0f3004216e432d849b073a4cac1ca923d0c52188c30e854d08be126424284b91132174418d88fb066e45f456845d1893600841ce932b0c5216e432d80f3072a48f4311861d08be357c808445f800a1fb4319845f1ae9126e079865b004216e43f280cf113a126c27592c9077612b224dc0050fda16e432b849b06360dfc0a8880b0d12180a24dc0cf077e4b2432b85b9187a2efc2fd8ac320fa02fc21b845f0ba2126c430489d819e00842dc865b0ada20d41d0838f201a191427584ad07ad191606f80cf000a0efc322910e913308747f391f490c318cc002902310bb2a0c421c7b907a920d62dc80050ada4bf43dc482982a20c323f2c02101e61caa22fc0050fda16e422f837f06ba2efa395c5b923591b463f286d109821caa3f2c4c7097a168c5af47db8cc21ea43a0903b0f57287c1948a0a8f0b0a6c13d475d8cc21ea43a0847121891cae2d18b388da3168c59746878da2334a079c0210b7232c432a923f0b0e152498e80050fda18cc32d872b0eba0c6c05e8c0d01e625bc275891b0d0e042c08987358a3a247c39a475d8b7225a46af81bd02f11cae39581ce8e6b) (q (ReplayFast.packedGroup 6 0x151c4e58a3c86e718fc32e87b10e46140c4f0885706e6248476142e791c2027c173809f0c7e19743d487771526423c3978a2513962a5a397c84f14490b9e32d831905cd0dce1cb883085cf140c7d684d910ae3b0c0a08a1e813b1cbc17385b90cb60c6404f89b3076a180c8d5812f1d0a1fc482b8fa70b72180c2948ce30c66095c1b98271101621446188e45006203ac04e83f51f4126ce0e7872f85ce196c18c809f0e5e21843198ce30bbd203e09481270fbd1cbe430809f05ce196c18c9219002e1cbc1b9865b1f5a13ac0b59093101e455a397c65b05ce486400b809f06320dcc04f82e70cb60c647d684eb02d6424c4078a26802f140c0df880b073a47bc0fe801686e748fc97e821f1f5a48f47888f3d079e1cba176c8310faa2a42173c2ed06e60b9a176c2e720be218417382ed013e18fc32e87a9211e272c1948a090a8e281a176c2ed013e18fc32e87a90eee32dc1c086f885db0b9c176905e8b6f0cc446542ed85ce027c31f865d0f4e41742db87ab109e0bb432e87af0cb60c642de8ce30bbe00f42bbd1750aed213e31f809f0cba1ea43d5908f0cb613ac42788e50a8e21844e588e2909f196c18c89b28b6f027c31f865d0f521ddc65b8381109e2a0c43042ed8b6e0bb4947898a950716f4545484f85ce140c04f863f0cba1e9c7f1865b0632218442b8a83109e47dc4754a838f4e3f8c52992210fdd213e0a08c2506710b9e04f865b06320b9c512884f150604bc4ac88e1143a2aae08f8e849507027c31f865d0f521ddc54985bd1506073a427c09f0c7e19743d482e7143e1d0442783b992b223841dc8a1c909f027c31f865d0f521ddc65b8381152616f45458a1f14460ebc51042e7813e18fc32e87a90eee2a4c173865b0632222431f865d0f521ddc549908f0a822ffc65b81f3070214cc54b84dd109e336c2ef4a97996e0e0431f86f91446286c3a88a1c952728945ff8a8f83ee2632173c63f05ce28942de809f0cba1ea484787410eee32dc4e583811516287c50d8b7914392a2e4bd862515c10b9e470809f0cb60c6424c865b0632027c281885705ce2c1c50f87c98a1e1f22541c97b09ae336a3aec75d228529f616c8a049403171c41649e18c7e19743d487770a0648341c08cb7123d272e7f78541195e26e60f983810a6526ce4408b9292ff138c570845b07ea3e7c47183df11d125f62718ae108b60fd47cf8a3107be29422acc4c70ab125e630c8d7092e319043274569865615a223ac47908e901de2a8807685a70a7416943938a960e4a4aec45b190d1e3e3c7910688f7065423d812e927b19bc49bc2810d9e09fa3c7c01b0f1e19c4025804d10cd1e2e2e9878a91b7014446d48b9851622e2498c50126951fe62d387f891370a6c6b145a38b7e106a192c3fd113503d607a8d9c851f0a3c19241db8b46076a490c1411242296a42bcae910ad248651883e514a516de19488de8a6714cc2db8a8a923f27f453c87db14492436616857c920f0cbc46948ff8b7e159a47ec8fd097a132c47f48fd91fa131456c48af86ea016c1d54885a1ea114c3d748738ca60f0c22c84d910e5017e055805e8d3307cc7f7449b82be3b4224cc4eb1f590d76442897086a70f0c32984591a762e6204fc09f2436027c010849b115e05ac3ee835d0b8212640e383528937027c2d584f286bb22bc04f80210d320d742e0921b076a32c40b583810b56126c5264699804222bc04f835d0b82486c3ee816b06a732c42d58a4d06a624f41c0869907e50d7604f835c822f37ac6c8410b8cee19bc317810b022d240e4c8832b1411230e271875b172513de1c084f6915f027c575489d94560ca450b488986e628923fbc5c919751f6e2e48da08f831e14923924c8ef724345c98b0c8ebb42b42be475b82b22ba422e90468dd313646a74499813e1262343cb291662132c49845838f82252c19589568a9f131c3ad451ba24e003225bca5b098a23ca1f9cb5908d50dfe198897886a718f431f8ab6837313ec1d8416b878647bc2a492490f09027e04f816b06fe06e4343416b82d630f404f85bd06a60ed40e7435382d630f42a742ef89b22e620dfc39d247906e60b58c3d013e16f498d86350042196c18981b90a06146c2ed87f7069a332c2fc85bd1eda160c1168f2e837305ac61e809f0b7a4c6c2a740c5873e0164244409f837e05ac177914d018a06fc177816b1062453405783f9004230f41a687f7030a095c2f4865b0626332c6648f871c7a177c075809f0d661bf422384211f060f0c1e481b91111089e8b181d0837f0bbc0c2816b04ae17a4010865b000a30f418981bf0dd218cc40591ef0062087c1fa83f301c2037c20e8353006e177c25b8227231a1f6c7c38f851c7a0ff40758dbd088d089e01080e101be0d4c91e80a10fb63e247978f05079e089c6e546e9837e1a1e0b580c5987a03121f9c89d037f196c010816b187a0c4c1778005037e18cc405896923de006c01883f1096e0b2437487850d0e177c806891b09d6374c1178f38837f0bbc0b580050a3617642ed84b705920fcc0df877a87e705ac28d85c5187a0fca2c1c1e70436077c13d451ba33605aa1f9c7f715a10bbe0b583f30196033c17743f382d60fcc06f8c3d039512de5ed816a87e705ac28d8021187a12dc31c85bd113a47841c085830bf617145e28ad10eba0fcc24a8d7f023e) (ReplayFast.packedGroup 6 0x23c615b8c20919f0f7c58f48cd96c2131449d48c396d22e4244acb4509922dfa445c41b00a602c420880cf227d215e09c8e5890a349b457142db85b61042330c5bb12610ef633083bd0cbd1a1e3438b0e816b219c05a80cb20e9213e07091668ab714fc2bc87750ab51b863708be8904f44745a34825819a033c2f24821a69209ea40fcf131f6e155c7dc48118b3225220e8c1d109491fc61f783d084b7096c78f47ef962225220e8c1d1106a16648b141d1906a16640e847e989520c22345c6710cde00dc994868a89373a5424d8df28b5f3f142d78f688fc73b2c478803484d309a43f18e888fb735441128d528f333b3c0af8e928ef73ce40b18ea88ebb1d742b985751f351d7679985711e7d1d2e3a58ead1b3208ac780474b9e4e37fc776472f9e2a3df41188df08dbb1b741158d0a8dbb39c40af8eaa84bf3b9c717825f1e351a2e20d8be28c1b45a44ed83648b5f16bc7e84609819a03740e645b7839a0374168454f807600e409f44f79fa63dac2d78fc6822f045c7e88f7f0bde3f2a25ec4931f3512969458b630a2a24fa24ac0e1225110c67cd8f3f0aea3ed21dcc50f12e10ed63cc882c87631c1432f438389f612245ec88d7258236dc252437f8eee423c65b925b25750dce60787e90fc10d7660488b710622a440f0915f04910d1682c909d023613da19ac08b010e09fa198c541185626e45ff43158a86174c94141c5848607147a380e285cf03bc8f342dd8a9e29042608a4485b70ddc1e9409d867e272200bc57d013a005c46e409d802e027426582db05ba2a74198897285bb0b6c04e84cd098a005c16e833505ce0c6418a4335953e2a8c18cc4fb06450b7616d809d099a131400b809f05ba0b9c18a8893070218e4615837e862b0cc44bb42e7898a0cc44ba42dd953e2a8c55288930ffa06e41c08a9b155210c455042db813a132c16d801713e90b6e04e8017098a140c16d832313ed0b6e04e8503013e005c26284cd05b60b744498381264a27f216ec4c513ed0b6e55d8ab5076248349598abc802f005c43042cf870a10c215dc8cd097a233a00bc2bb002e16da15dc017013a132c86282bb013a131400b82cf05b617041da42db8c7e027c32f87a90eee2cb44498381196e4322167c2bb013a131416784fb0646287a167c2bb013a131404f863f143e0b9c51242bb813a133486b80178c7e027425c809f0cb60c5415d865f0f4e3f8c167801716e21fbc8a185090b8a174c6ad88ee85b3239426388ea802f18fc04f865f0f4e3f8c28182d90fa60b6c47680170c1223ca16dc09f0cbe1ea48478703097215046158ff1070207cc6fc889317b214cc57488e708b623a41fa88e3103e0f7c2478eba85b318fc32f87a90eee12e490e845909020e741c08cb711d90b3e15d809d0996129c04e84c50972140c16782d90a060c8c413839d05e62b8409486290dea07ec5d642d986464872167c503013a131431f809f0cbe1ea43bb865b062a061425c8319196a0d14167889303720e0465b911919062842167c63f013e0b6c52a82d9059d0b6e31f809f0cbe1ea4381875b14aa28c441088250a820b3c6158ff10c1a0b7416d838100920e0c570868b08b6294436e83f507be3fac0098eba8633133431f865f0f521ddc25c921d08b212041c08cb714d50aee400809d0996287404e84cd098a196c18a863f013e140c19a8319068a197c3d7870d05750cd653e863f013e0cd41a2865f059e1e9c7f1835d16290d1665a86350bbe235c1a69265006d0cd604e84cd14450aee19187dd0576349c584431986462c1a173c89518550b3e32f87a90a8230ac3d0838106e502762be82cf013a0ca44f742cf93e2027604e9183059e1cbc04e82e7013e170431f865d0f5e1a5c386865b06320ae469383310bea17144b38cb11b623eb467683c911150b3e04e91830e5e0274173809f0c7e19743d7870d059e18fc32e87af0e1a1ea43a08d27144e05ac1dc8a1e859f349c3f842bb89f6138c191875b0ef5027615d809d013e12544e4409d8576027447942bb85761f6c04e921f05760b9c04e809f0c7e19743d3874b1fc61d74167816b14b50b3e5378a668577027404f865b06320aec1678a2b131a0adc7ba42bb813e213c12b81850c7e19743d38fe30f5e1a5c40988111392172495a9211067e0d142f982bb11f20cd2427c09d14551fc62e0931b144d1cbe04e889c85cf1cbc864872f0b6e1cbc04e82e70fb64392173c7f1013e18fc32e87a90e5e0b9c3a0865b063225641dc812f143a287c08f84dd1d011fc639787f10b6f16dc47047f185ce027c397863f0cba1ea43bb8cb70fe20e04449865b06320cc4461895e8fe318fc32e87a90eee32dc1c088930cb60c643f8472f813a247c04f863f0cba1ea43bb8bff109e02740fb88510fb619743d4908f133e1cbc5264851813e18fc32e87a90eee32dc1c082e70cb60c6442b885112fd215e04f863f0cba1ea484789cb10c1214604f863f0cba196c18c82e70f521ddc65b83811126230c4be484f944a238404f82e70c7e19743d48777196e0e045ff81f30a8213fc847865b06322a4c2998a1b23aa287490687f19186287a1b9c44d15c10b9e0e7809d05ce0dcc04f863f0cba1ea4847809f10c223cc47688eb1396422422088e286e70b9c32d809d013e0c6443083730fb6027c31f865d0f52423c5268a790e5f))) (q (ReplayFast.packedGroup 6 0x153418d83bd060a0abc414414d8f16028c32d80b5036e027c1f48633074225cc792814d0fbd06de3c580b501460fa4319865b1c72090c405861d036e11c448d41b7816a1e2c121880b1c72028c1f4809f0c66196c0a6c61d08de0c6c0a884988217054445f40b588ea13fc05183e90cb602d41ce82f306462b8418d8e99179a21d496940b5901e028c1f486330cb61e2c2e080b5175a18ac30e854d042a0c6c23781b711f64bcc0a6810a90530a8c13d40b588ea1e2c051865b101e13fc1f483a1192a3c943ef8f250c3a1704319831b08de085451188fb029a02d210ac2150225203e4a584748f17028c43047078652286a2fac05312fd11d60518cfe88e30544237c31b08dd06de089865708de23ec0db810b854602d68ca827a815311c484e8b3281470fa405180a90a92490c60e8db11e4a19dc337838f073a19542a48633192a1f843e58475021602d492a41bf842e0c32054c0a301520e740df85c113c200ac043930c837f02a41ce80a30df206fc04f81c7243a1c1a26ec629101e2b32054c0a3013e137461e80a9055e2a5c3c580a309ba30f40548a97055e027c1de40a989ba0fa405483490b8207bc13d40a9814613742e085f501520b1c157809f0f1602a426e85c1013e028c2fa82c7055e0ef61de87e5a4c215f21dec6630f5e1a5c3d48703077a2a6c53845f58c66280448740a9814613742e0827b19160a0432d81c718aa0ac41f480a909d6246c3a540a98b82159c32b862b105202a226ec5f506c213722fac4dd055e028c1f4809f0bea071c383878b8c7224e407985cb184117d61b1889889bb028c0e3809f177e137438343bd904e17d452640a381460d841de446f8c52188c5a743bd8146160c2e0827b0546153479240a381460e746888582814711bc32d80a309720ef491f8a9f123516ce2e58fb4877b028c2d9846f013e272c4ea8639077a1ea484785c101e624e413d823d244a15f22d9c0a30fca2ed44e540a38b661e2c05182af013e2a842be40a387d211bc2c185c104f6315464582810cb62a8c27586571e4a18ac186815102a61f7c05181cc9547160c2e0828104f6254c62a874a95434ad485f48998b7238e497e889911f527561578aa288df275423745b38a923c942c1446f88de2a8415785b3013e2a8e7df9261217d2a8623785b3013e2a842e0827b050208f4525856b21ea14f43d4908f1f7e4c0c85f4aa1939611be23789d5873a2b843148bad0b0511be2c1846f1e4a188c29c8baa88df160c2e089d5025e36c416382af06c63efc85f8e8108de319a4eac3e90c662a842c185c104f64bec4ea834903dd275601b89d49543160c2e0827b0502469c4a9874a953f49349228c1d1512403254ecae701c92a0e281801b0252219a383d0870e0d29f67358e7d04623582511d1a71e4a47bc15188fa943b18cc5de856694034bec01b4707940213ca22bc4570acd137649c863b01e6196c38385cb11e10fa626e8a23143a1704541809f1b620fa2511c017187a287626e8580940315f44328a9314020bea4f0c503175a203c903463f8cba0f963d8872307c902a62e0854d0fbe02a498644dd8afa278454e8a7d09ba28f438287dd1471137604f863f13c2137454e8a7d0cbe1ebc34b8a970afa288c3ee92391439288e04f863f0cbe1ebc38687dd14452a7626e863f13c229f454b857d013e197c3d7870d0d2e2a7451a8a3d145e281c263809c953b17042be809f1b62287491c8a22953702dc6508a66952f1704319890f0c463c9253ec9e10c7e027c541857d14fa197c3d784f30d2e4d3c91c899695072a0c26e4a93931e0cac5034a8b932a0cac5064a83838e005a53ec98f269e28f24f0c017187a48fc04f89b38afa43d43d782fb0e1a0c524a5c5b90c66243c3118e3890cb2abc4cb47e59abe2b0491e44dd802e13743c5cd5f247a2b045da85828b6712e491f85b91abe1f9226ec4dd140613742be863f013e16cc2e08db1016e29fc108878a8b6716cc26ec4dd12aa27cc2be8a7d13f20f7c2f1914f13fd137604f863f0cbe1ebc34b857d09ba21944ad923912c521962be809f0c7e197c4f084dd0e0a1ebc34b833310ca0e049218a6d247228e2432c57d0e0a00344a58865131e28e40b58a30929715f44d98a1d02d6294a432c7b10e46131c1f244dd8afa137438288652486259a432c32d2486284a2f1c5c11b6113764f0857d0c7e1c1426e89671b6217049a7894a89bb0e042be809f0cbe1ea4847800d06660e845418db10cee17044c984dd0f0a493415488650bc52a0e51c899b0b82208411e85c91fe6298a4f0c9e10afa471438285c11b62292253ec3331311289e46f832d119525864ca833312c10fa64fd8a0313e627fc2be83e913f127861ce8d1113c1288e18a8a7e943b29c43828a6c93c30e740df8a1d2486278250ed1c3131127862be85b30e0a0bea4edca4d20b2299a4e5c9b9099647124dcc8d30666232a4d9c9630666265a4c3c333131d219621e853a842b315410a886492ff208462180cd04a91cce286873292fb130c87649778d3626924bac1eb0fbe034c10e49738116021c06380d317052566015802d0aa509f615880bf04f9252676b8da9044a370249fcb2516e60f7c5c5493ba046261a0e2c5bd03890fa62a185c707be11041f4450b918a142c6934705a4621c1469349219186235a48fc6090441) (q (ReplayFast.packedGroup 6 0x1f8410b92f525c646a2052c0490f660804407881519824bd4052892c8bab1e2c2ea91610b761e4c1e390390c0517562dd85030c6a189431691ed18ee21343058217164249fc2ea44ad895a0f52260c4c11fad2a8e25d850f17b92a463198a909543138c5e34a9f8786194c69d4a9d883e0fec3b147618d9242c4249842d0ec23f021c8c391204525260ac815b0036032c80645178a2e2a7454f8225129212446b34a9f9b2a12446b24a9d9dae08c41158e9c882b059420a81631c9529d678a8f7d044a3d4228bca7509223a8428b8d6a8487034c06392ff04860b5254dcddd1ab205940b08d6e93c327840cc4a979a7a1b7606e8a968937050c24d86dd02c205946b5822d1acd1b7636e8dad045a371224dc49b02c205946bd4a9781fa0b52242d0a309092a462df8fec94eb252477e466b8ca219aa511c06300d2373202fc12900bd24862718920942717bc25248fb8c3e23ea500cf33085a3cea49fcd930b96319a3dcc005011a022c82988c68f132e141e34735927e1e222b5c56b0e6a2b8210ec3a1071e08743dc49d5873a13742b246f189ce419a085c6330c52188c2a586570f96042c01a421d82a225bc378821c8ad717042a681fb0ad51cd631490e30c15125e39a849690eb27545db435190ea0d424f0c1a91a79275682d905892df195c4b745198a32038a44fc2e1113d272e2dc89b38c662a7433c499f8b8a49324ccc5d30af920c64188a9107020f6c3a1497d97ce416c4be42b585720ad44cf499783ee267a4cac1f71329261e31682df05c2333c24182ff025504e609f813904ca39da4bfc1f711a525be1709308929f054c0d78bcd1741252e67783f49273136417f892f82520e7c566490da5aa48a247dc6290c5a25ba47bcdaf1431236e4d0832b1431235e6798480874b07b4410405f874a017a466c515262122fe88c857c913f11846c248998a3a13da151c2a3234e0c1237ac0dd01be179a1a8c351179909e6045827885ff0bfc37a4897a0e6362c5e3484d813a005a3a8c5050156439a1cdcaf3065627a204ec09f01390dfe2e48bd306fe1efa04ec75107360e5c229875110620e6c2298751013a16ec7fc8397202e064c330409d88a61d440e3839b0ffa487404e857c90530ac436d46d5872e104a1cdc4530ea214140e186d50b8602bc32d831708360e6c80680bd19c201e2407c81510351e2e2dd90488dab203c2be82d90daa0276279878b131602742c046d5901e114c16c81c319361d442dd86d5092a0d8415585fe8dab1d4422981bd1936196c0db86d5105217648ec48298c7219743d48777105220be5ff857c905315544d9920085b30b6426584cd14891d463a88048902b00cc87d480f838e114a405c201009116a632d855517f5114e00b809f08a50df61cb88d715c2376c1be89d90825114e2c190f50f5e16a42e18fbf08a642fc2d487c98b86151a3c5d0f50f521ddc2be854117fe13cc31c85c91b691d6e5338a4d14e2131c5db438389c60e0a2d4c5a90e661d460f98639121917d62fa89368e67012467f469d8a2a2132346c40516451a0685088d28c0f264c199895e812f025c71545f38032038a2f1c59d1a91175e58c906e81b30b8406c4119819e046206dc05301b510a60d084288b67190c34045b1830a2cca296c38d11b5126644b88f688eb4b842c0447196462d9c260840488df2ffc56b42158bae1a120fac8cd098213344974049813e11bc10a825721ea1ea43d78777211e1a5c23884750b6215f465b8bff009207d42328499146a28f494b85c90a1a181c95d4499a1ea1ea43bb8cb70702423c2a087af0d2e126453886f90f92296a0fad0f50f521ddc5ff87a71fc61ebc34b908f0c7214b440a8a35147a07d4288929718ba17245e99261034e17cc18f8c4e8b63085423781c708e111d610a847508dd15de8ba90428abb284c19689668a5b4cdc29692391489151e16385768a5b29c42ac8a4c88e343d43d786970f521ddc23a857d0a8232dc238908f217e12662e485b088eb0b1c2de90f50f5e15dc2be447192b60cb4503446f813e085405190f50f5e1a5c51b847108de071c535857d247229e42de82c7176a0ce41588a611d0e0f7c3464471814628dc87a87a90e82291c2388a6b063a298456f852d07f64272238c1c708df028c84b42a7a47215f210ac215054e11bc1dec02121ea1ea43bb83bc88df11c4010899708de234a238c1c70b050ef663a857c854f028c4cc80a3105d085604f80a3042a18e41f4887e842b0a9c10a83bd21ea1e9c7f189970b06160434e89931a8e262a237c73313290ef605182150c7221fc1f480a321ea1ea43bb8639131e26443a88385113e157210ac2a7077a071c10a863901460fa46fe4215838e138c4dc865b062e028c0dc875b042a3c342628992842b085490043bd8146071c87a87a90eee18e42378999077a261c8e289cb0a8d11be87a87a90eee37f46538333238a0e144ad43bda052253c2ae42a7813e18e487a87af0e1a028c1de82a707d3474c2be42a793360a9c4c443bda1ea1ebc3868a7513fa0a9e18a857c842b2e4c4c941b7862e0d920a6c221054e0d9205ac85f066640a2051c0a30bc61e2a051c475014602d43c5814d073a48644f0414d836e028c0a680b5013e196c2ee80f312720c6c2d9414d836e1e2c2e080b501460fa404f865b029a2eb410a862b0c3a) (ReplayFast.packedGroup 6 0x1460d5815700362b7a014c0511e6600cc74c8e6f1c5e06c476d818704c206ac0ab802915c601040ad8aa51e7a008404c8f3505fe1d742c88a810cda275c486409987fa0c942d0818e80a300cc74c8e6f01823cc41e48098806706ac0608f3100660b9473780510942026679c81651569014671781ab006609840aa802915c603ac799806903560b947378041055a3b6c0c3815501fe00bc0288f2f033e241478d8299013101460d5815500520d84427877c806709848548f3d000a38bc0608f3104c200cc0c081851cde01044b7848b03561da416f824906de04441858f3900a205946d242499e664cf479a87d5049201442f042ff853e10dc22a41819cde25bc17181ab154a072c1ab83611e5e1da40c082df1db6061c8db86cf1e3500ce0608f3100b625bc1308f3d000a0e24019829320620bfc96c438980b642a418543278f66203a149c107110d098679e8aa501823cc445e8b0481e703cc80387ee841b03cc3f7418f81d6202404d40c19c5e10041c083890e2a0304854832681832b8c6d28063080203ac03f8c7f190242a4797820d04ae277c359911f0dfa1d8c22385290bd22a5c060925f033606ac8d98ea90ef60a4c0af826d1cde11ec33c40c184ae277c3548f2f15c631fc64081bd0fb20984149829704da3cfc33c8c050fae10dc0c78e6f1e763cd40608eda84c33cbc075807f0e52068c0cf8ea91a1e3b6a106d0a91e5e2b8c6d28063080203ac03f8aa5041a06143da86a90d661bf422385e905a2098414187290346067c75489ed1db508368548f2f15c63694031840101d601fc55285b70e721cdc37e911f0f6a1c6443482d105061ca447c81a3033e3cec754820d1db521a657180eb00fe31fc64088691e7e0a5c39481a3033e3aa45468eda90d31f5c2fc853900451c6663f90a91e5e3694031807f1902497c7a4819b0356098476d92350ef6061c14b8e6f1e7e11ec2fc45b78ec6111c29485e90b6d0c9e79780890116023476d8f1b08260c9c434471595520e267178adf0032006c027804d1dce39bc79e85571f7a10040228ae307121c547998719079a0e2c2348f388e2b100407586ad0e761ed42228185030e14a44998eda8713100402283ad06d237841c4875d0e2a1f5c8588f3b192e124c2458ae5902e3aa2571c42508463cfc3eb8f3a95bf2a9480646fb88021bea56dc2b11c5d2b662008f36813301fc12782a504ae3cfc04c82972369044608884a1102d2b461e68f32958f107c79a4ac598fe320433c4ac187963cca55ec48b192d1f8621287e0954b03e46d280fd15492aee22283f902e92ade6d58f3e956b0f2c6d24aaf87923ce2554cda5154b31147914a9182ca39ba43cc3f907fa09761f78f34808721e4021825704ba3b9c5728f1a951f127c75449a19826304433c4417815e105a402c2c7234230246a588b68f03364c6bc8c67184e45e2185c7cb0615199e54886458c4617041cc8564848b091401b45f3970a3ed228bc6430b92480a25ecfb3097a3b12166ccdf109a35e20d9cf4f1ef608ac6f640ed8a2e1d2a011c53b0cee180c166853b2276380c27f802301da0f440d9812f0e660abc07e82c707b201cc806801d003e43a43ab8d79063639e474282291cdd0b3629d80ed036619dc301829f07b203f416681c10be640320d9c43b07a103b607680cf0c8903b629d86770c0644ec29d8d8d09fe292c701812f00461ccc3389347053e03f4964836f07961d5c6bc80ed0366038c3c09083187a0014333880481db070418d8e5d1d0a08d46ab4023a2764d1c64680fd134201746c680bf07ae10ec1b78757053e10ec05f90a9151e07040d580ed06360c0c011801715312a3e0d980e3187a31b24d0cc8d017e0f623b8c50f0ee232ea4bcc4df09d2230c74d4857897e12ec47541398272215a43ac01d205d215604188548fc317ac22347cf840231cc3c9cc1f1341176e04f8fe88bb3132443a45d587922f222c3c1f30091083e19f820e8a9f027c86a452d813e498223cc48d09263b420dfc62d0c3e06fa22dc3110ca20c6a1a8c54f23cd0a8e2dc85fb19d210dc0ba8d1884b301a40428427220108665478a24842f161c65840c7813e00b642686550059029602e8057126d00b605285bd005a140c31a80c70cc61ea43bb81c5070207d69788486838b32dc2be40c78b7a140c31a84b9254a37e45ba86250702243c99281f4814b17542aa820100922182016c1270252175442686350aaa196c0168479014a0c6c063915b14ca1f5442681c512f20a8a0e2d0530af9031e32d8555109a17540168479014a0c6c31a81290a06338c53285f9040a1f84094900d018e14b2052c127025218d412c85db0bb20292016c5d5109a140c2aa865b005a120431281c500920ce410041c58a06120422d84590c4a049c0948635063623ec10b82190f9e409406380d1198e0d42016c1270252175442686350aaa196c23b81c504b20c6c8ad8a65005a1fd49378034805b00b406980d50f250966093863500921ecc8ad880e838b18d44268129024e11dc2ea85550cb6176c2ec80a5063617642ed85030c6a15543c98033102a095455280cb25ca071412c84d900e9096618386270bf23d847888f751f1a2a3c12c833b13152a9609485030c6a403405e85f90fc3375c78882311ee91e4e23b879309c648623c9c127025218d43fa87cb006a))))) (q (q (q (ReplayFast.packedGroup 6 0x31fc640807b2672109434f8f3f0d92270c2458a1481b700e47988111002600fc5528c7f190204d479d81af0a6a3cdc0c090371b4a010c03d8e2f084a47ec6218f3f04ee13d43de88d701b504d64f28edb02223ce401f852900522a942478da70da6409c37f86a5099e11940b780130052312c099c1331c5d04c6552811100720eb43b983d2807300e4088819b07ad00e655a8f37007238bc43c80438052312c35386fd0d42447c073803f0a521114212841f1e7e3cd4046804315c63c8a01cc01300523cdc1e58da501de00e439d86a323463b9c8c484f08073004c79b8aa5188600fc29480ef0071044601f8013022101ee009803f0a5200a40c093390ffe1d8a009c013032638ba01cc3f9080e2b1c2224013a06e004c7988185007e36942948f371e7a00e407380290132312c1fc83fd0d4e3cd437e81751b1a107479f85eb0895004e00980e70351004e0098ea9030a2b640228029154a026439e8da48027062c76d803f038e01140c2802915b2026c354807b20f6004a04ccc4b01ce223a035cda50052312c27885e1231238ba02dc43d01c500fe1248f311e6e00fc0988ea900b6108420f8f331e6a0f2c0468ae309e1016e04c8f3b00d63ce402d848b092204d4799405b84923cc402d803f028a3ccc09b819d1db6062c85d414581323cec0d782491e623cdc0148aa5079610e479e8da5000a03bc07182831836097209bc06b1e723cdc014902b026e1a7c81b82e71b4904de85886c9076600440a24099807e04dc75481070492026209bcf3700d63ce409b8da504c2094209bc06b1e72123c09b8f370a5614241248f3100520f2c257892a84a3123c01482511e79098601486c91b4e09764f28eda84a303bc211852b0e6e1d4c22585ab09a509260d4806b070201cc1ec412d9b4a00a45528c810d4604b20c0caa507f210046218e2e825b312c71784f10bc21de424c406b9e6e00fc0148aa503023cc402d83cf079236947998249047e04b48058f3b01fe3aa4249806b1f81092679b8da501de3ccc0148185032638bc01c8c4b0d3e1a8488f809b0d620fe479a82931d521d840e0c67d1e7506060c081a9a06e36920c0c03f025e00a40c28193114a38ba0bec52b1e7604d621c901480a3104c137914a807f043401f8c57026a06041ce8f3d1e6e00a402883d7248a06a41f78f3507fa05f2028c03f026a01440c041a9922624642cd891483033ce479b80291e620f641e883ef1e6a0fec488852b1e7606bc21c851f0df23c0a09ac7fd021900fe79b8465154a11f423b8f3109b204d41fc803f02df1dcc6d2406180c2250c4a240618b36204201fc02918fe3204077803f26721a84353868f0dfa01841c3838b1e660d9c1b58f351e7a02341bb87e10aae3cfc77389c30b0a206a09ac47d1e623cdc232802902de3ccc1b481810336369401f81352671066e5528772830311f4798840102fb2a14717416f89ce11f47988f3d02de0fec12e416f8052027c48c4155a6720fec1b581359a721a82086c0290a3a24d479d40c996b621341134099a5b23cc2019c12f0256043424040299e6e00a401982b11b4900ce019809900522a9406481cd0a7213f479c8c431521032604c8029190206b40d581351d52073c0af8365130a39ba019caa50132032409a8033039504d601482b103563aa404c8da50ef6057c737811189c604ba019c0c90a5202640198f33084200a463f8c81038203646d280ef0222276463291cb1cde0fe400d805702be11147988ea90e760da40ab90fd09160eca088cc8118fe00a404c80d904ee19e413a8d1281b3254c804914a819300a415880331e662a9404c81cd03563aa40d78f3b092606a476d8081035a3cbc0cd902d039e18242108069005232046d280ef02be39bc54289d9130a0fe45e58f2311720a2479f91010bca43f441d4099806600a40cb809907aa030663f8c810cf2015c5528779081e0b5c6894099856200a2019c029056200a463f8c811b4a00cc04c8e6f150a27642e180c100a646e2060c77b22da27640298193150a05bc13740999b4a00cc79880ef02be05947548f390942205c0d880311db63cf404c88b106ee22ec79d8f351e7e13bc1fd884525561f8204ccda502be3aa40d581651e7212840ad88170052021c55283c101b21df42784033805231fc64080331cde059455740339a662a12014ce2f006606a476d81af1e7604440148ea901823cc46d2877b02be39bc23e8105035a3cbc13080d115c601940758c7f190202640978185032a06f448285f901923c6a088c0c11e62014655288bc806700a4754826101823cc4717803300a23ce43bd8da51e7a0f2c0888bf31e5d04467998491000a2b8c03280eb00fe068c0888f3b0fae3cfc3ae889121fa10ba088cf3301d614ac04c87271e6a0ff480040998cf63cfa028c0c11e6209840148ea900ca38bc0758aa518fe32041e78da502be39bc8548f2f00a2072c69e817d030a065429b8edb0cf23cec082809880a3030479880291d520f3c6d2815f1cde11f402d8051038e04d2028c26100523aa463f8aa501823cc41e78da502be39bc8548f2f0346019471780eb190207340c2818b180a3b6c08280511e76026621189051e360a64136825080a303ac03f8aa507923ccc21089051e360a6427a87eb1e7e3cd414b91b50d6100ce8548302805300cc02880291b49) (ReplayFast.packedGroup 6 0x369499c86a70dfa1a7c85886a301de018c03d804b1c5e00e43c3808f1d52205c0d881ab00363b6c04080990342010204cc421011a2a94880828301c610dc79f88550b9a0a2c78d8ce71e460fe4620408f884200e403d807f0052010c798806b1b4a4ce434f86c90d4603bc0318aa51f823cec29b8bcf0fd63b6c1418081033a440203fc0131cde03fc0808ae480f7010c798802900f61a7c99c806b1b4901ee24580431e6200e485886c9192e3ccc24e81111e7501ae56d804b80863cc40098e6f0096122c035807b1e663cdc00480eb0802325c2108185030e43f476d873b245a24ca03dc06b079a00e2035c04b011e010c798803900523694073806b093a3cec0889027114d01ae6d2848b00863cc401c80131cde00a479983510d3e42c436487c70186280497c8a8e8097004c737804b1db6061c004404b807206c475488ad1e7606940098e6f0202019403f80431e6200a45528f37001203ac0c2804b08463ccc2198849079a0a0c869806a809710847e084930da646f43e340438072004c7378029119238bc08483c91e663cdc00480eb030e3b6c1e78da506a21a7c0d88ea90ec201064568f3a80730104021803907963cc201cc039030a010404c8edb01b63cec0098e6f020601ec7178f3900521e7c07986c08073010c03d8e2f0082012c06d8f3b1e72004c7378029154a02cc2038f4d1e6e3cc429584690246133c247803920263aa2091c0131cde1d4c079c6c9104603ca021c07b1c5e010402580db1e763ce40098e6f154a3ccc246804301660fe42038f371e62325c9a0813a8087036c79d8f391e66004c73780991db6040c03d8e2f0052061402188c91e61010606d8f3b07b6010479b40f3850e3aa206dd26500f638bc20584091589026604c8f3b01b606144208031203d036e79b8f3900f638bc04c8f3b086a1abc79880131cde00a46878ea902021e7c36090b10f4a026e8198f32813301ec717818d013201ec71783db1e6e010479c852b0a12004c7378953080e10247988f4d08d214ec4c040999e6e01ec717818507b601044a984092296170c56240419b4a03bc020407b802639bc0c4800880833ce479a80131cde369401d80291e6e14ac21191e7108e1a7c35390b10dfa11141fc809900f6010204cd0b11e6a10cc21b8f331e7e12342e5842e80f73ce479b852b1b4a108c01480131cde00ec8f386a70dfa2aea020cf31100e0fbc799401196ae479a004c12309e2048c04d82571b4a0044079805d002639bc03d81031db602240808ea9001203fc06d8f3701d601040148aa50132312c1fc83fd0d463cd41b887d5249e078479d8f1b08460bfc1698f3f1e5e069c42a4123802203cc02e900e81e7004445a80db01e6026e6d280290eb101ee03d809b07ae004c73780410052048c04d81311b4903ce12b808f154a344c965825e813700441e58f37002201ec79c8123002639bc02080291e66026c1fc80f3024a1b1c37f867d1e76123429584ce81e73cdc06d807b024600441b8809b07f203cc79e812d0bd62ada096cf371e66108407580131cde0104014844b0f6e1cea079c4651e7214a422080f281373cdc799842100f63ce409180eb002639bc0208029154a026c0c786ad0d6643f436286fd024a111429584bb1e760edc3f58f3d0be21d7414f8f22824701ec79b80eb002639bc02080291e6a0ff404d86ad0d8a04940088029002639bc0208f371e723cd41fe80991b4a03ac04d86b30dfa107c22284bb267a2b0203dc1231b4a3cdc07580131cde0104047802900f60d42091c3cf00233cdc79887b50d5a1b1487e8029002639bc02080111e72048c0098e6f0202040c7548edb02e606c455e8f3280231ed435686c501d611a43cf80110df5036e79b80eb002639bc020802901b63ce40968f3108d21ed437d86ad00222bb2096c5e91e6e004c7378041025a3cd41fe841f031d04b60968ab5002639bc0208029026322a404c412d81b617a479b80131cde01047998421031e0fe41fe8f3506e2493c79b8f3308423ce42f48029154a3cec2958847117a3692087c4210259036e06d8ad10bd23cdc0098e6f008210840878f31025b10040c7410f879e036e79b80131cde01040148da5114a3cc462580990d3e0fe41fe8f3502120f2479981c100521d847548817021e036a088c0131cde00a424584a121023aa2084c371091602340148aa500fe0f241e78f331b4a288c79b8f3d01de312c210812d0d3e1cec85883b3076e00443ae8109086e3aa424f8f3b08aa0aac14188f91e5d04260148cbf204e108404680131cde2a9499d8fc11e5e3cec3f5924f0e160a741fc8f3f05d23c8a06dc4011e6203ac0098e6f1db6061c081804100522a9445e8da523ce01ee35086c30245010e40392590f3d00e601c83cb00723cdc6d280ef002639bc01d852900522a941e491e71e7a1a7c35380050d921bf4021807b083a10940718f3f053e13c203dc005154a112c45985eb1e46084c79f40439e72004c73781af1e76208c0d58ea8807300e479885291e6e14dc79d842300860f346d2404380524ce401f86a71e6a1bf44548762807f4ce43ff8a9c80733cc479c80131cde11a40148f3d200e027c4934013807e004c01c8f3100f63aa40838f370302036c4a88da5008604ca06dc8931d3101ee79b819b1b4a036c0848edb02623ccc01c8f310052)) (q (ReplayFast.packedGroup 6 0x140c025832314b5012e0258a7109e6245c3ee88be80d7012c538806b14b623cc26685a90cc61ec4391852f0a121be43748381198a29fa035c04b14e20ebc533404b809612dc0358a7911260e0431c807d8afa01ee04f8c2a80d70c6425b804b809618e40358a79109a008444e80490d3215f2035d0650f52423c025857d016e461453f87dd09e5012e02590be80af18f404f84c107b64112025c09f21ea1ea484787770c7215f40258a7917fe0cc44cb404ba29a13ca023c2110011010e469832b11bd01065df80bf0b72346493d837b095900fe273874e807711441a240398c760ec42bd401397f6004c100831b1e21004e90f8219057247445fd87e5243d001e0fb89928007001c00180090f461e140108a810aea15cc01c8015017a195c009863309e208bc6e68dd9077e00ec10e84b50fda341c1ec403b8cae078c3f49022800f00ec0a98003002a13c401c896f000e1fb48548768800f00ec00a80bd0cae004c319800703ca078c81184a309520f5a003c039000625bc3c28013000e07f408583a8800f000c3c28039043a3e5401d8009002a13c400981ff242a016425a8b9b1d0a3ed441384691f5a128400382fa8077000c00a84f1007225bc32b932306120c0c1d487ed05a500e6001800905c600542458089011601f4043808d000a39146eb8f611f423b7c073828d007200ec7618fb5033a04142154039802a000c3c280390012022c0028f61051a375c0438e4501ce022476f808d1f42019c3d1848b0076001c3dc9053094212ac3f38fad1f621334214403b81aa034c00187850bcd00e604680051f42021c722809307fa3e9a001c013002a122c0ef80030ade0f0c3e082e3144600e4044808b010e02340028e451bae3d847d08f991dbe039c7ac84270e4a43f4813814b1d860c047c6819f0de500e631980030a92004c0ef87c1002a02f496d83c31085000e0099093189a034c0ef821d0f36314c00185650b820d9443040038026424c62680d301ba077c3cd8c5518a61e8c2af93050216054402a805903fa2e6c01c800300422a042d08a86800739147c68f751ec23a14655885f030a000c83a8ede80733f9c2fe4013802a00e491e8e39247e16e41d080130076178422b815112e900ee01c8e390a9a48fc00a803b012a3f9c300403b8f4631ac0518039247e2a0471c86230c52005431983c50076034c06a88c70bce174c236403b807238e491e83a10fbe1e8c01c923f1c7218a43118633078a18ac009861d02a2471c1864013802a00e471c854d247e087c00985e0807331ac05187a311b61e8c63580a3002a47bc79285c10a92044c014cb8f0bba11b200ac0150742403a00ad18718d634443d180a311b5001e003843080271e8c18b4011819a0a7c6754009802a0fe401f8f3100123cdc01c8f3507fa38bc5258c8106de015c01480111b4a004c737803b01de479c35086c3030a28ec76d8103024a119407a83aa802b00a40088da5002639bc01d8f3701de479c35386fd00723cd420f8f3d002a3ce422284470a563cec0d78040807f005479c80131cde00446d2803b00723cd4014846902aa3cda00ac0111b4a002401c8f3500520f2479b8f3d1e6203bc99c83fb06d6345435386fd0b4e184a008c0090796004479c8f37001200e479a80131cde00a4798804706d60fec23483870e361bac79e809f09aa1344294848b02f900461e68009802206140048e2f1e6e005402180ef007d010e01c8f3500863ccc2cb91bd0d4e00440c280091c5e00540098e6f005236fc01fc2871b49004602180151e6600e479a80131cde00a479b803f2026369401d80ef002100fe79b80431e6600e479a8c7f190214a401f804b1c5e03ac1fe933e8097254c06c840d1bcd00fe79b80391e6a3ccc213803f1b49010e00a81ab154a010c0e6804b0086122c00a81ab18fe32040ad88fb00d500fe01c8f35002639bc014803b01de00fc8f38f310d4e1bf422283f907fa292c717406b8026411c79c81ab1cde00a455281cb02b606c48338edb1af20aec48e817111f9012e021848b002a06ac01c8f35002639bc0148aa5036208fc0e68edb1e7613bc46884e30b61010e245801500723cd40098e6f005206140218da50076012c03f81b11db6043429b8f3b1e6e068427780ef1141012e1eb80438916064400acf33154a3aa402180150926124479d8f39047e061415880091c5d005600a8ea900723cd47998597002639bc08080391e6a0db42138029154a1c843928be1204e0f9c0a38fc1142a4cec1718f3b1db63cbc044870b1592218a021cea91e6600e479a80131cde00a46d2803b0096010c2cb404b9b4a00547548f330916124c2488f3b1e7214dc0d780131cde00ec01c8f351e660db421380291e6e03bc8f3869f0d4e42c438986fd1eb20f9c22385c724e23cfa00acea9002a3cda021c725237a409c35380bb25f100561fc80131cde040401c8f351e660db4034808500522a941fe83fb1c5e3cc402b8a4b18a228ec0c281971db6067402180ef01e2369479183cf04d609c479c8f1b1dce124481581d90029010e0ce80131cde040479980391e6a010c3658b1b217209640bb828309de3cec0d78767087a3cfc14582911e4609ac78d4043833a004c7378f3300524be42488f39079e0302020c005154a17c42f58f2315ea3cfa01ccf37013600a40218f3100d6) (q (ReplayFast.packedGroup 6 0x38c8aa80f302173ba453940e393f6038c539810b14d61c1453688650b824c6c0858a6b01c629cc4fd870514da152443285c10aca0e0491887a90e8205ac5228a5305ba40ea071c865021629ac2e080e30c9a32c42ea905481c729b40868a3501c627ea086c865021629ac2e089fb0bd247bc0868cb114da087c2e382110b4217747ab410d82160e64535410b93f6455404e8a730216294c32585a7021a044451a86e514da038e071850a822321942e18501141e0cfc1bf410d8b4e294c0868a3514a6291452f800310ae04443a68a6e822329144328741020a32a44b1410d948a150442b871c8217455404e87a314e504260af8ecc820b1d04381803a80831e8c0208c6a8207167485087750629040612d919681ff283c859802121ea1e9c7f186550a9217043198a7110664534051857d2422085c1d483c725b6368a079ca6d03b615f2077c57d0a8229cc075c5870a9d039622c893881c70f7c52f40db9d6a37240af8e7c81871af42dc85d523c101061cc912b008102e6108800921360532059c5cb0b3e4822054c5c90ee1025e07480a280ff16e44ea40438b0e2ffa001c00311e6025c05488f501ce23b403f8043015302a446c80968153025c05485d711d902a600188f3015223bc764897081531b9404bc0a911da039c47a88e5012e238c1c2800311e6169c05992a911de19042e580e30ff2237433f8e0501b62382059c0a911da039c08288f48153000c47980a911c20ae405988f501a64972059c7a301de040a054c0a9020a239405488e908a2000c479809711c61e8c9548ec911de05742be40a9815223d416c81c7144d02a605980a9000623cc3d18103255213a48c988ef0ca2172c46e8fd10422279c7a940b38152000c47987a30b4203ac08140a9800623cc47a85ab11ea18e404b88e3000623cc32e80a91372241c47083e5038e23aa054c8f50c72000c479865d0f5e1a5c3d48741012e238c47285c10afa4ad491c81db057223ac47788e1038e32c41c080a8812f010c04b810309fa239c32192a91d3613a44778509016623b42df8c6b0732461c16d40b38006193c47940978f46010e1fc800311e623d407380c311d9000e021809701ca039c47a85bb0fa6000c08187f31d35025e02188e30202042447680ff11de03cc08180ef09d230f40e380b30402234c05c88cb0b3a025a084c023020b1e8c0814101808623d407380e591da008c00181028087010c00180e511ea039c4768023263a24d490e810481cb000c47185d709ce1b9447680e5124240dc27240e58006040407240438c9223d407388ed00460e8c8f0809f11de43d43d38fe3000624d43cb857c80071e8c02188f501ce23b400b831b0005040e47288eb11ce24d442b844f02060424476810b08d61d0493385bd00862182085c38511c647642e28bdc8213239c2dc92670e8240ec1c08cb1008248f2082c8ef013e2664401410391e6040c47288e711d604142be85a70b92098c3fb88d310a61f0a082c8ed225623bc2e58aa282072394473885711d6238c22080d30ee1010e61e804281cb239c47583f90aaa454c3df87770e8247e447280e511e603fc4778801187a1a02080c0e711ea415432888dd067e237a072c0e711ea23ac22088d9126a039207fc8ed01ce23d432680ff20de239207fc8ed01ce23d432688e3232623b447580e711ea1af425c87a311ce24d468f917281e723b407387a311e903be8c9845b0cd903963ca80e481cf200432d857d0a82027c07788f301ce43d42a787af03e61f2402440ef8b4a196c2be88010a82039c2a781f3110a170c02440eba55223ba073c8f50c720fa446940e58dca23ba071c5e30eea228a06dc33b11bd01fe06d807f144d036e3e988e70c7a0e7404f80db0ad6234c06988f081b7239c31e88e311d6487431f40d9873a13ec17984e300b200ca069c5c90af9030e47185bf22560e6447780d3018621442be40c391c6030c89588ef0c76034c32e87a9211e1d042aa865b0fa21f34280850511d22394465845120b24274090811d0a8a1e842f4857d0f0223141f181dd0d05034e06984b9073244ac2df921d09fa075415882da81a744ac47784b90ffa0b6427e871f2265030e2cf85a511de44ac47640c1a2a2159a011c5b90c66008c29c91ab0182034c33c92d30185034e06085b90046180c29c89b281870a8c01b40c18b72008c2fd91ab0c0614e4060863301a6415c0e386792312030c94840d38c8a2eaa011c5b90c66008c29a87f30c0617ec04680e50bf1008e2dc80230bf5030e8548037086e4ca2060c5b90bf6287429c8535004502ee3ae8d968137078404d40b78f26317a059c97f11d9026e1278c372181026628285c3082d024e1e1865310e61364377408f8986143c946407f8a060c8a035d20507460d5426e404b823e27d2006c4f300962934035808f0b8a22fc03f8381001a493452d408f813e43d43d38fe3142e299c2ed9043067629c40478a2a80ff01ac2e08cb1117d01ae575806b14e229e40258a4d0cb6023c00988f309960bac3318a3d0f521d04381807e811f299c31c804b149a23cc83681c71b2501fe4798a6713b600ec59e406b80d6027c0258a4d098e29e433187a9211e1ddc2ac8a3d0afa15045ff8cb703e60e048728533243d01ae0258a4d098e14a453c809d0042198c3d887230eb5012e85f806b14f2) (ReplayFast.packedGroup 6 0x9e0ef8db2803f401c1b18027012a4034025801f031645ba025d067004e0254806801d043e007c07f804b000600cc0c6878d00a2122c53a80ed117602c2076c027012a4b1a058c1170949025683380ff0096000c019818d00a2122c0668209104a088408b84a51f9e3d441168f7c80a3040c8038027056201445da80ff009600cc001818d20ce053480688bd003a02541af836304a6207c7148170812b009c08182b100a22ed443f405182660802013d067200e03fc245802700660254028815d02e5014682a861b00a1025682a861b01fe122c8039067012a014602883d6812b03fc245802701da04940b780b10066025409c848b012a41f41ec83d711862e441bb88bb0296033c25d8c510366045c6f489dd0b2904962e090550c361eb4833861d1e4a424c09e81250005052e4928923104e16842878fd2827b03fc245906702b6037c5c84125806604940ca812e827300cc07f848b20ce424c5618159049a0492076c0ed0207415430e8d190b7203fc245838f1abe1742076c3d901da0dbc1eb40eda00e009c01983d902ba419c1d5801d030100ce0768189006503b601980ed038622f2076c03324164a940938503199e0e34019850320aa2b2c326861d0c42186c07680ff0916401c8338b9107ae0384067902500a207c404a826d02060b42076c0330a0603b485184810ac62f42076c03303122054013805d0d7a08140ef81e103ae00cc28186310402095c0f9906701fe122c44081850096415430d863715960ce413b8273230e165446185dd09160fd4076813909ee3dac6fa82850efd04e624584a5106a11e411385cb0ab503b60e88dc6806703b409c82b1009e02fc2eb8a590eaa00cc905848282730f6402580ff0916415432683d7205a1e72092d00706c6126a076c125090a40dc803887516ee03fc245906715d2012c1b18609205a086c35e818301d904968038363024a012c83390550c9a247a028c6310d7a0142092c8b5012902c6079804b816219dc0928bbb20ce03fc24590070096252415884fb09fe04bc954802706c607248078281117a4b2400e801f0fe2060c070824f000604f409c8e2902c21cc209ec12f0916217c134814b030d04968c3804b809602c433892a901fe122c80390670c6207240928051259104960b990068097401c05884fb09fe04bc33b92a9004e03fc245906721260d8c0e483d9259205743018143071e22ec0258c67127e05f46c940b18162071c82a861b1756160a058c0b103924b22058d00706c60d7c95480ff0916419c3188377006e0144058801f102a403c04a40b1831614ea028c22101c207a2013c0ff0916401c833800302ea009c27e8197110206740e380b1056222d47a68203024a4aa474d850906c601442ee8377027a40a49008c49169504f60c88cd102c224fc75240b1833a401c001906701fe122c013888106be2a6c0e4836302ea065c09e81e7038e4aa410f8171003a02c417a419d82ea009c0ce837d025d06760e38026833706bc781402781fe122c28e8026831f35344c4417782821a545084027804e14140bb82b1206e219c00d900e82ef05d40138783040203fc803800301e6130c24583631b461cba013c0ff200e000c07984c302ea419c01388750e8e05dc1b1860904361d2a013c02701fe401c00180f30986122c83383630c12461c8078da319f629d2013c0ff000603cc26181750916419c0138bc7031d009e0ac815b005e2b0c06e8da30436009a0bac0ff0916419c0cd819d0a0a14040cf81751102063e09780ff000603cc261848b20ce368c3cc818e82eb401c2e182b1230e05d20cfc19b0f7603fa0cec0ff0006066c07984c3091616b46d1851d1a55066e2e184fd227a03fc24590070a7636dc293835f086a00da0cbc125040106467338f0110be0adc6c9418f891614746f88d5d1aee24d40a0804a831b12fc2618a44831710e43ab4189a14633c20c3c2011ca2399c0a092008303087c0b9417d8b4208447ab4177825e013444b417586c60a0209ec363027905ce1b1809480972374025895482e3262419f898a827b04f43a540ffa34a03fc35e8a5682df48545c8415d902a1d3c1ec415585621e34140414d819a033c1658f288207401c3d181c30206007c1dd900d1721040e45d83630c0103fe8d2856f20ce27dc0a68a5b02aa4cc407f85b913262954081857c82ab401c1af814d14b6415483389f70422000c505833f1e863d042ce8a5500462e1c07984c914810536833802593ee009419f8a0a82670ac40278cc081b3130c2d9407ba43a2dc403d80d9097213ec83c8baa81b312e409980d9000613140a3c1c7244501ee03d88ed098a295203dc57d243a2dc40a3863900f5051e1c0838280c301844a389410b4a2a0209ec13d082a051c0b08764827b04f43ed82310456395a0a5c9c111aa12fc4df4147882a39ca0a2c2b7057226f209dc4591a7504de96f906e826b15f404f8bfe806700cc24441339b12028a098c2b90a5904b619f922e824b31ac8c392a912f1048e08f85d8824306b44a7411d8aa228a2089c00d150d04462d083b4821f223444a410d89b20d4a022c045021d042e01090f481ff424c35d85ce81e721948aa80e3187a29c2077c337036d038e2be915501c6042c0798a6b10ca455432d809f01de170c44240f381c645540798ee914e617a407f886481e7)))) (q (q (ReplayFast.packedGroup 6 0xe4059822520d101de17d82110b0101c62c7930b00e1015603b87dd225601544c785492656003498d86770cde01ec04b810b0f621c8c08680c5021e138c07140558a9201dc995800d0fba025c895931b0cee19bc03d810b0f621c8c08680c500aa138c079810f06662a0c4ad410fa4421012086d07d18e2045203bd12b00ed040e3838a0681ef1fdc91c8a3080ef008408580f705ba03cc081800d23c20e042a4858b0afa043448b85c5054640f403b83c904aa16ba086c10b0f521d04520909d14a1040e3d887230f5e1a5c87682a7146103de0818023001a042c3d38fe3021a03dc0a38606821b47340e389608207042c2e08023001a1e9c7f1810314a2290408587a90b821d04658838116e24272081c0f70a36290a07bc5170af902c60588cb081db16fc77b405980b21a4a072c0591171034602c83ec815b016488040a980b24592050c0590d2102260448cd8812b47bc2dc81ef054a0b042fe409388c618cc1c8885c8113119c600406180c20834050810f0b322a02042c0851eee17c47d440858bd617b47b84081888202a202cc0590102021431c8058810b197c04f80588103022404087a9211e1c5a040c0590cb6044c01187a901e61c0c0408085161620aa044c7a90afa423c2da405980b2204c194880c810713a400f4059909620ac02c801f09ce207202cc267003e12e4040808501062b3c39f875f07021c3c2be8ad3106e13e4658883c808f0ef4426403398162ff42f78c1480530d24496401b8032006c37481b910e6024c0a781190a45006e00d803300320164023809d11ed006e00d83390066006402c8047013a00a41ce8b8f0bba0c5c2f9404780b230f4014839d09b2116402392a5212d011e2ee8059006600a41ce801b0ffa006431a847f008e0c5c5c28fb5171e216c0244047811200cc014839d0ffa011c39a408ba37e0a02023c089006600642ee805909b206dc1af8046811300a41ce9097038e01660198a2d0032005a019c4d9003200cc652402989b200a48c383d8808f000c0798113099a22aa014c0190112329400c810d241a19dc3fe82ef0df2016407b827f0d76022426c8b77008e0fbc92783f118b200a4257404781ee1ccc023408980b20bbc26c82c50ee60f6202cd20d0cee1ff41778a850501011e1898a8107fe011c5584029819e1cf200dc4d900321ff4338920d23fe00dc1a691a5092a186c22c86270c460fdc83c8a9f02764bac1e591a10f11006622c8657011202b407f80190ffa136400d838d0052188c1fb83f5006e022c32b879b00b2117c18484b3087206ec3aa8523011b071c18d405980ba195c02c408b80ba195c0bf805982a2403c08b4029803218d404480ff0036195c22c88588037483417786f90ce2016463c8c8909b21164680817e803303fc044865708b218d404580190056021c4ac893d0c5d0066045801b0df20e3422c892f0052049c00c80ad0cae18d401a808d18aa41c418d866f1b0602f2046c019015a022432b92bd00361be400c80ad0112054c32b831b25a24b948ca88bd1a25022e00d86f9071a11644978029024e022c04a8034811700641218278803700a426c845901161204667801a811700a43fe865708b218d433b867101a100a626c87fd01fe022432b84590c6a4a5404682ef08e64a9433b8671073e022c19a86b501d9006626c87fd01fe022432b84590c6a00640818c7900524a5404692a50cee03b2014c4590cae040c00c80ff011231e44ac8c8901ca07ac26c8029061a12cc438834b077e0482014c6350206195c0448459003203fc63c8959191203940f685cf03d602b40e1873d0ffa0124014410389b21ff4044865708b219bc3118671066a0fdc2408ccf23fe006c01b812721e60d2c1a4851924ee1cf408b401989b21ff4044865708b205fc37481510032188c1fb9265020603e439e401989b211640bf81510ffa022432b8635181e299408e801901ca0dcc667867701a1006626c845902fe054c0a886e9003203540958121838e148a08ed29505de19dc1cf83350069045e08183710495034606885f4820702f4846803681ff116432b8b9b073a136457086f901fe21dc93b81af10e103fe1ce86f917361ff404480ff18f215342e085f481ff19c4191401b803604aa076c5531276034600e83a4815b136c32b9054814b205449b408985be022405684d9014902b622c85c3015a30a402c8936814b116466786770a0602945cc86d90be9022604480d109ae13ec4c340d185be022406880e5039d034631386d105be0344076894d0c1235cc102882081db022407f82df05c200d433b8103025640b407683790242148c7ad410381120b7c07240ff81a20b7c1708089006a189c368865706c6205407f867701ca116431a812b0c12121c525890a81ff0b7c313865708b218d44a68d6d0c124c62068c5c101120b8416f83950069022631386d101fe136406a80d108b2148c43882fd05e2022207fc62705c218d464284fb0cf22eac2de8d3505c2189c32b84590c6a0c9c4b940ed82a60bf41788b6e811b0e34177408b8036227c32b846102a206d422f401b803600bc0458dbb025d022e6c3812f072e1ccc8d288f681130014046808b011230640bd8fa081630e841c787cb0c660f0c2a4811d0fc502561e1811c80b7027418e40519802300c33c404b835e016a00fc6bd003d) (q (ReplayFast.packedGroup 6 0x444028033007a14fc0758a68807b014401e8a690066027408587a9211e1ddc01086390022298c53380c71486039c1758a33066215f2028ca690066012e025809c807b29a4019809d007a012e08587a90eee265409a403d94d200cc04e8021002215f404c803c806729845458011229a00cc01eca69013e43d43d78697002215f45199239038e03ca019cc3d14cd009e2dc8c6b22560e641c9857f07d5004689c8a0c800b00f425c8005004e004433a86330c6219cc30b8051206e17fc019848b02fe119c5c289a0806719cc01382b10cea012c31a90370836001400885ff007a18cc3188687123603e401981550026202c0e38d7880a319d40138635206e001400886730bfa00f4319863100a22e1469b8cc31a4633844d085ef0636364c0e3820c80a319d40138635206e0ac400280110ce617f401e86330c2a184431892410b1e06c43438949057a066401982f718be0a0405a404b916a009a01ec005002219cc2fe804b002200f465e8d2d00a2012c01e8d2d000a009c31986150c2218c415e816c807b009c31986150ce60f3c02c8d1b007a080202cc027079e001402e80591a6d01760028027079a043202cc0270022330c69185ef050e31cc6818d230022330c33a867308360a045f5840104ca271a025c005002219cc2fe804b0c6234b43198b85000a004465e8d2d004e1854308858f057a01461198c6e8097012c29b8051000a4724013804b002219cc2fe83cf0c6218d4275848b01f206bc0e980b71a6e30d46618d231a1a340c6708065051603c42108c9706be43f408b8cf480a30f34013404b8096014400280110ce617fc01386330c620f3468691c91709014600280110ce617fc30886750c2e34bc65e84b10a7634a45098d1c809700141d690052392012c6978c2f1a5234b4249857114ad012e1d690050c6218d42758027075a0f3c00291c9002219cc2ff86750c6618c431a80f90096461c81b8b8500ba05544d080b518e5012e002801119ca308c66e8cd519c23334656828b034a03c402c4005804e18cc3398005009e0804556803d83c209f2002c04b004e004433a86330c6219cc00283cf0c060ac4140841b021e1e4c43d8118800b00f402884670916012c00286310c6a35e448d805d8c620232028c04b004e004431986310ce631bc3c982b1050100f601390370ce6004401e8281009618cc31881088097001401380f9002219d431986310ce6055415888bd0636106c405403d8562009a002c0270022001401e83cd1a6233840088cad004e18cc30a86110c622e142c98233057a317a01eccd919c2009c00886330c6218d430b891b091602245d8810702fe34c4030400599c200446568cd5007a009c31986310be200141e78ccd045a002415e8c5f0aae027c5c64005802232b400280270cea14ec07c804b055208b40044027804e00f60088d30804f009c008803d18f603f4661403d804e00f411b822b191d00f60138ba301fa2f02013c0110c6618c40138b8518aa2f046618121002218cc33981df0079009e092811d022a18cc2c48bc11a4634dc031823119c231cc02e8027219a01446818beb19ea039461a4125822a04945e040e58802068c0724125823a04541ea805d024308c4639411d822a00446614117834602b208ac0110cea18cc3398117197204740ef805d004e0804659841b17ae04546b6411d8022045c5d4823518b5017602e8246822f08dc5dc80110cea18cc3398233173e077c12380270402017420d8b951ada2ecc08ac1e70802008408c410d8c66185430886310b1a2e1207ec011045e08b45d440b78c660432028c0110c6619cc0ef82f703ce00f66b68200802333dc31891b10022027c67040118c22186400880dd01be045c1b1836105f206f41838050802318c407e8633016e1e4c01e801105aa00f43188633022902de31880fd0c6602dc01e801105aa04561b18bfb19c1004601e86150c2218c4070829b057e004418d8114816f18cc10080b706c620e208cc6330c622c9a05bc6330c62080405b40518cea18cc31886350ce604bc02841179aaa1b7208ac6110c3218c414e829f060a2a645c78cf8821f18cc31887ce821b18c45c241098f262fd2028c2cd00a103d61a0901c81b7132441840d5823e25f2062c3df0e85030e1088e74818303cc444802121e21564081409592023f54598406f8286057c03780da812704246f7404181822efc02089cb0126030477480c30e55024e04a80c1177e0b0c0498e390c3a311c33440938f46030477480c30bae025456185b901aa41f47ff843b0ce24cc400f80930cca01de03b800881832efc04a85b90182226c4e68cb1247e0e840ff40c18b7203046588549018903065df8095226a3ffa054c01f121102562e080c10ada025402083a1104202a42e080c10ada188c8f780f514ed03065df82c9015215242a581fd0ac21e8c0879108815304342e080c10542159c553804101523ffc5df87ad1b1a4d14122410d8bae17042b38023187a48645538633021a0c4465180bd1ffe2efc8d586f50e0104368a687a3004617042b382a1154e30f41c0810d0c66194482a838f0fda12e45df83f504e20914317844d21e211ac3a0876d1b4614ba087c8bb1ffd043601180f281c730f467f40c58c9a1af41e485928153008c2eb80410a0d025e0788423015100e62e585990a7e) (ReplayFast.packedGroup 6 0x43d43d887230f5200b40218b8916f6004428680471682004c00d8470808f001426380750d19010e008809f21ea1e9c7f1863900720014016865b00862df42968bd3055e03ba021c005013e43d43d38fe3005a410c2e48af1000a2df455f833f221a004201cc02d007200340989198807318e4016801702161e9c7f187af0d2e0b8c002809f1626220c58a852d246e2f4c90882b3034e025c0a48039068d00b60028889038e00b201cc329000a2892016c043008e00b401c810a808f005c046805b002e419401cc7a71fc600e40794043800a21fa016c005111100860368010803348cc0084005909a042c3d48777026a006431681f30c4a187c0238005109a008400880490cb602242be83df06363e8200cc84d02161ea43bb802100ae011c03c8733003201f4678401980ae011c03c8733010e049c443802d0032010c08587b10e461e9c7f187af0d2e008457080f301160ca450f857d00ae011c07b8cbb113a031c8bf408b972e282a043c057008e01e4399810b0f521ddc0108acd00fb0e040e2404980fa027408587a90eee021c2d28047009207cc4174087810e015c023802d0116006c00680c7011a027c57c8afb21ea1e9c7f18afd002214543cb408d80d20ce2045c4530042011c39981f302161ea43bb8bff15ae0044229810b0f521c0c02b802d0032011c51888cd12b5021e1ab807c80af015c426407d808e040a02bc047010e015c081810b0f521ddc010807c80af021c08587a90eee008402b807d870a30e4302807c80af011c02480470042042c3d4877700ae07cc2374089808e012202bc08700ae042c3d38fe30f52423c02380430c720224045832915fe2f4c18f8c5c81170ca457e4089870a01f2021c57d02161ea43bb8021008e010a043c087008e28ba043c08700ae042c3d78697004243c452681c7054e2912043c04702161ea43bb873303e604d202bc05700f307cc08587a90eee04d202bc02d008e1ccc03c85bd0cb6021c02b831b017a0ac43c790390501021e02380790aaa030203ccc3d005901d62638104808f213408587af004200b42e1857d008e151c426857d005a00842e188850019011e426810b0f521ddc09a81f3211e15f40168541004232dc1c0853319fd00b603c80470022218404e802102161ea43bb8bff00ea1e9c7f187030aaa262c1969029010e03cc821910d21ba0c840168c612561021e0e3886080eb218404e810b0f4e3f8c3d4908f05c60d5c023807500f2150431c85c9252e31745e992bb034e0a3c30784ed002101e6023899c80eb011c430809d02161ea43bb8021132e2ffc4f5406980d219bc03a8281056201a4337807504f6469c10a40758cde01a48798075126e00748b5407585620d0a034d187017a0d5c1af83dd006e0d8c1ed86bf00d2095c342828921be01d45f192650d56107421b86cd014217bc35c40758ce2004c0578f79116d01c608f8ca9097e467a035c4e1003d017e2868010806728dc43f810b0f4e3f8c3d7869705c6027c02f886f0b9218e491b9261125219fc2898359051200ca02fc32d12ca017c157852c80bf02bc2e1808b05021d4484c82ec8097170c27e804a80bb05144f54005800a252a02cc005115d015e00285de80a7001403c4051800a243a01ec0050e0100ae0028374805335fc4ab40138c921ff4008802b007a0144014801280a300ac47b40138056004c02c88f6807b00f42e1837c807b2a84280934b00a6138c44b802b996a01ac28083970056121c22e801310ce02bc028402b807a00143fe80570056004c1cb8501225616fc26e80e90cb241ac18b878d03c602f4317847705b500f63fe80130192147418b805d0b860804787803d0f2501761cb85010326106a02bc39700ba140402b84190b4604a409380350026029402840578b8616fc02b405d802602bc02e85bf00a1017600987fd0a3a253402e8b5b109a01ac113405d85621ada02cc84d212d015e009805191b600f6426887e805303cc02b8d448027004c2e18931072e1404414826e8027004c33089d9000a140400985bb072e07d2009c005011a022402f837d072e14043fe801306aa44ac2df80ed107e0b6c02e926901c2037c0288029189a07d45619269242a11dc5658005061a206c3558791069e284c34240298b7e0d541cb850111fe3e3c26e888a802702241cb86db011a022403a805f06fa0e5c28087fd08221b543378071007a004c1e0843e8027117404380130b06029c05580290c1606fc0de8156807b001432a8397010e140480b8a65007a01642c14071872e0234044807506fa00443fe8b8507b20f5425c88b1040201c40858b5b0f263c5a046c95d13b202241cb86db0825022604483970562104c934903712b9022615880cf201a2a0c2c140758de22182038c7b10e4601865db80f280bf017c030804d056240343308a8880c3017c1cb83d52066276436a405f800a0e5c28087fd090e257430f86250c5218b493f8b210daa0ac41ea88bb0782162487580711fe9017631687cb00a6405a02cc05f0fea2caa028c07502ae1174243404b800a19e201ec00523b6081a01cc2c70b7a15dc008c0110f46004401c84e9200e00e400884e9003e4abc188403980722944079800313f235345064039a2ba28847748011941a00441948a2080670d1c0a48096802329a4019803d0072299c53480330096))) (q (ReplayFast.packedGroup 6 0x257c18789550282020c079850f1da5008e00085a7061e007c002812f010612e408f802300e60ac44a483cd03360ccc0b4813f1d1a3a442fb8ab2806700040018005004e290404180f30053023c2be402780d60002011c0010a520014097830f0b4e3584010800300d60d8c3048881080601ba010c36314f9006e0008005003e0044274806b0a3a006c09780210d6e0f84224898300510086000801b0c3619a400f84e905621b9c816868a8037006c3c7900e80370004774806b0c3619a444083c70a420004035801f09d2147435b81a500ca0d7c1b183dd006e1a1414483db21be1afc2168493015a43f41d983b706ce15c497a84370d71001600280008033328c00040158a2a005200bcdcb1e0a08c47b640158a1a24aa009c0a90001003635e8000801714747d240018002008a002c4e7003d00060008015022500060098017002217a40058001003200342be800517f60b3a009c0110042009c034804b01e6004c00680db0005006600b85e9001600042be80050a82006c00c869d002100b66038010801700b400885c10226002c0798021004e01a40284015987a009a005c57d241e005c005914d0065002e000920f002e17a400a832d00162fec04c4033801615f4019800d0246000a019d20f0026005a016c027187a008a000c00114f5009e0008a2c8047000446d4021800223da00cc00114b9005e0008a3e802b000450c400d8002293a005c00112d9001606981128003003400280010016015408587a71fc603cc008899f208500060028001002e005400c933500fd0066008800b001a042c07987a71fc622fc82140178022002c08587b10e46000400680050b0603fc03d80608017000400a800d0026002c00b8c3d0041005e00280010026028c00590930cb60c5c03b400b813e00140008013014600cc3ee865b002a2b0c18b81590c1a461c2788c3308e90006006800b148a001401380190b82027c000807b0cc61ea43a0802d224e11aa000c027000a00040b580188017001400680150002009c00c8023013e43d43d38fe3002e027c002800d002a0004013801921ea1ea438187410046170461e816b225632c403d8381002212941f9800a8047008c0b5807a804730f404f86390cbe1ec439187a90e8205ac8958023148a2d3458e8b350809008e0118010803300642be40338f82077c3c240198032009c0068005013e43d49a787af0d2e00cc5079239225626c2019c09f0b924d3c0008c831311006600c84f3000a0034507809f004e15242dc8d41247e25a404d913721ea1e9c7f180110a1a410c2e2924d1131006600280270a920004006809f065613cc6a080331352269c00c89a4806716e48be8c82804f0004002809f006600d401c802721ea1e9c1cd8fe314fe4d3c2e489b5025a26aa01cc035006600148a6855c806b00cc0008015000a00d461e914d217e076c7df4035813e009c87a87af0f4e1c3482e80350072076c021820f135d00e64f589ad0dee26da01ac09f006a0cac9358af6806b43d43d7870d03b60c543444027804e1e2c6a040338002003400a8005013e028c0f99093004230f47a5803321ea1e9c7f180350072011c2e990430021011e04f832b152a08440804039813e00e44d6869b136d00e687a87af0e1a010c01c897680870c544d14039a1ea1ea4847801107be461201ac035139e27a400c89c4806b0cac1cd8add00322b52019ca0f00660cac4f140338656274a010c09f0cb643d43d78697004203ca016c4510021005e02f921080030014006801506ae0b8c08587af0d2e1e9c7f18017005a196c04f80f3022615f48578569098e18e428881db242248dc4e492390a5a1574289844305660004895895a805b003400b810b0f5e1a5c00a8005005a03cc32d809f022615f49a781db2472266c8958a92805b196c08587af013e17048a6806901e600b402a81130066206405840338d2e267c416402d81e6042c3d78697013e196c010c1130afa48e40ed8a38802f00540028c3d001a03cc2be802106561fec4c88583002e0044919898e804303cc1ab809f0042004450484c702161e9c7f187a90e061d041719059221a410c9508c60804303cc61e83330042264200bcc6b1bf60e4c561854d074e00d200ac015001a001400b8861229a040c079857d005a0064878402da43201fa00bc01501c6218200ac00d000a218444e8cff229a005c08587af0d2e027c079857d2472040a006c015001a160a011c5c102d632c403d9252801b001400a8023001a3efc0028023002a170433380a3005a07ec29685c9055e125c8c382a50d7225ec857402d813e43d43d48011211e18e485f8fbf0a5a17241578497144e08f48818ff312b5005600280330146461c00280150cb6071c18d84ff017a2eaa00ac005004600b400a922b0b8a071c00b8039249a015201cd34f24560cbc58b4015806600b400280a303e6005401181c70c72005c4de805d047202cc10589e90f0a015200ac02d000a04c40ed81c7002e26ec02a801502f100ce0168033269e15f2019c02d000a45340e3899d02622632016c00500460032005c8cf012900160168005212d000687a87af0dda001419683470e12473c37180d100ce018c000800b03f208ea016c57d005a00e402181c7013e43d43d78697000a196c08980f3247200ca021c039038e001443f8005013e) (q (ReplayFast.packedGroup 6 0x36006802500b20004079805f0b7a0ca450580058972143c297876b1fc62e92000c05f000a00040014005807a004c00f800f00ae00ac00180f3009216f49338aa30e8217148fc91d9008d000e0018025003e003c002801b01e6004400b802f007d005e0028011003603cc002833b0052285a008c0490676282a002c005003e005c00880f3149a13245ef802514b5005e00f801d002203cc00b800f023e13245ef802512bd005e0088017004e03cc0118bdf0031008e15a835b0e221c8c01140178022009c01280f3002e00b4031835c802f036402482b9002d00b600f844114622f945174027801201440134011802200542c0401180b6004400a89f68023007c008801513e900462be8643002219fc02c9118802312fc0088015140600b44f940118f7e0184381874100760042010c86d00210076005802101e60074009802b0062418401a4031803e129a00ec00b003a014c00f800f004203cc0158049005f034c55140278972014a00ec01f0016293401080f30bb2004200dc015001100660128048802f2ae4298400b80a20022002c00505c6006a004c01b000b009c02a802b00ae0064004883500120154002802b13a2324400c805d1f15002602a800500560564017801902b6037411180df0062060c2f380ba800b00640208055005603cc00280490072000c6a68036800b0154025800900160014524400b80aa012c4fa400980aa00ac0058a5713ee0016002800880170104002800b01e60154015800311821db43a08c7d023600cc690400b808203cc02a802b000a143c0248a5713ee0026108833d002e0022002c041000a018c005801d043e013c7de400b800a01540058041201a00ac1e680cd0196033c11085250bca02ec52b8a7f097a02142f78f74800b0014026903900d1001602180670bd2015400582b1079e0614020806b01ea03ec004802b079a00142fd806504ae147406b8d9f04523c240228e26800b19dc002406b80ce01a400e821f1f7901a636f900c80cf0004158804f017e327a00bc7c52136424c00b40438086010602b8054800301040004005800a2782032c00510d5018e0028a9680c3001467f405f800a218202ec00510f9016e26f800080b34aa4000405789d2000202ad0070001014e82a800080a31944000404b89ce0002024c005143d011e0028a1a808700140e7403f800a28aa01ec005144900e600289f0806f00145024035800a1eaa019c0050dc100ae2708000804b1e8c0004021a326000200ad2af0001002e00087a3200e13a40088021002a002a010c001004a37445ea8020804b0094013cbd500010096000800501f240dc14a9187201a39fc75e8f0b003a05847d184e921de3e9c10d8229001100860028cd700e600840e790ef004e0094002800120ae00f48f181ab032a2db2013c005004243bc54b80259ee201cc8f4823108063c2a010c00109d2000464e8fa30cd6008473f8ae91d7a058c81b8dd0804305940b08dd1052a3af200fc001000a139c09b401b800a0c42007c00521e1001e320864314ad001600080070036001465180211472194405c89f2800b000400d80070006020c0798005145e003c287844f003e12e4187803713e5008e5db8010804319a4000401b8002003c001808301e6006c01080411dd205dc4fe4021800215f4007808301e6007c25c8081000215f40078003003e12e47748a0323fa004200dc001001e000c04180f3000a006c77489f51a9a282200dc001001e007c25c91730e821db404190ed01e5003e000808301e600140038027003e12e45208a31001e010452a83850afa0314008400f8002009c0038a31010603cc52d8ee913ee15f40078a570a86171c088400f804e003c1c080051482001c518838514aa00cc658400f804e296c0008027003e000c04180f3000e28c4220802319461934774801b000a00941e783c9001e00ac01a809100b2295401f81590b4e024c01040358002009c0118ee9179200ce2e08034804b0004013808301e6001c518844100463eec2d38a551962490c2e08f4b0afa264c7b182411415008e000802714ae3ba40124007800e008c01984f30002001c01180430072020c4c580f300063ba40c74043800e1e0c011887f000200e400180070f06008c013832b04023ba40fb85a7110227bc0a08ea28073001c0118027006b282c19589928067000400d8bc2804701a402940078002009c0028007000604bc011803300823ba46fd8c6b0a7a424c2be80351482257c52d8a5713ee047c2d080c2806b000c0138005006a292452689f50b42050410888811d5d00d6000808301e600d44b589670b8e2a8a01ac0010006020c079801f097232a4038874513fe280c38686470b42171c01c857880670004001808301e6009c0028a55148e03544b240238002000c0038027000a44ac7748a55148e259403889fc800f00040118005010643645d391d901e6000c09785c5238a009c0038aa312bd001e2aa8201004e047c06a800706c63972011c001004e001404180f30006008c52d8a4d01aa25aa011c003000a04bc01980230b4e2aac01a4039823e32a43a48bed0dae124c0b340358002328c04180f3004e257c1dc896680470004187801f010603cc00180270972169c011895f12aa113c01a8509006f4134396876f0a5d00d6000830f004e22040008003004e) (ReplayFast.packedGroup 1 0x6002400f8005004a0034000801501e6240c197899b132626645514005803603cc2de8025001a002c02984b9000e001452b89990041)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39124 : (runProg 6 (evenMask 217) (s39124,get4 s39124 0) p39124).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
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
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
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
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h63 h64 h76 h80 h84 h90 h93 h100 h104 h109 h116 h117 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s39124 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4240 u117 117),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5323 u26 26) u90 90) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1937,(R Z6130 u28 28),Z1937,Z1937⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6888,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4434,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1128 u94 94),(R (R Z5410 u26 26) u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2183,(R Z6412 u28 28),Z2183,Z2183⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7133 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4818 u76 76) u93 93) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1384,Z5608,Z1384,Z1384⟩,⟨(R u126 Z2391 126),Z6620,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3575,Z7518,Z3575,Z3575⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z5014,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1712,Z5844,Z1712,Z1712⟩,⟨Z2652,Z6770,Z2652,Z2652⟩,⟨Z3786,Z7729,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4277 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z968 u84 84),(R (R (R Z5344 u26 26) u90 90) u109 109),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1984 7),Z6192,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),(R Z6907 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z284,(R Z4590 u109 109),Z284,Z284⟩,⟨(R u71 Z1167 71),(R Z5435 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2224,Z6472,Z2224,Z2224⟩,⟨Z3352,Z7204,Z3352,Z3352⟩⟩,⟨⟨Z458,(R Z4862 u76 76),Z458,Z458⟩,⟨(R u30 Z1450 30),(R Z5717 u109 109),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6680 u104 104),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3644,Z7577,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5206 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1754 100),Z5976,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u20 Z2673 20),Z6806,(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z3835,(R (R Z7757 u28 28) u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4299 u26 26) u90 90) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1032,(R (R Z5373 u26 26) u90 90),Z1032,Z1032⟩,⟨Z2044,Z6252,Z2044,Z2044⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6995 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z309 7),Z4702,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1212,(R Z5499 u117 117),Z1212,Z1212⟩,⟨Z2248,Z6524,Z2248,Z2248⟩,⟨Z3412,(R Z7254 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z503,(R Z4889 u76 76),Z503,Z503⟩,⟨(R u63 Z1568 63),(R Z5775 u117 117),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u57 Z2512 57),Z6717,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3708,Z7601,Z3708,Z3708⟩⟩,⟨⟨(R u80 Z794 80),Z5259,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u100 Z1797 100),(R Z6022 u116 116),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u126 Z2816 126),Z6832,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3883,Z7831,Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z88,(R Z4356 u117 117),Z88,Z88⟩,⟨(R u30 Z1084 30),(R (R (R Z5391 u26 26) u90 90) u109 109),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u121 Z2125 121),(R Z6364 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7088,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),(R (R Z5555 u93 93) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u100 Z2276 100),(R (R Z6562 u28 28) u116 116),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3447,Z7367,Z3447,Z3447⟩⟩,⟨⟨Z550,(R (R (R Z4944 u26 26) u90 90) u109 109),Z550,Z550⟩,⟨(R u80 Z1640 80),(R Z5798 u117 117),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2596,(R Z6746 u116 116),Z2596,Z2596⟩,⟨Z3739,(R (R Z7650 u28 28) u116 116),Z3739,Z3739⟩⟩,⟨⟨(R u65 Z843 65),Z5292,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1885,Z6072,Z1885,Z1885⟩,⟨(R Z2874 u117 117),Z6855,(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4256 u26 26) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5330 u26 26) u90 90) u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1959,Z6148,Z1959,Z1959⟩,⟨(R u57 Z2945 57),Z6892,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4452,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5420 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2188,(R Z6432 u104 104),Z2188,Z2188⟩,⟨Z3320,Z7146,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z418 65),(R Z4829 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,Z5620,Z1391,Z1391⟩,⟨Z2401,(R Z6636 u104 104),Z2401,Z2401⟩,⟨Z3609,(R Z7524 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u30 Z669 30),(R (R Z5193 u26 26) u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R Z1735 u36 36),(R Z5857 u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2658,Z6776,Z2658,Z2658⟩,⟨Z3803,(R Z7737 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4282 u26 26) u90 90) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z974 20),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u7 Z1992 7),Z6208,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),Z6955,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z290,Z4612,Z290,Z290⟩,⟨(R u71 Z1174 71),(R Z5439 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2230,(R Z6488 u116 116),Z2230,Z2230⟩,⟨Z3372,(R Z7217 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z484,(R (R Z4868 u76 76) u109 109),Z484,Z484⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5753 u109 109),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2454,Z6690,Z2454,Z2454⟩,⟨Z3651,Z7585,Z3651,Z3651⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5215,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1758,Z5986,Z1758,Z1758⟩,⟨(R u20 Z2681 20),Z6811,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3859,(R (R Z7762 u28 28) u104 104),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4306 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1046,(R (R Z5377 u26 26) u90 90),Z1046,Z1046⟩,⟨Z2054,Z6264,Z2054,Z2054⟩,⟨(R u57 Z3033 57),Z7039,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4724,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1224,(R (R Z5513 u93 93) u109 109),Z1224,Z1224⟩,⟨Z2255,(R Z6534 u28 28),Z2255,Z2255⟩,⟨Z3422,Z7261,Z3422,Z3422⟩⟩,⟨⟨Z518,(R Z4901 u76 76),Z518,Z518⟩,⟨Z1584,Z5780,Z1584,Z1584⟩,⟨(R u121 Z2535 121),Z6722,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3715,Z7617,Z3715,Z3715⟩⟩,⟨⟨(R u80 Z804 80),Z5266,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u100 Z1846 100),Z6032,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u63 Z2827 63),(R Z6837 u116 116),(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3967,(R Z7843 u104 104),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4380 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,(R (R (R Z5395 u26 26) u90 90) u109 109),Z1103,Z1103⟩,⟨Z2151,Z6380,Z2151,Z2151⟩,⟨(R (R Z3119 u116 116) u128 128),Z7092,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z4791 u26 26) u76 76) u90 90) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1359,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1359,Z1359⟩,⟨(R u100 Z2285 100),Z6572,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3503,Z7492,Z3503,Z3503⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R (R Z4948 u26 26) u90 90) u117 117),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u1 Z1663 1),Z5814,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2610 u116 116),Z6752,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3756,(R Z7683 u116 116),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z851 65),(R Z5303 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1895,Z6092,Z1895,Z1895⟩,⟨Z2878,Z6870,Z2878,Z2878⟩,(R Z4038 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4261 u26 26) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z926 20),(R (R (R Z5334 u26 26) u90 90) u93 93),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1971 u104 104),(R Z6162 u116 116),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2949 121),(R Z6896 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z259,Z4536,Z259,Z259⟩,⟨(R u7 Z1145 7),(R Z5425 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2198,(R Z6444 u116 116),Z2198,Z2198⟩,⟨Z3326,(R (R Z7165 u104 104) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z427 65),(R Z4852 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5638,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u63 Z2409 63),Z6652,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3618,(R (R Z7529 u28 28) u116 116),Z3618,Z3618⟩⟩,⟨⟨Z683,(R (R Z5198 u26 26) u90 90),Z683,Z683⟩,⟨Z1743,Z5866,Z1743,Z1743⟩,⟨(R Z2662 u116 116),(R Z6796 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3809,(R Z7742 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4287 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z982 20),(R (R Z5364 u26 26) u90 90),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1997 7),Z6220,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6964,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z294,(R Z4640 u109 109),Z294,Z294⟩,⟨(R u20 Z1183 20),Z5462,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2238,Z6500,Z2238,Z2238⟩,⟨Z3378,Z7227,Z3378,Z3378⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4873 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5758,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6700,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3668,(R Z7589 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u71 Z742 71),(R Z5224 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1782,Z5996,Z1782,Z1782⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6816 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3863,(R (R Z7766 u28 28) u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4316 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5382 u26 26) u90 90) u109 109),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u57 Z2089 57),Z6284,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3048 121),Z7049,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4743 u76 76) u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1231 u84 84),(R Z5519 u93 93),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2266 u36 36),(R Z6544 u28 28),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3428,(R Z7288 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z535,Z4927,Z535,Z535⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5789 u109 109),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u121 Z2548 121),Z6734,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3722,Z7627,Z3722,Z3722⟩⟩,⟨⟨(R u80 Z808 80),Z5275,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z6048,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R u63 Z2834 63),(R (R Z6843 u28 28) u104 104),(R u63 Z2834 63),(R u63 Z2834 63)⟩,⟨(R (R (R Z3987 u26 26) u76 76) u90 90),(R Z7851 u116 116),(R (R (R Z3987 u26 26) u76 76) u90 90),(R (R (R Z3987 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4400 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,(R (R Z5400 u26 26) u90 90),Z1114,Z1114⟩,⟨(R (R Z2162 u46 46) u58 58),Z6392,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3198 126),Z7103,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1370,(R Z5574 u93 93),Z1370,Z1370⟩,⟨(R (R Z2316 u46 46) u61 61),Z6588,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3519,Z7500,Z3519,Z3519⟩⟩,⟨⟨Z609,Z4953,Z609,Z609⟩,⟨(R u65 Z1692 65),(R Z5821 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2619,Z6756,Z2619,Z2619⟩,⟨Z3762,(R (R Z7692 u28 28) u104 104),Z3762,Z3762⟩⟩,⟨⟨Z859,(R (R Z5314 u26 26) u90 90),Z859,Z859⟩,⟨(R Z1920 u117 117),Z6104,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2897,Z6878,Z2897,Z2897⟩,(R (R Z4060 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4272 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z961,(R (R (R Z5338 u26 26) u90 90) u93 93),Z961,Z961⟩,⟨Z1975,Z6172,Z1975,Z1975⟩,⟨(R u121 Z2953 121),Z6900,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z268,Z4568,Z268,Z268⟩,⟨(R u71 Z1158 71),(R Z5429 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2212,(R Z6456 u28 28),Z2212,Z2212⟩,⟨Z3337,Z7179,Z3337,Z3337⟩⟩,⟨⟨Z436,(R Z4857 u76 76),Z436,Z436⟩,⟨(R (R Z1445 u76 76) u84 84),Z5644,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2432,(R Z6668 u116 116),Z2432,Z2432⟩,⟨Z3635,(R Z7566 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5202 u26 26) u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1750 100),Z5960,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2667,Z6802,Z2667,Z2667⟩,⟨Z3828,(R (R Z7752 u28 28) u116 116),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4292 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z5368 u26 26) u90 90),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u71 Z2021 71),Z6232,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6988,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z298,Z4668,Z298,Z298⟩,⟨(R u20 Z1200 20),(R Z5483 u109 109),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2242,(R Z6514 u104 104),Z2242,Z2242⟩,⟨Z3385,(R Z7250 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z496,(R Z4884 u76 76),Z496,Z496⟩,⟨Z1554,Z5769,Z1554,Z1554⟩,⟨(R u80 Z2493 80),(R Z6712 u116 116),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3690,(R Z7593 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u71 Z749 71),(R Z5232 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1791,(R Z6010 u104 104),Z1791,Z1791⟩,⟨(R u126 Z2809 126),Z6822,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3875,(R Z7792 u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4338 u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,(R (R (R Z5386 u26 26) u90 90) u117 117),Z1077,Z1077⟩,⟨(R u121 Z2112 121),Z6356,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3069 u127 127),Z7083,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4777 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1248 57),(R Z5542 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 Z2270 100),(R Z6554 u28 28),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3441,Z7309,Z3441,Z3441⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4939 u26 26) u90 90),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u30 Z1608 30),(R Z5793 u109 109),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6739,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3733,Z7637,Z3733,Z3733⟩⟩,⟨⟨(R u1 Z817 1),Z5283,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z6060,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨Z2857,(R Z6847 u28 28),Z2857,Z2857⟩,(R Z4014 u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4408 u93 93) u117 117),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1123 u94 94),(R (R Z5405 u26 26) u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2171,Z6404,Z2171,Z2171⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z7118 u28 28),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4800 u76 76),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1376,Z5599,Z1376,Z1376⟩,⟨(R Z2321 u61 61),Z6598,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3534,(R Z7512 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z623,Z4960,Z623,Z623⟩,⟨(R u65 Z1700 65),(R (R Z5832 u109 109) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2634,Z6761,Z2634,Z2634⟩,⟨Z3778,Z7719,Z3778,Z3778⟩⟩,⟨⟨(R Z889 u26 26),(R (R (R Z5319 u26 26) u90 90) u109 109),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1924,Z6120,Z1924,Z1924⟩,⟨Z2908,(R Z6883 u116 116),Z2908,Z2908⟩,(R (R Z4191 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4244,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z913 u84 84),(R (R Z5324 u26 26) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6132 u28 28),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z6889,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4445,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R (R (R Z5412 u26 26) u90 90) u117 117),Z1129,Z1129⟩,⟨Z2185,Z6416,Z2185,Z2185⟩,⟨Z3317,(R Z7134 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4819 u76 76) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1388,Z5610,Z1388,Z1388⟩,⟨(R u126 Z2393 126),(R Z6622 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3579,(R Z7520 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z5022,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1718,Z5850,Z1718,Z1718⟩,⟨Z2655,Z6772,Z2655,Z2655⟩,⟨Z3787,(R Z7734 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4278 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,(R (R Z5345 u26 26) u90 90),Z969,Z969⟩,⟨(R u7 Z1986 7),(R Z6194 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2958 121),Z6918,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z285,Z4602,Z285,Z285⟩,⟨(R u71 Z1169 71),Z5436,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2225,(R Z6476 u104 104),Z2225,Z2225⟩,⟨Z3353,(R Z7213 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R Z461 u26 26),(R Z4863 u76 76),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u30 Z1455 30),(R Z5739 u117 117),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z6682 u104 104) u116 116),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3645,(R Z7578 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z722 7),(R Z5208 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1755,Z5978,Z1755,Z1755⟩,⟨(R u20 Z2675 20),Z6807,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3837,(R (R Z7759 u28 28) u104 104),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4300 u26 26) u90 90) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1038,(R (R (R Z5374 u26 26) u90 90) u109 109),Z1038,Z1038⟩,⟨Z2050,(R Z6254 u28 28),Z2050,Z2050⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z6996 u28 28) u104 104),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z315 7),Z4704,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1217,Z5500,Z1217,Z1217⟩,⟨Z2249,(R Z6526 u116 116),Z2249,Z2249⟩,⟨Z3413,(R (R Z7255 u28 28) u116 116),Z3413,Z3413⟩⟩,⟨⟨Z514,(R Z4891 u76 76),Z514,Z514⟩,⟨(R u63 Z1569 63),Z5776,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u57 Z2518 57),Z6718,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3710,(R Z7603 u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u80 Z798 80),(R Z5260 u109 109),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u100 Z1799 100),(R Z6024 u116 116),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u126 Z2818 126),(R Z6834 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3884,Z7837,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4360,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u30 Z1087 30),(R (R (R Z5392 u26 26) u90 90) u109 109),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R Z2131 u109 109),Z6368,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7089,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4788 u26 26) u76 76) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1341,(R (R Z5559 u93 93) u109 109),Z1341,Z1341⟩,⟨(R u100 Z2279 100),(R (R Z6564 u28 28) u116 116),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3491,Z7489,Z3491,Z3491⟩⟩,⟨⟨Z555,(R (R Z4945 u26 26) u90 90),Z555,Z555⟩,⟨(R u80 Z1649 80),Z5799,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2605,Z6748,Z2605,Z2605⟩,⟨Z3752,(R Z7662 u104 104),Z3752,Z3752⟩⟩,⟨⟨(R u65 Z845 65),Z5293,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1888,Z6076,Z1888,Z1888⟩,⟨(R (R Z2875 u117 117) u127 127),Z6863,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R Z4032 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4258 u26 26) u90 90) u93 93),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z917,(R (R (R Z5331 u26 26) u90 90) u93 93),Z917,Z917⟩,⟨Z1960,(R Z6150 u104 104),Z1960,Z1960⟩,⟨(R u57 Z2946 57),Z6893,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4462,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5422 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2189,Z6436,Z2189,Z2189⟩,⟨Z3321,(R Z7147 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4834 u76 76) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1392,(R Z5621 u117 117),Z1392,Z1392⟩,⟨Z2402,Z6644,Z2402,Z2402⟩,⟨Z3610,(R (R Z7526 u28 28) u104 104),Z3610,Z3610⟩⟩,⟨⟨(R u80 Z679 80),(R (R (R Z5194 u26 26) u90 90) u93 93),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1738 u36 36),(R Z5858 u117 117),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2659,Z6793,Z2659,Z2659⟩,⟨Z3805,(R Z7738 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4283 u26 26) u90 90) u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z976 20),(R (R Z5349 u26 26) u90 90),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1993 7),Z6212,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),(R Z6957 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z291,Z4614,Z291,Z291⟩,⟨(R u71 Z1175 71),Z5441,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2233,Z6492,Z2233,Z2233⟩,⟨Z3373,Z7223,Z3373,Z3373⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4869 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5754,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2459,Z6692,Z2459,Z2459⟩,⟨Z3661,(R Z7586 u116 116),Z3661,Z3661⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5217,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1763,Z5988,Z1763,Z1763⟩,⟨(R u20 Z2684 20),Z6812,(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨Z3860,(R Z7763 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4307 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1047,(R (R (R Z5378 u26 26) u90 90) u117 117),Z1047,Z1047⟩,⟨(R Z2055 u36 36),Z6268,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z3034 57),Z7040,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4735 u26 26) u76 76) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1228,(R Z5515 u93 93),Z1228,Z1228⟩,⟨Z2258,(R Z6536 u28 28),Z2258,Z2258⟩,⟨Z3424,Z7262,Z3424,Z3424⟩⟩,⟨⟨Z519,(R (R Z4921 u26 26) u90 90),Z519,Z519⟩,⟨Z1585,Z5781,Z1585,Z1585⟩,⟨(R u121 Z2541 121),Z6725,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3716,Z7619,Z3716,Z3716⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),Z5268,(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R u100 Z1848 100),Z6036,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2830 63),(R Z6839 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨(R Z3974 u76 76),(R (R Z7844 u104 104) u116 116),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4390 u93 93) u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,(R (R Z5397 u26 26) u90 90),Z1105,Z1105⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6382 u104 104),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z3120 u128 128),(R Z7093 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1363 u28 28),(R (R Z5563 u93 93) u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2291 u76 76),Z6576,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3505,Z7494,Z3505,Z3505⟩⟩,⟨⟨Z599,(R (R Z4949 u26 26) u90 90),Z599,Z599⟩,⟨(R u1 Z1666 1),(R Z5817 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2611,Z6753,Z2611,Z2611⟩,⟨Z3758,(R Z7685 u116 116),Z3758,Z3758⟩⟩,⟨⟨(R u65 Z853 65),(R Z5307 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1897,(R Z6094 u116 116),Z1897,Z1897⟩,⟨Z2884,Z6871,Z2884,Z2884⟩,(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4263 u26 26) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z943,(R (R (R Z5335 u26 26) u90 90) u93 93),Z943,Z943⟩,⟨(R Z1972 u104 104),(R Z6164 u116 116),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2950 121),Z6897,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z262,Z4548,Z262,Z262⟩,⟨(R u7 Z1146 7),(R Z5426 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2207,Z6448,Z2207,Z2207⟩,⟨Z3328,Z7167,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z428 65),(R Z4853 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5639 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u63 Z2411 63),(R Z6656 u104 104),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3620,Z7535,Z3620,Z3620⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z5199 u26 26) u90 90),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1744,(R Z5869 u117 117),Z1744,Z1744⟩,⟨(R Z2663 u116 116),Z6797,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3823,(R (R Z7743 u28 28) u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4288 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z983 20),(R (R (R Z5365 u26 26) u90 90) u109 109),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u71 Z2016 71),Z6224,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6969 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z295,(R Z4644 u109 109),Z295,Z295⟩,⟨(R u20 Z1189 20),(R Z5473 u109 109),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2239,Z6502,Z2239,Z2239⟩,⟨Z3380,Z7244,Z3380,Z3380⟩⟩,⟨⟨(R Z491 u90 90),(R Z4874 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5759,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2481,(R Z6704 u116 116),Z2481,Z2481⟩,⟨Z3675,(R Z7590 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5227 u93 93) u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1787 u36 36),Z5998,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6817,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3864,(R Z7767 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4318,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5383 u26 26) u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2091 57),(R Z6288 u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3058 121),(R Z7051 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4768 u26 26) u76 76) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1232,(R (R Z5534 u93 93) u109 109),Z1232,Z1232⟩,⟨(R Z2267 u36 36),(R Z6548 u28 28),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3430,(R Z7290 u116 116),Z3430,Z3430⟩⟩,⟨⟨Z538,Z4931,Z538,Z538⟩,⟨(R Z1604 u127 127),(R Z5790 u109 109),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2556 u117 117),Z6735,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3725,(R Z7628 u116 116),Z3725,Z3725⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),Z5278,(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R (R u100 Z1866 100) u104 104),Z6052,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u63 Z2836 63),(R Z6844 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R (R (R Z3988 u26 26) u76 76) u90 90),(R Z7852 u116 116),(R (R (R Z3988 u26 26) u76 76) u90 90),(R (R (R Z3988 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨Z141,(R Z4402 u93 93),Z141,Z141⟩,⟨Z1115,(R (R Z5401 u26 26) u90 90),Z1115,Z1115⟩,⟨Z2163,(R Z6394 u116 116),Z2163,Z2163⟩,⟨(R u126 Z3204 126),Z7104,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4796 u26 26) u76 76) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1372,(R (R Z5577 u93 93) u117 117),Z1372,Z1372⟩,⟨(R (R Z2318 u46 46) u61 61),Z6592,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3521,Z7501,Z3521,Z3521⟩⟩,⟨⟨Z615,Z4956,Z615,Z615⟩,⟨(R u65 Z1694 65),(R Z5826 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2620,Z6758,Z2620,Z2620⟩,⟨Z3763,(R Z7693 u28 28),Z3763,Z3763⟩⟩,⟨⟨Z864,(R (R Z5316 u26 26) u90 90),Z864,Z864⟩,⟨(R (R Z1921 u109 109) u117 117),Z6108,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6879 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4274 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z964 u84 84),(R (R Z5341 u26 26) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1976 u104 104),Z6180,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2954 121),Z6903,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z269,Z4570,Z269,Z269⟩,⟨(R u71 Z1161 71),Z5432,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2219,Z6460,Z2219,Z2219⟩,⟨Z3339,Z7185,Z3339,Z3339⟩⟩,⟨⟨Z440,(R Z4859 u76 76),Z440,Z440⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5647 u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2434,Z6672,Z2434,Z2434⟩,⟨Z3637,(R Z7568 u28 28),Z3637,Z3637⟩⟩,⟨⟨Z705,(R (R Z5203 u26 26) u90 90),Z705,Z705⟩,⟨(R u100 Z1751 100),Z5964,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2668,Z6803,Z2668,Z2668⟩,⟨Z3829,(R Z7753 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4294 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R (R Z5369 u26 26) u90 90) u117 117),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u71 Z2022 71),Z6240,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3020 57),(R Z6990 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4688,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u20 Z1201 20),Z5488,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2243,(R Z6516 u104 104),Z2243,Z2243⟩,⟨Z3386,(R Z7251 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z497,(R (R Z4885 u76 76) u117 117),Z497,Z497⟩,⟨(R u63 Z1557 63),Z5771,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6713,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3691,(R Z7594 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u71 Z751 71),Z5242,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1792 100),(R Z6012 u104 104),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u126 Z2812 126),Z6823,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3880,(R (R Z7810 u104 104) u116 116),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4340 u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u30 Z1078 30),(R (R Z5387 u26 26) u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u121 Z2117 121),Z6358,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,Z7084,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z329 71),(R Z4782 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1250 57),(R Z5544 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2271,(R Z6556 u28 28),Z2271,Z2271⟩,⟨Z3443,(R Z7322 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4941 u26 26) u90 90),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5794 u109 109),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6742,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3735,(R Z7638 u104 104),Z3735,Z3735⟩⟩,⟨⟨(R u1 Z823 1),(R Z5287 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,(R Z6062 u28 28),Z1871,Z1871⟩,⟨Z2858,Z6850,Z2858,Z2858⟩,(R (R Z4018 u76 76) u109 109)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4409 u93 93),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1124 u94 94),(R (R Z5406 u26 26) u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2175,Z6406,Z2175,Z2175⟩,⟨(R u63 Z3231 63),Z7124,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4813 u76 76) u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1378,Z5603,Z1378,Z1378⟩,⟨(R u126 Z2386 126),Z6600,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3545,Z7513,Z3545,Z3545⟩⟩,⟨⟨Z625,(R Z4966 u93 93),Z625,Z625⟩,⟨(R u65 Z1701 65),(R Z5839 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2635,(R Z6762 u116 116),Z2635,Z2635⟩,⟨Z3780,(R Z7723 u104 104),Z3780,Z3780⟩⟩,⟨⟨Z897,(R (R Z5320 u26 26) u90 90),Z897,Z897⟩,⟨Z1925,Z6124,Z1925,Z1925⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6884,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,(R (R Z4192 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4248,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5327 u26 26) u90 90) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6136,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2939 57),Z6890,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4448,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5413 u26 26) u90 90) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2186,Z6424,Z2186,Z2186⟩,⟨Z3318,(R (R Z7135 u28 28) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1389,Z5615,Z1389,Z1389⟩,⟨(R u126 Z2394 126),Z6628,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3598,(R Z7522 u28 28),Z3598,Z3598⟩⟩,⟨⟨Z652,(R Z5047 u117 117),Z652,Z652⟩,⟨Z1729,Z5854,Z1729,Z1729⟩,⟨Z2656,Z6773,Z2656,Z2656⟩,⟨Z3789,(R Z7735 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4279 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z971 20),(R (R Z5346 u26 26) u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1987 7),(R Z6196 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2959 121),Z6948,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z287,Z4603,Z287,Z287⟩,⟨(R u71 Z1171 71),Z5437,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2226,Z6480,Z2226,Z2226⟩,⟨Z3355,Z7214,Z3355,Z3355⟩⟩,⟨⟨Z462,(R Z4865 u76 76),Z462,Z462⟩,⟨Z1458,Z5741,Z1458,Z1458⟩,⟨(R Z2452 u127 127),(R (R Z6684 u104 104) u116 116),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3647,Z7581,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z723 7),Z5211,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1756,Z5980,Z1756,Z1756⟩,⟨Z2677,(R Z6808 u28 28),Z2677,Z2677⟩,⟨Z3854,(R (R Z7760 u28 28) u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4303 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1041,(R (R Z5375 u26 26) u90 90),Z1041,Z1041⟩,⟨(R Z2052 u36 36),(R Z6256 u28 28),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z6999 u28 28) u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4712 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1222,(R Z5503 u117 117),Z1222,Z1222⟩,⟨Z2252,(R Z6528 u116 116),Z2252,Z2252⟩,⟨Z3415,(R Z7256 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z515,(R Z4892 u76 76),Z515,Z515⟩,⟨(R u63 Z1571 63),Z5777,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u57 Z2521 57),Z6719,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3712,Z7612,Z3712,Z3712⟩⟩,⟨⟨(R u80 Z799 80),Z5263,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1805,Z6028,Z1805,Z1805⟩,⟨Z2825,Z6835,Z2825,Z2825⟩,⟨Z3885,(R Z7838 u116 116),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4362,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),Z1088,Z1088⟩,⟨Z2136,Z6370,Z2136,Z2136⟩,⟨Z3107,(R Z7090 u104 104),Z3107,Z3107⟩⟩,⟨⟨Z334,(R (R (R Z4789 u26 26) u76 76) u90 90),Z334,Z334⟩,⟨Z1352,(R (R Z5560 u93 93) u109 109),Z1352,Z1352⟩,⟨Z2280,(R Z6566 u28 28),Z2280,Z2280⟩,⟨Z3500,Z7490,Z3500,Z3500⟩⟩,⟨⟨Z561,(R (R Z4946 u26 26) u90 90),Z561,Z561⟩,⟨(R (R Z1654 u94 94) u128 128),Z5800,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2607 u116 116),Z6750,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3753,Z7672,Z3753,Z3753⟩⟩,⟨⟨(R u65 Z847 65),Z5295,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,Z6080,Z1893,Z1893⟩,⟨(R Z2876 u127 127),Z6866,(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R (R Z4034 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4259 u26 26) u90 90) u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z921 20),(R (R (R (R Z5332 u26 26) u90 90) u93 93) u109 109),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1968,(R Z6152 u104 104),Z1968,Z1968⟩,⟨(R u57 Z2947 57),Z6894,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4464,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5423 u93 93) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2194,Z6440,Z2194,Z2194⟩,⟨Z3322,(R Z7156 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z422 65),(R Z4835 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1393,Z5622,Z1393,Z1393⟩,⟨(R u63 Z2404 63),(R Z6646 u116 116),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3611,(R Z7527 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z5195 u26 26) u90 90),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u100 Z1740 100),Z5860,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2660 u116 116),Z6794,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3806,(R (R Z7739 u28 28) u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4284 u26 26) u90 90) u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z977 20),(R (R Z5350 u26 26) u90 90),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u7 Z1995 7),(R Z6216 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),Z6960,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z292,Z4616,Z292,Z292⟩,⟨Z1177,(R Z5456 u109 109),Z1177,Z1177⟩,⟨Z2236,(R Z6494 u28 28),Z2236,Z2236⟩,⟨Z3375,Z7224,Z3375,Z3375⟩⟩,⟨⟨(R Z488 u76 76),(R Z4870 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5755,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6694 u116 116),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3663,Z7587,Z3663,Z3663⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5218 u117 117),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1765,(R Z5990 u28 28),Z1765,Z1765⟩,⟨(R Z2687 u36 36),Z6814,(R Z2687 u36 36),(R Z2687 u36 36)⟩,⟨Z3861,(R (R Z7764 u28 28) u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4308 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1049,(R (R Z5379 u26 26) u90 90),Z1049,Z1049⟩,⟨Z2083,Z6272,Z2083,Z2083⟩,⟨(R u121 Z3046 121),(R Z7043 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4741 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1229 u84 84),(R Z5516 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2261,(R Z6538 u28 28),Z2261,Z2261⟩,⟨Z3425,(R (R Z7285 u104 104) u116 116),Z3425,Z3425⟩⟩,⟨⟨Z531,(R Z4923 u93 93),Z531,Z531⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5783 u117 117),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u121 Z2542 121),Z6728,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3718,Z7622,Z3718,Z3718⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),Z5270,(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R u100 Z1853 100),Z6040,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2832,(R Z6841 u28 28),Z2832,Z2832⟩,⟨(R (R (R Z3985 u26 26) u76 76) u90 90),(R Z7845 u104 104),(R (R (R Z3985 u26 26) u76 76) u90 90),(R (R (R Z3985 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4392 u93 93) u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1106,(R (R Z5398 u26 26) u90 90),Z1106,Z1106⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6384 u104 104),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7096,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4793 u26 26) u76 76) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1364 u28 28),(R Z5566 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2306,Z6580,Z2306,Z2306⟩,⟨Z3512,Z7497,Z3512,Z3512⟩⟩,⟨⟨Z602,(R (R Z4950 u26 26) u90 90),Z602,Z602⟩,⟨(R u1 Z1672 1),(R Z5818 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2612 u116 116),(R Z6754 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3759,(R Z7688 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z854 65),(R Z5308 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1918 u109 109) u117 117),(R Z6096 u116 116),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨Z2885,(R Z6874 u104 104),Z2885,Z2885⟩,(R (R Z4058 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4269 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z954,(R (R (R (R Z5336 u26 26) u90 90) u93 93) u117 117),Z954,Z954⟩,⟨(R Z1973 u104 104),Z6166,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2951 121),Z6898,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z265,Z4554,Z265,Z265⟩,⟨(R u7 Z1148 7),(R (R Z5427 u93 93) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2209,Z6452,Z2209,Z2209⟩,⟨Z3333,(R Z7168 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z430 65),(R Z4854 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5640,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u63 Z2413 63),Z6660,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3632,Z7561,Z3632,Z3632⟩⟩,⟨⟨(R u80 Z691 80),(R (R (R Z5200 u26 26) u90 90) u109 109),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1746,Z5954,Z1746,Z1746⟩,⟨(R Z2664 u116 116),Z6799,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3826,(R (R Z7746 u28 28) u116 116),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4290 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z986 20),(R (R Z5366 u26 26) u90 90),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u71 Z2018 71),(R Z6226 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6976,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z296,Z4656,Z296,Z296⟩,⟨(R u20 Z1193 20),Z5474,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2240,Z6508,Z2240,Z2240⟩,⟨Z3382,(R Z7246 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4876 u76 76) u109 109),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u30 (R Z1521 u26 26) 30),(R Z5761 u109 109),(R u30 (R Z1521 u26 26) 30),(R u30 (R Z1521 u26 26) 30)⟩,⟨(R u80 Z2484 80),Z6708,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3677,(R Z7591 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u71 Z746 71),(R Z5230 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1788 u36 36),Z6004,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6818,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3866,(R (R Z7768 u28 28) u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4328,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5384 u26 26) u90 90),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u57 Z2093 57),Z6292,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3059 121),Z7054,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4773 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1233 u84 84),(R Z5537 u93 93),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2268 u36 36),(R (R Z6550 u28 28) u104 104),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3437,(R Z7292 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4937 u26 26) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5791 u109 109),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2560,Z6737,Z2560,Z2560⟩,⟨Z3729,(R Z7630 u116 116),Z3729,Z3729⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),Z5280,(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z6056,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u63 Z2839 63),(R Z6845 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4006 u76 76)⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4404 u93 93),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1118,(R (R Z5403 u26 26) u90 90),Z1118,Z1118⟩,⟨Z2164,(R Z6396 u116 116),Z2164,Z2164⟩,⟨(R u126 Z3205 126),(R Z7105 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R Z4797 u26 26) u76 76) u90 90),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1373,(R Z5578 u93 93),Z1373,Z1373⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6594 u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3522,Z7503,Z3522,Z3522⟩⟩,⟨⟨Z620,Z4957,Z620,Z620⟩,⟨(R u65 Z1695 65),(R (R Z5828 u109 109) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2623,(R Z6759 u104 104),Z2623,Z2623⟩,⟨Z3775,(R (R Z7695 u28 28) u116 116),Z3775,Z3775⟩⟩,⟨⟨(R u20 Z868 20),(R (R Z5317 u26 26) u90 90),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R (R Z1922 u109 109) u117 117),Z6114,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6881 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4275 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z966 u84 84),(R (R Z5342 u26 26) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,Z6184,Z1977,Z1977⟩,⟨(R u121 Z2955 121),Z6905,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z270,Z4582,Z270,Z270⟩,⟨(R u71 Z1163 71),Z5433,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2220,Z6464,Z2220,Z2220⟩,⟨Z3341,Z7202,Z3341,Z3341⟩⟩,⟨⟨Z447,(R (R Z4860 u76 76) u109 109),Z447,Z447⟩,⟨(R u30 Z1448 30),(R Z5713 u117 117),(R u30 Z1448 30),(R u30 Z1448 30)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z6674 u104 104),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3641,Z7571,Z3641,Z3641⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1752 100),Z5968,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u20 Z2670 20),(R Z6804 u116 116),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3830,(R (R Z7754 u28 28) u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4295 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,(R (R Z5370 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u71 Z2023 71),Z6244,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3021 57),(R Z6992 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4696 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1206,Z5489,Z1206,Z1206⟩,⟨Z2245,Z6518,Z2245,Z2245⟩,⟨Z3388,(R (R Z7252 u28 28) u104 104),Z3388,Z3388⟩⟩,⟨⟨Z499,(R Z4886 u76 76),Z499,Z499⟩,⟨(R u63 Z1560 63),Z5772,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2507,Z6714,Z2507,Z2507⟩,⟨Z3696,(R (R Z7595 u28 28) u116 116),Z3696,Z3696⟩⟩,⟨⟨(R u80 Z787 80),(R Z5243 u117 117),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u100 Z1794 100),Z6016,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u126 Z2813 126),Z6826,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3881,Z7822,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4350,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1079,(R (R Z5388 u26 26) u90 90),Z1079,Z1079⟩,⟨(R u121 Z2119 121),Z6360,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7085 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4784 u26 26) u76 76) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1251 57),(R Z5546 u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u100 Z2273 100),(R Z6558 u28 28),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3445,Z7325,Z3445,Z3445⟩⟩,⟨⟨Z545,(R (R Z4942 u26 26) u90 90),Z545,Z545⟩,⟨Z1637,Z5796,Z1637,Z1637⟩,⟨(R (R Z2586 u54 54) u58 58),Z6744,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3737,Z7639,Z3737,Z3737⟩⟩,⟨⟨(R u1 Z828 1),(R Z5289 u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1876,(R Z6064 u28 28),Z1876,Z1876⟩,⟨(R (R Z2872 u117 117) u127 127),Z6852,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨Z194,(R Z4416 u93 93),Z194,Z194⟩,⟨(R Z1126 u94 94),(R (R (R Z5408 u26 26) u90 90) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2177,Z6408,Z2177,Z2177⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7126 u116 116),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4816 u76 76) u93 93),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1379,(R Z5604 u117 117),Z1379,Z1379⟩,⟨(R u126 Z2388 126),Z6604,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3550,Z7515,Z3550,Z3550⟩⟩,⟨⟨(R Z646 u93 93),(R Z4973 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1703 65),Z5840,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2638,Z6766,Z2638,Z2638⟩,⟨Z3782,Z7727,Z3782,Z3782⟩⟩,⟨⟨Z909,(R (R Z5321 u26 26) u90 90),Z909,Z909⟩,⟨Z1928,Z6126,Z1928,Z1928⟩,⟨(R (R Z2926 u116 116) u128 128),Z6885,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R Z4197 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4254 u26 26) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z915 u90 90),(R (R (R Z5329 u26 26) u90 90) u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1957,Z6144,Z1957,Z1957⟩,⟨(R u57 Z2940 57),(R Z6891 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4450,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5415 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2187,Z6428,Z2187,Z2187⟩,⟨Z3319,Z7141,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z415 65),(R Z4828 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1390,Z5618,Z1390,Z1390⟩,⟨(R Z2396 u109 109),Z6632,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3608,(R Z7523 u28 28),Z3608,Z3608⟩⟩,⟨⟨Z657,Z5048,Z657,Z657⟩,⟨(R Z1734 u36 36),Z5855,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2657,(R Z6774 u104 104),Z2657,Z2657⟩,⟨Z3799,(R (R Z7736 u28 28) u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4280 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z973 20),(R (R Z5347 u26 26) u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1990 7),Z6200,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2960 121),(R Z6949 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z288,Z4604,Z288,Z288⟩,⟨(R u71 Z1172 71),Z5438,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2228,Z6484,Z2228,Z2228⟩,⟨Z3359,Z7216,Z3359,Z3359⟩⟩,⟨⟨Z473,(R Z4866 u76 76),Z473,Z473⟩,⟨Z1461,Z5750,Z1461,Z1461⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6688 u104 104),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3649,Z7584,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z725 7),Z5212,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1757,Z5984,Z1757,Z1757⟩,⟨(R u20 Z2679 20),Z6809,(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨Z3858,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4304 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1044,(R (R Z5376 u26 26) u90 90),Z1044,Z1044⟩,⟨(R Z2053 u36 36),Z6260,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z3032 57),Z7031,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4716 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1223,(R Z5512 u93 93),Z1223,Z1223⟩,⟨Z2254,Z6532,Z2254,Z2254⟩,⟨Z3420,Z7258,Z3420,Z3420⟩⟩,⟨⟨Z517,(R Z4895 u76 76),Z517,Z517⟩,⟨Z1574,(R Z5779 u117 117),Z1574,Z1574⟩,⟨(R u57 Z2522 57),Z6720,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3713,(R Z7613 u104 104),Z3713,Z3713⟩⟩,⟨⟨(R u80 Z800 80),Z5265,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1817,Z6030,Z1817,Z1817⟩,⟨Z2826,Z6836,Z2826,Z2826⟩,⟨Z3886,(R Z7840 u116 116),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4364,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1099 u54 54),(R (R (R Z5394 u26 26) u90 90) u109 109),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2140,Z6376,Z2140,Z2140⟩,⟨(R (R Z3118 u116 116) u128 128),Z7091,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4790 u26 26) u76 76) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1358,(R (R Z5561 u93 93) u109 109),Z1358,Z1358⟩,⟨(R u100 Z2282 100),(R Z6568 u28 28),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3501,(R Z7491 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z4947 u26 26) u90 90),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1659,(R Z5803 u117 117),Z1659,Z1659⟩,⟨(R Z2608 u116 116),Z6751,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3754,Z7682,Z3754,Z3754⟩⟩,⟨⟨(R u65 Z849 65),Z5296,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1894,(R Z6084 u104 104),Z1894,Z1894⟩,⟨(R (R Z2877 u117 117) u127 127),Z6868,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z4036 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4260 u26 26) u90 90) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z924 20),(R (R (R Z5333 u26 26) u90 90) u93 93),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1969,Z6160,Z1969,Z1969⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6895,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z247,(R Z4524 u109 109),Z247,Z247⟩,⟨(R u7 Z1143 7),(R Z5424 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2196,(R Z6442 u116 116),Z2196,Z2196⟩,⟨Z3323,(R Z7158 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z424 65),(R Z4836 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1427,Z5623,Z1427,Z1427⟩,⟨(R u63 Z2407 63),(R Z6648 u116 116),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3613,(R Z7528 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z5197 u26 26) u90 90),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u100 Z1741 100),(R Z5864 u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2661 u116 116),Z6795,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3808,(R Z7740 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4286 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z980 20),(R (R Z5363 u26 26) u90 90),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u7 Z1996 7),Z6218,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2964 121),(R Z6961 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z293,(R (R Z4636 u109 109) u117 117),Z293,Z293⟩,⟨Z1182,Z5459,Z1182,Z1182⟩,⟨Z2237,(R Z6496 u28 28),Z2237,Z2237⟩,⟨Z3376,(R Z7225 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4872 u76 76) u117 117),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5756,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6698,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3665,(R Z7588 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5219,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1779,(R Z5992 u28 28),Z1779,Z1779⟩,⟨Z2735,Z6815,Z2735,Z2735⟩,⟨Z3862,(R Z7765 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4313 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1072 u117 117),(R (R Z5380 u26 26) u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2086 57),(R Z6276 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3047 121),Z7044,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4742 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1230 u84 84),(R (R Z5517 u93 93) u117 117),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2264 u36 36),(R Z6542 u28 28),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3427,Z7287,Z3427,Z3427⟩⟩,⟨⟨Z532,Z4926,Z532,Z532⟩,⟨(R (R Z1602 u93 93) u127 127),Z5786,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u121 Z2547 121),(R Z6729 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3719,(R Z7623 u104 104),Z3719,Z3719⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),Z5272,(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R u100 Z1859 100),Z6046,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u63 Z2833 63),(R Z6842 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨(R (R (R Z3986 u26 26) u76 76) u90 90),(R Z7849 u116 116),(R (R (R Z3986 u26 26) u76 76) u90 90),(R (R (R Z3986 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4397 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,(R (R (R Z5399 u26 26) u90 90) u117 117),Z1108,Z1108⟩,⟨(R Z2160 u58 58),Z6386,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3197 126),(R Z7097 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4794 u26 26) u76 76) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1369,(R Z5572 u93 93),Z1369,Z1369⟩,⟨Z2310,(R Z6584 u104 104),Z2310,Z2310⟩,⟨Z3517,(R Z7499 u116 116),Z3517,Z3517⟩⟩,⟨⟨Z606,(R Z4952 u93 93),Z606,Z606⟩,⟨(R u65 Z1689 65),(R Z5820 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,Z6755,Z2613,Z2613⟩,⟨Z3760,(R Z7690 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5313 u26 26) u90 90) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1919 u109 109),Z6100,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2888,(R (R Z6876 u104 104) u116 116),Z2888,Z2888⟩,(R (R Z4059 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4271 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z958,(R (R (R Z5337 u26 26) u90 90) u93 93),Z958,Z958⟩,⟨(R Z1974 u104 104),Z6168,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2952 121),(R Z6899 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z267,Z4566,Z267,Z267⟩,⟨(R u7 Z1149 7),(R Z5428 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2210,(R Z6454 u28 28),Z2210,Z2210⟩,⟨Z3335,(R Z7170 u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z431 65),(R Z4856 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5643 u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2423,Z6664,Z2423,Z2423⟩,⟨Z3633,(R Z7564 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z5201 u26 26) u90 90),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u100 Z1749 100),Z5956,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2665,Z6800,Z2665,Z2665⟩,⟨Z3827,(R Z7751 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4291 u26 26) u90 90),Z35,Z35⟩,⟨(R u20 Z989 20),(R (R Z5367 u26 26) u90 90),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u71 Z2019 71),(R Z6228 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3018,Z6978,Z3018,Z3018⟩⟩,⟨⟨Z297,Z4664,Z297,Z297⟩,⟨(R u20 Z1195 20),Z5478,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2241,Z6512,Z2241,Z2241⟩,⟨Z3384,(R Z7248 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z493,(R Z4883 u76 76),Z493,Z493⟩,⟨Z1553,Z5768,Z1553,Z1553⟩,⟨(R u80 Z2487 80),(R Z6710 u116 116),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3689,(R (R Z7592 u28 28) u104 104),Z3689,Z3689⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5231 u93 93) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1790 u36 36),Z6008,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6820,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3868,Z7772,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4330,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,(R (R Z5385 u26 26) u90 90),Z1076,Z1076⟩,⟨(R u57 Z2095 57),Z6352,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3060 121),Z7082,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4774 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1234 u84 84),(R (R Z5538 u93 93) u117 117),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2269,(R (R Z6552 u28 28) u104 104),Z2269,Z2269⟩,⟨Z3439,Z7308,Z3439,Z3439⟩⟩,⟨⟨(R Z541 u76 76),(R (R (R Z4938 u26 26) u90 90) u93 93),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1606,(R (R Z5792 u109 109) u117 117),Z1606,Z1606⟩,⟨Z2576,(R Z6738 u28 28),Z2576,Z2576⟩,⟨Z3732,(R Z7632 u116 116),Z3732,Z3732⟩⟩,⟨⟨Z811,Z5282,Z811,Z811⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z6058,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u63 Z2842 63),(R (R Z6846 u28 28) u116 116),(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4405 u93 93) u117 117),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1121,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1121,Z1121⟩,⟨Z2166,Z6400,Z2166,Z2166⟩,⟨(R u126 Z3207 126),Z7107,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4799 u76 76) u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1375,(R (R Z5581 u93 93) u117 117),Z1375,Z1375⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6596 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3524,Z7508,Z3524,Z3524⟩⟩,⟨⟨Z621,Z4959,Z621,Z621⟩,⟨(R u65 Z1698 65),(R Z5829 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,Z6760,Z2632,Z2632⟩,⟨Z3776,(R Z7696 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z5318 u26 26) u90 90),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6116,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6882,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R (R Z4190 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4276 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z967 u84 84),(R (R Z5343 u26 26) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1981 7),Z6188,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),Z6906,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z271,Z4584,Z271,Z271⟩,⟨(R u71 Z1165 71),Z5434,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2222,Z6468,Z2222,Z2222⟩,⟨Z3351,Z7203,Z3351,Z3351⟩⟩,⟨⟨Z453,(R Z4861 u76 76),Z453,Z453⟩,⟨(R u30 Z1449 30),Z5714,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R Z2449 u109 109),(R Z6676 u104 104),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3642,(R Z7576 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5205 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1753 100),Z5974,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2671,Z6805,Z2671,Z2671⟩,⟨Z3833,(R Z7755 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4298 u26 26) u90 90) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1027,(R (R Z5371 u26 26) u90 90),Z1027,Z1027⟩,⟨(R Z2024 u104 104),Z6248,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3022 57),(R Z6993 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4700,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1210,Z5496,Z1210,Z1210⟩,⟨Z2246,Z6520,Z2246,Z2246⟩,⟨Z3390,(R Z7253 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z500,(R Z4887 u76 76),Z500,Z500⟩,⟨(R u63 Z1566 63),Z5774,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u57 Z2509 57),Z6715,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3707,(R Z7596 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u80 Z788 80),Z5258,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u100 Z1796 100),Z6020,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u126 Z2815 126),(R Z6829 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3882,(R Z7830 u116 116),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z87,Z4352,Z87,Z87⟩,⟨Z1082,(R (R (R Z5390 u26 26) u90 90) u109 109),Z1082,Z1082⟩,⟨(R u121 Z2123 121),(R Z6362 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7087,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R (R Z4785 u26 26) u76 76) u90 90) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),(R (R Z5551 u93 93) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2274,(R Z6560 u28 28),Z2274,Z2274⟩,⟨Z3446,(R (R Z7360 u28 28) u116 116),Z3446,Z3446⟩⟩,⟨⟨Z548,(R (R Z4943 u26 26) u90 90),Z548,Z548⟩,⟨(R u80 Z1638 80),Z5797,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2593,Z6745,Z2593,Z2593⟩,⟨Z3738,(R Z7643 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R u65 Z840 65),(R Z5290 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,Z6068,Z1879,Z1879⟩,⟨(R (R Z2873 u117 117) u127 127),Z6853,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4430,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1127 u94 94),(R (R Z5409 u26 26) u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2180,(R Z6410 u28 28),Z2180,Z2180⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7132 u28 28) u104 104),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z387,(R (R Z4817 u76 76) u93 93),Z387,Z387⟩,⟨Z1381,Z5605,Z1381,Z1381⟩,⟨(R u126 Z2390 126),Z6608,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3572,Z7516,Z3572,Z3572⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z5006,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u65 Z1704 65),Z5841,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2651,Z6767,Z2651,Z2651⟩,⟨Z3784,(R Z7728 u116 116),Z3784,Z3784⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5322 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1931,Z6128,Z1931,Z1931⟩,⟨(R (R Z2928 u104 104) u128 128),Z6887,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,Z4236⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39124 ok39124)
