import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s16882 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 828739306377019400) (lf 155653) (lf 155653)) (lf 16711622839) (lf 827491) (lf 9150404801462079504412)) (node (node (lf 3288473609) (lf 130854232883212) (lf 3288473609) (lf 3288473609)) (lf 8412670172896167501956) (lf 24294211626) (lf 123158993305676)) (node (node (lf 2080595991) (lf 7674737338654227218470) (lf 2080595991) (lf 2080595991)) (lf 121510062301325) (lf 3252619) (lf 8412724209487914467392)) (node (lf 97318390243469) (lf 16711950549) (lf 3440987) (lf 1130517866014703642))) (node (node (node (lf 4630585349) (lf 130851010773000) (lf 4630585349) (lf 4630585349)) (lf 105015575691422) (lf 128108474179749) (lf 9150566931048665137180)) (node (node (lf 1728659) (lf 999900282413105174) (lf 1728659) (lf 1728659)) (lf 57729259987013) (lf 811091) (lf 136354743648356)) (node (node (lf 87046201075363972919820304) (lf 891820490707484740) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 14027448519) (lf 3244303) (lf 9150593986731289870426)) (node (lf 11879702699) (lf 9224371956933029609626) (lf 3506539) (lf 138004682539044))) (node (node (node (lf 109960827576452) (lf 891813890416492552) (lf 109960827576452) (lf 109960827576452)) (lf 13624713411) (lf 135805324288199) (lf 116560447045686)) (node (node (lf 100066162565266) (lf 101166881308704) (lf 100066162565266) (lf 100066162565266)) (lf 128106595147913) (lf 16712130743) (lf 105565330604086)) (node (node (lf 1315075282931302404) (lf 1044957171689521246) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 123709085573321) (lf 3244331) (lf 1130514566271811592)) (node (lf 864788446912544912) (lf 15101305045) (lf 3375485) (lf 138004682588202))) (node (node (node (lf 918828892453707908) (lf 8560226073697495678984) (lf 918828892453707908) (lf 918828892453707908)) (lf 97926681115941660810297348) (lf 66527500755045) (lf 112163071557696)) (node (node (lf 86871888846994) (lf 130855843004448) (lf 86871888846994) (lf 86871888846994)) (lf 113813212455107) (lf 2105595) (lf 8412724203990356328502)) (node (node (lf 126456052375714) (lf 1071984267951407174) (lf 126456052375714) (lf 126456052375714)) (lf 14698569923) (lf 3227975) (lf 1130507970141470742)) (node (lf 1396149973036711958) (lf 1008928926708908190) (lf 112160655638556) (lf 1130517868833275972)))) (node (node (node (node (lf 548883) (lf 7674476113383164837896) (lf 548883) (lf 548883)) (lf 4362575917) (lf 15369789603) (lf 125354795368476)) (node (node (lf 5436219409) (lf 693636808134836246) (lf 5436219409) (lf 5436219409)) (lf 6912794691) (lf 15906480301) (lf 119860995244116)) (node (node (lf 6375596055) (lf 8560226092389193351210) (lf 6375596055) (lf 6375596055)) (lf 8707800064226900869260) (lf 3482023) (lf 8412670170690432434248)) (node (lf 792728653582860428) (lf 16644833492) (lf 3408225) (lf 138000118136864))) (node (node (node (lf 1122437) (lf 828753600028393480) (lf 1122437) (lf 1122437)) (lf 1441187618913386528) (lf 1044961022799544484) (lf 100067101294636)) (node (node (lf 12013756563) (lf 7674728322658879438870) (lf 12013756563) (lf 12013756563)) (lf 57729259986953) (lf 2023635) (lf 112161729380396)) (node (node (lf 2886000675) (lf 1044942878038360132) (lf 2886000675) (lf 2886000675)) (lf 14966972619) (lf 3162395) (lf 1130480481410842632)) (node (lf 11745452199) (lf 6241869901) (lf 3457393) (lf 1130511269750145062))) (node (node (node (lf 1155085) (lf 130854232850440) (lf 1155085) (lf 1155085)) (lf 14161600707) (lf 127008828350631) (lf 126456051843126)) (node (node (lf 100066162565266) (lf 107764488110112) (lf 100066162565266) (lf 100066162565266)) (lf 13490495625) (lf 206716307144808) (lf 119858981978166)) (node (node (lf 11611185285) (lf 8560172060188781084734) (lf 11611185285) (lf 11611185285)) (lf 1008921229322191048) (lf 3424567) (lf 138004682309640)) (node (lf 105564995944592) (lf 14832803997) (lf 3506557) (lf 1130525564072607792))) (node (node (node (lf 1302673) (lf 828744804203675660) (lf 1302673) (lf 1302673)) (lf 125907840311491) (lf 7047258185) (lf 125357211287616)) (node (node (lf 119857371898002) (lf 8560081973902582349860) (lf 119857371898002) (lf 119857371898002)) (lf 119860593524939) (lf 2105565) (lf 119859653066816)) (node (lf 95669055742114) (lf 12544308438262509879364) (lf 3244363) (lf 1130525562327777302)) (node (lf 135802505339063) (lf 53332690051105) (lf 125354795368476) (lf 1130517868967493702)))) (node (node (node (node (lf 1335429) (lf 7674521149379438624776) (lf 1335429) (lf 1335429)) (lf 4362592311) (lf 1876069) (lf 8412580074508629049372)) (node (node (lf 11879456905) (lf 828752501456273430) (lf 11879456905) (lf 11879456905)) (lf 127007486189767) (lf 131407076245678) (lf 136353669906516)) (node (node (lf 14966579355) (lf 7674728336952530599984) (lf 14966579355) (lf 14966579355)) (lf 1695823) (lf 3211529) (lf 9150611991234194735176)) (node (lf 1062946280693858444) (lf 1794139) (lf 3375461) (lf 138001997414432))) (node (node (node (lf 11074117765) (lf 8560036922513145774088) (lf 11074117765) (lf 11074117765)) (lf 140750441922744) (lf 57731273252903) (lf 116559775957036)) (node (node (lf 1745043) (lf 1071965573032230934) (lf 1745043) (lf 1745043)) (lf 57729796874249) (lf 1859795) (lf 125355869110316)) (node (node (lf 15235063971) (lf 1044943977549987910) (lf 15235063971) (lf 15235063971)) (lf 16040845519) (lf 3277089) (lf 1130493675550572552)) (node (lf 16040452263) (lf 6510321693) (lf 3408249) (lf 138004682555430))) (node (node (node (lf 9887797121270329483268) (lf 8560145008904202862600) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8338874188302428700867) (lf 9076870068535266394310) (lf 1671244)) (node (node (lf 1269787) (lf 882809985133166624) (lf 1269787) (lf 1269787)) (lf 128107132035209) (lf 16712130793) (lf 136351656640566)) (node (node (lf 1026915284114751620) (lf 7674755369545411149892) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1008921229187940496) (lf 3547567) (lf 1130496974353940492)) (node (lf 12282388643) (lf 6510338139) (lf 3408255) (lf 138003608961118))) (node (node (node (lf 1695903) (lf 8560054939110678544396) (lf 1695903) (lf 1695903)) (lf 125908377215173) (lf 136904835915977) (lf 116561655005256)) (node (node (lf 10537361549) (lf 882806693175001126) (lf 10537361549) (lf 10537361549)) (lf 44535388921925) (lf 3129406) (lf 136352864600136)) (node (lf 1417261) (lf 1745107) (lf 3375445) (lf 1130494776270176282)) (node (lf 105015642742935) (lf 1585320401457250336) (lf 7084324429206577840156) (lf 1130517869235929162)))) (node (node (node (node (lf 1597603) (lf 855758700152094728) (lf 1597603) (lf 1597603)) (lf 105565935550638) (lf 130307497681061) (lf 9150503880653881835548)) (node (node (lf 1812127763) (lf 8560081966206000955414) (lf 1812127763) (lf 1812127763)) (lf 126457663258823) (lf 7047094321) (lf 125359358771296)) (node (node (lf 4362346525) (lf 891817192172601406) (lf 4362346525) (lf 4362346525)) (lf 5302214727) (lf 3195149) (lf 9150611993433217990732)) (node (lf 4228259887) (lf 122610245001371) (lf 3457383) (lf 16846274592))) (node (node (node (lf 13221798021) (lf 7674638242969750470664) (lf 13221798021) (lf 13221798021)) (lf 4765294659) (lf 128108608643239) (lf 1490998)) (node (node (lf 1745029) (lf 828753601236353050) (lf 1745029) (lf 1745029)) (lf 14027399367) (lf 991349) (lf 9150449846254446313516)) (node (node (lf 12013887651) (lf 130855441203274) (lf 12013887651) (lf 12013887651)) (lf 6510223433) (lf 3227943) (lf 138001058430984)) (node (lf 4362477613) (lf 15101305051) (lf 3506553) (lf 1130512369530224682))) (node (node (node (lf 774704907479523460) (lf 8560172030501967134728) (lf 774704907479523460) (lf 774704907479523460)) (lf 55531042054213) (lf 9076870068535266164902) (lf 1867876)) (node (node (lf 10404368998033204142098) (lf 130855037599776) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 6107537483) (lf 1153058410315186360) (lf 7822338321638029361206)) (node (node (lf 127005875298467) (lf 1071984267817189444) (lf 127005875298467) (lf 127005875298467)) (lf 745555) (lf 3293509) (lf 1130525561656688652)) (node (lf 1515685) (lf 6376087583) (lf 100066027552796) (lf 1130514569895690302))) (node (node (node (lf 2214731789) (lf 909828289194442764) (lf 2214731789) (lf 2214731789)) (lf 125908377182341) (lf 128108541542600) (lf 126457259802696)) (node (node (lf 2214846491) (lf 999900283486847014) (lf 2214846491) (lf 2214846491)) (lf 114912724082885) (lf 17248821441) (lf 136354475212896)) (node (lf 26941055082509) (lf 6375923735) (lf 3359063) (lf 1130507970409906202)) (node (lf 9076626847213796245654) (lf 17248821457) (lf 100066027552796) (lf 138004682899536))))) (node (node (node (node (node (lf 286725) (lf 7231754255613330292744) (lf 286725) (lf 286725)) (lf 136902151184567) (lf 843875) (lf 105563585773596)) (node (node (lf 5435957257) (lf 7674728317161321299980) (lf 5435957257) (lf 5435957257)) (lf 1630279) (lf 199018181902378) (lf 125358016593996)) (node (node (lf 4228112411) (lf 8560226090190170095654) (lf 4228112411) (lf 4228112411)) (lf 130306155323533) (lf 3260675) (lf 9150593972437638709312)) (node (lf 130304007577765) (lf 16711852233) (lf 3473755) (lf 1130525562596212762))) (node (node (node (lf 2483134469) (lf 7231862342004387381256) (lf 2483134469) (lf 2483134469)) (lf 1581121) (lf 130307497435301) (lf 8412724189696705167388)) (node (node (lf 10403111059) (lf 130854232965142) (lf 10403111059) (lf 10403111059)) (lf 40136939708425) (lf 679987) (lf 136354877866086)) (node (node (lf 1335331) (lf 909834889216999492) (lf 1335331) (lf 1335331)) (lf 14966989007) (lf 3260687) (lf 9150612004428334268512)) (node (lf 11879702695) (lf 9224362949183415074970) (lf 3285391) (lf 1130496976098770982))) (node (node (node (lf 109960827576452) (lf 936849886690279432) (lf 109960827576452) (lf 109960827576452)) (lf 14161584323) (lf 135805324288167) (lf 119858981978166)) (node (node (lf 10604437650) (lf 1044931877552914464) (lf 10604437650) (lf 10604437650)) (lf 14027399365) (lf 16577781943) (lf 109963377180726)) (node (node (lf 11611185315) (lf 130856783380574) (lf 11611185315) (lf 11611185315)) (lf 123709085556937) (lf 3309867) (lf 1130517864806744072)) (node (lf 105564995961004) (lf 15101305037) (lf 3391869) (lf 1130507971886301232))) (node (node (node (lf 253969) (lf 1071971069650927624) (lf 253969) (lf 253969)) (lf 112713432342723) (lf 8121032807) (lf 116561118134336)) (node (node (lf 981871590655615122) (lf 1044957166320730144) (lf 981871590655615122) (lf 981871590655615122)) (lf 120410282221763) (lf 2056429) (lf 109964048269376)) (node (node (lf 126456052433063) (lf 1071978770661621834) (lf 126456052433063) (lf 126456052433063)) (lf 14698569875) (lf 3293511) (lf 1130512368188047382)) (node (lf 101717107957927) (lf 123160269275294) (lf 116558702215196) (lf 1130525565414785092)))) (node (node (node (node (lf 548899) (lf 8559919828922833928200) (lf 548899) (lf 548899)) (lf 4362575901) (lf 15504007363) (lf 136349911810076)) (node (node (lf 9731940489) (lf 7010456384819777716246) (lf 9731940489) (lf 9731940489)) (lf 12027736546106405347394) (lf 130307430383788) (lf 123159530176596)) (node (node (lf 6375858207) (lf 855785096081817648) (lf 6375858207) (lf 6375858207)) (lf 8707854109071898132620) (lf 3514795) (lf 9150539933640156676168)) (node (lf 1062946280693907620) (lf 16644735176) (lf 3440993) (lf 96764875374624))) (node (node (node (lf 11074084997) (lf 7231871349203642138632) (lf 11074084997) (lf 11074084997)) (lf 106115691389105) (lf 1062975421309026468) (lf 1409068)) (node (node (lf 14161240211) (lf 8560172038198548529174) (lf 14161240211) (lf 14161240211)) (lf 57729796874309) (lf 2023603) (lf 116559775957036)) (node (node (lf 11208532131) (lf 130855038550084) (lf 11208532131) (lf 11208532131)) (lf 16040714443) (lf 3195163) (lf 1130485978969063432)) (node (lf 12819226795) (lf 6241869853) (lf 3482023) (lf 1130512369261789222))) (node (node (node (lf 42334217805837) (lf 7231979435594699227144) (lf 42334217805837) (lf 42334217805837)) (lf 15235342531) (lf 135805726941383) (lf 136351656640566)) (node (node (lf 2214780937) (lf 108863999754272) (lf 2214780937) (lf 2214780937)) (lf 128106595131529) (lf 206716307144808) (lf 123157516910646)) (node (node (lf 15369347237) (lf 8560181067388035842110) (lf 15369347237) (lf 15369347237)) (lf 941365585509941392) (lf 3277119) (lf 137998104789004)) (node (lf 1499315) (lf 14832738461) (lf 3539325) (lf 138004682637360))) (node (node (node (lf 1433745) (lf 1044912086343483404) (lf 1433745) (lf 1433745)) (lf 125908377182403) (lf 8121032777) (lf 126456722931776)) (node (node (lf 1286173) (lf 828755801064947750) (lf 1286173) (lf 1286173)) (lf 119860459299010) (lf 1941725) (lf 125357211287616)) (node (lf 11678351531) (lf 1531287651155091538) (lf 3178833) (lf 138004682424342)) (node (lf 101717107859607) (lf 53332689952801) (lf 126454307012636) (lf 1130525565549002822)))) (node (node (node (node (lf 1597573) (lf 8559964864919107715080) (lf 1597573) (lf 1597573)) (lf 11732417495893667069982) (lf 13134604255219359170628) (lf 9150449837458353291292)) (node (node (lf 14026940553) (lf 8560027923010472411158) (lf 14026940553) (lf 14026940553)) (lf 127007486173379) (lf 16040706222) (lf 123159932829786)) (node (node (lf 12819095703) (lf 7674737344151785357360) (lf 12819095703) (lf 12819095703)) (lf 5436465227) (lf 3227913) (lf 9150620998433449492552)) (node (lf 1433647) (lf 52232909840411) (lf 3391845) (lf 138002265882656))) (node (node (node (lf 13221601413) (lf 7231889363602151653384) (lf 13221601413) (lf 13221601413)) (lf 140750441922736) (lf 1612345848116297798) (lf 119858310889516)) (node (node (lf 1286277) (lf 1071971070590451734) (lf 1286277) (lf 1286277)) (lf 114912455614661) (lf 1859763) (lf 136350985551916)) (node (node (lf 11476983971) (lf 130855172767814) (lf 11476983971) (lf 11476983971)) (lf 1712209) (lf 3178789) (lf 1130494775062216712)) (node (lf 16040583343) (lf 6241820749) (lf 3424633) (lf 1130500274902138922))) (node (node (node (lf 112710479126669) (lf 7305793433487435923464) (lf 112710479126669) (lf 112710479126669)) (lf 1613893) (lf 9076870068535266394278) (lf 1736788)) (node (node (lf 50029725442067) (lf 891820483057057824) (lf 50029725442067) (lf 50029725442067)) (lf 15638012041) (lf 16712130745) (lf 7527136373262611120182)) (node (node (lf 1324087980348203042) (lf 8560226106682844512324) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 1728595) (lf 3178821) (lf 1130500272888872972)) (node (lf 12282388627) (lf 794719) (lf 3441023) (lf 138004280049768))) (node (node (node (lf 1695919) (lf 8560081960708442816524) (lf 1695919) (lf 1695919)) (lf 125907571875973) (lf 136904835899593) (lf 119860189937736)) (node (node (lf 14832345229) (lf 891813892429758502) (lf 14832345229) (lf 14832345229)) (lf 44535388921869) (lf 25636356158) (lf 119860458373196)) (node (lf 26941055131685) (lf 14295916741) (lf 3391829) (lf 1130496975293464602)) (node (lf 7010591510958326464662) (lf 1585320401323032608) (lf 7379472334386467536924) (lf 1130525565817438282)))) (node (node (node (node (lf 106663500726404) (lf 882780298318970888) (lf 106663500726404) (lf 106663500726404)) (lf 105565935550622) (lf 125909316706469) (lf 9150539909450900865052)) (node (node (lf 1237139) (lf 1071953478404145174) (lf 1237139) (lf 1237139)) (lf 126457663250626) (lf 24696914000) (lf 126458870415456)) (node (node (lf 6509830173) (lf 936853188446388286) (lf 6509830173) (lf 6509830173)) (lf 6375989323) (lf 3244301) (lf 9150611997831264501844)) (node (lf 3154468903) (lf 120410684874907) (lf 3359083) (lf 1130496975964553252))) (node (node (node (lf 1122313) (lf 8560081958509419560968) (lf 1122313) (lf 1122313)) (lf 5033730115) (lf 135805726957799) (lf 105565330604086)) (node (node (lf 116558702723204) (lf 1044925280483049504) (lf 116558702723204) (lf 116558702723204)) (lf 114912455614601) (lf 958565) (lf 9150503889449974857772)) (node (node (lf 15235113123) (lf 999913478834339920) (lf 15235113123) (lf 15235113123)) (lf 101553310987325458780586000) (lf 3260711) (lf 1130507969201946632)) (node (lf 11215908654132681342992) (lf 14832853205) (lf 3539321) (lf 1130514568553513002))) (node (node (node (lf 918820095555379332) (lf 7674737322161552801800) (lf 918820095555379332) (lf 918820095555379332)) (lf 55531042086981) (lf 9076870067985174806694) (lf 1884262)) (node (node (lf 1270064574955225115) (lf 936857579513495584) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 6107553867) (lf 2056411) (lf 8265060179407863906358)) (node (node (lf 127005875364007) (lf 8560226107782356140102) (lf 127005875364007) (lf 127005875364007)) (lf 14698586323) (lf 3342661) (lf 138004682342412)) (node (lf 12349489316) (lf 123710025195727) (lf 1277980) (lf 1130517868430622782))) (node (node (node (lf 3288473613) (lf 936849886958714892) (lf 3288473613) (lf 3288473613)) (lf 8412670172896167502018) (lf 136355080093896) (lf 136352864600136)) (node (node (lf 2214846487) (lf 130854233096230) (lf 2214846487) (lf 2214846487)) (lf 114912724082829) (lf 141303889002688) (lf 136354743648356)) (node (lf 97318390292645) (lf 188022797254726) (lf 3424599) (lf 1130511268944838682)) (node (lf 9076653869361651826838) (lf 1153045214564942032) (lf 7527091322972686172188) (lf 130856782831710))))) (node (node (node (node (node (lf 548869) (lf 7305541231908302716936) (lf 548869) (lf 548869)) (lf 16711688377) (lf 15504023779) (lf 109961632350236)) (node (node (lf 3288604689) (lf 8560172032700990390284) (lf 3288604689) (lf 3288604689)) (lf 56630151028807) (lf 15906676941) (lf 126457528238156)) (node (node (lf 6375596059) (lf 8560081977201117233194) (lf 6375596059) (lf 6375596059)) (lf 8707854109071898132676) (lf 3318163) (lf 7822338331533634011208)) (node (lf 130304007577741) (lf 16711950537) (lf 3318163) (lf 138004682457114))) (node (node (node (lf 4630618117) (lf 8560027915313891016712) (lf 4630618117) (lf 4630618117)) (lf 35738356162593) (lf 1062977070778040516) (lf 9150593952646429409308)) (node (node (lf 12013723795) (lf 8560145016600784257046) (lf 12013723795) (lf 12013723795)) (lf 57729796874311) (lf 2056439) (lf 100067101294636)) (node (node (lf 2617548835) (lf 936856486981271620) (lf 2617548835) (lf 2617548835)) (lf 16040730831) (lf 3293455) (lf 9150621013826612281444)) (node (lf 12819243183) (lf 6510321755) (lf 3375473) (lf 1130500274633703462))) (node (node (node (lf 13422895236) (lf 999900281473581064) (lf 13422895236) (lf 13422895236)) (lf 15235326147) (lf 128108608413863) (lf 123157516910646)) (node (node (lf 12215050386) (lf 130853695258656) (lf 12215050386) (lf 12215050386)) (lf 114912455598217) (lf 136356019617974) (lf 112162400469046)) (node (node (lf 125905692565667) (lf 130857454469224) (lf 125905692565667) (lf 125905692565667)) (lf 114912724066449) (lf 3178801) (lf 1130525561388253192)) (node (lf 97318457409680) (lf 15101304989) (lf 3416479) (lf 1130514568956166192))) (node (node (node (lf 385055) (lf 8560289124092278980616) (lf 385055) (lf 385055)) (lf 125907571876035) (lf 7047274569) (lf 119859653066816)) (node (node (lf 119857371906203) (lf 130857453813792) (lf 119857371906203) (lf 119857371906203)) (lf 120410416439491) (lf 2056413) (lf 112163071557696)) (node (node (lf 1400875) (lf 1071978771064275024) (lf 1400875) (lf 1400875)) (lf 981901281160872082) (lf 3162443) (lf 1130514567211335702)) (node (lf 105015777091751) (lf 122610177917086) (lf 119857237147676) (lf 138004682801220)))) (node (node (node (node (lf 1161964990027153412) (lf 7231799291609604079624) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 4094009373) (lf 15504007331) (lf 7379562406379015110684)) (node (node (lf 11879456909) (lf 855766396733489174) (lf 11879456909) (lf 11879456909)) (lf 113812943986883) (lf 16040902862) (lf 125358553464916)) (node (node (lf 10671579287) (lf 130854233178160) (lf 10671579287) (lf 10671579287)) (lf 8707854107422429315212) (lf 3383707) (lf 8265123239698251857992)) (node (lf 1062946280693907596) (lf 16644833480) (lf 3490145) (lf 138000520839200))) (node (node (node (lf 13221568645) (lf 7305658325498614562824) (lf 13221568645) (lf 13221568645)) (lf 106115624272048) (lf 1062977070777794724) (lf 105564659515436)) (node (node (lf 1286291) (lf 7674737329858134196246) (lf 1286291) (lf 1286291)) (lf 44535120437257) (lf 2056419) (lf 119858310889516)) (node (node (lf 11476967587) (lf 936857586492899398) (lf 11476967587) (lf 11476967587)) (lf 14966972615) (lf 3277083) (lf 1130488177992351752)) (node (lf 16040452267) (lf 6510321749) (lf 3252619) (lf 1130514568285077542))) (node (node (node (lf 9887652997286160605188) (lf 7305766411889671651336) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 14161633475) (lf 131407143297191) (lf 1572928)) (node (node (lf 18790744086) (lf 122058139484192) (lf 18790744086) (lf 18790744086)) (lf 15638077641) (lf 25233924212) (lf 125356540198966)) (node (node (lf 125905692565637) (lf 7674737355146901635140) (lf 125905692565637) (lf 125905692565637)) (lf 1008921229322190992) (lf 3350935) (lf 1130493675819008012)) (node (lf 1466531) (lf 1826911) (lf 3359103) (lf 138002266783818))) (node (node (node (lf 1695889) (lf 8560027917512914272268) (lf 1695889) (lf 1695889)) (lf 117111747322053) (lf 136904835916005) (lf 136352327729216)) (node (node (lf 18143888236557) (lf 828759099599880230) (lf 18143888236557) (lf 18143888236557)) (lf 119860593516738) (lf 140754267504860) (lf 126456722931776)) (node (lf 11544125602) (lf 1531287650685304900) (lf 3211601) (lf 137999044313114)) (node (lf 135802102669479) (lf 1585320401457348688) (lf 136349911810076) (lf 1130531063107223622)))) (node (node (node (node (lf 1335443) (lf 7231817306008113594376) (lf 1335443) (lf 1335443)) (lf 106115691372719) (lf 13134604255219359170596) (lf 7527172387765978988572)) (node (node (lf 14027202705) (lf 828753600967917590) (lf 14027202705) (lf 14027202705)) (lf 113263121064130) (lf 131407076245678) (lf 126458467762266)) (node (node (lf 14966579351) (lf 8560226095687728234544) (lf 14966579351) (lf 14966579351)) (lf 5436465223) (lf 3326217) (lf 9150539935839179931724)) (node (lf 3288719403) (lf 12765570287955625001034) (lf 3457381) (lf 138002668584992))) (node (node (node (lf 1351813) (lf 7231916385199915925512) (lf 1351813) (lf 1351813)) (lf 140750441873584) (lf 131407277777123) (lf 125355869110316)) (node (node (lf 14295474309) (lf 1071984264730181654) (lf 14295474309) (lf 14295474309)) (lf 13490512069) (lf 1728691) (lf 7379562415175108132908)) (node (node (lf 12013854883) (lf 936859785516154954) (lf 12013854883) (lf 12013854883)) (lf 5436448841) (lf 3195173) (lf 1130496974085505032)) (node (lf 8781505959783715651750) (lf 6241820701) (lf 3449251) (lf 1130507971483648042))) (node (node (node (lf 112711552835717) (lf 7453367386077380771848) (lf 112711552835717) (lf 112711552835717)) (lf 46734412161093) (lf 8781695141208057757862) (lf 1785946)) (node (node (lf 50029859659795) (lf 936856480001851424) (lf 50029859659795) (lf 50029859659795)) (lf 8560226109437932765320) (lf 17249018041) (lf 7822284278442500816950)) (node (node (lf 1324114368627269666) (lf 1071971073677459524) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 696403) (lf 3195205) (lf 1130514566540247052)) (node (lf 1515699) (lf 778331) (lf 3506559) (lf 16846274744))) (node (node (node (lf 113261375897744) (lf 882806691430170636) (lf 113261375897744) (lf 113261375897744)) (lf 125908377247941) (lf 1117020816129425608) (lf 123158724870216)) (node (node (lf 120956816408716) (lf 909828290939273254) (lf 120956816408716) (lf 120956816408716)) (lf 42336231399437) (lf 17249018081) (lf 123159932829786)) (node (lf 26941055131661) (lf 1810645) (lf 3424597) (lf 1130500273828397082)) (node (lf 9076653869361651925158) (lf 15101321425) (lf 8264916049926136627228) (lf 138004682850378)))) (node (node (node (node (lf 872488965) (lf 891787497707929608) (lf 872488965) (lf 872488965)) (lf 105565935485086) (lf 130307766132933) (lf 8265123215508996046876)) (node (node (lf 1269907) (lf 855785094336987158) (lf 1269907) (lf 1269907)) (lf 1646665) (lf 24696913968) (lf 136354475212896)) (node (node (lf 53330676293661) (lf 1044939579503476798) (lf 53330676293661) (lf 53330676293661)) (lf 6375989319) (lf 3162383) (lf 8412724223781565628506)) (node (lf 4228243499) (lf 9224371956933029675210) (lf 3391851) (lf 1130514568150859812))) (node (node (node (lf 1188989885118226436) (lf 855785093397463048) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 5033746499) (lf 131407277777095) (lf 109963377180726)) (node (node (lf 1237015) (lf 101166210138144) (lf 1237015) (lf 1237015)) (lf 15638012103) (lf 958549) (lf 8265123224305089069100)) (node (node (lf 8338730055520019054755) (lf 1044949475108126800) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 114912858317001) (lf 3309863) (lf 1130511267736879112)) (node (lf 106114751783085) (lf 14832853197) (lf 3187075) (lf 1130517867088445482))) (node (node (node (lf 918828891648401540) (lf 8560181037701221892104) (lf 918828891648401540) (lf 918828891648401540)) (lf 97926090784102505085681668) (lf 1908841) (lf 2031736)) (node (node (lf 1270064574955216914) (lf 1044943972181000224) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 6107521091) (lf 761917) (lf 9150503894947532996662)) (node (node (lf 100067236438178) (lf 1071971073811677254) (lf 100067236438178) (lf 100067236438178)) (lf 14295916739) (lf 3162439) (lf 1130488178931875862)) (node (lf 1499191) (lf 123160269373646) (lf 105563585773596) (lf 1130525565012131902))) (node (node (node (lf 5435957261) (lf 999900281742016524) (lf 5435957261) (lf 5435957261)) (lf 7822338331541218279556) (lf 136355080077512) (lf 116561923440716)) (node (node (lf 4228128799) (lf 7305793449980110340134) (lf 4228128799) (lf 4228128799)) (lf 112713566560397) (lf 3162371) (lf 8265060184905422045248)) (node (lf 97318390292621) (lf 188022797254678) (lf 3490135) (lf 1130512368456482842)) (node (lf 9076653868811560468630) (lf 1859683) (lf 7822239228152575868956) (lf 138004683014238))))) (node (node (node (node (node (lf 286739) (lf 7453115184498247565320) (lf 286739) (lf 286739)) (lf 136352328261814) (lf 15369789635) (lf 119857237147676)) (node (node (lf 5436088337) (lf 8560226075896518934540) (lf 5436088337) (lf 5436088337)) (lf 6912811079) (lf 15906676909) (lf 136353133035596)) (node (node (lf 4228112407) (lf 1071961176327831594) (lf 4228112407) (lf 4228112407)) (lf 8117504253868195217548) (lf 3449251) (lf 9150503904843137646664)) (node (lf 130303739076749) (lf 15034122440) (lf 3375457) (lf 137999849668640))) (node (node (node (lf 9463472261) (lf 1071946880394756104) (lf 9463472261) (lf 9463472261)) (lf 1441187619047702560) (lf 1062977070778040484) (lf 9150611967044938924060)) (node (node (lf 14161207443) (lf 7305793441184017317910) (lf 14161207443) (lf 14161207443)) (lf 44535120453641) (lf 2023651) (lf 105564659515436)) (node (node (lf 2885984291) (lf 999906881764573252) (lf 2885984291) (lf 2885984291)) (lf 13893198023) (lf 3490073) (lf 137997837049864)) (node (lf 16040468655) (lf 6241869909) (lf 3408241) (lf 1130507971215212582))) (node (node (node (lf 13422952585) (lf 1044936277747367944) (lf 13422952585) (lf 13422952585)) (lf 13624729795) (lf 131407143526599) (lf 125356540198966)) (node (node (lf 12215107735) (lf 104465953177632) (lf 12215107735) (lf 12215107735)) (lf 15638012101) (lf 2039929) (lf 116560447045686)) (node (node (lf 15369281699) (lf 7305793463174249873470) (lf 15369281699) (lf 15369281699)) (lf 123709085556881) (lf 3211569) (lf 1130531058946473992)) (node (lf 105564995960976) (lf 14832804045) (lf 3441021) (lf 1130517867491098672))) (node (node (node (lf 1216014783430770704) (lf 1071984263790657544) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 117111747289283) (lf 8121032805) (lf 123158187999296)) (node (node (lf 119857237680274) (lf 8560054952304818077732) (lf 119857237680274) (lf 119857237680274)) (lf 113263389532354) (lf 2105581) (lf 116561118134336)) (node (node (lf 1342097980676988962) (lf 1071984269562019934) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 1744981) (lf 3195211) (lf 1130517865746268182)) (node (lf 105015777091735) (lf 1843297) (lf 123155772080156) (lf 1130514570432561222)))) (node (node (node (node (lf 1204357) (lf 7305586267904576503816) (lf 1204357) (lf 1204357)) (lf 1564735) (lf 1035953273856082082) (lf 8043645193033766928412)) (node (node (lf 14026940557) (lf 1044917583901622294) (lf 14026940557) (lf 14026940557)) (lf 127007083520195) (lf 16040902830) (lf 126458065109076)) (node (node (lf 12819095707) (lf 7305793455477668479024) (lf 12819095707) (lf 12819095707)) (lf 8707854109071898083468) (lf 3178761) (lf 8486529204579442917448)) (node (lf 1062944631225090188) (lf 136354475966664) (lf 3514795) (lf 138001460477984))) (node (node (node (lf 1155205) (lf 7674593206973476683784) (lf 1155205) (lf 1155205)) (lf 1153027620231119024) (lf 1892455) (lf 109962706092076)) (node (node (lf 14295474323) (lf 8560181045397803286550) (lf 14295474323) (lf 14295474323)) (lf 57729259970569) (lf 2056371) (lf 123156845821996)) (node (node (lf 12013838499) (lf 999907981276201030) (lf 12013838499) (lf 12013838499)) (lf 16040714439) (lf 3178785) (lf 137997836353544)) (node (lf 12819226791) (lf 6510321741) (lf 3375481) (lf 1130525563401519142))) (node (node (node (lf 9887797112474236461060) (lf 7674701293364533772296) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 15235375299) (lf 135805189808295) (lf 1638472)) (node (node (lf 18790744072) (lf 15973416992) (lf 18790744072) (lf 18790744072)) (lf 14027399305) (lf 141303956300009) (lf 126456051843126)) (node (node (lf 15369281669) (lf 8560181070686570725444) (lf 15369281669) (lf 15369281669)) (lf 1008921229322158224) (lf 3522881) (lf 1130494775330652172)) (node (lf 1466515) (lf 6510338139) (lf 3383707) (lf 122058139672670))) (node (node (node (lf 1433759) (lf 828753600296828940) (lf 1433759) (lf 1433759)) (lf 125907840344261) (lf 128108608659657) (lf 112163608428616)) (node (node (lf 33537319477275) (lf 855785095410728998) (lf 33537319477275) (lf 33537319477275)) (lf 1679437) (lf 3129438) (lf 136352327729216)) (node (lf 11678343330) (lf 14295916741) (lf 3244369) (lf 1130493676758532122)) (node (lf 105015642841255) (lf 1585320401457348640) (lf 94568469331996) (lf 138004682817606)))) (node (node (node (node (lf 1597587) (lf 101164196823048) (lf 1597587) (lf 1597587)) (lf 106115691372703) (lf 130307766132963) (lf 7822320292945868685340)) (node (node (lf 1204243) (lf 828755799991205910) (lf 1204243) (lf 1204243)) (lf 126457260597442) (lf 131407076245678) (lf 136354072559706)) (node (node (lf 14966841503) (lf 1071984266475012144) (lf 14966841503) (lf 14966841503)) (lf 6376005711) (lf 3178765) (lf 9150593979034708475980)) (node (lf 3288719399) (lf 122610245066907) (lf 3506533) (lf 138003608223776))) (node (node (node (lf 1613957) (lf 7305703361494888349704) (lf 1613957) (lf 1613957)) (lf 1597507) (lf 128108608643271) (lf 136350985551916)) (node (node (lf 1745053) (lf 855768595756744730) (lf 1745053) (lf 1745053)) (lf 110514274869385) (lf 1126035161941164210) (lf 8265006130714777223212)) (node (node (lf 15235080355) (lf 1044946176573243466) (lf 15235080355) (lf 15235080355)) (lf 6510223437) (lf 3162407) (lf 1130500272620437512)) (node (lf 1450033) (lf 6241755165) (lf 3473785) (lf 1130511270018580522))) (node (node (node (lf 112711552966797) (lf 7674728314962298044424) (lf 112711552966797) (lf 112711552966797)) (lf 55530505183301) (lf 9076843046387410583718) (lf 1835104)) (node (node (lf 1270031589472165906) (lf 1044942872669356064) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 1663051) (lf 16712016057) (lf 8412580088802280210486)) (node (node (lf 10847144912193109418018) (lf 8560289157077627813956) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 6107603027) (lf 3227973) (lf 1130517865075179532)) (node (lf 1466533) (lf 6376087631) (lf 94568469331996) (lf 1130512370872401982))) (node (node (node (lf 1140957193) (lf 891813890684928012) (lf 1140957193) (lf 1140957193)) (lf 125907840311429) (lf 136355080093924) (lf 125357748158536)) (node (node (lf 1302559) (lf 936849888703545382) (lf 1302559) (lf 1302559)) (lf 44535388872717) (lf 17249018049) (lf 126458467762266)) (node (lf 24741897609229) (lf 1745093) (lf 3490133) (lf 138001058578458)) (node (lf 9076653869361651925142) (lf 15101305041) (lf 9150359765465805717532) (lf 1130525566220091472)))) (node (node (node (node (lf 2483101701) (lf 936823494652723208) (lf 2483101701) (lf 2483101701)) (lf 864796144030826654) (lf 130307766132901) (lf 8412697168098940895260)) (node (node (lf 1466515) (lf 882806692101259286) (lf 1466515) (lf 1466515)) (lf 44535120453701) (lf 202317119488048) (lf 126459138850916)) (node (node (lf 6510092321) (lf 130854635896894) (lf 6510092321) (lf 6510092321)) (lf 14027448523) (lf 3211535) (lf 8486511200076538052698)) (node (lf 4228243495) (lf 9224371956933029675162) (lf 3457387) (lf 1130525563267301412))) (node (node (node (lf 9664798852) (lf 882806691161735176) (lf 9664798852) (lf 9664798852)) (lf 13356277955) (lf 131407277777063) (lf 112162400469046)) (node (node (lf 450583) (lf 1044926379994693664) (lf 450583) (lf 450583)) (lf 13490512009) (lf 16712130791) (lf 9150593961442522431532)) (node (node (lf 1351717) (lf 130855843856464) (lf 1351717) (lf 1351717)) (lf 123709085573325) (lf 3195179) (lf 1130512367248523272)) (node (lf 106114751766673) (lf 14832853149) (lf 3219847) (lf 1130525563669954602))) (node (node (node (lf 918828892453732493) (lf 7674755336560062316552) (lf 918828892453732493) (lf 918828892453732493)) (lf 97926681079912863791333380) (lf 7047274597) (lf 109964048269376)) (node (node (lf 120407060603027) (lf 130855171833888) (lf 120407060603027) (lf 120407060603027)) (lf 12175256455500821782594) (lf 208914994659388) (lf 8265096208204882935862)) (node (node (lf 126455515504802) (lf 8560289158177139441734) (lf 126455515504802) (lf 126455515504802)) (lf 14295916691) (lf 3211591) (lf 1130496975025029142)) (node (lf 34638307581975) (lf 123160269373598) (lf 109961632350236) (lf 138004682752062))) (node (node (node (lf 2214731785) (lf 1044936278015803404) (lf 2214731785) (lf 2214731785)) (lf 8412670170696942895236) (lf 24294211658) (lf 119860458373196)) (node (node (lf 6375612447) (lf 7674728331454972461094) (lf 6375612447) (lf 6375612447)) (lf 130305886871693) (lf 3187075) (lf 8265123235300205346880)) (node (lf 95119232770189) (lf 15101239497) (lf 3391835) (lf 1130514567479771162)) (node (lf 12953526455) (lf 6913040483) (lf 8412535038512355262492) (lf 138004683096168))))))
set_option maxRecDepth 524288 in
private def p16882 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x296e065807100de295252cc4db0d91295e2d1854a94ab124c3cc4a5380d201bc0e34a3580de28d2528c31b00cd293e0d28a208a8716142a1417b825a05ea526c073069d292e08a80c28aaf16b42ab417d82fa05aa524c1a70925145e28b806682f705ec0b64a47821e069410e4a399472019a522c1a102dd290e04e89a6948307fc0fb41c1811a06040e049f5811a06044fa4a3f826606a40b74a35938628d251ec1a302b9132e2658a3b89be16c42e285c29473168c2914a3780d2267251ac0711467124c3b54a31834626ca2bfc5c50afd14962928066945f270c3bb4a2d8afa163c2ea45738b8a15ca515c091133928a61158776944f2774512c42f0919288e1e984f29443043c110446188c226024e1c10d1385287e26d809d01e2039a50ec325092518ce3198078935b01a44d649e38056282a1efc3df0e5918ce0d989e30c66286e19884928c67136c3e883d50c6528661928074942f06540cb87a2942b044c0f38220942701e4508c1b30925283e04e89de941b01a44de4a0b807e01b424949e380f206cc4f18a0980e2124a4f1c07903662824110479b80ce278c29f474d8f361d343a84a0983fe08724cdc02b1335281e1fa83e0940b136c3dd89990f71086e0d5816b02de05c4091821a932f019c4cb89c4940716b429c479b82f205d43cd45138b5a144a500c4db0e82266439f49ff811600fa4fec08900cd27ee038822093f30214040872e8e9b05cc3a645198b7e14624c2c1dd1389173626f89850b9916464b9859093ef023c4fac03100b1265e4cb853893e70cb44ed49f181f203b4033804f0a2f14742de851693b300a40204501863e276227fc5010a42019a002c0670a3a148427f85010a1e1584002803c93df019c14585210b5a15820bfc17f02d52776094815493b3136c4ec49db89b60f924e5c01502dd27260d5816e936f1df44cc877e933b00a401f49978b5a1482296c101020a1da2002c005051503062d1852c80f3138c4ee80c100f206bc4cb818b026605ba4cbc0790faa08ac2c5c1e5043101e64e5807881b3077411180d880f303043d087b1024a01e44db89dd0b161f2c0d2817d0f82066c4ce8997044207740a985390b5a148403a831100cd265e4ee807902fa1f040cd81170ffa26ec03385210a0214e44e281dd132d267603c8799136e01fc4ea8748932f276c10c458b81821e843d8812513ba05c427181b70316162c10d80850f31162e0d589b7062226ec03a81170ff9086e0cb80670a8a14841118501043214e40ee8152818301e44ee817102fe06043e087cb032a030407b81170ffa1e644dd808500ce1484280853904361ec42a289c50446077410c421b835e04ac2c5815c81831e6406089970e91030606080cb0435265e03c8031136e00fa06cc1bb132e054a03cc9dd13d61e642718079031e0364089876b0196267206cc9dd13d6069406c499d8e9214a601a899c81b3276c10e40798eb627744f5879900f227240d2817109b605ec0b787a1002a006401189df0f0a03b4026851709fe14a44f7821d00e2045c08982ed0ffa1dac3fa8099072603624f7c9dd13b627ae271818d032206ac4f549b793ba138c034806b043a06fc4db818d13db06444f5c12d02dd26de4ee806900d608740df87cb044626dc0b884e1011e1fe43cc8235139207943d88197138127a619483e48abb16f42ae49e7862a0414033851d09fe15ac4f2c3cf0675278e2df851e93bb27743ea49ad89c226b24f0c0cb0ed5277e08789a68183032c3b5809b018127764f089df03fe18ac4e687c1043a01a40e089dc93c318ac4e687c1034a27724efc62b139a1f0410c822b13bb1f2c0b981d90f41276e11587d493b30bec17445058a0a14f24ebc3d50ff92756013803e93a717142ce49d1811a07124e7c53d00ce141429249c389b6270a4e6c1ab02d5272e3cc89c981ee136c07c80fb0f0a270c3b549c780ca271609481528437086c3b549c3814603a22a2c1bb00ce15142de851c9383136c04481bb0a8a13fc28e806706260c544dc49bf81d603b43ad89bd805e01624ddc4db063a0c6c4dcc7ef13321fd24dbc06900d608824dac1af136704ac0ae49b1835e16a6095815e8a1314242d449af841e26a24d6c06b012208d410e49ab89c612b4015802d085526a627889750991269e26d80e88b1707943ea421b83ce1f5210cc21b00de086209bc071043904d609a8137096d15d61d8811b07dd14362d7850d0b9a13ca097c12f003515261f784bd06aa162c1b585278b6a15d2285c50b0a4d141e01a815083c3141c2a481e08af3173c2bc49a5802a005c20740538796014c07a49a3817e0df22d9c1a902d10d461f685b30b6a162a1a4c34900da0d424d0c4bd06aa0da24cfc00f002e09f24cec091007d266e169804493330c9c12382ec932f14dc2de8544932b01a403683e0826310dc22084b6825f04bc09884b693270c9c14a499181420d924c7c09b017526361e1830e93170b2c02143df8e820e4c3a243dd87be01c41ee42c581260b140204989829e051c00d4987879613b24c2c5cf0b81260e0d6816a930312e4265841512ff16c42c9c5c50b2525f6244897b878613b24bcc4b908ae1174265897789e225d62d789738b9e17324b8c4b10952115c22881b102b925be25c84cc92db0d741af801a92d70e941e7896986b20e52264c4b90991) (q (ReplayFast.packedGroup 6 0x5fe00281f1000205fc4f98a7482ff1f0451f820f0a66040c00084db00ce14742de850f02fe1fbc19683e482ff000426d817f054e1fe41918a0682ff000426d803d003a007c1f2875b0f4201cc0bf42dd8362124a0f8c4db000205f619883e481ef03dc3f387b906261f543f440f786320c543dd87d50fe103760cc819f0f4903561988a4881a706840be4005800a275a068c06d038d001e03c87de800b136c002800713320cac4dd82ed0fd61efc12087e300420a8c06887f70a021d6403b89bf0326069c0d887c90f5e05d40948167007a144c2a040d181060c54249819303661f7408180da800f00143f9800701a2064c0d381b1036606b43e487af0fba1efc040812902060b6c192809681a32874003c0050fe61fdc0418313000e01cc0c981b1036606b43d787dd0f7e04a40818096800f001c249405f862608f4153828a800f00143f987f7065e1fac11e82a7000e1f7406887bf00be1f44296405f8002088415380050fe608f4189805f0fe60c4c04185610b5a1484033819b0f5e07c43cb80cb0ec90346000822103ba1fdc0418a3f02de1ebc091812d0f3e007c01e850f0b7a13f400680d501a60342003c005065e1fac153823d0626020c08180070f7e067403385210b5a158402fc28b001710bc2474007947e05bc3d7812d033e03743cf4005800a0ccc00581ad0362069c0c980730726041426d80f713320ba428082f905da08dc0038763091a10bc16e805f0f550b7618e84ff05b91d8e04080770ea50b762b0853905160a8c4ee87a8800f0e4c0828007140a1edc03b801d063a0b7207bc1ad0362069c0c980730f761f143d6808100bf04a4246842f07ae273a002c00b0366064c039839309b6001452e87d90fb60ba41778762800b002c0d881a7032601cc1c9810509b6017c07b899905d20bb41778241144a001216ec2a301b7036c0334005820a0b743e387e90fc2020418e82a300090b760828083062e1d8c4db87aa81ef1fc43d68083062e04a404bca25139d017e00581ad0726041416e400b8926002c1c9832f06561f9c3e683790ec9002e50e89bf01ee067404b8393020a1d943f8809901060c5c033851d0a3e14842de85bf0b5a15ac295853f0ac2035c24987f1062e020c036832f0fce0a9c005805f02cd025e50e80968eab05d4538409781ee06744df849307261fc40418105062e019c29085ad0ac2147c2df853f0a5614742de856b000201b419787e7054e002c0b3805f01ae025c061400b8246002c094828b14be1eb202fc0eb09ca138c0b8875500b2017c01983048eab1fc418b87550096279207bc393020a03dc4dd82dd85ba281207bc7f10f760c5c51f816f01ee048c4dc404d8a2e01324cbc1730c651f4650a87d081a31fdc18980d10f7e066c4cb40d18fee0c4c16b80d109ca138c10d87c902fa1d6418580f513c30bcc2f049bf8656124a3e6c7d9036628543e649bb835a05bc00c84db06560bb24dcc7e70fe21eb41978083062e067c24b842f139d0b7618e839309b60b7419983250faa1eec3c4800705d201fc00e82ef13e2064c24947d5864a1e760d6849285bb0c741c9800109ca136c27180f706560ba417682ef00320904187804905ba1d8c0038791835a05ba3b1c083054e279a16ec193033201d40b7808d0f6503de3c987bb0fe201fc51f81ad02de0a9c3d6812d033e1e7406ec067003e036e29085130079001e3df87510f7a0e4c28087ba800329540008a3500e201bc16e80070efa298453e400794da2784000800714da01bc03882dd00f21e42003ca6d00020b744dd8763147e03dc033851f0b7e14fc29580f701b603dc03487c10f3226fc0b880dd000e059a3b2c76907261d923b1c00100e201bc4dc81150ec629843ea4763822a0b743b147918f2206743eb8a610fbd1e4651f87b50f72298453d47638f22032c3b149bb80e201bc26d849313761fac5318a7693730b7453687fd0726136c4dc4a5d89b61f5c3ee899907261f6216eca6d00f20b7453687de85bb000451f8a6d0f8229b40008a3f14f203dc53d80670a3e16fc29f82dd02ce05c454042dd94da000451f8a7901ee29ec03385230b46152c16e806900de048c51f8a7b02ba077452e821295030b7453fc06900de071253eca350f0929ee0ce87c094f329b418e87fd13c304543eac9e10f310b763ea807100de124c3e5400980120b7406e47d580e201bc24987d50f3129de4cc87f28fab0004038806f092601e4270823314ee28fc27187df14e2062c095800100de05743ea81eb13c129de0dc864c94eb1fbc18c87f494e714740334a71844a1a9a52dca6503321ed2000c07100de124c0004a338ee626de09489ce8fcb136c18d831d136d00065198113000214ce3d8819f0fbd00065388a5b01ee01bc3d887990ffa26ec033851d0b7a14cc00087c102de05ac091812d02e21e8400f8140800328d43c280f71376019c28f85bf0a7e14ac038806909b604a40b38171137e035c06d800107261fd44cc82e905da1fbc177824113e21f943ad82a30a02279c3fc4a7180fe1e624e7c9cf02a9296e08a8a3394b601c40378a3294b3084452c4a6f89b61ba2536c07114d701bc2494a69847e0a52533c3e707b929960ce81950f852956038806f14a9298e038806f06321fac3fe8a61889a125a52ac07f14a9297e217815e94bb088c0e34a35946a) (ReplayFast.packedGroup 6 0x3620c9c0f70f8e1e543fb808514a103de18980670112021c3c640d9804e022c27284e300ba2764164830481ab138427283fb09b61ecc3c487bf0f7a08941c983eb0dfd012e27080050466139426d84e3061603d40be84e3031a139426d84e107f603541c986070de61bd437486ad009604743a5409789b605f40694005800a025c5368784812f001406c809701ee01920bfc39302fd03de0388069095a129401f804700260b04229829a81b329b400240d58eb21e5c3fb80ed13c1034e27084e507f6000426d83df0e8a1d0c3b1872e812f00140388a49000e00140388a490fea035400280711492129403484af01a607f425284ad08b600043a487b10ed61fbc04b81df0ffe10c436740d5800a01c452487f5000a01c452484a5095e034c0fe84a5095a116c00084e509b6138c3a487b10ed61fbc0ef86c90d9e0b6421882870d8a1ffc36182cb0609034e00280711492045406c8064800b00140d0816f01a60194048821a81a7001406a832f00da06840b7800101a6086c39d40d58342124a069c0d50ece00140d0816b02e2034c0bd816501ee064c524806d0342086c0b741938002064c3a0421b802200fa0c9c0010e661d0c3988729033e008c179807d020b145c0284005800a03543e8878481ab04143bc80d5136d041606a8104800b167400287850326001c3fa8283095e12940fe82d109b61b241c982f90ff9064e0028007000a1fd40028785095e12942ce81fd0326276c19184db04360b44364421b80ca086c168c7b103be1daa10dc06d094a12b422d84e509c61b3c16c87b10fde1b14218830b060a1ffc013898a8327036410d40058b3a00040d380050e5a02440c9875d01aa1df41bc8782800b1674002832f13e6069c10d809100e9001625784a503fa001406a82d10fae1f741bc876085a30354524876709ca13841fd83110eca0b443f383790fe50c4626d86c90f561ebc0ef876885a30c441c987650f5e1e5c3d6809903be021c36580670a3e16fc295811b01ad086e25784a503fa000426d87330e561cec1ef87de83270cbc03a417f8ffa1394270817e81b31294256845b0122139427087ef0ffa0e4c06c809702ff0fec3fc84db0f3d036626d86f70f6210c43ff409785a211e44d5804280cb00043a4406380021cbc043874280bf009c4ff4005800a06740cd87a6800b1e8c3da4001812e283c04b81930002025c03c8097036626fa000c9c50a1e05fc0318065012e001400087710eea017c4e681ab02de05c410e82210246036202fc0050efe05fc04b800113721dcc0d9822103ba271c29e8493091e1614192832f085e158c3c0805f0ef905fe4e2809702fe064e00081af04420794002877682ff025c25784a502fe064c4e187b9148e293c11581f8832701fc002876c82ff025c00084db095e12940bf8193043a088410d89c301d207e400a822b02de1f343af421b812e00040c9821d000a1dc40cb8a290ee905fe4e2850f012e083c00287750ee2086c188817e8437001404b800100ce086c29089b90ee616b40d98539130a0882287c097000a000425784a5034a0874110822b145e07e204bc005012e27143bc4097812e143c4e5832b05b9143e2998097138a03744dc84db13320014000832b137614b400b8241134e1dec3ba877d0ee21dcc01082a3010200f428785bd0a6e289a04bc9cb0eae0b742998757138a0374002800109b61dc41f280050f3a1dcc0948775010226dc3c187e5012d1ee603f80810f191d5e299800109b61ee43ab47bb94ca296c3d94757800a0cc44db83250f760cbc18880730eea1dfc3c0877d03321d5a299c5331397000452189b88ebf1d7c0658788938b136c00087b8937300143c247a3833e1e8a299c0050002136c29987b90ef114ce0d387670f7614cc24947bb80fe020c3ca4533800a0cc44db832f06560c44299819d0ece069c00084db0f7626e43dc87809373001400084db0eae1ee43bf47bb800a000426d87b90ef914ce3b380050002136c2998a3f0ee61ee604e80e88ecf0c945244533949214cc0d3800506560cc419789c50f721eec4db819f0ecd14ce03b80830a651d9e18881a7000a1d5c3c087ad13860de43b347b9800a000426d877d13721ee24e2c0050002136c3b889b90f451eee002800109b61dfc3dd89b9939603a24dbc10702161da44e187828fe3296453747eb844a19923f1c3110f391f860478058800b001426d86548fbf077c36447d18206001a3e6ca1703361e923abc0670a4216b42b087568f6f019c2b3851e8f5b0cc419287f68f57136c1e986f4820b040c08287dc8f53066c4e245678b7e159a3d0c03300b51e7e3cc876387d61bd23abc00b00bd167604d80c282ff2844003400589b60014000817f07c914b626d82ec82ff05fc0028331000d05fe0bf807f01021e342968a490f3114ce3ab80d30f7914b60bf808309fa00120bfc4db000a00044f4817e8a3b0ab419d417f800a000426d817f06220f92289c1b114c105fe0bf84db000a000417cc3e5065a0cc43f7417f800a05fc17c85018fea13fe19882dc82ff05fc0ce810300ce14842d68539000a0f3417c87ad13ba100c23f859d0b8a174427742f982fe067408180670a3a16f42b5800509fe0b6417c44ff8002136c1f284fd86460cc43fc42f989b60a9c533833a82ff00140bf84db000227a20f8c07307c9))) (q (q (ReplayFast.packedGroup 6 0x112c25b43c9879213b229ac09b1495092e1258249096d14ce121827c8a63072c0ed452f812a071a295c08d038d148e1e384ec81af040c06b4521834a071a28fc0bb013e076a28ec24304fd013e17b804e86030c8414a421d80d601a410e4187830e13b2079c08f01e60c0402d41218a5e048228bc23f0535144e015803e85f308e414542458ad60cea113c2f909be089a121c245048612da287c54114061ea20fdc4d708f507ce0f984ab03f5020e041851c86db12f41b6436b897a0daa1b4c4bd06d1104e25d8412882b12ec20a45038b6a15ea16dc5c505b514062de8a7289fb16f42b244df8aa2153a24bc58f0b190f962c7857c87c3163c2bb43df8b56167a1d1c5ab0b310e862d58594873f173c2cd439d8a9a156a191c5bf0aa90c462df853485f3172c26f42dd8b92137a16dc5c309bd0b162e084de8583171c26f400d8a060032141c4db073d086e26d83a083e3136c1d141b589b60e72000c001140106b61238992832700043a2417f80021d0a0bec0010e7d04b6000873c8247000439b40f780021cd206ec0010e610366000872e81ab000439440d380021cb204bc0010e75019e000874680c70004393404b81360312005c4f912f50026244818a800f010400281a50456087403481c6800b0014000804b000e002451f84e10466001400580010e6e1cbc11280010e6a1cdc2718a1f0e5206340ba86a68013001400080090097002c39d4009800a270c25784a503fa138400382330012002e04e8a37134d00264e180010e661cdc395872f03be089431d4007801628ac003800500021d043a480010e5e03f40d18a3f09b6022c3b3800901ba10bc24b815f00e20054074404180021ce2003c00700170004515873a800f001451589c300021ccc3a0872f0e56067c07e81df0e9200040d387670e86018c18980670a4216b429c800702ae048c094816f0e69001e0d3800a800b0014003878500961de43b68775044a138411981b100021cb44f18775147e1dcc271876f031605cc3164009834610fc2474007800a00243ec8007036228743c784e109ca136c3ed82dd06620fec3ee83930ec50026270804b0466001400487c50f26089428082c08013001402584e10466034c1688008804f04ac0a84009800a012c270823301a600240148027007e136c034806d07c9009e0bf87c90f2e089404b4009800a06c450e80050362012c270823301a6040c51f87bb05ba01b4038833101b20b1401381930a3e14842df85ad0a561584004848f011610bc21f804101ee0a2c3f484990fd9034e06a84ff00c9012e002804b01a600140d18a1a81ef0c6418987e881bb000439a80630e861cfc3a3819d062608f415289ee81a70014069804b80960192069c0050ece012c069408b865e144a025c5290122068c51f84e3038a27540c740058096001407b8784800b0014025877909c208cc3b880dd0eea1db404280fd0f061f94112808b0f0a0c94249848d035a10bc519408b8f061db4000872d0efe139426d84e109c61e041fd83eb0dfe0b6437e805f0615012e02580050fb2001c3d3808b01ef0cc453589da81171e3c07c87dd0636022c3ea87c3010a065c03385210b5a14e43da83250f86065c513408b8f1e1f741c984e109ca136c3ed83fb0ec5012e02587f50116001402580f7022a12bc25281fd09c208cc06e87cb0f321fc40818225010a0b6c3b580670a46168c2a581030f62077c10940f7800a012c07b87ca812f136c37483930ff9022e02587f5000a012c04587cb01ee025c096800100be1cba096c0dd044a040c26d83e500e613f40b58171138103de002804b01ee017c03240f789c208cc27280f50f32089426d87fd0eb60e4c076860e812f136c0f884e313da05aa045c0050096037408181b50f96086c03280f7011601d419187c10ff2025c28f85bf0a7e04b409487b0825b022c01384e509c6059c0b8805d060a262c24c87fe81ef001402584e104661f2c271818d0f8205f410d84e1000a08cc06e84db01ee0c8c1f083e7050503de002804b0f961f0409480dd020604b42df851f01ee1fe2096c53f02ce05d43ad404b809606b40b58171000a0374081812d0f8a1e4c11280850fc61512096c005009606b450484e3035a05ac0b7812d032200440b880dd020600043f18311066201d404582f90e6d0c4606e8103058a27fc17cc0010e5e27e41128544858b000427284db09c21cdc3c687c901160e4c03a832507f61d8c3e3404b94da012a0bec7870eaa1d3a025c00500961f1426d84e104661e4c112817d0583136c37483d50fe5012e025832509b6281c10d428382061394271818d01ea0b0409482f905060b143a5817500f6059c16d879a858b0c4414184e509c60894538874d05b200ac37282c506190c46000872f0eaa1ca217cc0010e6e0b46049899c8583040c26d87b30ea21e24076807b044a0484307853105b628e210dc4e1000a08cc06a805f01b31394271818d01ea036410d828307261e5c3aa87588507136c37486ad044a05d43a5421b89b61e343a987c901da0e4c30340d989b61ecc3a887890f7e03b411283930c1d035600084db0e6e1cbc1ef87ea8097012c00287a509b613841198787044a1ba41c9817d0f5d025e18989fc80830a74020404b800a025c06e84db09c208cc025817d0206035409481930a3e16fc29f816702e2) (ReplayFast.packedGroup 6 0xc2e02b830a8fdb12d40fa47eb898a12da3f4c2110da116361e2858c813f027c05084b68fcf0f2c2a747e586c60a0a3edc8a9101a0a9c453450386b20b641d483d50fb6140c1ca448382ca0b5c24147e3847e0a5a3efc40108fd1f6e1ea87da8eff26a42e3820f0efd1f7626184528fb70d644d147d784b61f5a3ecc20703b515b610282308acf159c2b647d784b21c1a3e8c347067e01d22d9c40b0b651e163d3801a8deb02fc3c2837d945a0df22a2c199011215120b3c19502cd169637a85a488c311a4230474d89de1d342e8460f874a183c4b54745806a009a1ccc33707310fbe3a283ee8f9b100424047cb817e22622c1c58308fd1f264bb896e8efb10143be4579814e03121f6c57907d91f1e038834c8f8b140c4b547c386520ba218fc31f05d11f0605b83868f7f0d641e789a28f7b06e424e47bb84e610a23dcc06d07c51ed60dc85c681831014214400d818200321a8c35112dd1ece008801904f916d620285b48f630ca41f142e185c20c3a0f9c0c303e50b86170834e8f331e6418647af834205a22e3c5c709911eb60ac87ab88ae114c19782948f2712143c947a987a615d22c0c24105d5140e28185808f4f130c20684b68f3f023402c47178e2e1c841d586248e2f0e941d886208de712c425486f28bcb0e942f246f382b2116a2e4c5c90c320ebc31245c9876e0ec438b4597876e179a2bdc5c90e69118612c87350de6165a1ffc79f0b2d0f961e984ee87c30ffc2304277885a109c13b857a86d3125c1f283e106aa0f4c1b447a5898607e239ec24d0e790d4e1a9836a8f470cac22d461b8c360edc38a411d823a089a047c08f00b51e7e1f089a08f070c7c173474f87a61d3c3c1479b848e0c9c173479985da0c7c187421f8236184203dc071043d014603d80508f2b01bc03887948f2f093c176479582de0064176479384de1bfa1bdc4bf08a10da61b4837b053e0fb23c7c577134110ce14384328f1b119c2d5478984de10aa3bac401130114de19785368eab0ccc3ba431185520c42027c07d009d0b7e18982de81c70444071410d87961d52051c0a302191e1e22f85a28f0b08442794783875a167a055c111015503ce01780f28aab0cb42aa4781866e0fb23bfc1b704651df623684d908a611440d781e5065a15544d984288ef7068c0b14779825605822e2c4b308ad127e24f85c509911dae234876a8eef130c14b472588d2119423587248eeb0a9c3ae47738986101422847718cf61dbe23186788edb19dc3b5c46b0d411d0612d82590cdd1c4e22f846908ce1c4a387c71108c61c3a055c0ab0e81170e1ad82828b67103400d42df84760bc416f4543826616ca247c0ab073603a2246c48d00e6123a1abc3a706ae0da2292c4ef07e725d44b743998b860fca071c39901c5059e0b385430a491da6242898682ab083c0aa476787f20fdc276422983720824114475d8eba0ab4157895a8ebb2534158894e8a8f206c40f829f1039143614f881086230a943ae4285842213c20aac50d09910416188854680a3065c0928179020a0144142851b140605523b2c99701ed1d8e42f82f510111b2e1d386ca8ec3234c15388d48b5713242d585ae8ebf076422c475d8542215a3adc405084d116623e847b080a10aa22ac459094e11523acc89f019623223abc2a312491d562448057061d1d4e1dd84ec8ea31d2c420474f8ae616241d683ee8a2322bc06588dc8647097c19185108e9b15cc2cf474b854e0ab449042038982080c3944749890e13b23a3c0cb11991d162d585868af315e44d1458f890e052c2c781da8e87101422b45798af2161a086c10d01851d061cb80e88e7f04d40ae473d849e12da39dc34707f5160e1ef85828e7300a4022473784b21cd620084128e670f141fd459b875a166a37fc4050dfd0636244805703190996132827300351cc611781b709391cbe4958849054624ca396c82911e20a8c479472b897e1ca627b84d88e4f0ed42cf46ff88de109237ec4270966076a37bc5c307dd0b162d582c4899b12e426646f592e613c2379c3e106d10c2e1e5830a8dd3100420a44cd94761332365c35706d51b2627580f4886b10d425b45d38a12126a0f0c1e10ba515ae2b582c0899712e426546c5835204cc0af46ad834616a2316c68d0cfa095c338413b89c204e609c813b096d183e2bf858907dd14960ca85248c0f02541a645cf863614022e5c0170b7a25b405d45c992fe132201cc0390a39171e24e85c58a1216da2e1c49705b9170618182fc815302a4074412982ea04a40b345bf8072006a2dec40b0b6b130c25b40c9821a028c06441c9865a0a620c2c18500bb023402e41c3839201ac0e143d787ae13ba2d6c1a5044116ae4b984ee8a9313742a445a387fe10522cfc35506d5166e1aa8a2306d6149c2e9459989ee13b22cac3c10ac10a0604e80e084f709ec009828085fb023c02e403380660bf4120827c8b1f12cc215458d89ea13b22c2c275085515f627c82308af7102400d457787c216e44b7456b8a4e0daa2b2c409080e006a1cfc39f0589158e1ad81b48ac313e4276455b877a07c22aac23f056a0a522a8c07b05ea00940284491864a12422a7c48906191536036806b0925039607080e5015606d22a5c1c500e60d2a2a0c377071514fe08980c28a7b045c1f14539812a071229bc017013e028414d8447888e)) (q (ReplayFast.packedGroup 6 0x1dcc202824b03dd040e26485b113a6171c0b9848082030ebc2cb40fb8fe6219207cc0f9020203ec08388b681f30a2c07c810311190a2e1458888810f0c4c04385bf048927ae178847e92eb25bc4ba8284821303fc084888e83df00a40f74617876e0ecc30b461b8c360ed41d9861887b70ee41ed821a8827098c409425b8766096c1ff841291d712ac259845291c327bc22d411d876204722c1c8e1093223120cec19f033a23aa073c0e703e104a60cb8128854b0a942c142678776099a2a7c2e30a9d03de4f580f68e770f0c39d45638776158a504c4a5095a123422b832f09b626645088004901b074c4064813877a204a3d3c1d10f4d1cee27c873a8e1b0f4c386412f806a04ba4e8c18113a10c6e18d82f107d60b7c2b380828ea31d444964a07894e12cc25689e4940b09bc18241af835e058a066c0bf019927fe1d689fe940711c43954369875a0da227fc4050e8613fc2284a0182b204f22b5c4bd0ad51afe25e86be93ff15dc2cf49cb939620f2467c8cf1146032c42449fd877a1214171826906191c2625d84bd0e1116962d2849a938b00dc4e2484583ee07e40d7884493f306940e280690b59225645e8895019620a24f9c2010a6127c616683488adb13dc2b6485784de0c8a42ac5ef0412180a359c20d0d65039e07080e7022206d2411c85705e6215206bc0d70c5a1a0a00ec01d0046009441149ef84960a524f6c011002a02ea316c62d01ae095433b4741816602b42d9451d806e147206bc7410c590036093800d01ad27a60e5878582461e124f3c5650296239a047c02f011d016e017805a93cb092c14b472586c60d844c4446988d2117c232867688d319e4234869e8e1f1c9438749e3802a003c0a8487380560112438c56508510cde19b849a8827096c20947bb880a11bc3dd486d806a0f7a066c4c9019a142c2dc46bf876a15aa307c6bf066e1aea1e7c3cf0c1d05d60ba887310da05cc43849e189ce08ba4efc34313191c7e1e9871e93bb01bc0af4905880e092c11f84e3085523a6244834a91cf121c215471387aa1492274c4e909ce0c143f0830c8617122418545018966129c0fa4179862e042c280417582ea24140bb88e882eb05e40ba88e68e1f1c4c38749db825610ea2e7c34b0b9e0d3c2448560908b04d40af42f9862a0a7c17c45cf86960f0c1a745bf81fe173a0a9c0950b7d000e422800302a5113e224844f096d1bce0e886f30f4d16fe0d38a18814f04e40b740a5814a029a07ec0fd0332140221dc2430b7d10d621d843493b311bc243845893af076c4eac03501751bb637582110d991b3e37682110d9d1a9635286a68eb31d6441f40db8332036a4e7c9cf023e046c2ee49cf8cce04642f349cd8126011a361c2110d8517ce104820b0be5160e153829f10b10e661d78398872b0b642c18394930f12244c349cb918e032c44e475d88ba0aa43ae45c5895617124e3c2a1105527161bb827e84ef121413b49c38956076a4d5c4850849156e1db82da8a9f005c1b0855b135606d2133c26705c6153a4e0c18f011a016a3a9c20d07620b6a2aec5290469154e2ae85528867130c0fe43a1836e0e820f7c09f0035057625b845b026a06bc0f7815c837700bc0304195803205720a0c48702961d6a082c487084d037623284328103138c0c580dc803f02040ca8127003e05cc0dd8105028113ce26d875287a30f44277437d86fa13ca17ec03105f91fb640f824100090cc61988a1086471214216407789521fb201ec02104760bd41918077007926ee1908298937312f41da82da936f26dc350845f0d4526de23384630d3d222e0ec823483db058c0af81ed02690c6627c8232851703f4445423d847a0c6414549b380d201c41a549ab822203824d3c115018d268e2438424835304cc0d4815c933f26cc015806b007d0c9e1938247053507ee16381fa8e63126c16f87de8def139c0c545a387621bda2c8c5a30b22164c10785a70e61262e278820f13151e1e1e3830e8a8b0c5c08585448b2313c42c8878687bf07fc29843a188020e841ef899f0829228624481c28b870eec2e14845810200f20f0c1e114451d1e450874710891e061d7878092a70a8c4a9499f8f9a04fc0b2818a932f0dc425b4993876626824c5c1b7045d261613886fe8fcf015c3f3497f89f21cca2c2c4850b09037e1df80de91a7121c4694977933200122e5c0190b951df625d86f6861312fc3be4307861213ac183496b89760b6a4a7c037133e02ea4a6c03704f924860c8818f037a05ba489c40704d61092488c4b3094e07da46ac4c308ad234e2048145084d1c8621886788b7b0f541e987208247072c2de40f7824603dc06a476584ea0c3a352c2110d49037609180050eca0372466c6510766194a3f2c1ad08a9037e06f87e4915306840b5463389da290c07a402d805a011207bc9cd0c6605d407b404f804a013a453c10f01d1217e07a8839013a283c01b80051083090400d4765939a1d9241cc019002a136c07489df00e2207e2968004903b07e429f81f4903706bc0af47b18f6207c2409c2e30609204641c89110546244a3f8c0ad13111fa626187f5096d1bbe3f486ee8c731fc431c480d83f2029e05384b68fff0a9415888408ffb109c20384090ff302b400d47f7839a073c00d47f583a2074c00d47f390260de442e47f1842219323f7c14b0321) (ReplayFast.packedGroup 6 0x1b841d885fe8cfb17a41db8682844f0464113467387a62292335c3d50e3d17f61d986d2875f0ebc36d83b30dbd0ebe1d783ad0db117860ed80b30fed04060808681076217822fdc1db13c627521c7c38f0db20edc2fe438f876a0ecc2fd434d871e0ed41a6446b88d6193a291c4890a45074e20281d28cb709ac2f5c1cd11010c463ae831110a60aac42d45cd8ffe210c154892c8aef09a44d54555831e062c046805a8a4b1b143d6435f813e02ea1a0c2090c5509e6135890c83a709d44d540a58b9a0f92015c02b068202941bf81d2814b21a41a0840508ba149427181cb0b6a0d7405c835f111a26240ac80a504f114964348405098611744c28913116e109445987ab0fea09d40ac888f0aaa24321a0c3410a33118c32d40df829e074c0a388c109b60ee42b0866b08c621842f58525079a037a1abc4630bd50d061ab81cb10d200ac26384e3071616d4261845d014a056428c872508460d0414789908683056c202877301260d042494519880a117406087bb048605cc4c8435790d2101426181cb08ba1d6c0a3814f02e60d5c389868886af21a428c845d0eb6053c0a387930986072c2028173084a094c2bb8357132619fa28cc4c310d211743ad8147039610140a78173084a094c23586710ce60e9c3c7445388c61a3a052c40509861d0c229829101490e3e33e83b70bc50d361d985e0849b121c3f7402b8056074c434824d04e221140ec8869049a00ac0e98271108a052c22e8147029e12c405b80b11182139c1c7802b091a14640f9806900e229fc118834d10f50e3e434824d0056074c1388845028e053c05888c1016e1174258848d0d5a057c40d89e1071e21ee4e78582908b11742148501880e21ea258c9ab094e12cc25684b1108a026c061806f02261402335c4630cd51e8603587a08f5b057c0d1818a8edf068c29c466f88c61a6c1d6868e871f01ac039834c83a711ac3b7402b90d2117426184050cde09341388429005621a41c7866f049a2614271845d080a09c421484c305aa0a4414787ad08a6029425a81d312451eb63378869049a09c41c7845d05aa0a3c2028429130a138c0ac814f111902962618a6d14220294219402b805600fc083854d08a5024e04984288aab0bac44444ff8aaa13fa337c4c707190bd617a866e84f31014261845d084e0304271827904d61eb4446492388ba1094271812e921b101413c888c91ff056c249438f88ba21a447f84c7071e1e4c1a6854d05721dca47fc321064a1dca303c60704690e3e202845d069226ac13a838e916f003c13c88b708ba244c21284b1095a129c09748e188ba0502460c45d04ca1594212489191220eb41d7867c9123224434545018812057c28042b7856e041c3a148b788ba10b421382790ac922ce439802d085921ee204888083db068c0f64855934a027a2d1c11b041a168a353c85510f6083435341518032004c0a8436386c625fa452c3d50e39226e2e1832901cd07c60e58a4081cf0d6c1dd80e7013a07c244cc745112f16740fc4891875a0ecc34047b980d21ee2447c4db06b612da446c96d0fd1024e04982d48b97004c2e54889800a079402048818172201a088c3e3022207c243dc20b10a921e619089ee90d3119c32c486184160ed42664823834e1152403c0b100351afe1aa86be8ff3056446a47f38d1a1d361d683d30e991c1604d81f880eb085c03a4617841626e210dc21b0c2e1c123eec20f09e11c361ea870c8faf015c1e580f483c302fc0f046e389f21dfa361c6c30dc51f2609c816c8ec70ec426546b586e202c42d984b68c2b070c460417790d222440bb889685eb0bd4179c61505e60bc443a461592460bdc43c45918b221d8c17882f7100d0bd643d893505ea2492306c4b1096a23822f9c5f30c1a083435a421b876a0ecc30a40e581ca086a388c48900ae063a1d0c50907421272385c70b0fae1c423b6c4851319143e0f281a88253143c094476b81661fe23aac1590fb9029605280c28b23208c401445f88be1642336c2a311fd037620180dc8ad70d542b5461d8296121c37e459791d20712005c4850015157e1198155879a05522a9c4f9046915462428a0487e3047c1f8452980ae12240c84519841e1f221f5c2a510c2254c4ad42f980e60882152c755054a2172164c9eb093508f61ea861c847308e4233876c84731dac33d412b84fe09f4242875a820f024c43940bd85ee009414f823905f2154c12f408787d6021a049c093017a04ac16482d3005600fc03585a903b2267c261866d03ae0afc294859703ee041c013805f0b7e05c4036829d142210bc228840b05ce24e4499823d0abe1464495890d0aa22202336c02b133e00fc03585a903ae076415f84c3012602f40fb806d146e19b450883e306f2250a336ca111265041e169854d020d18de25d84bd0e350d8e1e68524849b131c1c441ef911e2294112889882e7136c25b836306c2006a049c1730125048e126812281270764015803f00d6282c31b8093133e00ac01f806b0b52130c0e581f700f207bc205899b08a107be4cf802b007e01ac2d484c3025607bc21c88b48c6f267c015803f00d616a4261812b08920a3c3fa81f700f207ba049c02b007e024c29488b30932226a2dfc48913bd165e01f806b095a282c22842278422082c113428b8c6e06e43364173813628dc06141078986)))) (q (q (q (ReplayFast.packedGroup 6 0x152c22e833309f216922a5c0950a9516961198447841e169219ac141022e05dc39c81ff066a0ddc20e806707d602c406281d5087a0fac0338371088e165a2d6c48b0f3e0c1a2cbc64b017e22d221ec1ff140e13144cb441d84720764422433582ee11ec23e8405071a13e41bb8335035a110420e84e3000e222c22c441d83aa265a19ac33502fe04b414f817c866b002c1b881d5086a1a1c19a895d10c60a8c4aa4177871a0f0427c8739008213b40bb841d064208d41188095034a165a20ec739008213e41bb8235046202540d281c50b9e0c9439741778e7205dc1bb82ab8c3a107415882ab107d107642382ad125105de1c684f907821ce402084ed08f611f40058749083a107c17c81db0a6206b421e81cd009605b405c893f00c20bcc35d81770db915b62e6868482ef02fc0bb42f98ea2190c3ab8842822f0e0410281170e72010417c8205097e1cac23684f714da15b411a86810b9616b217cc3810ada081408b84bf0e561ce4020846d0d02172c02588ce822f12342b68647040a012c451856d022e0be44a1829906f30de449945cb87be21b40e585cb0286201a342c847127a0a9c498468189ee08142f5866f87be072c10b88988c8f08141ef81cb0982085410b85a9112d181625982508bfb102c206888082830e1c0a0838a88c302fc325438f8d0e0b6434b41f188ca1a8a0a0c20503e20e3c0a0872b0e521234255894503b600d405d8017052e24cc3bc872111f5050627c8205071e19c422e81410d0218121c7c205071e1cac394848d094a12ac0ed8873006a02ec00b82970e5e09f400589c4871f08140f886470bfa11b40258739008213e41aa868912fa19bc05f838f08c21b322fec4f9040a07c42fe84788c8f08140f8804b09f2191c236873900821a144be86888d0b1a14337468989f217aa323c6470d0b02fc36346818ae61c9a1ffc3b507fd19be13d80d7113d0ffe12c83ff0e6d191e24688a288eb1c3c23a89448c871d2c14f883e85f301cc4fd4117822e0be429e464183b600d44c7463f84e211bc0ec80c0886324cc47d8431128918b601b89c5002e02ea314c61f08f9187649e8843055e249230bc0b90d6917f625485eb846a27e411841f1840a0f7c0e584c100a2080c4cd89ed0142026c02081f103f212dc21c881a877f136c1df87488bcf179c1d586928bb30c9c182458f8e3a0eac311458580d605ba2adc55d131209da2a2c48508b20c8a235c2710b4d0ece24282691025096e12d854501be0ecc3da862884b7131c103825b0c5a037c1d984c90b62096c2a284c7040e161423584cb099216c425c86470bb210044c0855b075604fc31f864303b60ef42f5446b8c82185c2ec43b38a8a1b0212dc545098e081c06f85fd04b602dc2c7851904d2163c12984c90b6218fc23583b30d8d11ae2b989a108d5096e06f8545099216c44e985930c8e10044c08735027e094c05b84830c82096c31f45fd8a8a131c10380df099218742d886d70ae602dc2c785190daa094c13485fd1341187620084c9130216c409f859313a602dc39a86d504a6096c30e463782361ada316c61f0953052c254858e8c3f052c2c7865b03b504860a387d8810b0214090454592ea193205ac10d0616050c42040af816a02bc2b244ef8b8e26a427785450935187624186d28c23215405d460984121aa2303c9cd0bf30a8c42345d1890e02cc3fe4585841617e2280c5010b09169e05880b913cd13fe243891311a6220210fc4ff0232087c38042778aba09da2a7c40d0ea90ef61de854e8aef139442f455d880e15da28fc4b90c6d0ea627181918322065e522818e80a3072c4eb40238046014207ec2ef0c59000e0cb8002810b021407e439587520e5228cc7f10bc1120e38884830fcd13fe308811f0c4513764948931053e24f2254c0370a3d11ae4ba86c688c712a4306445384b2095c05f86d8875f255c4af82a310c90a064a5885105462522073c0e705ce01c4140889a874b1e4422a4363896e090c1b9894c86830e941d8861e8283169c2e8898b0939037e23580df10d205041a0848708ba052c216825304e2118c1b1868e868321a447081418a3211ac434834101be11741d7845309f20dfc0a080c104a60d8c329445392de16bc4b983e50cad0ebe06f83a78bb6083431543998c0e157416a434190d200ac22e84c7040e187406f83410c990d8e26e878e86a7182410686b08587182410586ea83030d4c25b40df8056037c2318649005611ac06f818105860dfc3c986410c7e0ecc26642c38056037c231864900560b0c06f818108d61e4c1d784cc863f101418f82e901260cac22a42c3830211ac23180df005612e405b86450bb2192408d8793073218fa0c0c0df08ce00ac32340df830202dc16184cd01be119c34c83b10bd10b0e235837f0303060406f8467099a1a3423383ad0d31060606f84cd08ce11ac34683b5076617a4341834312ea0d8c33440df858611ac0c0879301be0d5e05b810109990b0e23581810f26037c44884cc8303118c06f869b058613341d880b706ad037e235837f08d6133406f87931199037e231846b08ba114c1d383b30d2a1a1442b848501bd01760c0805c858719bc2664141878a05042b086ff094a13fc1614141828e050421181d911161dac2be81a5038a0244147809505a919fe00c824912e10b0e161897e8bff) (ReplayFast.packedGroup 6 0x35402e8205016e0e1c029857d0aa606944e8800d01aa017427b8205016e0e1c2a9804b079615f40d280f5021e1f441fd8331119d014e102857d0aa606941ef85e1003227243888a4f00a6071202ec00d01aa13dc10280dd078a15f402e80e30296111c1fd833106120d1a071c0b307be038a02ec00d01aa081406e8553015a02cc08b83df0396080c02e80fb0b6611e208bc00d0166035406e82050afa154c0d283c501c6017451080f481f70e0427b84d10afa154c1e280f5021e283c31984b70306111c0a883fb072e0d92071c2050afa154c0ed84af0b1a061452786c881bb1f0400640d5801a02f605b838a813310a400ec409080e1daa006c7390c9e045c0a08377028202f4102838d025203ec17780e3001a004400a88710472019c00c801d06e207fc06281cd01aa0a5c092830307ea13242d885b701ba0e8c04c84c5026a04e42c983af02120a9409e83fd082a0524405885d033e008c24f40d58912004400a887100320354181830102a604cc3b7815582ea18aa0a9c40d08aa1f5409e40d5891206f406a414985461442094c00d01c6004400a8871017a081411c8067003a088c245817101f613242db85af0a1225cc27740e3817a081423e80fb0282003423d89d908b2139c271841708ba07344cb8443027a22a4094400d82820ddc00640dd8b6e0e8c2d885930e6a026606e869e801b193c00680bd040a050408b80b101f208e403381ff01320e3409283331376038c0db849f01f5038e06280e30b95049605e814103aa081421e831081f302e443840998132193a071c4f90251035627c8311035a0c1c02c855f0e75026600680bd040a045c0608239071a13e43bf80fa80c30d74440401d817a08143238140801b050408b80bd040a117423e847b08b214044ec84e709d60e34006801d0a960fec1e685ab0de10076094867a801b02f4102847b028211f408b845909d607542718417017225b425b8443071a02c4287888104a210d411b850113b20184273842f08ba07fc06280fb02920034119815507f5003606a830f044608ac3d783fb0336038c07c800d003a209c092809903be055c29d8a5704250266426829f109d007615182ad0196236a006c153066a212c40a8833104e151c00e809901da00320a9c0cb0ec105262a58129935e08ca08bc1d9017b1ce40a48117017a0f7c34440d58fb605dc0df40bd82820ddc06a8141025202f408b83c106e20e040a484f9046a075c321815302fe0aac3b880670ac210643f5417f8292045c27c81410782054c3b682ab02fe0bd44df81a7036608ba0bfc7e5128a24fc17980df0e0d054e11c80670ac2122c18381ad0622193a094c0bd0282045c1b88381029213e411a81d703ba03540bf81470eda0884246824105260a640e481ad00e601b42b18169038a0bd4094859110ce037c343412982a604a406f82af05620e3c4a8412992b20ab448a890302522422149c48d06221dc44a2424193621ab41174221880a16d4271842482ff0e043a285a5091a11d206ac1490442045a05ec141022e0e040a484f9078208d411085eb08fa104420f847b0ac210bc2d2812d02fe035405e844502f908d64fa8234844313e411a8231034a14e20dfc50d101d06f612085ac829305040a483df03b612bc0de81bf09f20f044be874908f2193c11a837709f208c427c822107f6072418841bf8c3e0e3423c83fe837b05040a481db039a0f7c08b84f9070218a411a84b3095606f451e82930f55045e1c68117028105260a081bf0292052c23c83810e1e019c2ca81830aa509060d68310837f05240a1814b027e050423c82e1035a2204120838d037e13dc2448349062219dc22f867885c30b8432541bf871a06fc252872885c305040c18007037f175c1c64149828218c40d681bf0292050c4408017048225b41c084f9029618a411c80670b2a27a40c189e10c861f940d985cc837f18c40a081431102090432589f5037e060c0a1888105c20d2416b838d06ea13dc2cc84f3000204b40bf87c3053e1c340c942e1878e0b82318c6310aa618c4325c41d071918c60a58141030618c4395823900ce191e2ca838c861b0f1c18646318282060c0a5847d000e175e1ba8598883b081427b823487ff08144e1872886bf00dc1af433f8c6a175c1ff8630833f20c44e3882c8337066c0cf8906861f0cfc20e42e9861e0ba2321ca31136a08ba30ec017002602ea0c0c1d5030108860d289b30441173e2ad83488b8b0e9c265429391d6171414984928b9b102c22a89bf04a116960e584c303ea085c0e584c3112d143e220844b8496006a223c54b04691076417882b053e20b21f5c4f7068f191c2f5433f867e0ab415388fc867f19b448043359006202414f8804864320d414f883686230c441f54177855a0a8c456415382a60ab4158888482a7221c157888281f7050408b838d09f205dc0ff8739066a16941bb841d00ce076405880c503aa0cfc4be89b3068e03ec190844a81f702c427c806712fa023c0ff80c507ea111c0a9896112b20a8c07d4447831208cc28781ab143a11521a3c9bb0b950cfe1bb85a501620f0405c887103aa07fc06284f90e72107403384ed09160d1c19f85cd088e112e4f7844b0b2d111e19984f9088e08cc3b788230389173614c85cb8c96172c05f88ae8b970a1c35145a588fa0ddc0ec85a70a8a)) (q (ReplayFast.packedGroup 6 0x72c29880b3015a009c40e419b93da06060c0881b0e0a20720c0c1f703ea27742ce415d867e18ba070c015001e005c44683868143028c07083bb014104d61e3822b061902861ad813480f31e9404d881c80a3130c0e580510c8202843d281f7087e111421c807902b9059e0ac881c824f096c00fc0df003d040e12d80df0205042e147819e8207060408184c90b6e12241d04103899216bc4b98103024e042c1e886ae82171e3426485b70a12126c18b85af12e613c408585c7033202242d889d30af61edc3984127899216c42c986e90802040c00685af12e616dc28489d303360f5c3c685c70902126c1ec8089024e059a0cdc18107ce0a74177857b099216dc28485b113a61e342e3849b0e62022418b84fd0489040e26485b10b26100408186e8832f179c1d885e48303037c043813f0ee9021e0cb8087006606041614197830200cc33e84cc822b0f5408a41818ca2060401584c90b6216dc4e985090af610041644181810e096a07bc40d01ed05de0a585d082e709d4258416b88de0c7a09ec2cb056d04de0f681fc822b0d641ca408781be021a082c4c90b62164c39a84010b6e14244e982c90ca1021e082801f801a0a7411184c90b72142c2d789730b6e14242d889d30b26100439a86e909e2171c3c687cd0592007c0cc87df0936021c067410580661962080c073026d03de0e88a0081cf130c2a1816b13061f24039860c81c304542e140bb93660382034c27108de030202dc6c3050e1b3a019c1010016174400e88e700660b1c00640338202096c0e58531001602cc00e88e7098e02b42e880b70066016c23784c30f6614cc13e8841000a241410781e512f1016e080800b04b614c400e88e703f61742019c0b3003a239c05683cb00ae14a415487110aee03d40d0852f038e27a41858069091d002e26381010066169c47384ad0966129c202840900b60ab4005838880b7121c2928281055a016c0fe809b017600bc0cb824c80670404019800d08d627b4243827304de05dc49087a102dd00ce2638101006e121c01984ad0966129c202856508120a9404d825b0a4a0ab40fe805b843a272429080088067131c0808105027a11bc39c80330a02196c135837301ce096c2c085b5000a001c10e805b01ed00ce39c828113da253c26182af075200cc00289c9000e002209ec101020a131c163847a8203040405b80df027a10140b983df0a62130c0e6842b09c6121426485b10ae6073c466818082e704f40e680c104b611bc006413d898e040405b80df027a0f7c0b9801d055105ce0e788cd099216dc28485b113a615cc4d0836b09961284164819a827b0404263801d0552073421584e7027a0c3c12d413d898e037c08084c90b5e25cc2d88573016602dc32986cb0caa1314109817311521dec09e421384b60a4c3ee8318839f13242db850904421b9a0e6c253020202dc06f84c90b6215cc329835506d9040608081cd07be037c35384b9099216c410982da820307340e583770202130c202842b09c6265a080c377098e07340e783df0a02037c35381010995073e05c80b10aca11ec21441cd898e037c0e6825b001a1e4c15484ad001613242d884b9053d073617981cd0582073417981cf001a0dfc08782dd09761bea16ec5c905ba0bd624b82578c161ea437c41cf85e6095c0e786ef0432031410382f4839b0bcc12b81cd06410bce179830904b5073625981cf039a0034132842b09ce0c3e0ea85ea84af0c3c198861b021e095a160c51f0c36043c16085270bda1c9c3484331861e0bca190c219040e070c14586ef12150c3e32e87d9061300341d384cd02030dfc08042f588c22272179c0df069a1712174c0ad0396050c3b5843b02461f9a170c0690f8d0ac6297839b06150ab624389ed055a29142aa42ad93da0934156858500b50abe242840506be10aa156c18b0312121c0178610855312141548426823b082c08e42a98f1211ea090c1cd02410a4e06f84c90b6e142414942a588d611ec27f429f8c56195c3a985da8527195c19b86508503081c254426383b6050c44042578ad61a4212ac8bb1126032c41242418682163a05ac811016a0c8211ac62707621c8a119c9311252181c26e415782ae1c2a117c1d506c5085e3cc802f0fc20164182806d0f2d060e08f8182842716dc28482130f7a085a115c7e1060908863de86aa842f1b9c1da8602842717bc1da86aa830704642fa41498292084c08f862482a7054c35c81530305084e0a4861283bf09b43c341c5947e0e920dfc05704c616fa0dec3770c5906de14081b710960aa44a341b7855e0a8442641b391a20abc40c4141902e050446441a791b2237c151882080f701cc03d419f896a18120cdc6090dc9060e10585f682ef27040c5415782ae05dc38d417f8dce0844363417784aa096438c415784ae096438a4153841a082430941498236046438141418546232a09cc3bd003504d63d88282825316f44b3412582861daa08bc4e509b6138c00287ed05d1035623e80d4821f1acc30540fb83aa159425b40e386ee253a06ec1a30e7d035611c8066816b0ab4153890e80bb005c13f405391ae216406588aa801b1ce400680d5040a017405b83870afa02b402980b50296156c23683ea816b003406a805d040a02dc1c380b300a602b42be8553034a037426082170fa202d433740dd801a) (ReplayFast.packedGroup 6 0x5ca099c99902d504be1c2800c8257078425186f4824315c44b98284812308041c280008113022418b8090823300ac264409d898208040cf405187020874028809c822f09ec0ab8958822704bc09d818e8223080426081cb005a010428e40bb86fe02ec2e141098f8a1efa07fc1650f9903b6015812681d31e9c44040db8c420b6430c40c9880e10aa062c3d307dd021606489a70af20a0a03fc42f091901e608883dc809b22f408b804d133a20a2026c03b112a026c08488f90232013406280c3014601e403888b90a2e0c9c14c88f111ea0ae41c9831b11ed013608c803b021223e444a8293024203a4042864106ee23c43968021022623bc45c80ff00fe076c06d89f514fe05ec4378171033a03b402640db804203fc03f80db11d90216089806f052623e407f809b00fe076c05b8085018a0e2426081f4810b03ac47783e7078a15f407a81c111da089404240e9807603a2090c03b0146225208cc03b112a072c02541178a9a23ea084c535112903a62ce889481670814501800c8153194c1d68656814f12bc252820113e60a04020400b9312002a04ec4c104020602048c1790489007602b80b30fae027400e8987077e084c453883900de01c408b816f04e90076084801d09c21f5c04e8057014e024413489fd0fce1cf43ca80a8814f1f5c04e80b30a5203a429481a10fae007427080b30562029a00ec7d7013a046413b84cf003903a652980e8823304243eb809d00ae024413489fd0fce1e5407441098fae027405980570e2206340488a5313fa03a2059c177003a11cc006401d80ae121c0a580ad02ee0934388801d085602cc1378269001a11ec00d8023024204cc3ce857708c61fa207ec201098200345018383030103c634c83d301e217a407e857481e31a6407880fd8b0e25cc1f240f18d3203c41f283f30d4103c634c83d301e21e0434140f18d320f4c078867701fa1a3408484f70cd20ce41f285d5092e0fc2084c4890e72079207ec0f10cee0da42ea83e481e30e0c3f940e392860de445140dd8856138c25b40d18aca26aa055c39107b9029625f827c8133052c019409581be171a048c14d028a006a046c4a7096604dc488408385a2246c39c802905a600fc48e80910932242a03dc4850f11014e029856705bd014e18982f1010500060068207000212fc02984ad043200140d684d706f6115c19581b1032a14b202dc191031602342904053801a081c00081d503b2014c26b84d5016602dc25f8741096e19fc0958387018212fc03d874100b621e41bd81b11439016e00684bf0166163403d805b016e14743a084b70cfe2644052837b013206c44df8493012a0c1a052c9ef065a1cca04cc0b70cfe26443a081a90b1a0dec0d8848b031226fc249809581e20f6a02dc8a101ba068c0c281c7012a016c399407b8e8212dc33f87aa80b702ac3644053809607540068207000212fc26b84d5014a185c0de8739001a18741c3805b00a60c0404c40538c3a1ce40068311052a0cb403d83fb07860ee406b85db00a6034408c863b0cc2140c33240d18c7206ca052c1d901c6030204bc1c30a5e0254084405b870e003402d80e5034d016e10d870902d9008e03980d08003003401187390432001416b809700b6000204cc2190c7206da011c0a50132008c006820703aa02dc269851c8047029404c81d9001a081c05b873902ba0e1c0ea804b0046039426989e5091a03f2084c07311d103f623c8469043206dc36786ed00a60a1c22988b0804705742348739016e11e4006820703aa012c269838713ca163401181af036e05fc376825900a5008e23480b7070e1ce423c831107ea0ebc084800d0386014c06b80fd03a20c0c10c802282bb057405b800d040e012c1c38739016e039423c80d708d2014a0aec00d0386012c31784790c7a197c23481b90f95029604c81bd0149039627a897c80bb003c02e40a583b2029404c8387001a081c26984d508f2075402587390c3a27b44f2816104160c441fa83f702ba25f44d9840f0f0612dc072899082bb0e1c4f2847906221d9c1fa800d038611a41d7810900a6035c07e830302ba05d40e881690356008e0db825503de008a0e8c1d10cd107be0f78225019620ea117c4bb097a1a32011c8c311ba22fc011886a84170e1c0068709034e25f410d816c834f17cc2ef86bf0ce1029600682070702134c04c81d50e72279424680a5139e069a052c6770bbe197c33a84bb04160ec40524227817e19120b6c00d0bbe18f4113865e81330264006820702da13542698769003a08ba0b6c099001a081c26a80e386ee038c15683868133003410381d902da135c04c416d83b21ce40ea800d040e135c269842d08520c8c4f28487081206ec0e1816d0432193c0db86a50d9e11940ba42ad890a25ea154c0bf0c750a8e43b8801054621d214fc48d07ba16f44a1429391e60c7447c4281807e041c4d681f484fb11b426c42758a5e0632115c58311c9024e50e8092822b1a8c20181148447052c2984221839613040c080b1039a14c20f2c3c909e60792101c4730405045634381150d2d087626084f509b1084e1e584850c6507ee4db84770516070c0f6c48d122d01e62618078839f1a741d885ec8303072c0e78181028614c20f2c3dd0325074633182590cbd073e0e5819f0335073640e89b10b5207dc03780c2833f))) (q (q (ReplayFast.packedGroup 6 0x56c049801188de101426182650fa6027a001c46f001e1e4c148828f089a0ae4026893d053a10440ee82b5057e24a442382e7004224dc11d82f10992097c2db8559073a1424282851500061272007c46f1289001e05681cc800b193c0088201006e00e40ec80430ece0fe4002800f000e11ec006809707ee00b43a48033017a021a019c48d08f60fd408b80b1016e02ec08a402d891600cc14581ec800f003419982ad12fa07ec26485d30b6d00160068039002200dc0218767012e0fe40ec8201000a001c18182ad12fa00b4073823902a9011626188d511fe1142003c4c30072004401b80430ece07641008007039601144cb838a808b003404b840d08161014245847d038a1dac0478188808700440ec8739040200140038311001a11f422c8033090e0a2c0e180b480731ce4271801104020014003817d025a0a843af8066806f0044100838c805b151423e401d829200cc00c4011800a001c00e81410a6200d40028007003a0be4020802d054603cc01b80110f8227da008c531003a0104002800705f200b41518039006a03cc01b805702c2004201cc03501e60d2401bc3f90ece061c2e0402d805a010c01b801d0082010c01c8049078a03d405b80a30716027407280d680871f0401cc02d002300344e78011006f0074002800705f2287401b4011800e001400e8051002100de00e8041000a001c17c85310ece107c09d821d0ee6003a016c005000e007417c804100d601cc01681610ece23a41a58005000e007417c83f90082072c15685fb07020042016c07300d60014003801d05f20d3c039806b000a001c00e82f900821d9c474834b000a001c00e82f907f201043b4809d002311f411c8010803b21cc2984011925217e449840058022001c0e5802d006e130c01c84050086079c0f58743000a10842da824306c60dcc1af801d0ed6039c07b4043880a130c0e580410b6a072c12183730a320d7a002c4ad0fda1e8c0024039806e072c01680390986035412189c48073130c01681cb04020444020836f0bfa12da01bc0370296150201bc02d006e00442a08007040208742b6809b0b9d00de23d842113e500660a48015829a03ac10f401186ee006401681cb0082004426187a502b2076c4ed8037002a017401c841b043a038201bc159098600b402081cb13b60e2c00ac1cb04f2040a008c1cb002207dc26085408023072c2a084c103f226c44f9400f805607c2003c00700220054007823f005a010c3bb81cb006e112a007c23f005a010c3bb81cb001a003c53487e3020207f40fb8449040222341c540438eee072c0068041012a07f40808076802b001c04d801480230044003401594d201c40614011802a004411f837704fe2624298801984020e2a003c0470026072c00c8247000e001400b82490f0a0a64039816f008e006400b81cb0492004c1238007000a1e1414c807302be01c40f9806d1376072412584c1001a0e2c1c683c1016e07641fd81c70dee13a4043865c800f011c1248013002e072c02280070086092c3c289bb00fa0aaa003c2470032072c0f4824b000e27240ec8080811b153c4404047808e00340808294808f0a54038859d008e08041c581ad000a0a5c3bb81cb03fa0dc422740779426207a023c30100ee011c036829480ef0a5c15580410eee072c0988437088a203403b853f0f4901f6260844108f501a6123824f08b5013e324869b017e07841e984a306f900961b8837f004a16f401283cd04e20dfc05b846b077606d4050804f05c60b94123806903b201f44c2846f09ce0e640a4828b0c2901f624680e280d30dfc01283bb079a06d405b82d700d21a8c201847f05ea1682027c3bb004a0f340da82d7016202e405b846b13121fdc280806903b605ac351840301f611fc0a98171073d009605880b90aca09c41bf80b708d6036c26d80a1004a26243fb806901ba076c24684c501f607a4046814905162312012c2710162036c05c8565016e009428080f900d205ac169848d06fe028405b846b119e03ec087817105890096138837f01420eec05b846b08220764012804f04a20a3403c404f86fe1ee4172816d07c5009611b83bb06fe0a741b381b50f9e249c1718247037624bc43e802504c2155c28d856f026624ec307831500fa0bdc02785a3067504ce167874681b709c41bf80b70e2e02e42b2846b07ba04cc4c4850101f201a4175848d13e2258c3fd896501b60b14106860e82670dfc1ee80b70e2e11ac099848d0ff6043c162413384e20a3c099825082e302dc235837f02920a2c0e1878a81f707fc006835b09b618fc26280b9016203ea0b6c513014229b4467416b8c360dfc2e4416993d211da0b2c3dd0cd62502081c01704c6278a075c0eb016e040a075c0eb0bb5040e00f8127020608243264103805602a426540eb81d6040c0b2820d005604fc26580eb07620f7c4e78667023216ec26f822882cb03ac081802b0ee901d610a807482af11ac23b4043808226b4021408d811a055a0b0c06b149900e6210803882bb065c06f83d3047a057410684ca82bb0f5435e415791ce070a0a6c1830c6e17c206bc27b01ae1d62062c11b0189025626d858b12ed022606f84c9012a13342db8763135216ac0cc83b70a12022424d414b8402088207ec00d040603f2099c7930265051620687f882770a74119413783a6) (ReplayFast.packedGroup 6 0xca44518933125624fc49c82890042014c17882df0ad2155c0658019003615243be4029800e247a013c2bf119d007e004801f034a107410c801e801b003410c401f80de001c041801e800f0024107800709ee08c2012c0fd0011001e004820f0c7213040e5800503ea07dc003815908e20e0c4f98641006a1674056876b0b6601c41478044800f002431c81cb041e13040fb80090296002400281cb0982000c239838300a2139c37e80070c81008e0118027004a18e2011c023004f04bc0044023804a0864011802580120e1400240238012012c1c287391395007e06389ca803b0f4c108812a80370a7412f4019853a097200ac2a70c9d004e1b0865480230134002400b87620312004c65d0012004c04c80b7074e00e4005801107ce0d5a009c01113fe194a008c01104b600243268099023216dc284802b0f7a18aa004c0090cb1004632b80df0dc500262338105001200e400584c70022187400581bf0711002609380390016004408c85b113a6164c01584890822131c20087350dd2094c09f848313da064402a801b01fe072c04d848903220f7c005800900b614ac01181a3086611dc14d838906860b5402f85be8023007c315864d01da049c08c85b70a121ef2007c3830009002e1c1800f06fe004c09380b70016195413683c7002a0904008896f0b6215fc00c84890cae0d44199830505ae25a200cc96f0b62090425c835305b500561bf800b07ba004c05b800f04da1e4c24282a50a0213140a3814f110225b409a824f0aba075c0ae82d3032612da009c37f016e002c32a800f04da0f1c38b80250b7a195c00a8489021e0b1425d8012802b0d6400a82d7060a0ccc1f686d0802b04241e7811b0c0100462de81270ce5002e05b800b0f260dfc0078011002a043c00c8012802b0a740938353002900660e7896b0b12095a00ac0df099617fc06680150112188a00ac3e90b55004e3918627046a0312008c00f06fe002c3c9865d024e03c2005c011059a004c1718477016e02c4005802480270f1c2a8847680230dfc13683c70026017c00a801105a900561bf835b078e0cf417d80790ac5004e1ad84db001e0f1c05b80b901621314009848909da099c0898138802709b405c80b101a20f1c05b800f010a0dfc4db80130972132409385b10c6a1a643a985e8802712342cb400f801e0d0c0098015003a009c26d835b07060b340e580b7017202c43c28019136e12344724027816e0074009804d001e0d0c0098015016e007400c8345133a036405880b9059a0dc44f483dd136e01740fd401d801e00740ec826d059a0c8a00ec00f059a04da00ac013001e0cf41a2826d017202c41ef81ff002a0b3406840158e8a01d40f98a7f0459004e0078343068a02dc05c80b108d600fc1c1801307be07fc09f81430082018409c89e9059a0f744db829f008e25041f08672802713ec29189cf01b1003e007848903be017c136801300760b541c181568027003c24481df00aa017c136810d002601241c183dd0162072c32a83710f0a287c0698063032616f401680d9023203bc01b85b08027003c24484db06b6104c074401186b60c9c2b1832d00f1003e008800f06fe0e0c1ad84db0396140405b83df017202c40e180190f0a123423b822a8023003c1c1835b09b600d40e581d901621e14246804307662622007c011078e004c007855105da01b400a8031016e016200ac48504da0f1c03d80af042d004e0088015070600a41bf826d0026266417682d500e211dc2ce801d016e006406c86f3110100760e5886d07be07fc01387a480270044014826d078e0c142718013003a03a403082bd0de50076009801100520232009c26d0066004400a838308ee0b5414d806d005d004602b801507060dfc00984850022076405b803d07ba28340ae80178b3a1d1a009c35d0026005c00a8383005209b41e3801d060a266412782d508ee130c034806703c6019425b4067808227a200ec15100ae0d741c1802906fe09b427182ff00ce11dc1ef81c3016e007411540678026005c085878480af0d740098017002a0e0c13683c703be003c18384e3133205a416a4015870600a41bf805704da017c18382ed002600fc4ca83c705a61e5c4cc800f008a26dc4a280150251015e036899c80530e0c014826d078e015c0ef800f060e138c23b832b02460bb202bc54d005f02dc4de402984da00a416a83711332022c0198a09005e14dc4f4848c805300a42a6803e807709b41e382b90bb1005602f805709120dfc24281ff007604642dc850b019e02dc00a405d82ba238a02bc2cf03bd014626084d880030014000404d839608041c185fa80930dfc002404788ee0592021c9b708ee251201ec025000900e6006800504b500de1d582da806709b4183402d87a608f2008c26b0191003e2428764800714c4202846f0006109427184c3001e0044147809f131100460ad846f080a024c3b9400f88de1014001842509c614c4261880d0e860a3c4c4400388de0ad40018273098610140a28531027a0104211809f1181000e298846f0006003c0088325080a0112008c40508de000c46a8107028a004416a400388de000c3c9879b126e00b449e8405056a109449484e705e20294343402d88de1e4c14e840508220aec15988470182268c49482fd007a21fa001c00f00061014237814511aa)) (q (ReplayFast.packedGroup 3 0x72c00389f3006a029c05680050982008c0e68167103a000c2388507020e0494174878508760a3c00982d501560f541708016800f0054006800f004a001c0088223045e006400585dc803304742cd85e280230024007800d039613040cd8009001a00140018010801f0024007800c802b008c32b400d802a0034003802304320024059804e802b008c00a800d000e013a00ac009000e02cc011804b113a089c154811f118d003600c800d003e001c48f842f002a0cbc24a4015800e1ce441e842f12320054248891a8033002400f842f02c6008c1c180a900fe012c014802708620b4c16382cd1092038c1e680ab0a7a) (ReplayFast.packedGroup 2 0x16000400380050e9a000a003c009000e000434580a90c8a04842cf400980120004003801d0d8d002608f874e800b00143314003800a199a000c00907060004001400b80120244001400780120804001400580120814001c009001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16882 : (runProg 6 (evenMask 217) (s16882,get4 s16882 0) p16882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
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
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h29 h55 h63 h64 h74 h76 h80 h84 h90 h93 h94 h107 h108 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4133 u20 20) u29 29) u84 84) u93 93)
  have u67 := (R (R (R (R Z4134 u20 20) u29 29) u84 84) u93 93)
  have u5 := (R (R (R (R Z4135 u20 20) u29 29) u84 84) u93 93)
  have u69 := (R (R (R (R Z4136 u20 20) u29 29) u84 84) u93 93)
  have u12 := (R (R (R (R (R Z4754 u20 20) u29 29) u76 76) u84 84) u93 93)
  have u43 := (R (R (R (R (R Z5106 u20 20) u29 29) u84 84) u93 93) u107 107)
  have u53 := (R (R (R (R (R Z5111 u20 20) u29 29) u84 84) u93 93) u117 117)
  have u56 := (R (R (R (R (R Z5112 u20 20) u29 29) u84 84) u93 93) u120 120)
  have u54 := (R u62 (R u56 (R u53 Z2774 53) 56) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s16882 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6721 u28 28),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u90 Z1424 90),(R u57 (R u53 Z2512 53) 57),Z4964⟩,⟨⟨(R u7 Z340 7),(R (R Z7000 u28 28) u55 55),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1764,(R (R (R (R u53 Z2741 53) u54 54) u55 55) u61 61),(R (R Z5141 u20 20) u84 84)⟩,⟨⟨(R u7 Z716 7),Z7613,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1965,Z3322,Z5632⟩,⟨Z1114,(R u108 Z2280 108),Z3737,Z6276⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z6792 u55 55) u80 80),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1605 u93 93) u127 127),Z2602,Z5034⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z7254 u28 28),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1821,(R u57 Z2945 57),(R (R Z5181 u20 20) u84 84)⟩,⟨⟨Z782,(R Z7741 u28 28),Z782,Z782⟩,(R u71 Z2010 71),Z3385,Z5821⟩,⟨(R u71 Z1158 71),Z2345,Z3808,(R Z6400 u55 55)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z6841 u28 28),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,(R u65 Z1692 65),Z2647,(R (R Z5092 u20 20) u84 84)⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z7434 u28 28) u80 80),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,Z1854,(R u121 Z3048 121),(R (R Z5418 u29 29) u93 93)⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R Z7766 u28 28),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,Z2061,Z3521,Z6008⟩,⟨(R Z1229 u84 84),(R u126 Z2386 126),Z3873,(R Z6492 u55 55)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z6876,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1736,Z2668,(R (R Z5116 u20 20) u84 84)⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R (R Z7482 u55 55) u80 80),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,Z1898,(R u126 Z3195 126),Z5488⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z7832 u55 55),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u121 Z2126 121),Z3645,Z6200⟩,⟨(R (R Z1364 u28 28) u59 59),(R Z2451 u127 127),(R (R Z4910 u20 20) u84 84),Z6612⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6726,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u62 Z1515 62),(R u121 Z2542 121),(R (R Z4973 u29 29) u93 93)⟩,⟨⟨(R u7 Z344 7),(R Z7173 u80 80),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u43 Z1779 43),(R u126 Z2818 126),(R (R Z5149 u20 20) u84 84)⟩,⟨⟨(R u7 Z723 7),Z7680,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1973,Z3335,Z5666⟩,⟨(R Z1123 u94 94),(R u108 (R (R Z2291 u76 76) u107 107) 108),Z3759,(R Z6304 u80 80)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z6808 u28 28),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R (R Z1632 u28 28) u64 64),(R Z2610 u122 122),(R (R Z5058 u20 20) u84 84)⟩,⟨⟨(R u65 Z430 65),Z7267,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1828,(R u121 Z2956 121),(R (R Z5224 u29 29) u93 93)⟩,⟨⟨(R u1 Z823 1),(R Z7746 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u71 Z2018 71),Z3441,Z5956⟩,⟨(R u71 Z1167 71),(R u62 Z2356 62),Z3829,Z6420⟩⟩,⟨⟨⟨Z247,(R (R Z6847 u28 28) u55 55),Z247,Z247⟩,(R u65 Z1700 65),Z2655,(R (R Z5097 u20 20) u84 84)⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R Z7445 u28 28) u80 80),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,(R u108 Z1859 108),(R (R (R Z3092 u44 44) u59 59) u64 64),(R (R Z5423 u29 29) u93 93)⟩,⟨⟨(R u90 Z907 90),Z7774,(R u90 Z907 90),(R u90 Z907 90)⟩,(R Z2077 u120 120),Z3575,(R Z6028 u55 55)⟩,⟨(R (R Z1234 u84 84) u120 120),(R u126 Z2393 126),Z3878,Z6524⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z6907 u28 28),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1744,(R u56 Z2678 56),(R (R Z5121 u20 20) u84 84)⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z7520,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,(R (R Z1921 u69 69) u117 117),(R u126 Z3202 126),(R (R Z5513 u29 29) u93 93)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z2157 u44 44),Z3665,Z6224⟩,⟨Z1374,Z2458,(R (R Z4915 u20 20) u84 84),Z6636⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6759,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u63 Z1560 63),Z2560,Z4985⟩,⟨⟨(R u71 Z366 71),(R Z7205 u28 28),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1797,(R (R Z2874 u117 117) u120 120),(R (R Z5155 u20 20) u84 84)⟩,⟨⟨(R u71 Z746 71),Z7707,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1977,Z3352,Z5696⟩,⟨(R Z1128 u94 94),Z2295,Z3775,(R Z6324 u80 80)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6816,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1655 u80 80) u94 94),Z2623,(R (R Z5063 u20 20) u84 84)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R Z7277 u55 55),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,Z1837,(R u121 Z2961 121),(R (R Z5229 u29 29) u93 93)⟩,⟨⟨(R u65 Z847 65),(R Z7752 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u71 Z2023 71),Z3472,Z5976⟩,⟨(R u71 Z1174 71),(R u62 Z2364 62),Z3859,(R Z6448 u55 55)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z6854,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1706,Z2660,(R (R (R (R Z5104 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨Z599,(R Z7453 u80 80),Z599,Z599⟩,Z1863,(R u108 Z3105 108),(R (R Z5429 u29 29) u93 93)⟩,⟨⟨(R Z913 u84 84),Z7803,(R Z913 u84 84),(R Z913 u84 84)⟩,(R Z2082 u120 120),Z3620,Z6056⟩,⟨(R u121 Z1276 121),(R u63 Z2404 63),Z3882,(R Z6560 u28 28)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6980,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1752,Z2700,(R (R Z5128 u20 20) u84 84)⟩,⟨⟨(R u74 Z683 74),(R Z7589 u28 28),(R u74 Z683 74),(R u74 Z683 74)⟩,Z1925,(R (R u63 (R (R (R Z3233 u55 55) u59 59) u61 61) 63) u64 64),(R (R Z5530 u29 29) u93 93)⟩,⟨Z1076,(R u108 (R u74 Z2166 74) 108),Z3707,Z6244⟩,⟨Z1384,(R (R Z2479 u44 44) u64 64),Z4924,Z6656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6784 u80 80),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1601 u93 93) u127 127),Z2593,Z5010⟩,⟨⟨(R u1 Z398 1),Z7246,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1816 u67 67) u107 107),(R u56 Z2897 56),(R (R Z5172 u20 20) u84 84)⟩,⟨⟨(R u12 Z770 12),(R Z7734 u28 28),(R u12 Z770 12),(R u12 Z770 12)⟩,(R u7 Z1990 7),Z3373,Z5741⟩,⟨(R u7 Z1137 7),Z2336,Z3789,(R (R Z6348 u55 55) u80 80)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6834,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u1 Z1663 1),Z2643,(R (R (R (R Z5088 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R Z7322 u28 28),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,(R u108 Z1849 108),(R u62 (R u57 Z2966 57) 62),Z5245⟩,⟨⟨(R u65 Z854 65),(R (R Z7758 u28 28) u55 55),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u56 Z2047 56),Z3501,(R Z5992 u28 28)⟩,⟨(R u56 Z1197 56),(R u126 Z2377 126),Z3863,Z6468⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6861,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1726,Z2664,(R (R (R (R Z5109 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R Z621 u5 5),(R (R Z7467 u55 55) u80 80),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u53 Z1879 53),(R Z3119 u122 122),Z5454⟩,⟨⟨Z958,(R Z7817 u55 55),Z958,Z958⟩,(R u57 (R u43 Z2095 43) 57),Z3639,Z6092⟩,⟨(R u90 (R u74 Z1328 74) 90),(R u63 Z2417 63),(R (R Z4906 u20 20) u84 84),Z6580⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z6995 u28 28),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1758,(R (R Z2715 u84 84) u120 120),(R (R Z5133 u20 20) u84 84)⟩,⟨⟨(R u7 Z707 7),(R Z7594 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1951,(R u126 Z3306 126),(R (R Z5570 u29 29) u93 93)⟩,⟨Z1088,(R u43 Z2207 43),Z3716,Z6260⟩,⟨Z1391,(R u108 Z2497 108),(R (R Z4952 u29 29) u93 93),(R Z6688 u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6723,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1427,(R u57 (R u53 Z2518 53) 57),(R (R Z4966 u29 29) u93 93)⟩,⟨⟨(R u7 Z341 7),Z7011,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1765,(R (R (R u53 Z2744 53) u54 54) u61 61),(R (R Z5142 u20 20) u84 84)⟩,⟨⟨(R u7 Z719 7),Z7625,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1966,Z3323,Z5636⟩,⟨Z1115,(R u108 Z2282 108),Z3738,Z6284⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6798,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1606,Z2605,Z5036⟩,⟨⟨(R u65 Z424 65),(R (R Z7256 u28 28) u55 55),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1822,(R u57 Z2947 57),(R (R Z5185 u20 20) u84 84)⟩,⟨⟨Z811,(R Z7742 u28 28),Z811,Z811⟩,(R u71 Z2012 71),Z3386,Z5841⟩,⟨(R u71 Z1161 71),Z2346,Z3823,Z6404⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z6843 u28 28),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,(R u65 Z1694 65),Z2648,(R (R Z5094 u20 20) u84 84)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z7442 u80 80),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,(R u108 Z1855 108),(R u121 Z3059 121),(R (R Z5419 u29 29) u93 93)⟩,⟨⟨(R u90 Z895 90),(R (R Z7767 u28 28) u55 55),(R u90 Z895 90),(R u90 Z895 90)⟩,Z2067,Z3524,Z6012⟩,⟨(R (R Z1230 u84 84) u120 120),(R u126 Z2388 126),Z3874,Z6500⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z6877 u55 55),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1739,(R u56 Z2671 56),(R (R Z5117 u20 20) u84 84)⟩,⟨⟨(R Z647 u69 69),(R Z7486 u80 80),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1902,(R u126 Z3197 126),(R (R Z5509 u29 29) u93 93)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z7841 u55 55),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R u121 Z2128 121),Z3649,Z6208⟩,⟨Z1369,(R (R Z2452 u107 107) u127 127),(R (R Z4911 u20 20) u84 84),Z6620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6729,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u62 Z1516 62),(R u121 Z2547 121),(R (R Z4977 u29 29) u93 93)⟩,⟨⟨(R u71 Z361 71),Z7179,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1788 u3 3),(R (R Z2821 u117 117) u120 120),(R (R Z5150 u20 20) u84 84)⟩,⟨⟨(R u7 Z725 7),(R Z7688 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1974,Z3337,Z5670⟩,⟨(R Z1124 u94 94),(R u108 (R (R Z2292 u76 76) u107 107) 108),Z3760,(R Z6305 u80 80)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6810,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1637,(R Z2611 u122 122),(R (R (R (R Z5059 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R u65 Z431 65),Z7270,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1830,(R u121 Z2957 121),(R (R Z5225 u29 29) u93 93)⟩,⟨⟨(R u65 Z840 65),(R (R Z7747 u28 28) u55 55),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u71 Z2019 71),Z3443,Z5964⟩,⟨(R u71 Z1169 71),(R u62 Z2358 62),Z3830,Z6424⟩⟩,⟨⟨⟨Z267,Z6848,Z267,Z267⟩,(R u65 Z1701 65),Z2656,(R (R Z5100 u20 20) u84 84)⟩,⟨⟨(R u12 Z551 12),(R (R Z7446 u28 28) u80 80),(R u12 Z551 12),(R u12 Z551 12)⟩,Z1860,(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R Z5424 u29 29) u93 93)⟩,⟨⟨(R u90 Z908 90),Z7780,(R u90 Z908 90),(R u90 Z908 90)⟩,(R Z2079 u120 120),Z3610,(R Z6044 u80 80)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R u126 Z2394 126),Z3879,(R Z6532 u55 55)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z6944 u80 80),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1746,(R u56 Z2683 56),(R (R Z5122 u20 20) u84 84)⟩,⟨⟨Z652,(R Z7568 u28 28),Z652,Z652⟩,(R (R Z1922 u69 69) u117 117),(R u126 Z3207 126),(R (R Z5515 u29 29) u93 93)⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R Z2159 u10 10) u44 44),Z3689,(R Z6232 u55 55)⟩,⟨Z1375,Z2463,(R (R Z4916 u20 20) u84 84),Z6644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6762,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1574 u29 29),(R Z2581 u54 54),Z4989⟩,⟨⟨(R u71 Z367 71),Z7213,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1803,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z5165 u20 20) u84 84)⟩,⟨⟨(R u71 Z748 71),Z7713,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u7 Z1981 7),Z3353,Z5700⟩,⟨Z1129,Z2310,Z3776,(R Z6328 u80 80)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6821,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1656 u80 80) u94 94),(R (R Z2634 u55 55) u59 59),(R (R Z5065 u20 20) u84 84)⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R Z7286 u55 55),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,Z1845,(R u121 Z2962 121),(R (R Z5233 u29 29) u93 93)⟩,⟨⟨(R u65 Z849 65),(R (R Z7753 u28 28) u55 55),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2030,Z3488,Z5980⟩,⟨(R u71 Z1175 71),(R u62 Z2365 62),Z3860,Z6452⟩⟩,⟨⟨⟨Z288,Z6856,Z288,Z288⟩,Z1712,Z2661,(R (R (R (R Z5105 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨Z606,(R Z7461 u80 80),Z606,Z606⟩,(R u108 Z1864 108),(R u108 Z3107 108),Z5432⟩,⟨⟨(R (R Z938 u3 3) u20 20),Z7810,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,Z2083,Z3632,Z6060⟩,⟨(R u121 Z1277 121),(R u63 (R u43 Z2407 43) 63),Z3883,(R Z6564 u28 28)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6990,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1754,Z2706,(R (R Z5130 u20 20) u84 84)⟩,⟨⟨(R u74 Z696 74),(R Z7590 u28 28),(R u74 Z696 74),(R u74 Z696 74)⟩,Z1928,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R Z5534 u29 29) u93 93)⟩,⟨Z1077,(R u74 Z2171 74),Z3708,Z6248⟩,⟨Z1388,(R (R Z2480 u44 44) u64 64),Z4925,Z6664⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z6785 u80 80),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R (R Z1602 u93 93) u127 127),Z2596,Z5019⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z7247 u55 55),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R (R Z1817 u67 67) u107 107),(R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64),(R (R Z5173 u20 20) u84 84)⟩,⟨⟨(R u12 Z771 12),(R Z7736 u28 28),(R u12 Z771 12),(R u12 Z771 12)⟩,(R u7 Z1992 7),Z3375,Z5777⟩,⟨(R u7 Z1141 7),Z2339,Z3801,Z6356⟩⟩,⟨⟨⟨Z141,Z6837,Z141,Z141⟩,(R u1 Z1666 1),Z2644,(R (R Z5089 u20 20) u84 84)⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z7409 u80 80),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,Z1851,(R u62 (R u57 Z2970 57) 62),Z5266⟩,⟨⟨(R u65 Z856 65),(R Z7760 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2052,Z3503,Z5996⟩,⟨(R Z1203 u20 20),(R u126 Z2380 126),Z3864,Z6472⟩⟩,⟨⟨⟨(R Z295 u69 69),Z6864,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1729,Z2665,(R (R (R (R Z5110 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R (R Z623 u5 5) u29 29),(R Z7469 u80 80),(R (R Z623 u5 5) u29 29),(R (R Z623 u5 5) u29 29)⟩,(R u53 Z1885 53),(R u126 (R u121 Z3156 121) 126),Z5457⟩,⟨⟨Z961,Z7825,Z961,Z961⟩,(R u121 Z2115 121),Z3641,(R Z6100 u55 55)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z2429,(R (R (R (R Z4907 u20 20) u29 29) u84 84) u93 93),Z6584⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z6996 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1759,(R (R Z2717 u84 84) u120 120),(R (R Z5136 u20 20) u84 84)⟩,⟨⟨(R u7 Z710 7),(R (R Z7596 u28 28) u55 55),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1954,(R (R Z3315 u120 120) u127 127),(R (R Z5575 u29 29) u93 93)⟩,⟨Z1103,(R (R (R u43 Z2210 43) u44 44) u59 59),Z3719,Z6264⟩,⟨Z1392,(R Z2504 u80 80),Z4955,(R Z6705 u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6724,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u90 Z1433 90),(R u121 Z2535 121),(R (R Z4967 u29 29) u93 93)⟩,⟨⟨(R u7 Z342 7),Z7014,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1771,(R u126 Z2815 126),(R (R Z5143 u20 20) u84 84)⟩,⟨⟨(R u7 Z720 7),Z7641,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1971,Z3326,Z5653⟩,⟨Z1118,(R u108 Z2285 108),Z3756,(R Z6292 u55 55)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6804,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1614,(R Z2607 u122 122),Z5040⟩,⟨⟨(R u65 Z427 65),Z7263,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1824,(R u121 Z2954 121),(R (R Z5208 u29 29) u93 93)⟩,⟨⟨(R u1 Z814 1),(R Z7743 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2013 71),Z3388,Z5855⟩,⟨(R u71 Z1163 71),(R u62 Z2351 62),Z3826,Z6408⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z6845 u28 28),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,(R u65 Z1695 65),Z2649,(R (R Z5095 u20 20) u84 84)⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R (R Z7443 u55 55) u80 80),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,Z1857,(R (R Z3069 u107 107) u127 127),(R (R Z5420 u29 29) u93 93)⟩,⟨⟨Z897,(R (R Z7768 u28 28) u55 55),Z897,Z897⟩,Z2069,Z3545,Z6020⟩,⟨(R (R Z1231 u84 84) u120 120),(R u126 Z2390 126),Z3875,Z6512⟩⟩,⟨⟨⟨(R u7 Z314 7),Z6881,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1741,(R u56 Z2672 56),(R (R Z5119 u20 20) u84 84)⟩,⟨⟨(R (R Z649 u69 69) u93 93),(R (R Z7488 u55 55) u80 80),(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,Z1908,(R u126 Z3198 126),(R (R Z5510 u29 29) u93 93)⟩,⟨⟨Z1023,(R Z7847 u55 55),Z1023,Z1023⟩,(R Z2131 u107 107),Z3661,Z6212⟩,⟨Z1372,(R (R Z2453 u107 107) u127 127),(R (R Z4913 u20 20) u84 84),(R Z6628 u55 55)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6756,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u62 Z1520 62),(R u121 Z2548 121),Z4979⟩,⟨⟨(R u71 Z363 71),(R Z7193 u80 80),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1792,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z5151 u20 20) u84 84)⟩,⟨⟨(R u71 Z742 71),(R (R Z7696 u28 28) u55 55),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1975,Z3341,Z5680⟩,⟨(R Z1126 u94 94),(R u108 (R (R Z2293 u76 76) u107 107) 108),Z3762,(R Z6308 u80 80)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6811,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1653 u80 80) u94 94),(R Z2612 u122 122),(R (R Z5060 u20 20) u84 84)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z7273,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,Z1831,(R u121 Z2958 121),(R (R Z5227 u29 29) u93 93)⟩,⟨⟨(R u65 Z843 65),(R Z7749 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u71 Z2021 71),Z3446,Z5968⟩,⟨(R u71 Z1171 71),(R u62 Z2360 62),Z3854,Z6428⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6849,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u65 Z1703 65),Z2658,(R (R (R (R Z5102 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R (R (R u12 (R Z569 u10 10) 12) u28 28) u44 44),(R (R Z7450 u28 28) u80 80),(R (R (R u12 (R Z569 u10 10) 12) u28 28) u44 44),(R (R (R u12 (R Z569 u10 10) 12) u28 28) u44 44)⟩,(R u108 Z1861 108),(R (R (R (R Z3094 u28 28) u44 44) u59 59) u64 64),(R (R Z5425 u29 29) u93 93)⟩,⟨⟨Z909,Z7798,Z909,Z909⟩,(R Z2080 u120 120),Z3613,Z6048⟩,⟨(R u121 (R u90 Z1270 90) 121),Z2401,Z3880,(R Z6548 u28 28)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6957,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1749,Z2694,(R (R Z5125 u20 20) u84 84)⟩,⟨⟨Z654,(R Z7578 u28 28),Z654,Z654⟩,(R (R Z1923 u69 69) u117 117),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z5516 u29 29) u93 93)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R Z2160 u10 10) u44 44),Z3690,(R Z6236 u80 80)⟩,⟨Z1376,(R (R Z2475 u44 44) u64 64),(R (R Z4919 u20 20) u84 84),Z6648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6771,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1584,(R Z2582 u54 54),Z4991⟩,⟨⟨(R u71 Z370 71),(R Z7217 u28 28),(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1813 u67 67) u107 107),(R (R Z2876 u120 120) u127 127),(R (R Z5167 u20 20) u84 84)⟩,⟨⟨(R u71 Z749 71),Z7725,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u7 Z1984 7),Z3359,Z5715⟩,⟨(R u7 Z1132 7),(R Z2316 u61 61),Z3780,(R Z6332 u80 80)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z6831,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R (R Z1658 u80 80) u94 94),Z2640,(R (R Z5067 u20 20) u84 84)⟩,⟨⟨(R u74 Z484 74),(R Z7292 u55 55),(R u74 Z484 74),(R u74 Z484 74)⟩,(R u108 Z1846 108),(R u121 Z2963 121),Z5235⟩,⟨⟨(R u65 Z851 65),(R Z7754 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u56 Z2042 56),Z3489,Z5984⟩,⟨Z1177,(R u62 Z2367 62),Z3861,Z6460⟩⟩,⟨⟨⟨Z292,Z6857,Z292,Z292⟩,Z1723,Z2662,(R (R (R (R Z5107 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨Z612,(R Z7463 u80 80),Z612,Z612⟩,Z1867,(R u108 Z3116 108),Z5433⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R Z7811 u55 55),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R u57 (R u43 Z2086 43) 57),Z3633,Z6080⟩,⟨(R u90 (R u74 Z1317 74) 90),(R u63 (R u43 Z2413 43) 63),Z3885,(R (R Z6568 u28 28) u55 55)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z6993 u28 28),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1755,(R Z2713 u120 120),(R (R Z5131 u20 20) u84 84)⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z7591 u28 28),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,Z1931,(R u126 Z3302 126),(R (R Z5559 u29 29) u93 93)⟩,⟨Z1079,(R u108 (R u74 Z2175 74) 108),Z3710,Z6252⟩,⟨Z1389,(R u108 Z2485 108),Z4930,(R Z6672 u55 55)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6786 u80 80),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1603 u93 93) u127 127),Z2598,Z5029⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z7248 u28 28),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1818,(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),(R (R Z5176 u20 20) u84 84)⟩,⟨⟨Z774,(R Z7739 u28 28),Z774,Z774⟩,(R u7 Z1995 7),Z3382,Z5817⟩,⟨(R u7 Z1143 7),Z2342,Z3803,Z6380⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R Z6839 u28 28),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R u1 Z1672 1),Z2645,(R (R Z5090 u20 20) u84 84)⟩,⟨⟨Z493,(R (R Z7413 u28 28) u80 80),Z493,Z493⟩,(R u108 Z1852 108),(R u62 (R u57 Z2971 57) 62),Z5285⟩,⟨⟨Z859,(R Z7761 u28 28),Z859,Z859⟩,Z2057,Z3505,Z6000⟩,⟨Z1210,(R u126 Z2382 126),Z3866,Z6476⟩⟩,⟨⟨⟨(R Z296 u69 69),Z6867,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1734,Z2666,(R (R (R (R Z5113 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R (R Z625 u5 5) u29 29),(R Z7472 u80 80),(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,(R u53 Z1888 53),(R u62 Z3193 62),Z5462⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z7826 u55 55),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R u121 Z2117 121),Z3642,Z6172⟩,⟨Z1341,(R (R Z2448 u107 107) u127 127),(R (R Z4908 u20 20) u84 84),Z6592⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z6998 u28 28),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1760,(R (R Z2718 u84 84) u120 120),(R (R Z5138 u20 20) u84 84)⟩,⟨⟨(R u7 Z713 7),Z7605,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1957,Z3317,Z5601⟩,⟨Z1105,(R (R (R u43 Z2212 43) u44 44) u59 59),Z3722,Z6268⟩,⟨Z1393,Z2507,Z4956,(R Z6708 u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6725,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1445 u76 76) u84 84),(R u121 Z2541 121),(R (R Z4971 u29 29) u93 93)⟩,⟨⟨(R u7 Z343 7),Z7029,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u43 Z1773 43),(R u126 Z2816 126),(R (R Z5146 u20 20) u84 84)⟩,⟨⟨(R u7 Z722 7),(R Z7659 u55 55),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1972,Z3333,Z5661⟩,⟨Z1121,(R u108 (R (R Z2290 u76 76) u107 107) 108),Z3758,(R Z6300 u80 80)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6805 u55 55),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1629 u28 28) u64 64),(R Z2608 u122 122),Z5045⟩,⟨⟨(R u65 Z428 65),Z7265,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1825,(R u121 Z2955 121),(R (R Z5222 u29 29) u93 93)⟩,⟨⟨(R u1 Z817 1),(R Z7745 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u71 Z2016 71),Z3437,Z5874⟩,⟨(R u71 Z1165 71),(R u62 Z2354 62),Z3827,Z6416⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z6846 u28 28),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,(R u65 Z1698 65),Z2651,(R (R Z5096 u20 20) u84 84)⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R (R Z7444 u28 28) u80 80),(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,(R u108 Z1858 108),Z3071,(R (R Z5421 u29 29) u93 93)⟩,⟨⟨(R u90 Z899 90),Z7769,(R u90 Z899 90),(R u90 Z899 90)⟩,Z2071,Z3546,Z6024⟩,⟨(R (R Z1233 u84 84) u120 120),(R u126 Z2391 126),Z3876,Z6516⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z6883 u55 55),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1743,(R u56 Z2677 56),(R (R Z5120 u20 20) u84 84)⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z7510,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,(R (R Z1920 u69 69) u117 117),(R u126 Z3201 126),(R (R Z5511 u29 29) u93 93)⟩,⟨⟨(R (R Z1044 u5 5) u29 29),(R Z7852 u55 55),(R (R Z1044 u5 5) u29 29),(R (R Z1044 u5 5) u29 29)⟩,Z2136,Z3663,Z6216⟩,⟨Z1373,Z2454,(R (R Z4914 u20 20) u84 84),Z6632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6757,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1553,(R Z2556 u117 117),Z4983⟩,⟨⟨(R u71 Z364 71),(R Z7200 u80 80),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1794,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z5152 u20 20) u84 84)⟩,⟨⟨(R u71 Z745 71),Z7705,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1976,Z3351,Z5693⟩,⟨(R Z1127 u94 94),(R u108 (R Z2294 u76 76) 108),Z3763,(R Z6316 u80 80)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z6813,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R Z1654 u94 94),Z2613,(R (R Z5061 u20 20) u84 84)⟩,⟨⟨(R u74 Z473 74),Z7276,(R u74 Z473 74),(R u74 Z473 74)⟩,Z1834,(R u121 Z2960 121),(R (R Z5228 u29 29) u93 93)⟩,⟨⟨(R u65 Z845 65),(R Z7751 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u71 Z2022 71),Z3469,(R Z5972 u80 80)⟩,⟨(R u71 Z1172 71),(R u62 Z2362 62),Z3858,Z6440⟩⟩,⟨⟨⟨(R Z269 u5 5),Z6851,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u65 Z1704 65),Z2659,(R (R (R (R Z5103 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R (R (R u12 (R Z572 u10 10) 12) u28 28) u44 44),(R (R (R Z7452 u28 28) u55 55) u80 80),(R (R (R u12 (R Z572 u10 10) 12) u28 28) u44 44),(R (R (R u12 (R Z572 u10 10) 12) u28 28) u44 44)⟩,(R u108 Z1862 108),Z3102,(R (R Z5426 u29 29) u93 93)⟩,⟨⟨(R u90 Z910 90),Z7801,(R u90 Z910 90),(R u90 Z910 90)⟩,(R Z2081 u120 120),Z3619,Z6052⟩,⟨(R u121 (R u90 Z1271 90) 121),(R u43 Z2402 43),Z3881,(R Z6557 u28 28)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z6961 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1750,Z2695,(R (R Z5127 u20 20) u84 84)⟩,⟨⟨Z655,(R Z7588 u28 28),Z655,Z655⟩,Z1924,(R (R u63 (R (R (R Z3232 u55 55) u59 59) u61 61) 63) u64 64),(R (R Z5519 u29 29) u93 93)⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R u108 Z2164 108),Z3691,Z6240⟩,⟨Z1378,(R (R Z2477 u44 44) u64 64),(R (R Z4923 u29 29) u93 93),(R Z6652 u55 55)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6783 u28 28) u80 80),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1585,Z2587,Z4992⟩,⟨⟨Z387,(R Z7228 u28 28),Z387,Z387⟩,(R (R Z1815 u67 67) u107 107),(R (R Z2877 u117 117) u127 127),(R (R Z5170 u20 20) u84 84)⟩,⟨⟨(R u71 Z751 71),(R Z7732 u55 55),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u7 Z1986 7),Z3372,Z5736⟩,⟨(R u7 Z1135 7),Z2334,Z3782,(R Z6340 u80 80)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z6832,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1659,Z2642,(R (R Z5071 u20 20) u84 84)⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R Z7298 u80 80),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,Z1848,(R (R u121 Z2964 121) u122 122),Z5240⟩,⟨⟨(R u65 Z853 65),(R Z7757 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u56 Z2044 56),Z3498,Z5988⟩,⟨Z1182,(R u62 Z2368 62),Z3862,Z6464⟩⟩,⟨⟨⟨Z293,Z6858,Z293,Z293⟩,Z1724,Z2663,(R (R (R (R Z5108 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R (R Z620 u5 5) u29 29),(R Z7466 u80 80),(R (R Z620 u5 5) u29 29),(R (R Z620 u5 5) u29 29)⟩,Z1871,(R u108 Z3117 108),Z5437⟩,⟨⟨(R Z943 u3 3),Z7815,(R Z943 u3 3),(R Z943 u3 3)⟩,(R u57 Z2089 57),Z3635,Z6084⟩,⟨(R u90 (R u74 Z1322 74) 90),(R u63 Z2415 63),(R (R Z4904 u20 20) u84 84),Z6576⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z6994 u28 28),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1757,(R (R Z2714 u84 84) u120 120),(R (R Z5132 u20 20) u84 84)⟩,⟨⟨Z705,(R Z7592 u28 28),Z705,Z705⟩,Z1937,(R u126 Z3303 126),(R (R Z5561 u29 29) u93 93)⟩,⟨Z1082,(R u108 (R u74 Z2177 74) 108),Z3713,(R Z6256 u28 28)⟩,⟨Z1390,(R u108 Z2491 108),Z4935,Z6680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6788 u80 80),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1604 u127 127),Z2599,Z5030⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z7249 u28 28),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,Z1819,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R Z5178 u20 20) u84 84)⟩,⟨⟨(R u12 Z777 12),(R (R Z7740 u28 28) u55 55),(R u12 Z777 12),(R u12 Z777 12)⟩,(R u71 Z2007 71),Z3384,Z5818⟩,⟨(R u7 Z1146 7),Z2344,Z3806,Z6392⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z6840 u28 28),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,(R u65 Z1689 65),Z2646,(R (R Z5091 u20 20) u84 84)⟩,⟨⟨(R u43 (R u12 Z503 12) 43),(R Z7421 u80 80),(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,(R u108 Z1853 108),(R u121 Z3046 121),Z5296⟩,⟨⟨Z864,(R (R Z7762 u28 28) u55 55),Z864,Z864⟩,Z2058,Z3519,Z6004⟩,⟨Z1222,(R u126 Z2384 126),Z3868,Z6484⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6869,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1735,(R u56 Z2667 56),(R (R Z5115 u20 20) u84 84)⟩,⟨⟨Z632,(R (R Z7473 u55 55) u80 80),Z632,Z632⟩,(R Z1893 u5 5),(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),Z5466⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z7830,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u121 Z2119 121),Z3644,Z6188⟩,⟨Z1358,(R (R Z2450 u107 107) u127 127),(R (R Z4909 u20 20) u84 84),(R Z6600 u55 55)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z6999 u28 28),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1762,(R (R (R (R u53 Z2740 53) u54 54) u55 55) u61 61),(R (R Z5140 u20 20) u84 84)⟩,⟨⟨(R u7 Z714 7),Z7607,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1960,Z3318,Z5625⟩,⟨Z1108,(R u108 Z2279 108),Z3735,Z6272⟩,⟨(R u90 Z1421 90),(R u57 Z2509 57),Z4960,(R Z6712 u55 55)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16882 ok16882)
