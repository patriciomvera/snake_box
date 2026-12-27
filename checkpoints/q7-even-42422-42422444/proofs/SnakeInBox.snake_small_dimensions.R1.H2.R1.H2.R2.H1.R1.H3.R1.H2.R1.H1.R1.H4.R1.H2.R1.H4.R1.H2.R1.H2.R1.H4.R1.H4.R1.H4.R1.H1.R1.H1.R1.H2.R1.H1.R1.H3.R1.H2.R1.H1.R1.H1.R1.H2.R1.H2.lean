import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s26146 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 864776896402423836) (lf 155653) (lf 155653)) (node (lf 3288719399) (lf 13422510152) (lf 3288719399) (lf 3288719399)) (node (lf 53332287348809) (lf 855785094336987158) (lf 53332287348809) (lf 53332287348809)) (lf 136905775456473)) (node (node (lf 81605370723245044590002182) (lf 116553870131240) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 141300197695665) (lf 1080980466318393428) (lf 141300197695665) (lf 141300197695665)) (node (lf 1585320401323098144) (lf 12349423658) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3211553)) (node (node (lf 14563860629) (lf 1080990361923141672) (lf 14563860629) (lf 14563860629)) (node (lf 127007083520195) (lf 8855473108646722584676) (lf 127007083520195) (lf 127007083520195)) (node (lf 57731273498665) (lf 118760544075846) (lf 57731273498665) (lf 57731273498665)) (lf 3285391)) (node (node (lf 14966579351) (lf 7896107289032050409536) (lf 14966579351) (lf 14966579351)) (node (lf 6375989323) (lf 972878683709308936) (lf 6375989323) (lf 6375989323)) (lf 13503521126143666798638) (lf 1008916276754251848))) (node (node (node (lf 873787397950718084) (lf 109961632350236) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3288719401) (lf 131954818023496) (lf 3288719401) (lf 3288719401)) (node (lf 123709622493385) (lf 891813891624452122) (lf 123709622493385) (lf 123709622493385)) (lf 14020074998952721350716)) (node (node (lf 2214731785) (lf 918844280247222312) (lf 2214731785) (lf 2214731785)) (node (lf 14161584323) (lf 8855491114249139077204) (lf 14161584323) (lf 14161584323)) (node (lf 6913024035) (lf 8781541988576371720240) (lf 6913024035) (lf 6913024035)) (lf 3408193)) (node (node (lf 972878684649324680) (lf 1116998268757737526) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 48933166964745) (lf 136355146301546) (lf 48933166964745) (lf 48933166964745)) (lf 66527500509225) (lf 3219847)) (node (node (lf 123708011454621) (lf 116561118134336) (lf 123708011454621) (lf 123708011454621)) (node (lf 14430150867) (lf 7305631306099873546252) (lf 14430150867) (lf 14430150867)) (lf 1657386792662171752) (lf 1117010364392734806))) (node (node (node (lf 1613957) (lf 8634031075386093895708) (lf 1613957) (lf 1613957)) (node (lf 34638307581975) (lf 1026932871938129996) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241869853) (lf 972878685319921696) (lf 6241869853) (lf 6241869853)) (lf 3285391)) (node (node (lf 14161240211) (lf 13690830888) (lf 14161240211) (lf 14161240211)) (node (lf 97926681115941660810297348) (lf 8855464093750886432854) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676963) (lf 891820490707484740) (lf 15906676963) (lf 15906676963)) (lf 3490125)) (node (node (lf 15944730714125) (lf 13690830902) (lf 15944730714125) (lf 15944730714125)) (node (lf 1044953874296258696) (lf 13154295876) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 1925227) (lf 1008892087498440732)) (node (node (lf 30239321546787) (lf 8486529200181396406336) (lf 30239321546787) (lf 30239321546787)) (node (lf 990910679573217476) (lf 999900281742016524) (lf 990910679573217476) (lf 990910679573217476)) (lf 958547) (lf 1117024658043895920))) (node (node (node (lf 106507) (lf 8486511165991677591580) (lf 106507) (lf 106507)) (node (lf 1564735) (lf 8855491109851092566092) (lf 1564735) (lf 1564735)) (node (lf 53332690034719) (lf 882806693175001126) (lf 53332690034719) (lf 53332690034719)) (lf 3293455)) (node (node (lf 1220741) (lf 123151745499176) (lf 1220741) (lf 1220741)) (node (lf 125908377182341) (lf 1080992560946430042) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407277777063) (lf 999917876880851032) (lf 131407277777063) (lf 131407277777063)) (lf 3408225)) (node (node (lf 2214846491) (lf 125351037190198) (lf 2214846491) (lf 2214846491)) (node (lf 59928551661581) (lf 84671522357256) (lf 59928551661581) (lf 59928551661581)) (lf 893035) (lf 116557292929078)) (node (node (lf 1333122667058085896) (lf 7896161336625625464904) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 122609976631495) (lf 107762072190996) (lf 122609976631495) (lf 122609976631495)) (lf 2023543) (lf 1116978477548240924)))) (node (node (node (node (lf 548883) (lf 8633941003393546321948) (lf 548883) (lf 548883)) (node (lf 7449468967) (lf 8486529204579442917448) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769429) (lf 1071957876451164182) (lf 66526963769429) (lf 66526963769429)) (lf 1153058410315186360)) (node (node (lf 1695889) (lf 131948911968296) (lf 1695889) (lf 1695889)) (node (lf 1153027620231119024) (lf 8486511196778003169364) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123709890961569) (lf 127554758180906) (lf 123709890961569) (lf 123709890961569)) (lf 3309863)) (node (node (lf 10805747849) (lf 1117021358502264872) (lf 10805747849) (lf 10805747849)) (node (lf 118211393151171) (lf 9150639028225121796196) (lf 118211393151171) (lf 118211393151171)) (node (lf 66527500755017) (lf 122059347443786) (lf 66527500755017) (lf 66527500755017)) (lf 3457393)) (node (node (lf 10625612834976808796176) (lf 109964048269376) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 7449862223) (lf 104462731952136) (lf 7449862223) (lf 7449862223)) (lf 132507192090799) (lf 13422362635))) (node (node (node (lf 4630585349) (lf 8265060165114212745244) (lf 4630585349) (lf 4630585349)) (node (lf 62126769446953) (lf 8412670172889455689804) (lf 62126769446953) (lf 62126769446953)) (node (lf 15101272265) (lf 108861986488346) (lf 15101272265) (lf 15101272265)) (lf 17181802716)) (node (node (lf 10805715085) (lf 1053952271081603112) (lf 10805715085) (lf 10805715085)) (node (lf 15235342531) (lf 131955623329876) (lf 15235342531) (lf 15235342531)) (node (lf 15369789603) (lf 127555160834096) (lf 15369789603) (lf 15369789603)) (lf 3522881)) (node (node (lf 10404098780955983101962) (lf 963880277192015926) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 57729259970569) (lf 792710508083281932) (lf 57729259970569) (lf 57729259970569)) (lf 136905372803303) (lf 3441021)) (node (node (lf 123708011454609) (lf 8855401031261475225664) (lf 123708011454609) (lf 123708011454609)) (node (lf 14430134419) (lf 91268860657676) (lf 14430134419) (lf 14430134419)) (lf 141303419363561) (lf 1106010))) (node (node (node (lf 319495) (lf 963856088204754972) (lf 319495) (lf 319495)) (node (lf 11437512780695877238806) (lf 13690945612) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241820749) (lf 7305793446681575456800) (lf 6241820749) (lf 6241820749)) (lf 3178761)) (node (node (lf 1243008891726479364) (lf 1026937269984591912) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 117111747289283) (lf 8855491115348650704982) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906676933) (lf 1071964475802632260) (lf 15906676933) (lf 15906676933)) (lf 3473749)) (node (node (lf 88521223397525) (lf 1035944469373550646) (lf 88521223397525) (lf 88521223397525)) (node (lf 58829979639883) (lf 76974940848136) (lf 58829979639883) (lf 58829979639883)) (lf 109412288167125515646877738) (lf 10469212171)) (node (node (lf 56628003266595) (lf 126456722931776) (lf 56628003266595) (lf 56628003266595)) (node (lf 990910679573102740) (lf 107761535320076) (lf 990910679573102740) (lf 990910679573102740)) (lf 1007715) (lf 16644104312))) (node (node (node (lf 1155085) (lf 8634103132980131954716) (lf 1155085) (lf 1155085)) (node (lf 12953575583) (lf 131955086458956) (lf 12953575583) (lf 12953575583)) (node (lf 123710025162911) (lf 999900283486847014) (lf 123710025162911) (lf 123710025162911)) (lf 3162391)) (node (node (lf 14295474325) (lf 737320) (lf 14295474325) (lf 14295474325)) (node (lf 8412670170696942895236) (lf 16643981402) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 135805726941351) (lf 1071978769453793374) (lf 135805726941351) (lf 135805726941351)) (lf 3375461)) (node (node (lf 2080595991) (lf 1117015860944044086) (lf 2080595991) (lf 2080595991)) (node (lf 12249124504285601103884) (lf 6494001586253917896712) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 7315693645) (lf 131948911968267)) (node (node (lf 15771984035) (lf 8634031099575349706824) (lf 15771984035) (lf 15771984035)) (node (lf 122609976533143) (lf 127553281785876) (lf 122609976533143) (lf 122609976533143)) (lf 7986798647) (lf 918820090991263772)))) (node (node (node (node (lf 1335429) (lf 7527172387765978988572) (lf 1335429) (lf 1335429)) (node (lf 16040468655) (lf 125357748158536) (lf 16040468655) (lf 16040468655)) (node (lf 119311441764553) (lf 118757322850326) (lf 119311441764553) (lf 119311441764553)) (lf 1007723)) (node (node (lf 1433759) (lf 963875879145439272) (lf 1433759) (lf 1433759)) (node (lf 1597507) (lf 123159530176596) (lf 1597507) (lf 1597507)) (node (lf 9445746397716005191840) (lf 1044936280431722544) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3391789)) (node (node (lf 14563844233) (lf 16643981352) (lf 14563844233) (lf 14563844233)) (node (lf 8486466154191170060422) (lf 136354743648356) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454227529) (lf 127557845188696) (lf 62129454227529) (lf 62129454227529)) (lf 3375481)) (node (node (lf 123705863954589) (lf 8855355995265201438784) (lf 123705863954589) (lf 123705863954589)) (node (lf 14966972615) (lf 118756383326216) (lf 14966972615) (lf 14966972615)) (lf 131407411994799) (lf 13691314252))) (node (node (node (lf 9463472261) (lf 8855355975473992138780) (lf 9463472261) (lf 9463472261)) (node (lf 131954281685166) (lf 116561923440716) (lf 131954281685166) (lf 131954281685166)) (node (lf 52232909840411) (lf 8191102054232423186464) (lf 52232909840411) (lf 52232909840411)) (lf 17248952545)) (node (node (lf 11879587985) (lf 954875276826345512) (lf 11879587985) (lf 11879587985)) (node (lf 1613893) (lf 1117010363385856086) (lf 1613893) (lf 1613893)) (node (lf 15772442819) (lf 882809992917844030) (lf 15772442819) (lf 15772442819)) (lf 3162439)) (node (node (lf 10671595675) (lf 1080973869248479286) (lf 10671595675) (lf 10671595675)) (node (lf 110514274869385) (lf 101166881873968) (lf 110514274869385) (lf 110514274869385)) (lf 132506789388489) (lf 3383707)) (node (node (lf 1400995) (lf 1026926274868363328) (lf 1400995) (lf 1400995)) (node (lf 48933972254741) (lf 8560054939110678544396) (lf 48933972254741) (lf 48933972254741)) (lf 141303419314353) (lf 15033171979))) (node (node (node (lf 1368199) (lf 8855401011470265925660) (lf 1368199) (lf 1368199)) (node (lf 16711688377) (lf 9150593979034708475980) (lf 16711688377) (lf 16711688377)) (node (lf 15101305037) (lf 118757993938976) (lf 15101305037) (lf 15101305037)) (lf 3293449)) (node (node (lf 10537312403) (lf 1117009263874179112) (lf 10537312403) (lf 10537312403)) (node (lf 125907840344261) (lf 136353804124246) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273252903) (lf 1044943977549987910) (lf 57731273252903) (lf 57731273252903)) (lf 3424599)) (node (node (lf 121506572230797) (lf 14227767350) (lf 121506572230797) (lf 121506572230797)) (node (lf 129206375243971) (lf 7305577260705321746440) (lf 129206375243971) (lf 129206375243971)) (lf 1071986469458690218) (lf 117656804573224)) (node (node (lf 1035923583015338118) (lf 131954281152576) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48934106488855) (lf 127552744914956) (lf 48934106488855) (lf 48934106488855)) (lf 111830139851395718072385586) (lf 918820090991149084))) (node (node (node (lf 112710479126669) (lf 8855473069064303984668) (lf 112710479126669) (lf 112710479126669)) (node (lf 35738221944865) (lf 8634040113371674230868) (lf 35738221944865) (lf 35738221944865)) (node (lf 123160269275294) (lf 108862791794726) (lf 123160269275294) (lf 123160269275294)) (lf 3293463)) (node (node (lf 10256777044239291965446) (lf 1080987063388209192) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 56629748359235) (lf 125359358771296) (lf 56629748359235) (lf 56629748359235)) (node (lf 8781695141208057757862) (lf 118760007204926) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3506533)) (node (node (lf 10805829787) (lf 15301640246) (lf 10805829787) (lf 10805829787)) (node (lf 130305886822541) (lf 93467615510536) (lf 130305886822541) (lf 130305886822541)) (lf 15906726117) (lf 900825487650652224)) (node (node (lf 4094042125) (lf 8265105225299742343240) (lf 4094042125) (lf 4094042125)) (node (lf 8191327264458147414166) (lf 87970996813846) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16577781975) (lf 1008892084880850972)))) (node (node (node (node (lf 1597575) (lf 8265042150715703230492) (lf 1597575) (lf 1597575)) (node (lf 12819226791) (lf 8855491107652069310536) (lf 12819226791) (lf 12819226791)) (node (lf 15101272279) (lf 87971265249306) (lf 15101272279) (lf 15101272279)) (lf 1007677)) (node (node (lf 1187857) (lf 1053947873035026472) (lf 1187857) (lf 1187857)) (node (lf 5570617411) (lf 9150611997831264501844) (lf 5570617411) (lf 5570617411)) (node (lf 1859683) (lf 8560172052492199690288) (lf 1859683) (lf 1859683)) (lf 3522861)) (node (node (lf 14564139169) (lf 1026926274868150326) (lf 14564139169) (lf 14564139169)) (node (lf 48933166964805) (lf 131956831289446) (lf 48933166964805) (lf 48933166964805)) (lf 57731139051561) (lf 3473785)) (node (node (lf 10805813393) (lf 8412670166292385923136) (lf 10805813393) (lf 10805813393)) (node (lf 1728595) (lf 81373255860236) (lf 1728595) (lf 1728595)) (lf 1080995317645164718) (lf 1080980467862077524))) (node (node (node (lf 1155205) (lf 954848888949997596) (lf 1155205) (lf 1155205)) (node (lf 131954281685136) (lf 8634040108973627719756) (lf 131954281685136) (lf 131954281685136)) (node (lf 1810525) (lf 855785095008075808) (lf 1810525) (lf 1810525)) (lf 3162371)) (node (node (lf 10134659219) (lf 1035940071326973992) (lf 10134659219) (lf 10134659219)) (node (lf 55531042054213) (lf 8855446079352376918102) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134604257418583777378) (lf 972881985465417790) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3342663)) (node (node (lf 1286173) (lf 112156226453558) (lf 1286173) (lf 1286173)) (node (lf 1044953874296258756) (lf 1044931878828441648) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 1080992019110461640) (lf 131950455947275)) (node (node (lf 1876131) (lf 12885639232) (lf 1876131) (lf 1876131)) (node (lf 102762974726248130400518164) (lf 882806691430170636) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1153054011731837104) (lf 1117019160485757030))) (node (node (node (lf 9740061023700435124228) (lf 1053928081825939484) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1392794) (lf 9150611993433217990732) (lf 1392794) (lf 1392794)) (node (lf 14832738461) (lf 96768163708966) (lf 14832738461) (lf 14832738461)) (lf 3162383)) (node (node (lf 117108525670547) (lf 1053959967663112232) (lf 117108525670547) (lf 117108525670547)) (node (lf 125907571875973) (lf 15033172058) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407277777123) (lf 14497022040) (lf 131407277777123) (lf 131407277777123)) (lf 3473755)) (node (node (lf 990879889489084556) (lf 1053959967663112246) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 128656552321218) (lf 828744803935240200) (lf 128656552321218) (lf 128656552321218)) (lf 1941613) (lf 131950455947304)) (node (node (lf 57727649128487) (lf 8633995070778330677320) (lf 57727649128487) (lf 57727649128487)) (node (lf 122610110882003) (lf 8560036929110215540756) (lf 122610110882003) (lf 122610110882003)) (lf 16510632146) (lf 1008892084880736284))) (node (node (node (lf 112159850864772) (lf 9150666010240467468316) (lf 112159850864772) (lf 112159850864772)) (node (lf 106115691389105) (lf 1008922871206723668) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690018337) (lf 122056931524646) (lf 53332690018337) (lf 53332690018337)) (lf 3277083)) (node (node (lf 963857191810515078) (lf 1080989262411497512) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 98531217785703672605851654) (lf 9150639026026098540640) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 122058944790596) (lf 1908841) (lf 1908841)) (lf 3359083)) (node (node (lf 10671579287) (lf 15704342582) (lf 10671579287) (lf 10671579287)) (node (lf 1062970472097464460) (lf 855785093397463048) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 15906676941) (lf 12885426187)) (node (node (lf 1351139265060618252) (lf 9150548940839411433544) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 1777753) (lf 8560036930209727168534) (lf 1777753) (lf 1777753)) (lf 1693419988264583272) (lf 7379562406379015110684))))) (node (node (node (node (node (lf 286725) (lf 8265006121918684200988) (lf 286725) (lf 286725)) (node (lf 4228259887) (lf 8634085142770878251080) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769431) (lf 882806692101259286) (lf 66526963769431) (lf 66526963769431)) (lf 136905775325369)) (node (node (lf 1187975) (lf 117653515976744) (lf 1187975) (lf 1187975)) (node (lf 141300197695649) (lf 1117009263874228308) (lf 141300197695649) (lf 141300197695649)) (node (lf 123710025212121) (lf 1044936280029069354) (lf 123710025212121) (lf 123710025212121)) (lf 3244321)) (node (node (lf 12416458903) (lf 1117019159478976552) (lf 12416458903) (lf 12416458903)) (node (lf 118211393167559) (lf 9150621013826612281444) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642343) (lf 122059079008326) (lf 66528037642343) (lf 66528037642343)) (lf 3309935)) (node (node (lf 14966841503) (lf 900825484630753344) (lf 14966841503) (lf 14966841503)) (node (lf 7449731147) (lf 999900281473581064) (lf 7449731147) (lf 7449731147)) (lf 13503521126143398363182) (lf 1053952273028038728))) (node (node (node (lf 1089541) (lf 7822338307344378200092) (lf 1089541) (lf 1089541)) (node (lf 4362477609) (lf 136352864600136) (lf 4362477609) (lf 4362477609)) (node (lf 15101272277) (lf 12349292570) (lf 15101272277) (lf 15101272277)) (lf 2105581)) (node (node (lf 3288473609) (lf 954873077803057192) (lf 3288473609) (lf 3288473609)) (node (lf 15235326147) (lf 9150639019429028773972) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 111062486171696) (lf 15504023779) (lf 15504023779)) (lf 3440961)) (node (node (lf 972878685320429704) (lf 12885426230) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 57729259986953) (lf 136355548954736) (lf 57729259986953) (lf 57729259986953)) (lf 132506789404901) (lf 3375485)) (node (node (lf 12953329809) (lf 8265105220901695832128) (lf 12953329809) (lf 12953329809)) (node (lf 14295916739) (lf 87970325725196) (lf 14295916739) (lf 14295916739)) (lf 13577312605488510992432) (lf 14362402902))) (node (node (node (lf 1105927) (lf 8855392004271011168284) (lf 1105927) (lf 1105927)) (node (lf 65424633159703) (lf 1053954470105006156) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321749) (lf 999900283084193824) (lf 6510321749) (lf 6510321749)) (lf 3449251)) (node (node (lf 945840594210685075) (lf 963886874261880872) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 112713432342723) (lf 125358687682646) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369789637) (lf 909834889216999492) (lf 15369789637) (lf 15369789637)) (lf 3375445)) (node (node (lf 18143888187405) (lf 116554273030198) (lf 18143888187405) (lf 18143888187405)) (node (lf 1044953874296242312) (lf 13154345028) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 61030076604459) (lf 1026906486007955484)) (node (node (lf 30239724216359) (lf 8855464081656258527296) (lf 30239724216359) (lf 30239724216359)) (node (lf 990910679573217428) (lf 1044936278015803404) (lf 990910679573217428) (lf 990910679573217428)) (lf 1007735) (lf 16107233392))) (node (node (node (lf 221195) (lf 8634085118581622439964) (lf 221195) (lf 221195)) (node (lf 35738356211759) (lf 9150639015030982262860) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690001999) (lf 891813892429758502) (lf 53332690001999) (lf 53332690001999)) (lf 3178773)) (node (node (lf 14295408773) (lf 125351037190184) (lf 14295408773) (lf 14295408773)) (node (lf 8412670172896167502018) (lf 1117021358502264922) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 135805324288199) (lf 1044953873154637912) (lf 135805324288199) (lf 135805324288199)) (lf 3440993)) (node (node (lf 2214846487) (lf 737334) (lf 2214846487) (lf 2214846487)) (node (lf 12249124504285601153092) (lf 828750301493461000) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 7584194661) (lf 117656804573238)) (node (node (lf 1333122667527872520) (lf 954873078205808712) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 122609976631447) (lf 108861583835156) (lf 122609976631447) (lf 122609976631447)) (lf 8121147495) (lf 10469310492)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855301932278463594524) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879702699) (lf 8634103157169387765832) (lf 11879702699) (lf 11879702699)) (node (lf 66526426865737) (lf 107762206408726) (lf 66526426865737) (lf 66526426865737)) (lf 1153058410315055288)) (node (node (lf 1302663) (lf 442408) (lf 1302663) (lf 1302663)) (node (lf 1153027620231119008) (lf 8634085149367948017748) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 141302345441441) (lf 855785096081817648) (lf 141302345441441) (lf 141302345441441)) (lf 3424553)) (node (node (lf 12416458901) (lf 15704342568) (lf 12416458901) (lf 12416458901)) (node (lf 127008023109831) (lf 128658162139236) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500754985) (lf 127556905664586) (lf 66527500754985) (lf 66527500754985)) (lf 3482023)) (node (node (lf 10625756950164884652048) (lf 918839883140268096) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13893198023) (lf 107761266884616) (lf 13893198023) (lf 13893198023)) (lf 132507192058063) (lf 954875280248963148))) (node (node (node (lf 1409392645) (lf 8412634117704157593628) (lf 1409392645) (lf 1409392645)) (node (lf 132504104607919) (lf 8634031101774372962380) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711950553) (lf 828753601639006240) (lf 16711950553) (lf 16711950553)) (lf 17249018097)) (node (node (lf 11879456909) (lf 1080973869248479272) (lf 11879456909) (lf 11879456909)) (node (lf 14161633475) (lf 136353669906516) (lf 14161633475) (lf 14161633475)) (node (lf 15772475619) (lf 8560262124484747264048) (lf 15772475619) (lf 15772475619)) (lf 3547567)) (node (node (lf 85232590831888008332066826) (lf 109957203165238) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 57730333745161) (lf 101164466003980) (lf 57730333745161) (lf 57730333745161)) (lf 132506789404873) (lf 3473789)) (node (node (lf 8265006124671624773776) (lf 9150548936441364922432) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 963886882651390098) (lf 8560036924712169029644) (lf 963886882651390098) (lf 963886882651390098)) (lf 132507192074417) (lf 737291))) (node (node (node (lf 581639) (lf 8265105201110486532124) (lf 581639) (lf 581639)) (node (lf 1581241) (lf 8412724216084984234060) (lf 1581241) (lf 1581241)) (node (lf 6241820701) (lf 107762877497376) (lf 6241820701) (lf 6241820701)) (lf 3211529)) (node (node (lf 10182981046450943836164) (lf 1035944469373550632) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 125907840311491) (lf 9150639020528540401750) (lf 125907840311491) (lf 125907840311491)) (node (lf 1062977070778040516) (lf 13289062470) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3490133)) (node (node (lf 88521223397517) (lf 1053958868151468086) (lf 88521223397517) (lf 88521223397517)) (node (lf 99740291179273090748661770) (lf 8559919828922833928200) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 131407411962027) (lf 109960223064104)) (node (node (lf 88858040197222780681601030) (lf 9150639008433912496192) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1761367) (lf 108861046964236) (lf 1761367) (lf 1761367)) (lf 1007699) (lf 16643981323))) (node (node (node (lf 5167521805) (lf 8855464061865049227292) (lf 5167521805) (lf 5167521805)) (node (lf 105565935485086) (lf 136353133035596) (lf 105565935485086) (lf 105565935485086)) (node (lf 123160269340878) (lf 1044936279760633894) (lf 123160269340878) (lf 123160269340878)) (lf 3211543)) (node (node (lf 1237015) (lf 1026943867054456872) (lf 1237015) (lf 1237015)) (node (lf 8412670172895966150788) (lf 8486529217773582450784) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805189808295) (lf 1071984267011932264) (lf 135805189808295) (lf 135805189808295)) (lf 3391845)) (node (node (lf 6375596059) (lf 15033172022) (lf 6375596059) (lf 6375596059)) (node (lf 112713566560397) (lf 828753600028393480) (lf 112713566560397) (lf 112713566560397)) (lf 893029) (lf 136348502523958)) (node (node (lf 128654538793122) (lf 8855392028460266979400) (lf 128654538793122) (lf 128654538793122)) (node (lf 135804653068439) (lf 6125039690877872898070) (lf 135804653068439) (lf 135804653068439)) (lf 7986667575) (lf 954848888547098652)))) (node (node (node (node (lf 1597573) (lf 7822320292945868685340) (lf 1597573) (lf 1597573)) (node (lf 11745452199) (lf 8855473093253559795784) (lf 11745452199) (lf 11745452199)) (node (lf 14564384981) (lf 122055857782806) (lf 14564384981) (lf 14564384981)) (lf 1007707)) (node (node (lf 1695903) (lf 105559156588584) (lf 1695903) (lf 1695903)) (node (lf 4765294659) (lf 8486529211176512684116) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214564941984) (lf 1071957878195994672) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3440941)) (node (node (lf 14564139157) (lf 918839882200645686) (lf 14564139157) (lf 14564139157)) (node (lf 8486466157489772093574) (lf 8855491124144743727206) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454227497) (lf 130856380121176) (lf 62129454227497) (lf 62129454227497)) (lf 3408249)) (node (node (lf 12953329823) (lf 112163071557696) (lf 12953329823) (lf 12953329823)) (node (lf 16040714439) (lf 122054918258696) (lf 16040714439) (lf 16040714439)) (lf 1080995317913796814) (lf 963886877550231636))) (node (node (node (lf 1122437) (lf 9150503880653881835548) (lf 1122437) (lf 1122437)) (node (lf 131953275027600) (lf 963882476483821644) (lf 131953275027600) (lf 131953275027600)) (node (lf 104576584825608357357961290) (lf 8560036935707285307424) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 17248952513)) (node (node (lf 792721505079361672) (lf 963882476215304232) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 46734143692867) (lf 14362034262) (lf 46734143692867) (lf 46734143692867)) (node (lf 15772442787) (lf 891817192172601406) (lf 15772442787) (lf 15772442787)) (lf 3211591)) (node (node (lf 10537361555) (lf 1117002666804314166) (lf 10537361555) (lf 10537361555)) (node (lf 128107668906183) (lf 101166881923120) (lf 128107668906183) (lf 128107668906183)) (lf 136904835899593) (lf 9060024331)) (node (node (lf 1859747) (lf 1035933474257322048) (lf 1859747) (lf 1859747)) (node (lf 102762974726248130400632900) (lf 7231916387398939181068) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1153054011731837160) (lf 1035953267681312868))) (node (node (node (lf 1630343) (lf 117658213859356) (lf 1630343) (lf 1630343)) (node (lf 12819194011) (lf 123158993305676) (lf 12819194011) (lf 12819194011)) (node (lf 15101304989) (lf 127554087092256) (lf 15101304989) (lf 15101304989)) (lf 3178765)) (node (node (lf 1220755) (lf 14227767336) (lf 1220755) (lf 1220755)) (node (lf 112713432342661) (lf 1026943867054456922) (lf 112713432342661) (lf 112713432342661)) (node (lf 61029808136231) (lf 1071965575314260038) (lf 61029808136231) (lf 61029808136231)) (lf 3359067)) (node (node (lf 88521223348365) (lf 117653784674358) (lf 88521223348365) (lf 88521223348365)) (node (lf 129206509461699) (lf 81372987424776) (lf 129206509461699) (lf 129206509461699)) (lf 1071986469458493610) (lf 123154362794024)) (node (node (lf 126455045701766) (lf 136352327729216) (lf 126455045701766) (lf 126455045701766)) (node (lf 52232641372183) (lf 84672327663636) (lf 52232641372183) (lf 52232641372183)) (lf 2023651) (lf 954848888546983964))) (node (node (node (lf 112710479093893) (lf 126454307012636) (lf 112710479093893) (lf 112710479093893)) (node (lf 1441187619047702576) (lf 8855401042256591503444) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1008928926440472734) (lf 7969885243834116915238) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3326231)) (node (node (lf 84023517546408279781031942) (lf 15033172008) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 47834058006599) (lf 8634112177562782056544) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076843046387410583718) (lf 108864805060676) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3539301)) (node (node (lf 10805829783) (lf 1053968763756265526) (lf 10805829783) (lf 10805829783)) (node (lf 1062970472097464516) (lf 828759097586614280) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 15906726093) (lf 954868683179196480)) (node (node (lf 7315267597) (lf 8412679177889687191624) (lf 7315267597) (lf 7315267597)) (node (lf 9076798002144061571222) (lf 8191075027137100775446) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 136356019618006) (lf 1026906483658768412)))) (node (node (node (node (lf 1335443) (lf 8633977032190565351452) (lf 1335443) (lf 1335443)) (node (lf 16040452263) (lf 9150639012831959007304) (lf 16040452263) (lf 16040452263)) (node (lf 136903762043081) (lf 8191075029336124031002) (lf 136903762043081) (lf 136903762043081)) (lf 893021)) (node (node (lf 1140957193) (lf 1080969471201902632) (lf 1140957193) (lf 1140957193)) (node (lf 6644359235) (lf 125358553464916) (lf 6644359235) (lf 6644359235)) (node (lf 6913040483) (lf 8781532981377116962864) (lf 6913040483) (lf 6913040483)) (lf 3359031)) (node (node (lf 14564139145) (lf 1035933474257109046) (lf 14564139145) (lf 14564139145)) (node (lf 57729259987013) (lf 136354877866086) (lf 57729259987013) (lf 57729259987013)) (lf 66528037642313) (lf 3506553)) (node (node (lf 12953329821) (lf 8486457142587358347328) (lf 12953329821) (lf 12953329821)) (node (lf 5839167571) (lf 82472767504396) (lf 5839167571) (lf 5839167571)) (lf 1076488969238724782) (lf 1117009264881107028))) (node (node (node (lf 13221601413) (lf 8265096193911231774748) (lf 13221601413) (lf 13221601413)) (node (lf 1515669) (lf 8855401037858544992332) (lf 1515669) (lf 1515669)) (node (lf 6510321755) (lf 882806692772347936) (lf 6510321755) (lf 6510321755)) (lf 3195139)) (node (node (lf 10403094675) (lf 1053954470104891432) (lf 10403094675) (lf 10403094675)) (node (lf 46734143692805) (lf 9150593984532266614870) (lf 46734143692805) (lf 46734143692805)) (node (lf 13134604257418382426180) (lf 999903583229689918) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3244363)) (node (node (lf 18143888236565) (lf 1008918473160097846) (lf 18143888236565) (lf 18143888236565)) (node (lf 972888033719779464) (lf 1071953476190060592) (lf 972888033719779464) (lf 972888033719779464)) (lf 1117020816129425608) (lf 918820094950866972)) (node (node (lf 1876101) (lf 8486511185782886891584) (lf 1876101) (lf 1876101)) (node (lf 117112149942421) (lf 891813890684928012) (lf 117112149942421) (lf 117112149942421)) (lf 1153054011731804336) (lf 15436144742))) (node (node (node (lf 9740205138888510980100) (lf 1080949679992815644) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 532541) (lf 125358016593996) (lf 532541) (lf 532541)) (node (lf 1008927826794610844) (lf 7969786164642314584102) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3211535)) (node (node (lf 14295408787) (lf 1080981565829988392) (lf 14295408787) (lf 14295408787)) (node (lf 125908377247941) (lf 1053967664244621402) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108608643271) (lf 14899675230) (lf 128108608643271) (lf 128108608643271)) (lf 3490139)) (node (node (lf 990878240020267148) (lf 1080981565829988406) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 128656686538946) (lf 7305586267904576503816) (lf 128656686538946) (lf 128656686538946)) (lf 7584194667) (lf 136348502523944)) (node (node (lf 57727112241161) (lf 8855355999663247949896) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311441748167) (lf 8560081965106489327636) (lf 119311441748167) (lf 119311441748167)) (lf 991349) (lf 1035913683047612444))) (node (node (node (lf 112160656195725) (lf 131951865233436) (lf 112160656195725) (lf 112160656195725)) (node (lf 106115691389089) (lf 1026937269984641108) (lf 106115691389089) (lf 106115691389089)) (node (lf 1585320401457348696) (lf 127554489745446) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391773)) (node (node (lf 10805764245) (lf 1117018059967332392) (lf 10805764245) (lf 10805764245)) (node (lf 98531217821735768159698950) (lf 128657893703776) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454243941) (lf 127556503011396) (lf 62129454243941) (lf 62129454243941)) (lf 3391851)) (node (node (lf 12819095707) (lf 16107044918) (lf 12819095707) (lf 12819095707)) (node (lf 1062970472097415308) (lf 891813890416492552) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1957999) (lf 918844284206678088)) (node (node (lf 11068532865974057385996) (lf 117661166649416) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 53332287348821) (lf 828759098526138390) (lf 53332287348821) (lf 53332287348821)) (lf 1693419988264583256) (lf 7527136358968959959068))))) (node (node (node (node (node (lf 286731) (lf 8412580074508629049372) (lf 286731) (lf 286731)) (node (lf 3154468903) (lf 9150593976835685220424) (lf 3154468903) (lf 3154468903)) (node (lf 66526426882121) (lf 891813891356016662) (lf 66526426882121) (lf 66526426882121)) (lf 136904835801273)) (node (node (lf 1302673) (lf 125351036895272) (lf 1302673) (lf 1302673)) (node (lf 141300197630113) (lf 14227816532) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025212065) (lf 1071957877793341482) (lf 123710025212065) (lf 123710025212065)) (lf 3277089)) (node (node (lf 14563942551) (lf 15435874344) (lf 14563942551) (lf 14563942551)) (node (lf 127007486189767) (lf 126459138850916) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454243913) (lf 127556637229126) (lf 62129454243913) (lf 62129454243913)) (lf 3408241)) (node (node (lf 1318945) (lf 8265042170506912530496) (lf 1318945) (lf 1318945)) (node (lf 6375989319) (lf 1044936277747367944) (lf 6375989319) (lf 6375989319)) (lf 132507192090855) (lf 1117002667811340360))) (node (node (node (lf 872488965) (lf 7896125283639350624284) (lf 872488965) (lf 872488965)) (node (lf 7583703081) (lf 954875277229064268) (lf 7583703081) (lf 7583703081)) (node (lf 14564368585) (lf 999900282681540634) (lf 14564368585) (lf 14564368585)) (lf 2105565)) (node (node (lf 3288604689) (lf 1026930672914726952) (lf 3288604689) (lf 3288604689)) (node (lf 13624729795) (lf 128657088397396) (lf 13624729795) (lf 13624729795)) (node (lf 15772459235) (lf 118759067680816) (lf 15772459235) (lf 15772459235)) (lf 3473729)) (node (node (lf 972878685320413320) (lf 918844280247222326) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 57730333745221) (lf 792708309462679560) (lf 57730333745221) (lf 57730333745221)) (lf 136904835916005) (lf 3391869)) (node (node (lf 15100813457) (lf 8412679173491640680512) (lf 15100813457) (lf 15100813457)) (node (lf 14295916691) (lf 6494001588452941152268) (lf 14295916691) (lf 14295916691)) (lf 1657386792662171696) (lf 14362001419))) (node (node (node (lf 73735) (lf 9150539909450900865052) (lf 73735) (lf 73735)) (node (lf 11437512784544503578662) (lf 1080976068271882316) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510321741) (lf 1044936279357980704) (lf 6510321741) (lf 6510321741)) (lf 3482023)) (node (node (lf 1220629) (lf 116554273030184) (lf 1220629) (lf 1220629)) (node (lf 117111478853827) (lf 8855473100950141190230) (lf 117111478853827) (lf 117111478853827)) (node (lf 15906709733) (lf 13154844740) (lf 15906709733) (lf 15906709733)) (lf 3391829)) (node (node (lf 51129505521677) (lf 1008922871206674486) (lf 51129505521677) (lf 51129505521677)) (node (lf 1663051) (lf 6124949611188743929864) (lf 1663051) (lf 1663051)) (lf 109412288176133265261609034) (lf 1116978478555529244)) (node (node (lf 56628540153895) (lf 125357211287616) (lf 56628540153895) (lf 56628540153895)) (node (lf 972894631594852500) (lf 1071957875780075532) (lf 972894631594852500) (lf 972894631594852500)) (lf 974947) (lf 16107044875))) (node (node (node (lf 352267) (lf 8855446047466539712540) (lf 352267) (lf 352267)) (node (lf 11732417495893667069982) (lf 128656551526476) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 12913153249393756454942) (lf 12349390886) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3195157)) (node (node (lf 1745045) (lf 128649974726696) (lf 1745045) (lf 1745045)) (node (lf 7822338331541218279556) (lf 15704342618) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407143526567) (lf 1071975470918910040) (lf 131407143526567) (lf 131407143526567)) (lf 3490145)) (node (node (lf 4228128799) (lf 1026943867054456886) (lf 4228128799) (lf 4228128799)) (node (lf 12249124504285601153036) (lf 7305631303900850290696) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 7584194637) (lf 123151745204235)) (node (node (lf 1400875) (lf 8265096218100487585864) (lf 1400875) (lf 1400875)) (node (lf 118211661586583) (lf 118757188632596) (lf 118211661586583) (lf 118211661586583)) (lf 8121147479) (lf 864776894657511452)))) (node (node (node (node (lf 1106053) (lf 9150449837458353291292) (lf 1106053) (lf 1106053)) (node (lf 11879702695) (lf 8855464086054305038408) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769417) (lf 108861718052886) (lf 66526963769417) (lf 66526963769417)) (lf 1121531562716496056)) (node (node (lf 1433735) (lf 918839882200645672) (lf 1433735) (lf 1433735)) (node (lf 1153027620231053472) (lf 8855446078252865290324) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1153045214564942040) (lf 12349472816) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3457321)) (node (node (lf 14563942549) (lf 1117024657037197352) (lf 14563942549) (lf 14563942549)) (node (lf 7896134315035445444742) (lf 9150666049822886068324) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731273269289) (lf 130855440597066) (lf 57731273269289) (lf 57731273269289)) (lf 3359091)) (node (node (lf 10625756967207516225552) (lf 8265060184905422045248) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14966972619) (lf 108860778528776) (lf 14966972619) (lf 14966972619)) (lf 132507192058031) (lf 1035940073541779532))) (node (node (node (lf 4630618117) (lf 8486421093999130017820) (lf 4630618117) (lf 4630618117)) (node (lf 132504104607889) (lf 8855392030659290234956) (lf 132504104607889) (lf 132504104607889)) (node (lf 16711885001) (lf 7305658338692754096160) (lf 16711885001) (lf 16711885001)) (lf 17249018081)) (node (node (lf 10805715081) (lf 1117002666804314152) (lf 10805715081) (lf 10805715081)) (node (lf 15235375299) (lf 1026938369496268886) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 8781623053369664536624) (lf 15504007363) (lf 15504007363)) (lf 3195205)) (node (node (lf 10404368998033136959498) (lf 1008916274136809526) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 119310502125765) (lf 972854493581082636) (lf 119310502125765) (lf 119310502125765)) (lf 136904835915977) (lf 3506557)) (node (node (lf 2886000675) (lf 117660629778496) (lf 2886000675) (lf 2886000675)) (node (lf 1744981) (lf 7305676342096147333132) (lf 1744981) (lf 1744981)) (lf 141303419363505) (lf 1117015861950873696))) (node (node (node (lf 1122439) (lf 8412679153700431380508) (lf 1122439) (lf 1122439)) (node (lf 16711688377) (lf 8634085144969901506636) (lf 16711688377) (lf 16711688377)) (node (lf 6241755165) (lf 8560172043696106668064) (lf 6241755165) (lf 6241755165)) (lf 3227913)) (node (node (lf 1243039678052057092) (lf 1053958868151468072) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 125908377182403) (lf 128657222615126) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 972886383511928902) (lf 1892455) (lf 1892455)) (lf 3359063)) (node (node (lf 121506840682651) (lf 1080980466318344246) (lf 121506840682651) (lf 121506840682651)) (node (lf 113813212455107) (lf 6124985639985762959368) (lf 113813212455107) (lf 113813212455107)) (lf 131407411765419) (lf 112159246352424)) (node (node (lf 88859811084653856798556166) (lf 128655746220096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 52232775721031) (lf 7969903243938975268876) (lf 52232775721031) (lf 52232775721031)) (lf 811091) (lf 864776894657396764))) (node (node (node (lf 5167620109) (lf 125354795368476) (lf 5167620109) (lf 5167620109)) (node (lf 1581121) (lf 8265105231896812109908) (lf 1581121) (lf 1581121)) (node (lf 1008928926440472734) (lf 7305793449980110340134) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3227927)) (node (node (lf 10256632915856606773254) (lf 1035951066443415592) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8412670172896167501956) (lf 8634103170363527299168) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9076870068535266394310) (lf 107764890763326) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424613)) (node (node (lf 4228112407) (lf 1053967664244621366) (lf 4228112407) (lf 4228112407)) (node (lf 121509793849485) (lf 91268592222216) (lf 121509793849485) (lf 121509793849485)) (lf 893005) (lf 1105974)) (node (node (lf 3288686605) (lf 9150539933640156676168) (lf 3288686605) (lf 3288686605)) (node (lf 135804116066455) (lf 828750302432985110) (lf 135804116066455) (lf 135804116066455)) (lf 16712130791) (lf 963856087936057372)))) (node (node (node (node (lf 1204359) (lf 7896107269240841109532) (lf 1204359) (lf 1204359)) (node (lf 12819226795) (lf 9150620998433449492552) (lf 12819226795) (lf 12819226795)) (node (lf 123709622509769) (lf 127553416003606) (lf 123709622509769) (lf 123709622509769)) (lf 1007725)) (node (node (lf 1695919) (lf 1026926274868150312) (lf 1695919) (lf 1695919)) (node (lf 5033730115) (lf 8634103163766457532500) (lf 5033730115) (lf 5033730115)) (node (lf 1153045214564909216) (lf 7305793455477668479024) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3457325)) (node (node (lf 12416458889) (lf 954868679756480566) (lf 12416458889) (lf 12416458889)) (node (lf 8486466157489704943750) (lf 128658296356966) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500738633) (lf 127558247841886) (lf 66527500738633) (lf 66527500738633)) (lf 3424633)) (node (node (lf 15100813471) (lf 7896161332227578953792) (lf 15100813471) (lf 15100813471)) (node (lf 16040845519) (lf 127552476479496) (lf 16040845519) (lf 16040845519)) (lf 1080995317913796782) (lf 1008922873824018516))) (node (node (node (lf 13221568645) (lf 112160655638556) (lf 13221568645) (lf 13221568645)) (node (lf 1080969475564880016) (lf 8265105227498765598796) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 104576584825608357357961242) (lf 7305703374689027883040) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17248821441)) (node (node (lf 1543675923) (lf 1008918473160097832) (lf 1543675923) (lf 1543675923)) (node (lf 46734412161093) (lf 8412724221582542372950) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 909831590682116158) (lf 1876069) (lf 1876069)) (lf 3227975)) (node (node (lf 10671579283) (lf 13422362678) (lf 10671579283) (lf 10671579283)) (node (lf 128106595147913) (lf 11812118576) (lf 128106595147913) (lf 128106595147913)) (lf 136905372803273) (lf 105562176487435)) (node (node (lf 11476983971) (lf 1080969471202115648) (lf 11476983971) (lf 11476983971)) (node (lf 102762974726248130400632852) (lf 96766418878476) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9445818464107210014896) (lf 15301640203))) (node (node (node (lf 1122313) (lf 1008892084881145884) (lf 1122313) (lf 1122313)) (node (lf 1556650) (lf 8634103159368411021388) (lf 1556650) (lf 1556650)) (node (lf 14832804045) (lf 828759099599880230) (lf 14832804045) (lf 14832804045)) (lf 3195149)) (node (node (lf 14295408787) (lf 1008923970718318632) (lf 14295408787) (lf 14295408787)) (node (lf 125908377215173) (lf 1053965465221333082) (lf 125908377215173) (lf 125908377215173)) (node (lf 108203214782563847118798886) (lf 13557497930) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391835)) (node (node (lf 720662262378037388) (lf 1008923970718318646) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 113263389532354) (lf 8559955857719852957704) (lf 113263389532354) (lf 113263389532354)) (lf 1062978719843958954) (lf 125353386082344)) (node (node (lf 126455515504774) (lf 918844281186779208) (lf 126455515504774) (lf 126455515504774)) (node (lf 103367511432038939215151174) (lf 87970862596116) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2023635) (lf 963856087935942684))) (node (node (node (lf 85771571798148) (lf 8855491083462813499420) (lf 85771571798148) (lf 85771571798148)) (node (lf 11806208975238779502624) (lf 9150548947436481200212) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 122609909481630) (lf 8560181054193896308774) (lf 122609909481630) (lf 122609909481630)) (lf 3195163)) (node (node (lf 14429642899) (lf 1035953265466703912) (lf 14429642899) (lf 14429642899)) (node (lf 56630151028807) (lf 8855473106447699329120) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870068535266164902) (lf 111063828348996) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359079)) (node (node (lf 12819112095) (lf 1080990361923141686) (lf 12819112095) (lf 12819112095)) (node (lf 990904631520952460) (lf 7305703361494888349704) (lf 990904631520952460) (lf 990904631520952460)) (lf 16175177957) (lf 1116998269764829248)) (node (node (lf 1351112876781551628) (lf 8634040106774604464200) (lf 1351112876781551628) (lf 1351112876781551628)) (node (lf 9076770979996205891734) (lf 6494001593950499291158) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2039929) (lf 1053928081825644572)))) (node (node (node (node (lf 1597587) (lf 8855337961075482624028) (lf 1597587) (lf 1597587)) (node (lf 16040583343) (lf 128656283091016) (lf 16040583343) (lf 16040583343)) (node (lf 14564384969) (lf 855785094605422618) (lf 14564384969) (lf 14564384969)) (lf 892989)) (node (node (lf 2214731789) (lf 1116998268757737512) (lf 2214731789) (lf 2214731789)) (node (lf 13356277955) (lf 8855473099850629562452) (lf 13356277955) (lf 13356277955)) (node (lf 7181475939) (lf 108863462883376) (lf 7181475939) (lf 7181475939)) (lf 3309887)) (node (node (lf 828750302433935496) (lf 1053947873035026486) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 40136939708425) (lf 9150666053121420951658) (lf 40136939708425) (lf 40136939708425)) (lf 66528037642281) (lf 3539321)) (node (node (lf 15100813469) (lf 8855392024062220468288) (lf 15100813469) (lf 15100813469)) (node (lf 6107603027) (lf 7453178237092054122508) (lf 6107603027) (lf 6107603027)) (lf 1974385) (lf 14228185172))) (node (node (node (lf 1220741) (lf 8412670146501176623132) (lf 1220741) (lf 1220741)) (node (lf 1507476) (lf 117661435084876) (lf 1507476) (lf 1507476)) (node (lf 6241869909) (lf 891813892027105312) (lf 6241869909) (lf 6241869909)) (lf 3227907)) (node (node (lf 14161191059) (lf 1080976068271767592) (lf 14161191059) (lf 14161191059)) (node (lf 55531042086981) (lf 123159664394326) (lf 55531042086981) (lf 55531042086981)) (node (lf 13134604257418583777348) (lf 1044939579503476798) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3391821)) (node (node (lf 18143888236557) (lf 1026932871938015286) (lf 18143888236557) (lf 18143888236557)) (node (lf 1044945627757707400) (lf 127555697860712) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1117024664621465800) (lf 954848891969896476)) (node (node (lf 15302148228) (lf 8855446067257749012544) (lf 15302148228) (lf 15302148228)) (node (lf 121510599237829) (lf 909828289194442764) (lf 121510599237829) (lf 121510599237829)) (lf 1153054011597586608) (lf 15435874315))) (node (node (node (lf 13490069641) (lf 10469720092) (lf 13490069641) (lf 13490069641)) (node (lf 4362575901) (lf 8855473095452583051340) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 8560081975002093977638) (lf 1826911) (lf 1826911)) (lf 3244303)) (node (node (lf 1286293) (lf 1117010363385823272) (lf 1286293) (lf 1286293)) (node (lf 117111747289221) (lf 15301640282) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805726957799) (lf 15570763880) (lf 135805726957799) (lf 135805726957799)) (lf 3277151)) (node (node (lf 990879889489035404) (lf 14362001462) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1679437) (lf 82472499068936) (lf 1679437) (lf 1679437)) (lf 7315742821) (lf 1105960)) (node (node (lf 57727649128457) (lf 9150503904843137646664) (lf 57727649128457) (lf 57727649128457)) (node (lf 135804653084887) (lf 8781442893991406600212) (lf 135804653084887) (lf 135804653084887)) (lf 958565) (lf 1053928081825529884))) (node (node (node (lf 112160656171140) (lf 136349911810076) (lf 112160656171140) (lf 112160656171140)) (node (lf 106115691323553) (lf 1035944469373599828) (lf 106115691323553) (lf 106115691323553)) (node (lf 12986944728738600517664) (lf 130853024677926) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3490077)) (node (node (lf 10134659209) (lf 15301640232) (lf 10134659209) (lf 10134659209)) (node (lf 113812943986883) (lf 131956428636256) (lf 113812943986883) (lf 113812943986883)) (node (lf 66527500755045) (lf 130855037943876) (lf 66527500755045) (lf 66527500755045)) (lf 3457387)) (node (node (lf 14966579355) (lf 16643981366) (lf 14966579355) (lf 14966579355)) (node (lf 1695823) (lf 909828288926007304) (lf 1695823) (lf 1695823)) (lf 62129856929895) (lf 963880280480464968)) (node (node (lf 1351139265865924620) (lf 1053952271081750600) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 48934106603593) (lf 96767089967126) (lf 48934106603593) (lf 48934106603593)) (lf 1693419988130267224) (lf 7822284264148849655836))))) (node (node (node (node (node (lf 286739) (lf 8486367050803601473564) (lf 286739) (lf 286739)) (node (lf 4228243495) (lf 123158724870216) (lf 4228243495) (lf 4228243495)) (node (lf 53332287332425) (lf 972878684648833046) (lf 53332287332425) (lf 53332287332425)) (lf 1153058410315186392)) (node (node (lf 1433745) (lf 126450682740776) (lf 1433745) (lf 1433745)) (node (lf 869299194036617376) (lf 8412724220483030745172) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 141302345490649) (lf 8781541985277836836906) (lf 141302345490649) (lf 141302345490649)) (lf 3162407)) (node (node (lf 14564139159) (lf 1080992560946429992) (lf 14564139159) (lf 14564139159)) (node (lf 127008023060679) (lf 8855491123045232099428) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454243881) (lf 130855172161606) (lf 62129454243881) (lf 62129454243881)) (lf 3441009)) (node (node (lf 53330676293661) (lf 9150485886046581620800) (lf 53330676293661) (lf 53330676293661)) (node (lf 7449731143) (lf 1071957875511640072) (lf 7449731143) (lf 7449731143)) (lf 132507192090831) (lf 13422878792))) (node (node (node (lf 1409359877) (lf 918820091930968092) (lf 1409359877) (lf 1409359877)) (node (lf 7583834161) (lf 8265096220299510841420) (lf 7583834161) (lf 7583834161)) (node (lf 16711885013) (lf 107762474844186) (lf 16711885013) (lf 16711885013)) (lf 1941725)) (node (node (lf 9731940489) (lf 1035937872303685672) (lf 9731940489) (lf 9731940489)) (node (lf 14161600707) (lf 9150666041026793046100) (lf 14161600707) (lf 14161600707)) (node (lf 15369789635) (lf 122057602613296) (lf 15369789635) (lf 15369789635)) (lf 3506497)) (node (node (lf 1269787) (lf 954873077803057206) (lf 1269787) (lf 1269787)) (node (lf 48933166948361) (lf 720652914447876108) (lf 48933166948361) (lf 48933166948361)) (lf 128108608659657) (lf 3416479)) (node (node (lf 15101075617) (lf 8634040102376557953088) (lf 15101075617) (lf 15101075617)) (node (lf 14430134467) (lf 7231871351402665394188) (lf 14430134467) (lf 14430134467)) (lf 1657386792527921200) (lf 136348502523994))) (node (node (node (lf 188423) (lf 116558702215196) (lf 188423) (lf 188423)) (node (lf 11437512784544503578646) (lf 1117004865827717196) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510321693) (lf 1071957877122252832) (lf 6510321693) (lf 6510321693)) (lf 3514795)) (node (node (lf 46731190509587) (lf 1008922871206674472) (lf 46731190509587) (lf 46731190509587)) (node (lf 125907571876035) (lf 126458199326806) (lf 125907571876035) (lf 125907571876035)) (node (lf 15638241477) (lf 999906881764573252) (lf 15638241477) (lf 15638241477)) (lf 3424597)) (node (node (lf 85837127663781805736280076) (lf 1026937269984591926) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 58829979623499) (lf 6493884492663606050824) (lf 58829979623499) (lf 58829979623499)) (lf 109412288176133265261609002) (lf 10470088732)) (node (node (lf 30239724199971) (lf 8855473088855513284672) (lf 30239724199971) (lf 30239724199971)) (node (lf 990909030104334484) (lf 7305793435686459179020) (lf 990909030104334484) (lf 990909030104334484)) (lf 974931) (lf 16643981319))) (node (node (node (lf 614411) (lf 123155772080156) (lf 614411) (lf 614411)) (node (lf 12953575599) (lf 9150666036628746534988) (lf 12953575599) (lf 12953575599)) (node (lf 123710025162959) (lf 972878685722574886) (lf 123710025162959) (lf 123710025162959)) (lf 3277077)) (node (node (lf 10537312389) (lf 136347495645224) (lf 10537312389) (lf 10537312389)) (node (lf 8412634141899923931268) (lf 16107044954) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805726941383) (lf 1044957171689521246) (lf 135805726941383) (lf 135805726941383)) (lf 3514795)) (node (node (lf 6375612447) (lf 1035951066443415606) (lf 6375612447) (lf 6375612447)) (node (lf 100344827939107644646129676) (lf 87970057289736) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 925805) (lf 125351036895243)) (node (node (lf 15772016811) (lf 8486457146985404858440) (lf 15772016811) (lf 15772016811)) (node (lf 135804653068487) (lf 122055723565076) (lf 135804653068487) (lf 135804653068487)) (lf 8121147447) (lf 900805692213346332)))) (node (node (node (node (lf 1204357) (lf 105563585773596) (lf 1204357) (lf 1204357)) (node (lf 12819243183) (lf 9150611991234194735176) (lf 12819243183) (lf 12819243183)) (node (lf 123709622509781) (lf 111060741341206) (lf 123709622509781) (lf 123709622509781)) (lf 1153058409375531192)) (node (node (lf 1695879) (lf 954868679756480552) (lf 1695879) (lf 1695879)) (node (lf 1153027619828400288) (lf 9150593983432754987092) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1013431976714764448) (lf 972878686393663536) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3522857)) (node (node (lf 12416360585) (lf 16107044904) (lf 12416360585) (lf 12416360585)) (node (lf 8486430125394151096454) (lf 131956697071716) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642341) (lf 122060286967896) (lf 66528037642341) (lf 66528037642341)) (lf 3252619)) (node (node (lf 10805829789) (lf 8486421113790339317824) (lf 10805829789) (lf 10805829789)) (node (lf 16040714443) (lf 111059801817096) (lf 16040714443) (lf 16040714443)) (lf 131407411994831) (lf 1117004866834595916))) (node (node (node (lf 4630683653) (lf 8633995046589074866204) (lf 4630683653) (lf 4630683653)) (node (lf 105564995960976) (lf 9150539935839179931724) (lf 105564995960976) (lf 105564995960976)) (node (lf 9150593986187843240136) (lf 91270202834976) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 17249018049)) (node (node (lf 11879456905) (lf 13422362664) (lf 11879456905) (lf 11879456905)) (node (lf 8338874188302428700867) (lf 1053959967663145046) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007331) (lf 8781695110963702595632) (lf 15504007331) (lf 15504007331)) (lf 3227973)) (node (node (lf 87421711769747) (lf 1053952271081603126) (lf 87421711769747) (lf 87421711769747)) (node (lf 128106595147973) (lf 1044926381270302758) (lf 128106595147973) (lf 128106595147973)) (lf 136905372803301) (lf 3539325)) (node (node (lf 1368227) (lf 1008911876090445888) (lf 1368227) (lf 1368227)) (node (lf 51133264076869) (lf 7453250294686092181516) (lf 51133264076869) (lf 51133264076869)) (lf 132507057856689) (lf 15033491552))) (node (node (node (lf 1237127) (lf 8634040082585348653084) (lf 1237127) (lf 1237127)) (node (lf 2039993) (lf 8855446073854818779212) (lf 2039993) (lf 2039993)) (node (lf 15101305045) (lf 108862389141536) (lf 15101305045) (lf 15101305045)) (lf 3260681)) (node (node (lf 1243039678521843716) (lf 1080980466318344232) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 117111747322053) (lf 131955757547606) (lf 117111747322053) (lf 117111747322053)) (node (lf 61029942616103) (lf 999907981276201030) (lf 61029942616103) (lf 61029942616103)) (lf 3408215)) (node (node (lf 121506572230805) (lf 1117009263874179126) (lf 121506572230805) (lf 121506572230805)) (node (lf 129206509478091) (lf 6493920521460625080328) (lf 129206509478091) (lf 129206509478091)) (lf 1071986469458690250) (lf 116557292929064)) (node (node (lf 95668720124038) (lf 9150666030031676768320) (lf 95668720124038) (lf 95668720124038)) (node (lf 52232775720983) (lf 118756651761676) (lf 52232775720983) (lf 52232775720983)) (lf 811059) (lf 900805692213231644))) (node (node (node (lf 81000833945388945089052676) (lf 8634112140179386712092) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35738356162593) (lf 8412679184486756958292) (lf 35738356162593) (lf 35738356162593)) (node (lf 123160269340830) (lf 107763280150566) (lf 123160269340830) (lf 123160269340830)) (lf 3277079)) (node (node (lf 10256777031044682629126) (lf 1053965465221333032) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 47833655337027) (lf 8855464099248444571744) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076870068535266394278) (lf 108864402407486) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457381)) (node (node (lf 6375596055) (lf 1080989262411497526) (lf 6375596055) (lf 6375596055)) (node (lf 121509793800333) (lf 8560036922513145774088) (lf 121509793800333) (lf 121509793800333)) (lf 16175177963) (lf 442379)) (node (node (lf 4093992973) (lf 116561655005256) (lf 4093992973) (lf 4093992973)) (node (lf 9076798002144061571270) (lf 7305631311597431685142) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16712130775) (lf 85767947206684)))) (node (node (node (node (lf 1335431) (lf 900805693421453340) (lf 1335431) (lf 1335431)) (node (lf 16040452267) (lf 126457259802696) (lf 16040452267) (lf 16040452267)) (node (lf 136904298930391) (lf 7305631313796454940698) (lf 136904298930391) (lf 136904298930391)) (lf 1007709)) (node (node (lf 927837191354318982) (lf 1035933474257109032) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 5033746499) (lf 8855464092651374805076) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214430691488) (lf 107763951239216) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3506477)) (node (node (lf 14563942537) (lf 963875879145439286) (lf 14563942537) (lf 14563942537)) (node (lf 1646665) (lf 9150666050922397696102) (lf 1646665) (lf 1646665)) (node (lf 66527500738601) (lf 130857453863016) (lf 66527500738601) (lf 66527500738601)) (lf 3449251)) (node (node (lf 123708011454623) (lf 8265096213702441074752) (lf 123708011454623) (lf 123708011454623)) (node (lf 1071978770998051014) (lf 130851011411976) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1080995317913600174) (lf 1035944471588290644))) (node (node (node (lf 10000375941) (lf 7896161312436369653788) (lf 10000375941) (lf 10000375941)) (node (lf 1080969475564880016) (lf 8412679180088710447180) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 104576584816600607743361050) (lf 96767761055776) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 1157561459784024256)) (node (node (lf 1812127763) (lf 1026932871938015272) (lf 1812127763) (lf 1812127763)) (node (lf 55530505183301) (lf 8634085150467459645526) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076773038304280644) (lf 12752191550) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3260743)) (node (node (lf 86871888846994) (lf 954875276826345526) (lf 86871888846994) (lf 86871888846994)) (node (lf 119310502109321) (lf 11812167728) (lf 119310502109321) (lf 119310502109321)) (lf 1117024664621465828) (lf 126452897726475)) (node (node (lf 15235113123) (lf 1116998268757950528) (lf 15235113123) (lf 15235113123)) (node (lf 102762974726246480931749908) (lf 8560081960708442816524) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1085498367919587504) (lf 1053968765702455398))) (node (node (node (lf 40134926016521) (lf 1026906483659063324) (lf 40134926016521) (lf 40134926016521)) (node (lf 1556634) (lf 8855464088253328293964) (lf 1556634) (lf 1556634)) (node (lf 14832803997) (lf 7305703377987562766374) (lf 14832803997) (lf 14832803997)) (lf 3244301)) (node (node (lf 10537312403) (lf 1035945568885194792) (lf 10537312403) (lf 10537312403)) (node (lf 117111478853765) (lf 1117015860944044122) (lf 117111478853765) (lf 117111478853765)) (node (lf 108203214755541699262988326) (lf 999910180299456586) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3440987)) (node (node (lf 990879889489084564) (lf 1026938369496236086) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 128656686547147) (lf 6493929528659879837704) (lf 128656686547147) (lf 128656686547147)) (lf 1071985919098699946) (lf 126452897726504)) (node (node (lf 26940786663433) (lf 8265060189303468556360) (lf 26940786663433) (lf 26940786663433)) (node (lf 103367511405016791359471638) (lf 6494001592850987663380) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1859795) (lf 85767947091996))) (node (node (node (lf 918820095555379332) (lf 128653330300956) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1441187618913386528) (lf 117661971955796) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1843297) (lf 118758396592166) (lf 1843297) (lf 1843297)) (lf 3244315)) (node (node (lf 14429708439) (lf 1053967664244621352) (lf 14429708439) (lf 14429708439)) (node (lf 56630687899719) (lf 126458870415456) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870067985174806694) (lf 118760409858116) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457383)) (node (node (lf 14966595743) (lf 15435874358) (lf 14966595743) (lf 14966595743)) (node (lf 1062962225558880396) (lf 96766150443016) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16175177933) (lf 12886007872)) (node (node (lf 1351139265865973802) (lf 8855401035659521736776) (lf 1351139265865973802) (lf 1351139265865973802)) (node (lf 9076798002144061472918) (lf 91269531746326) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 13872496543863466164312) (lf 10469425180)))) (node (node (node (node (lf 1597603) (lf 9150485866255372320796) (lf 1597603) (lf 1597603)) (node (lf 1450033) (lf 9150666034429723279432) (lf 1450033) (lf 1450033)) (node (lf 16711885015) (lf 882806692369694746) (lf 16711885015) (lf 16711885015)) (lf 761917)) (node (node (lf 3288473613) (lf 12885426216) (lf 3288473613) (lf 3288473613)) (node (lf 13624713411) (lf 126458065109076) (lf 13624713411) (lf 13624713411)) (node (lf 7181492323) (lf 8560181059691454447664) (lf 7181492323) (lf 7181492323)) (lf 3350935)) (node (node (lf 972865490509791368) (lf 1080969471201902646) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 57730333745223) (lf 131957099724906) (lf 57730333745223) (lf 57730333745223)) (lf 62129453998121) (lf 3187075)) (node (node (lf 123705863938193) (lf 9150539929242110165056) (lf 123705863938193) (lf 123705863938193)) (node (lf 6107619411) (lf 84671790792716) (lf 6107619411) (lf 6107619411)) (lf 62129856913457) (lf 1008923973335646294))) (node (node (node (lf 13221666949) (lf 8486457122796149047324) (lf 13221666949) (lf 13221666949)) (node (lf 30239992635415) (lf 1008918473160212556) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241869901) (lf 12349341728) (lf 6241869901) (lf 6241869901)) (lf 3260675)) (node (node (lf 10403111059) (lf 1117004865827602472) (lf 10403111059) (lf 10403111059)) (node (lf 97926681079912863791333380) (lf 8634103164865969160278) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241507) (lf 1071961177267748926) (lf 15638241507) (lf 15638241507)) (lf 3457357)) (node (node (lf 33537319477275) (lf 1080976068271767606) (lf 33537319477275) (lf 33537319477275)) (node (lf 8560262138234951729288) (lf 130854232694894) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1117024664621449416) (lf 963856091224653852)) (node (node (lf 1368103) (lf 123158187999296) (lf 1368103) (lf 1368103)) (node (lf 119311307415701) (lf 12349177868) (lf 119311307415701) (lf 119311307415701)) (lf 958563) (lf 15704580202))) (node (node (node (lf 900799099506311300) (lf 8412724189696705167388) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 499741) (lf 126457528238156) (lf 499741) (lf 499741)) (node (lf 53332690034775) (lf 8781442903887011250214) (lf 53332690034775) (lf 53332690034775)) (lf 3260687)) (node (node (lf 14295474325) (lf 14362001448) (lf 14295474325) (lf 14295474325)) (node (lf 125907840311429) (lf 15435874394) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407277777095) (lf 15973417070) (lf 131407277777095) (lf 131407277777095)) (lf 3318163)) (node (node (lf 1302559) (lf 123151745499190) (lf 1302559) (lf 1302559)) (node (lf 42336231399437) (lf 828747002958528520) (lf 42336231399437) (lf 42336231399437)) (lf 7315742797) (lf 327691)) (node (node (lf 1333122667527872550) (lf 112163608428616) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 135804250415303) (lf 12349243412) (lf 135804250415303) (lf 135804250415303)) (lf 958549) (lf 1080949679992406044))) (node (node (node (lf 647215) (lf 112155286749224) (lf 647215) (lf 647215)) (node (lf 106115288670369) (lf 1053958868151517268) (lf 106115288670369) (lf 106115288670369)) (node (lf 1585320401457315872) (lf 8560262118987189125158) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3178785)) (node (node (lf 12416376981) (lf 1053968763756265512) (lf 12416376981) (lf 12416376981)) (node (lf 118210990497987) (lf 136354475212896) (lf 118210990497987) (lf 118210990497987)) (node (lf 57731273498697) (lf 111063962566726) (lf 57731273498697) (lf 57731273498697)) (lf 3244399)) (node (node (lf 12819095703) (lf 7822320312737077985344) (lf 12819095703) (lf 12819095703)) (node (lf 5302214727) (lf 12349145096) (lf 5302214727) (lf 5302214727)) (lf 61030076833839) (lf 109960223211592)) (node (node (lf 1351139265865973772) (lf 1117002666804461640) (lf 1351139265865973772) (lf 1351139265865973772)) (node (lf 66526426882133) (lf 7969786155846221561878) (lf 66526426882133) (lf 66526426882133)) (lf 141303956300009) (lf 7896071240443822080028))))))
set_option maxRecDepth 524288 in
private def p26146 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xede2ef83b6876b177c1da45f98bb617e221bc613086d10d630984348e07184c69a45fd8bb617f21d9c5df07651c0612f8d268ddb096c68d44bd8bba12f225bc5dd096d12e62ee84b88da31c5c36846e78e2e1bb235ec7270e491aae39386bc8d231c9c348467b8e4e19ea31ec70f0c79072e38f81ca8c731c7c31c46a98d561aa234cc6ab0d311a3e355868e8dcb1b9c37246db8dce1b6a365c6e70d951b0637386c08cfb1b9c33e46fd8e161bf237bc70b0ded1afe38586be8ddf1c2c37745d18e62174237cc7310df11bd639886f48dbf1b7c38146dd8e021b72342c7010d0918ee390863a8d5b1c8435646218e5e1882394c72d0c411c9639286208e471c8c310470d8e56188231fc7290c41174638685d0801718fc005463d8c7a002a31dc63b001518e631c800a9c0b01447024e158c2638520e7c051039d074e02881d283a301440e841d580a20752187c053061d03e602780f880bf013402f431180a60c42189c05306250c36029830c9b3317b46cc4d6b854a35aa6a8c0331aa138ee2bc86289c7312c40104def814619946f746958e161a5271bc0a31bdd38d631a8d389c6717bc3034e31898e0b9a18ac053062938be0bb84748d3b1b7c34e4e2d8c4a0a22715c0b501d938a600e82ea9c4f06bc0de4e25860e0fd2711c2170b35197e026803300bd020632f80809c4310a424b4e1f8726025a70ec0af012d199e38086669bbf15f448746b18d621922359c6ab0d5209da33ac6750d65376610580969b9f02046ec80ee8d130d6c00c80968cb301140774651844a089c44f41cb8cb20202003c0e9078d000e05081d70402011432886df0d12072c00380031b9d194602286510ce2377a6e9c0811ba6063233bc66d0ced375e00580811bae18ea35cc2110b351abe38786ae8d3f1a7c35c465b8cb6020270dc2110b65199633280c89c0f381c13b4e19858e352270bc64d0cad385621d839f08be10d2709c45f15e137160288dc49c23077c707c68d0e31368e12d822304ed1a2e6d1868a9c1b01140508163031203b433686829c1702ac1174e09815637b2703c7150d45381610681ce9c0717e4700c6210e261c9c392468d8e161a32085c28902160a3207fc0ff01f60a2a6ffc24b0479191e32386ca9b8b08346e24dfd9b1211f26e8c0911ba11b5639386d48e2b1c5c38a46618cc202026fdc0c504791b1639386c49bf3037411e4df784960a2a6fac4fd1a8137ce1478dc981523722332c6650e42192a6f3c0a71bcd37c6341864d8e1e19326f7c04903ae37ba079c047010237640794def804e016232ac7210ca937b601c80749bd7020403786590e3e194a6f4c03b00f1379e01880748cbb19740404de581020be432e86b58e1e1ad26f1c38d08e9378614b83d305f5377e02c800101d937760288dc49bb7376404046418c820202336c70f0cd93766336870f0cb91906320865e9b93054c6e446698e3e19a26e5c0590cf302046e586488cdf1c0433c46418c8219bc07646878e3e1a1a33ac7210ce91ac638f86b09baf1c8432d4dd58cfe062a6e9cdcb0cfd3746042822e9b9f03b402c86690e3e19226e6c7210cc91bee39386fa9b971c7c32c4dc9806e01d26e3c051043237160d781ce8e13168c322c6450e11370e1c884749b830b3c6dfc4550781191e323871a9b7b01c41bd4dbb8bc614242fb46438e2a190c35182729b3318ac6cc4db99ada00826dbc1b1007206f26dac0dd1b5d36ce1d08da68d371cc434d4db1830609aa6d7c24f047936b623d86c50e4e1b826d5c0df02ad36a61d084131b4f115c6d2c0df0785368e32186a29b43039411e45fb8bb617ea6cfc5ef083e18bc6cec24d0c151b1e38b86c69b371b0c369c7310da5366629486069b2f02c411746cd8e621b326cac22d0456025a6c9c1b7042e07aa6c8c6210e52190c37684b89b1f084c0f54d8d88aa15e416d83729b1711ec6c4c7150e2e1b8a6c3c4cb0c4e0f026c2c5df07fa0e6c1d94d83801e00741724d81836209626bfc25704b235f60d88d7b842a07aa1fbc2a507ed35e61c582a506b50c7e18f8b909aef18b4307431f972a0c7c5c643e9872206041f4846c8d6f1adc6bac7010cdd136e18784db09c617626b9c08f004135c62ee84bd1adf188437687170e5135b60d985d89ad7014c1c5830c9ad30e341ad4d6780a6181c2f685ef062935962d985bd0422358e1ca80969ac311441bc4d5f8ba6175c1f94d5d82ee11b26adc62f0c1d35662f6860c9aaf11441bd4d558106022c0d54d53812206aa6a8c04d015e017a6a7c0b104fe08da237c2110b310fde1c5835487e30fdc2ea83f088d711bc049846a9a9b0e9c1d48d489a97188413987250e4e1a826a4c1bb037200826a3c4590c5135162198d438c421b4c39887229a83176c2fc84b91a7f1c4c375c7270dd534f60fb8d3b8c421a54385872a9a7311443144d378c2610fc1a384369a6b10ec21a4d338856182a698c0c1026d34be2eb85d509e613b410d81ce957334bc54683ff157134be201840914e534b62ed8521081a17f2695c5db0bce17ea694c25b1339349e12d880a9a4b0e8c1d280209a4715844834d218ace089c2d34d1f8876184c22f839f086534762b2844506c5261668e8403080a261268ec981081a268a4aacd1d125210344aa4d1d880610144964d1b844e159c0fb4d19838a077a2fbc5db0bed) (q (ReplayFast.packedGroup 6 0x2f8c5a9832317d23e145a940f388461cb2004c4d30412197435a82fb00120a6c14c80f3048608fc2fb85d10e212d4e0268b529f2311c41f8431b86362e2a7c7c49d0aba12e27c6c5d70ba60fd23bac745030e1dd27c5c04d02262dfa7c4c08d010616bc11944f580a62f8a278c4f50ba613c27c3c4551d313e160068017063a2f846c5c4c703791d363ad874d0bfa11146c54025804a372a7c1c0531f03332c7bfc31d19893df63968cdc9ef7014c6654207879610ba078c241040e03c27bcc3cb08e53dde00c800d0aee15d4173400788ae001a396c019001a1cb27bac18502393dce2ba84ca9ee315ac25e4f6f811e022c2394f6d82c6072a3cbc7970e9d3dae1cd83b29ed308a413b42f985260be23cbc797038a1d827b3c24f19b63d96047808b08e1333e0268b7e97b7333c2698ce8969f2f6c5a781db17ad080e25184f282cb05941014f63909a100c42f46bb8026006400f8d2507891abe35786ba9ec30e4c1874f5f8112021c2cd4f5d853e0d527adc0751a8e01e2096c43102593d66032806316e216ee1298b60855b0ab42ec45b78b6e188c2dd4e1f82d202dc09d8e1e9eaf029c02f46d98dfa1b627aac7130dd612da7a9c49d096d3d4622984929e9f05d47684f4d8ac6110c203851105723a9a7a5c15902ae00dc03c4f3b89463cea757c4cb00823aba2a2c57d093e15127a4c2c705b20082714c00f1c513d1e2b5825b1e8b088c0ff4f43807601f27a0c6e70e0d3cfe0e28c6a991717b43178608867f0b5419f4bfb97f631541208c8a9e7b114431a87309e77149c2654f39818a0ed279bc5ed0c113b4e769847c9e6b105c7834f338846125a798c1a7051d3cbe0d3828a9e5b1b2c1d94f2b88923c6a794c5750c513c9e2c285b49e4b3a2423e4f2388420f02790c5e71a813c7e2f88e249e3b113c2078e989e3739e431f4f178bb63c5a78cc49d09713c5e7008f158a3a17e2789c34708653c461ce83b489b313642ec47098e121c32787c70d0dde12da2d2c70d0c8a169207fc62501fd3c366a8828e9e171b2c38d8d2a9e13191c1da4f078bde182a5cfc14302762e7a747ce8f0c7d3ab675683b29e0b176c2fb87131e071bac35e85c909713c0610981b503a1083610681d49dff232445882b7114506de2ec81b704b1347e68f840308be1b54370847c9dfb02c413f822e9df702c477cc175012d3bde1c983129deb15bc2a74ef38ac63b1a778c49d1a813bbe21e839d08693bb628784bd1dd734fc2fc4ed9809e3b626d2c453081e0e846d24ee9893a12ea726c0411c993b9e2f385f69dcb176c771cd2b04b63802770c25b044e352a76fc5a31dbb191438c4edb8aae15cc1aa4ed980a60fc276bc20f045d3b56107826a9da71b943944ed1842a025a767c5730aa1373e10c81ce8cef011c6e74129816a05040b481290cee03ba766c04100413ade0bc80bf01f1376e1c58eb681e3058c6ed80f09d970984764c1e504a908e60558078846308e404382309aef10ac6bb4ec7893612e2762c39b07f60ed2761c24f05153b0631786289d7f113c3144ebd889e0f0275dc21504d53ae62b786289d6f0a941874eb58c5618a2176c5750b790b8e171801305d93ace38686450b4d3ac601d836b1d5f0a7c1724ead8d961ca2755c62d0c513aa621d847c9d4f1b1437584b70b9a0eca752c53109953a8e16a8ea187420f1274fc2d507913a7631884969d371c3437e85488543175c265804105420b9274cc3a107853a5e252854e9d2b1b8423d4d8785aa361a749c6cb0e3617ea748c6d71d1f1b1c1da4e8d85a20dea745c6330c513a2637086e30d8a1c541da85c70bf53a1e2b283649d0b12a425380209cfb111c73e41cd887a07320cfc19f0322025a741c7151a553a0670085f69cff06c40f54e7d80c601840a3c25d030e051a73dce150dae39e638a85fa9cef12742a44e758c6a18a20e6c39d086d001632e8005039939ce14e832d061909961ab835b053e355a101c20304de0992738c4ab0a9d1ac6229815c85f300a418e82f90d62016a24ac429091f1254312848e9cdf356c6bb81aa9cdb05b412080ec9c9315c47244e6b830611ca71cc4b31c710aa6684838519fd0a9e15482a70bb139a615182e485030a043144e67841e02c413e822e9ccb117c0c54e63846618cc1454e6187220c5272fc04f02fe025a72ec5b10c51396e25284ca9cb308441174e5784d2025a72ac5771a8d358e0c18d629ca710441d08dc09ca3161c04b4e4f817203e2726c2a305d1392e22486209ac708746b14e49894a1552723cdcd019539162b785549be337c40c54e4387220c32720c4bf0bb138f671e80c8801735d40054e3f853a0b9271ec6690cc537560e58dd49c5708742cc4e1f81de19dc0954de1853a0c5269ac393053a0c3a693c21d1c3d346e03c845902ad1cc62b986288e5f35bc25d472d898e0ba2395c29d05d11c9e22881aa85470a8c15085d88e4b00e41b880788e430874135471f8c56183a26dc05309b51c5e1c08de08e1f13e418f470b82c638aa32cc1630cb1000e0b1800280b3011402c405b808a016a2a4c6110a91151e30885468a8b18442a244338c2610ca25dc5dd097504a603181288257018c095412d80c604b217cc04b05f10d2e033834a85f7012c17d41cd80920732077c04701dd03c602380f081db011c076406f80c201ba1dcc5df0771) (ReplayFast.packedGroup 6 0x160218005063a0c8c04181c119f61c947d48ca8800b058c05080b51c6e075c10086490c9a19a4343865905ee0bcc00241c182c6028418e80b5008607045f18c971c6e075c10086490c9a1ccc32e866905e619620e0c0a1062e009c05a80830086006400680cd0e4a131c331866705020b9c334864f06d6016471b8ca300ce07020e4c317063a0c8c01380b500a207245e48ba917a20334333864f17c638dc5da41c986460c7402881c918f63e9463741c9828601840508027016a010c0e480591c7a07060b180a1004e02d438586590386070417782f31bad081e1d6842e8393050c01380b50cc9005618e832318963e946294009847e08d431e812908fe0c8c18e8119062e00246258c53077a1cb2004c235064604a411f80b5062e00241de836f002a0a6432c8f67040d005600c800d05ca0d74013866b0caa01bc3968bd0801310e411a8323063a04a41fc863d047e0c5c045801519f61814004845908aa04dc2178c270796387c09d87450e7a17f41ce8cce81e31b141d94009825218f411a831d064633ec302805118de058c0508439047e009c05a8317011e010c00c800908ae0d542178cf50796019c1bf82970cb219dc33586730c761a7c0e482fa801304a431e8235063a0c8c67d860516822d0c0288c6f02c602841fc823f0106010c0068077179201840a187410e8a17f438d86e508f60e141e980f1000200246768c971f4633f223fc31d02320c5c047808b0032005423f84511cba114c241813706aa312c67c8c2719ea0f4c2188e1e88ff108c23b8317063a0c8c08c847f049613d43408be319f51a0618b8323011a006400682e506ba2f8c62986810286382c5e8468182c60284013808d03161a04705865500de2f4227acca90e5a325a23fc42306460c7418b847f090f01440eb8c7b0e5a31ba23fc0a308460c8c18e8027016a0c5c02c86490cd20a6423f8cfb1a2a0c7e71d831e88ff028c01380590c9637343248419063a046405a831700a2010c06687330ea231bc62582f304023db218fc4870c5104a611f80b50c7a08d4062831700a2013c02681290642009c18e847f063e31dc67b8e5d023e13d47ca8ca489eb023427a447f846a18f423f8d8b08ba0f4c76c8d4e9b1708d423f831702520c8418e823f004e02d431e80c50116020c028804f009a3d9c08f831f18ee33dc70681ab1b1604e45f18def194938360288c7704fe32940eb875a9b17022c0418019001a06ac2318f9e88ff37c411a81290642023c045847f07a611b4687447f847e04a411a8323004e0c8405a80c5009e01343cf85fd023e1c6c0c286e508fe120414c8443088e391c3354129846a1a9c1e881291be21e7c2068d8a9be3023c0458053009e3e426c5cd4f0c7904a611a86a7047e0f44062808b0106013c0268015001a047c0ce813716c204a403a8b489a9f093c3d046a7809a2e4227ac4f50501194e13b84810dca1a9a31ec04d1a9e2dfa076c02b00c202d40b1806f013a195c329866d0c7a072c0e380ec86df0064006836f1f25353e11a832300a6003400b8f811b16337214dc04f02410a660b783d301dd08d67bd829b1be2014c11a8c9d1c1a353c11f8df100a6090c7bb80b5004e0c5c14c8f959c6e192c6e680cd8e5a0eb40664f7780a6013c6064e0d82320a6a6a7c29b1be2014c08c8d4e8ba3089c12d8276846b174413f8317011a014c27a82350e4f33cc1948d04846b02340418f770469174602987270ba2046418b8053003200347188d4f9a020c9c679472784fe118c14080530ba3046412144638116020c22c872685370a6c0298c4e8537014c0278f950536118c0b18c0c88c737c411f80a1004e0c5c0298051009e31c46068c9d016a38dc0eb82010c92174433484770cb2353c680873308c50a6e7ca8df1047e014c028804f199631c460680b51f4e09b413c829b1c193e7e22b82e488c7058c05a80a1004e010c324864b0c9e19a40e58dcd0d0a1964065818b07960eb423b84631ece10ba7cac23f0106014c0068139028601d45e54f93877a0b9270bc66d016a1c2c0e0863c990f385c71b420584120814643406f828601ba7c4c083001a01d20d6c065035a18ea7c1c02b00df02740374e5d803200342278f949be301340298b8c9a9f0f3c20084051ece1eb25f4c04d16cd2f96029804d171a0c6c5ca44f58b5e353a11fc4f5047d2d4e027804d16b9000e12080028ba337c402c44f58ba22d4c7cf84f497c3128c2654bdf8e3217f25a9cb531f05174618e8b5317ca014c2e88be096a72f7c5f2811316a52f8e7c4828096a72f8c5a983231f4a2fa2140c2811cba3e4a7d4c2811f4f0234041822e9f4b003400b8d8a9f4304640ae4be380a63e845f14fa384f216ac7c94fa197be3e7e0898be49efb117c3d14bdf97ca3df41df8bde9efb013418b8f7b16fe0c8c7be4f9d8bca17ea667c64707652f96667823b17c93e6e046808b0c6a09aa000c0a303ae08040e586770c92000402c4f9987a6075c3a84be580a62d4c5f1832117c9333e0298ccf19960c8466c431f80a6013418f8f9786420c8c68847738ee6089c3cc423f847e08ec6674f9588a20b927c9c08d010608da7c2cb8f06be2d22788c43d1e2138ee00c800d05d215e417246b5803200341748e3b05c917460898f8085370904677429980a6014463842439a020cac682423f80a6))) (q (ReplayFast.packedGroup 6 0x2e3e2ae8e7696c3049c0e646d9831e025a2e6c08f06b517061db85bf8d961bc22a4c5cd0b7e17042a486d9086d173639186b70da617325a9cd4303992d0e28d85f696830b4479d49f98562132a0bcc179017e04da4f0c3ff1e35209e37284808f3f143c3cac6bd0e2617f23a9c52509461d4a3abc52517c11d562f7841b07dd1d4e2f684ec8ea3100c20689e08e9b008414bc3a90bb1090e12182968e8b0e740e687419b360eca39ccea70e251cde3188492877310241dc43d787ae048a39ac55d1de11cce2be8a9e8e5b0ae46c247258e3634b238bc04106f51c3e20383fb13e91c2e169837a8dff14c4168833c85bf0b7c1bd46b78c223a6a35ac5630c411a7e203840914351a7638985f68d0f085c2db4683880229c2340c40708120fec4fc46778cee33e423c8c4a8cef0ec45f3847917a919ce2018f1a80df13f403746718a163cfa13fc0b104fd0dfe2ae837e86db17941b6431b86460c6a096c16b025919b61078efa8cd718c42de46698aee16f2332c04b0e2d198e2278f22831305f40c4465d82fa04da32dcf1d1be119662ae8ee88a8b156c2a2465789f63bca32ac4431d8919362b88e968c9318b479a464380623d5a2a5c54b1b2517362e684368c7b085c04b463b8842123231cc7150bf116ee0d08f508b2b34ec0fd459388220f022c1c41d07e113d6280856b1d8d09fe13f81aa83a706bc0e944879db6154223fc5a71dba17f21ebce4f02490ef61ca818308e10c7e21e831e86ff0af4774437186e20dfc2b2856314a90dfe1b88b070ad229821b8c55b0abe157452b436f8ace2a821b6c3ff07360f5a18fc44b0892209a17dc44f07850bce058848e8503144414042ef942e15f450e42998532140c28e88a6853322b42838a148487090c3874297972a090e7cb824285270a04507851d11490a0628f851b11f508fe15e82b9114108d61f08dc2840f06c40de41c9895e00820e3c44308123c120e0c6330b7106b626f8f60831706d46c74189871a11c20b2c62b049e18220a1c57309620d442a7412982fe09aa078c593012a1652076c03b00e903362b484b680df178c24d8f550bf1010e021879508061e4a021c40907fe1e7a002c04f046a00140218b5306423042021c0050c7a010c027811917e1010e076804f000a18f411a823f00a203c4013832302520d7402180cd17ee30545cd8be300de321c5fe40cd88aa0c5c02780cd0e5a3052021c129062e010c1b780cc80870284191804f011e022c0288043019a2fdc60a837106d60a046078bfd00ce0dfc1008e370c92072c0b38471182504a618b8323009e006400680cd1c623052079c45902b903c60268005009e2d72076c00516a60c5c11a8005019a013c19180f3182903360278b53063a302a065c455078d016621e839d07650026389843d073a03c2002c129047e18f411a800500b20334004407f8c8617f2004c119016a0c5c028804d0086006400680ed00c200ac5c78b6d16ce0dfc14b81630286027403f835d05ca0eb421184270196002433186690c72071c385407f8056018405a8163013a01fc03740ed862e046405a8051009a2e3c5b68b6716920dfc14b816306de03b45bb816501de19cc34f82fb09a22f8c5ca4165809a0f2c1e98b931ede0dbc211831e81db0c5c1b78163009a2e3c1bf806700a22db405a8043014a0804064864107960f4c1208b9317123dbc2118f9b0d690336047801906aa04a402c80050c7a046411f80b5046a0144026804306ba0dac066816516da2d9c0b18143013a3e0c03fc6570caa19b40c580ef00fe0bbc0764165800a01345a440cd809a01845a440c982c6029433b4059846a001402c804d019a2ddc10081290c7a04645f480a502c608fc05a804302ca03240d681c9031204e40a18f89169106b6026806500c61cd45b88b610c66094c14640c980b20804052804d04de2e247ac804d171600bc149816300b202d4021818b1b9a06b45b882f30191062e33581c10cb5059611a8005009a03345bb81290c7a08fc0c58059040204645f480a5016a081c73682410ce21a740b24207809a2e2c017829302322fa402c8b890496058c05a804d00861cd40e4818905e6081c5b881ad0cb5062e0268005019a08d45bb81290c7a04645f4826d04de062c1038b888317013400280cd046a2ddc094863d047e04645f4826f00b208040528be50c0a058c05a8317009a010c5c58b89052600bc14c81c90cb606b45b882f3031611dc00442f3809a04ec2dd42998e7208a43994009816a19dc0e583cb0cc60022103c04d01160e1c3908b9683931a0c33f866d0396070617980ee819b00540268005171608d40268005047e18f40948be50b562e5c1c3805909a61674302831b02322fa405a829317c6070429181c9019a0f4c14c86b705f50336002812907f201345c98483019a1d4c3aa874d057211543a741c9809a0034030806716922e3c1b68238819b08fc11a80430199070611a8005047e18f4094805902322fa4026804309a61cdc3ab8b8b019b08242698387052600bc70b86ff0b050166028804d16d9005604680830465002610380ca800b08d4191831d047e009c094863d023202d418b808f0116014423f8009002a02840e4800518f631bc0e0805917c6316424380cd0826198c334829908e631e20e0c051016a023c04586490cd20a6432c8f7918f1) (q (ReplayFast.packedGroup 6 0x2f8280fc1271afd27e60608a271b6a3edc4fc901d9fee2aac4f789a10bb61034771895093f3177c0608a271b6a3edc4fc8fc715d226e4500840d1ff33b8c4b149f9818236d40dd8d7f203a15d40938a271f6e3eb47fc8407202a264c3c8825b157627e4723501d9f56177c6bf8127144e3edc80f8ae91372280480e8ae6a03f3eac2ef8ff9202a264c5358a69203b146c113825b1d653fe62ef90171ff2277a384c2270e11406e0dc8a04a0331b4c21a501784b62622502c021140a023477d4ff99ff21c8c3698ff0a02b0e742ef835d056a101c1d987450d963eb41a3872904b62732809c25b137136b615a84071b5a01627fccff9143909461288d5a9d77096475d8256a023089c2d1500f8afa2bda806c1af09e5402e5298ff115b140262518ffe9d4b15d47524a3f8be228fa803c21b039d40161838340a007171c78d500183623f527ffc30718b127862f289e0947f0c1c2794a27947e289a7fec39d068e1afe20382b507660d8c35f86c89ff7049c0aa4ff9880e0ad47234ff78ada15845154703873a1c0a7fac15702b602a403c4ff3839a29ac1a38b209fe30e7469b4a798022007c172498b856a1d124c1c983056a262a513ca27088a10ec5124a27944e10fc53c4fef8b8e370a5f0ca3f1f6e3eb435e8fed0e262f827dbc6111f6d3fb651f8a0715b2347c2058e469fd723cc2908a069f8f15847e34fe58ac215b452649e793ce142428588a29a3f294c15a8a06957712a42538fe086df15841b749e793ce148446542df88b215e403982de951f2a4420689ee94db08940fb496992d2101c49949f18bc62a7a48fc22304e51e0e4a2840b12591dfe2b08b208ea30e6c6e146818f061a043a8877e8773110c1dc4745887a1d123c1c9f1123e1e0a502cfe51fc127c65368a8f080a279248fc3ff081627c23c2c30d09e11e0e50283fd15751dfe53a840113d91dee2f385e312ed03066da80c105c20b5416682db08ae03a411e81b9123e3f840c280050ef604643c187810f0a1dfc2228e99068e347c3be4fe98bb63c6a7f3c62309953f9604681ea9fc705d40ab40c18182115c06f83c9078e0e8c1d281bb1b42352408c808300f20572060c4571b1a06e40dd80e91afe03041e34fe180423f7e0998d7a9fbb089c7dd491f82ba055c6f481330106008248ec19902ba029c08f491b923e24742a2891a9fb7025404482329fb3184c3088ae29faf111421d89389fab082c0f54fd384aa152c2ec4fd184a2183a7d6c5610ada2992769c5611f5936ae30987230da6115c22f8e151da6049c0c28daa9f5715847d54fcf8ace15845704faf8ac23eba7e6c5610ada298a7e5c5250c193f2622b80df084a0f227e3c56d14853f1627984ef1f870e4c1864fc18306095a5a0c57916813efe2bc8d469f7b257c21f893a9f771a4c351827304ee09840c2825502ba079403481fa9f7309840c282749f6f184c5724fb596160af45324d59885a3562723c6131c8d0e161c282f886cb01b41b24fb39bce0cf27d8c2611a953ebe2b38b1c9f5b159c58f4fab8ace15b45304fa9888e11144174a0b9f52143c28d8a0a9f532c1c28a8a1899f3159c67c4fa58bce25e267cc56b160d2e4e67c8d03063a2e4a7d1c4450876290a7cfc447087621627cdc56b16152b5e22f895c94a32b5c21f843b14a12b5e56b8445148d00de01b80ab00e93e5e22a80731f2b0b741bd4d7b84b235ec12b4f939f2610ec2228a489f27294c21f8ad89f23292c21f8ad29f1310ec3eb4f83900210ec4014e818bb63a027c0cdfd0bf53dee15883c69ef30ac47754f778a2e1f8a69fcd3f0bed3dbe2ba84a30a46132a7b6c5e314bd3d662f885d89eaf0e3c2db4f359e6a1114223882a931b3d5c4c6844d10053d5e22284470ff53d5628b889e9e7f11343ec4f359496113442f4f2d9e5a294c22688669e5b111422388349b0b15d46c24f23950a10fc5184efb84d60952775c55d1dd63d4a779c56b0d793ba67a98edb9e5a1bc276cc4531d8b04dc12c4ead873a3a6e1cd8ab090ab112c42a4dbd88b236f274bc1cf09ed39de15e8dc290ab10f422188549cdb10f42248a489cbb1b9c3514e47873a370a71ec5e315bd38ee12d8728947f10f42248443147d38de21e844315b138ce31585350c1d38c620489649c3f17bc2ec4e1b871e16ca70bc45109192e3e0f28b8e9c1b14d4703c42d0c1d37d622187f08deb1bd43884df18936178c6fa4def8a2e234a6ebce1b0b791ae635c85bc9b9b107c7194dc38bbe3ab26cdc06903fd364e2058d2a9b1f14ac2d94d8b807201f26c4c55f0bbe0dfe1bf863e855b0aac1564d858c5614bc2d94d4f8a4613c46e285b69a870ffc2048ab486ff1b9c1bf4d15843e16f252ac56b0ada295267ecd3b03f90d9e03687290d820d9a414c82919fa208c222883a99fb111c2268a2690531124221844b105133d6422844d145d333e2af855d14b1328e29584f0990f061c5cb4c79871e16e262cc5f109d9309e1ce839b155930564b18d2b15d1212e1ff884a982709540bd81369823184424e855d1b21030615580c11ae60d6a607c08906b52fde290850911e92fc62f884f697d3024c1354be788fa36242fb4be58a1e144450d4787800a1e1a5f1c0050f091dc600287708ce71794339479f8ac61e7a5f0c4090bf92f262f38e028b9b00642e64b9b874e00825cbce070bf5) (ReplayFast.packedGroup 6 0xb62b58db50b4a25f45908fd91822095c12a812703ca110c2ee81390f8e1f2c4e98ae904b638646c485490c421c3436d83490d321bbc381846104ea098c0fe81f70cb2027c0168dea84eb177422189d304b61c8c37c85470af6188434c81f7043e09d2608c2611afe04c4135821d041e09d622185dd13a62ba412d8d89182229ac27c82750b6e2c8a6cdc6331ca916966da8aaa84eb1774309856b0886096c35e86a1044e09d422c82270ad6110c2ee825b0e1a1a5431f86c7073a06146cd81850886386436d839d08f21c0c21985a5024e150c80f81589b3715ac1da80c51b3603ca5efc6ef17bd407680e85fca06713f428b88ec86ff1774308837ea06317dc80ec7131e331bac78c468f8de61a3c68c4d898c22362271bce3715213f7e00d8fde9f7740747dd502f81ce403e03980f294ab403c57e45598ab2351c52a502d888610ec542502b857228c2814c22303ed40961149024a04f106c30650258a26168a811c345044e096c2ee86210d3207fc034870d0dde19641588374a03f01a480f4cf98ac233e22a3c49d0a8d06de0db8d7a9adf18446b78f52a0431a64379501f84b61656113859494f7110c21d8a7a8d4b089c69086a504e540763738f189e833d042d3501b8572391a805c6130c222b827fec1c518f53fe624f85e90afa2e3e0e284d493630b3c7e4474584b626c21b1c34706c51bf61a382bd00b21d1436481270dfa2e3c12c4751857a1d427f9c2bd1c8d3fb62b08a549fd70a9c18a4fc78bba30427d8c5bf097939ee12d8c109c7b0fcc1fa839108e138ee15a8cf69c3318442b08e3a8d4b19143524abb8bbe110c3ca4a658bca39ea3c8c2230c42352c34c86bf84c23b240fb469f844634622e6c227044a223a16fc6a11b45030634f80c108b20b442bc85cd14ca03063c8869f01821ebc35f40c18182289c3c882df0bb62a4457e8abb0e4a26fa55dcafb1fca3edc113825b0e461b4c80581271f62095a3c8c69f0f22116416885790b9a1e44532cfbf05be17d4392863693e30e9c17f82ae8f230b7c34f80c1144e1e444f887bf0d7d27c67db8fab154a10244f88725139927c62ed8ee312f11e4606082df0d3e27c435f8d7f024e1ea43c8879d068e10247f887450dae0ac473c8f6f0bc61eea4f8c0c1144e0b7c7db8fab13e22a142048a650e4a26e2532c5db1ff127c67d580c1144e0b7c7db89f11552299439289a094cb176c113825b1d66147446949f18e4a10247d585db13e229944c98ee3128129962048d7f024e3fc436b87151cf217f42f3851d111527c67d58a6913a2096c39186d3203e3fc216fc2df1e891696113825b0b490b7e16f877f9b6a2bfa16fc2df0e4b092c6fc42df8d3e1c9422c82d11f7e0b7c2bc877f0c6e17361b985cd0d7d1dfe2998d7f099604cc09884a720351c9621d8fb701823eb46da89d31556096c2ef87230da6407c7f946bf83762aec6bf8ea50266386234fc77f15ca27c43bf8db50d7e030457d8aa5143a242c71e869f14ca0ad402c86cb0e4927c63bf8db516411dfe35f877f1f8e2b642b088e91402103480a89f115cd3f8611285a29f8f1dfc7a2cdb515d11dfe6da86bf01821dfc7fe8fbf0c663b4c71e8feb11e6281c5488afd044a102c23f4e3d9f7e18cc769857901823fb471e88d31f8e2aa271ec0c10af23efc3198fed081a38f4487875d0a363d1429e85fd03761d7455d843b0e361b9423d845f11be06e42f88fe1074e176271ec39d018215e47df86331fda10ec71e4fc78a4210347e34e3d8a42103471e85fc9fdb11644f788af1442102428e85fd0e261b1436a8fec9ffb36d435f877f01823ff45298a0715220ad420580590d961c6c695896a9ffb3eb40608a271b6a1afc3bf901d13e210348108ffd11a640545545021881a230453485211f8d40764f789df081235fc0938ff10dae3a0c49a50158a3a3f1e112847e8eff030457f8a230f922aac3bf891108763ff41ce840714d63efc7a2863309f22c8c11285a717c32f843824e3d8e262f8636283b516c303146ff49f18c6615d43148d7f029e37fa35fc0c113e22a444f88afb13e236d435f8fb715b210f457f8a07137e3f1c2b0840b09f240524f8c0c116c22a945b08db50d7e3edc0608a851f7e18dc060843b155627bc4d08fc70ac2103412d84f90a4627c47404b619b6a1afc5f08ae50d3e110c7df86370af211641ce8b21139a28747e38523162a242c2f18dbb1cf21c4c35186d70d8a368c02c83b5030a0ac4062815716c20dca6d6c34503992f862218db50d7e3efc31b8fb717c22ba44dc8a0108123f1c2b0825b09f2148c71e8e8097c31584221857908b22f842048dad1f8e13e429190151392178c6dd8e790e261b5c3628fed9fda016280ac5df04b61e527f6c2b106e635fc5b0c34516c13f1e0028f458af235fc09981bb1576132c1658d489b5b177c80b863f1c8e39e415885e31ede285a5f0c4430bbe15e422c89d31446101c12d8e470c420ac434c837b00d23d1448849f9868a0ac41b946bf81821afc54886bf1fca36d457f89bf04b63fb235fc0c1144e36d47db901d0182289c7db89f915ca0e747d68a65143a405435f84311b5927e64fc84f90182289c6da8fb717c23f1c5248ae91372280415a840d04b63fbc7404be18bbe27e427c80c1144e36d47d690211ffa264c535825b17c140862ef8a23202e)))) (q (q (ReplayFast.packedGroup 6 0x1ba060c265069a35a2037c1b707f20304037414b9ef20f22060c02d1b4a052a037c02d0ab217d406081b719f20fe42298d8900de067406e81570d6214fc35b8643031606f4098811f036606c457180eb04aa098410e8dc10ef617e46a087110b9e127424d869b048e25ca037c02d036e156467c8d8901820fe42298191091e0f6422e8ee908ce188c75d812701ba062c0de801f036606c41ad825506e61c84158806f0df212f432c84f90a2e370447f46f999f200b422986e90dce1b4c37c8eef13422984554497f92fe10144ca4e19857235ba6e0c5f109dd36261fc814a8db73adc08f45598ab206dc1fc802d032236d42478aab08ba3ba475d8b21024e1774574843d073a10d436d8e1913a506460ce802c829700b40a5848f1dd211d404a8ae2829700b422981911d76052c571809508ea1234311826506f12b8e1358ae19cfe0952558c5e712f529d675b815682a7114c1678dc107920e8c53a862306f60dcc0a98d69091d29d62298497091a054c6b4837494c3096c7ee4a0582120cea4e5c087010a09aa37ec29d06211a261c78688836f1c940db46b78a2a145c28788aa836f06dc2acc0e91afe04c47ef802d1b4a114c2ac82fb07921bf41d180410d6d1bf6016819d091d1ade23a8a05012a06c477d4559884600b21bfc77b0bed06de39286fd036e0dfc5524437887a1124521437f805a18c472a8559139a096c7368ae51f6a391a0dbc6fd036e10dc01686311caa1adc2ae86110bba096c1bf89cb087a391c31f82b1057239e42f28f6d13be28f4230c52b08c1272e12d8a4906ff1574224837e8d6f00b43188e5514ea26e221bc6fd036e00b44d08a850c623954791825b0c62395424e855d0c22177470c86db14620d1c35b81e504b2049c801843688c3105423049a58bce3baa3cfc61115491bf667c81b7139626947368ab10f3e1bf45308f2115c11bf657186fd14d12b8e522825b06fd2ac64dc89cd14eb1bf44c949a59f6e272c79189a4939729d4558843d15ce272c6d54ab195621e7c58f8ab10f3e3edc2ee802d1c32096c36d863f15ce391c73c82b10bca35fc6c48acf082a3d123cfcfb70f3d2ac64e889cb1399226e28b889a94eb2a9455489cb893a143c38149a593422aa43cfc25b0bba1e7a3a8c2bd15611d062148e9c87b3105424b41b78ea20f647f68741134a272c571839d036e3f645238a7493971d441ec87411cee26963a88aab0e8300b4229862d082e0f760ce849687b31d446da89a4836f2b8c1ce843d005a18d40d084530b76125c22e83d907ba10540db8a1b024e1d024d2c7251fb215ac2ee802d155626944e58ae304b610f43918e470da60ac415c8a1b082a35fc7a2c39d087a114c0938435039a11741a2848f02960dd24d2c02d1bde2aac574839d134939de57486fd14d51d4673b8fed1b6a1c947ec8aab148e1d442a38fd914d61bf453a47518f8e1d42790c25b1fe539de6da8e769dd304c47e04e778e4a39dc5904e83a04207fa73dc02d1bd718c46f54e77805a2b44555839b134a37be3188e549bd7114c31449a593a6096c7ec856b0bba00b42298b23044e2ba421e8e190d7a1b2c36d86a1076a03144d28127204610da6d5cae5087a2a923a0c2b90e8210d26c4c9d11442096c80d4c11857214447744bdf811211d2523ca47087a10fc5174a47950611245234ab18572277253dc2b70a323dc253acaa31396298c12d8e768ea32ac43a88a46934b095c7dc81568a8f0e741cf8a748183039c039819d01e500b601680c115e2030401685471615062e6e3818b04a9151e39289a50a8e36a401680c114f5151e2a38da91349151e2a3802d018218442b08bc912e2179c2ed8f1b08122a6a5e4c25b1389269601680c1134a10ec56e49a58a8e184401680c11afe049c4d285610ce62b0a537c40314dd19ce2ed8672934b1d144fc825b1349151e0168546959718cc6ca828e957710fc52644ad8be217640e4c4ad03911dfe2bb82cf06e515261ff8abc805b00b457d877f005a25ac2f3854911e5299616483c6936f01041738959803e06f23bfc02d0efd152624e855d0a911c0e5ef84b8805b00b4074823d04961c0a37cc6f915ca258c4ac88e8922f157481847038e0635fc09389b70c2610ec4fc8da9122d269e2ae8959893a145c79049178bba15ac48b88d9134e256428b825b1791245e2b5849d122e179c6a0851711bd245e2ee8883122e145c73d49f9880629924dbc70301d2115c06088e90df226e48098ae50446145c7dd49ab88223a62381c0e9047a092c6da8d7f1fb215ac09385dd0e062b8c4e5843b04b61c8c3698e151b522b2a381cdb50e0610ec57447c784b626da381cdb501d235fc0938f45093a3f642b584570bba36a438183f907920ac425d86e90dde1b4c3868e1504b626aa381cda90bba274c568825b1b551be62ae8f9a805b1c9401645498a2e3502016c02d0182152481684091f6e176c37c89cd12f23e6c77146f988123edc2ed855d1afe049c37c87230c7e2aec369850f06fe3a0c4b1894112f6391c0e684590aee27e237cc25b0812157449185e71eaa40c22d2c26b043a086427845499342176c2b58fb7205a096c35e871312a2179c6f785f8805b00b42a3cdb501822c42230c307067100b66da802d15fd0d262bb837a84eb1a44350402d8e4a00b2131c22503c5027e1d384ad1eb1) (q (ReplayFast.packedGroup 6 0xaa622e82a8852f15bc14b477f88aa1dfa2ddc6350b7519062ae8f5286ef011c320437586ee189c1ba4eb1806636e274dc5dd1de53a362ee8f029cdb10fc31f4417882e181a72cc6eb097932ae0728c5988460bea5f1c187088e11f235cc6b90b6526064c08b1d0aca298a4f3c0c51ff526062ad855f14cd00fe01d803f02a925fe6788232929f0c2c2c58c5881a3175406140718042034409983a900e1029e05380788f07129c16684ca8f0313a42ec477d8f06253a06cc4571a4a0364010424782ea05520fbc0210266095a038c0f50185002600483f903ee15d412380e91d3237ac0388be3000a1e04201877c848f00241fc8247151e00223b8c58919e216e2349c97f07fe102c4c045ad80be047a2d4c2f715a1002600485751bd500263c3800900e307dc07485a905ca01c40ae82e1037239b408c8c408b530b941e383a51a910b9616683a3078d0a5e2c28550801307dc038800917c600b414b8f6f0b0a06ec0dc864d1c8e39e214bc72513a624445118aff03ee01c458d850d052e15d41bd8223059639642638cab0b6235441878242852f2aac2218770833317c414b41899ebe16da004c02d0b5a002429185850b6d00263c381f70aea12940388e470376002426581b90562008415185e10bf61c4c3628e5913ce3442004c1bb00e207dc72387250f0e15d431484a50b5a13e42d48e590bfa154432681e703d2376c010835106a60aac14f8009031217642f981bb07e204a417281990d25062623881891f81396606e8fa11bf1391e09980d702b5120622184808b5b16b40164e3789e237046b54d898a42142448247859b821e122d8c0951d3516b60fb872500e215d425285ad19e2365c117808306f20d440ac85b102b933c610582110aa116c605d8d488b5b12942ba86290b6216b4628ceaf0c9907de0fb814d0e4a262a3b8c0091b1238da0fbcdf90c4a07dc229802d16e6116422b872500e203740aa81310ee12dce2ba85231e4d279e4f380591402148447447719d1a15d42dc858904d61e1c04b80b302362a3c004869399e232941378c508a8f3d7c72c41f78e4a07dc10789cb045d07de39284590872114c016845704aa06c4105822f0106022475882570266008412a81e5094a087c2ba87710c9a16142d582a10996176415885e1151e00245b986931c6e17ec2a3871313ce1b1412d805903ee15b45244e3794d62aac7238ae88a8f176c2fd87130e321b143468e371dc6184c02c854714613b8e4748d1915bd1dc612a81e5094a15d41a28eaf0556148c2ec85e1151e095c09380091dc61c4c2fd87709dc71a4436a8ee304b615b40fb4ee3946207345244eb1894a15d4009804106aa132c2d5864c9d3702241174e8d8aea161c63c864c9cf30a7c01040718e4a01c26c4cd8914d538de4b1805912a10aa61c082a88e970aac1aa407180e21d2c22b80e9078e0e8c1d287871a91262e74d82568e9715d40388deb13162a3c3a547838f061034746498b8aea37ac26584a500591d2e27c85751bd601c47b7802d094a39e4093813302a218a42d885a90aa219340f28253068a1d2c5f18d4902861dc65118aab14d6262c574474b805a19346ed864300d217f438986910e9635240a182e500111d2e3a5877104b638da73cc2571cf23a6e0ba8eba9cf315d46f5802d04ae06ec73c8be31d3539e62ba8deb005a095c13084f9037617f438e86a91cf23a6e74d85a913963d6a74dc1b903763a6c4e580789d3711640a18c9102ad39e63a58771123f096c48f4e779702323c0eb8c668303060408f4bdf810a2f7a677c0dd024133b610e859a8f2b176c3ca496988b20d441b9400992d20022172ca270e261c6438d86c50d1a1b941728ced142e22bc34f893499db120468f826f171333b45c4831d19dd347e5bb8a83992e0c7464e45478ada3b8a172cad91522347c02c412f8a8e3a6c541410598f20d5a038c071059a0b6c22b85751bd600ec0168de9094a020c04483550aaa07a40748d491a4a041462040d998820364082c133018604140ab40718aea37ac7588071005a161432640719d6215d46f5802d094a19342c385890aaa131c73b86251bf200b40f4803b047639e417280710f0e04ba73cc1e505620b2c15185e1151e39e2746c927125a10244994e7980d2002412d8b730d2607d40fe82230ada23025b9c7150d8e17ec5b94e4784b615b47234e6d9cda352273bc5bd1bae382a736c0d70479395e2b681fe9cab285c28588ae9c6f088c0fa4defa05a38da6d2c8d300b223a2648c0d7004131ae2ed877b1e351d2e002874a83a3086c0e840018092000262ac4450901063e285890a825f008404b818f025e055a3d4c7af1efa1ea25c2cb851922075c6354c4188ae349401080d907852a3e62a8c41151d362651182b5155525a64c48993056a26824a7c969129d31565118aab080e2bfa620c40b0812281a004c9d3139226244d089b9001236ea60accb9191e09bc6204b73982a01645554b6b817a1762571c4591d1906660cc805e8db3066436c46f98df231540ed8b7294c30a644558a130a16287a4cac605198925ce59a8eb28df307640ee8b6a8cb3176c1ff8f2a8ab30ad42038cf687b3099c72b434d88a639d2132ce6d1e45091e318819188a60f7200cc00d0032013402982eb067501be392806e8317067424a40c181823582037c02d1bde) (ReplayFast.packedGroup 6 0x102434e506b81ca41aa859c4251d3d1ce639c85fc8ca7061c32950b18c6608b42ba85310b7937f66fe8f9ca15f17b43a98203215b086c6ee413f9c2a04fc75450ab868637841a050a98a5a322a629cc530c0a30fa853c0e305ae0f1272ec4f51cba368a2d0c5650b412d56251820309da086c5aa4e8f8bbe3a3a852c63508a6125a1e0c2c50781369e2118da69dbf3b7c2fc4d9d8bda3672851c25f0ace18fa6acc63108a2124a63ac50d038a31d2649c3950d7132162968d5894db159c5364bc5990a2f140f68c92a1432c6c591857d1641009603080450136009269dc25f00da113469d81fea13f1294004909d85a23a9284dc5550a9e085c2cc4ff98a0e3fe210cc1b504aa096410c817b04d542662b98d46a12f100c7ce4fbb940e100c4fd4e459c72391277fc5110a1e288a761c6331d7138662ae8e18916f18bc76144e189c23eea11fc23f1dfe22da84ac2a706193bfe77f823f056a229211fc23f1dfd424e054807aa1230d6c1ba508f815e37fc26e508d87ee0cea0adc03d0072056a845c63f0b9212da5cdc0bd17354226233848e99db388c6768254a10f02ec09b4171817605c409b4311854e0c42842c8af0a2e2842841c25b03fe089c111890ea10318c475c4e25883a389283fc01b001e06f2741ce83097134e62bb86311a7141f628e8f1504523842728c5891ca141ee15e80cca0f317246a044878956004c00884f7039e06d404a8486a0ef18941bd50758bce258a839c307040541c60d28494a0df112c40b41d183a21542836c3a11ea941ae2098e9886cf097c2b6836699fb097c2b6806d089a33f2834c2cf2035419e16a83c50bae3a92832c5d30baa361a831c13301ad41862bd816ca0bb0ffc82e505f856212f268dcd1b02a941761cd82bd08920eca821c5150979035e00780d71fe9400e2b9802c9df3189431183729d9b087477c4eb5815600e403c8e0908b2382c74582329d4f18940ae424782f6091a748c0f10b320e3c2aa4e71869e15cc7384e65841608ca6efcddf121538763189042865f0a741974781872a11d2272c4e50f0135d6050805a862b0e4c18a4bd782fe03e25dbc05d01652e960268e1c970b0a8c7664b55872a165a5a7c0870112166226ec20b045d0e361c68ea689b3137426c432f865e06b2342ccf7063a2e42337c3df07b617621bbc9a1137e10244e942eb88b20dca0b4c0b506ed04ae02082ea81df05a46ba866f0d0a03bc732812a8ca709742238652969709640bd8254968f065424741d996962d3c5a381d916892d3e0ed81dd17492d2e5db900316951be637c8b8488670e747488432969b2d3c5a68b5503ae2f625a6cbd703b22d321eac39f07a916d62b78cf10b1216d2303c62b0ade16cc75a86070bde161c5f984749d6b15bc82e84831d6900d601a805ea0bb107c235505b9d5e0b8a5e6c34700da2f3282cc3a11eb1415e229819d0e81415631385bc8cb3179432c505387360ffc1da4ebf8c623afa828c4211d39164e16a85929f0f113c2108e9e9dc3108417d4ca1882603947c34c5f849e3ed25ebc1db03ba2f5a393c5671dc10da603683688ceb13e419187268ccb317c2688ca0825b199433a812ca09f15e4265504d8c22157c22686bc9f4714542f28d3e932f265c22387fc9a7f34fc3204f83888e110c41e4ad590ba111c56c49af9f06111c22089ae95773e8c55d8ad49f3f3e7c431844115a9412e308855b1fd1412611e803d2061411e12f84470d79411624690438c4e16ca820c2bd0c8140862b581ff204212ea81fc38f1c553bb62b18eec9adf15746b7503d80861e8281dc58d0b6940e6321811ea06f0c2c1f84bf19b822fc4183853ea06b12ac2a8503183d206f25c7c5e9171d40b67dd820d0b693a9e155835a932b265467b469d9d4e1a727e0c25b04e53d5622a82db07813d067a084bc97e705f47e0416182d205840b58bf2808f01140234c37814602945b34047808e012c5ad46af814230da1a5c42307910afe2298136852b115c7aa40a7852a0d2c35782be806300c405350278bce3c5214bc4ab052d408e22b83c68b270e842c9501f8b0a39c280dc45507913b762ef844b0d7913ee47a901b11f6243427d890296033b742d348f59602407c47c850311e9407e27e850f12012c0628585170a3a2c0280dd01b161a141c581501b8a02144c58b50138a322c32801c1d717553fee12581229fe7145c3ef4fdf871a3d727eec5f50a7d3cce2f385e512513c8e2278f32842718b424b41b5836a084c0e74a9395d62a4c2048b0284930e2c152831482db15c4791400b849205b4023800a9f77086c0ea4fb987b209546ec82889d53117c75446478c8e3e7220bc62d082d3ed62f790269f433e6c010463b889e18c431d4f9b81a608f2703c24f0c56381a782c5dd1e0a17142e18d90848b039421283c482db0914124816d01dd3e061c683549efb037448e4f718ae63b027b6c45506f53d5669283c098f331e42c3854e87eb0ea41fa4e79808239e2686c04f04ae02fc010438187020e246864f538aca22ea795cb090ad2298a793c1e700593c8e25285509e43319c1208cb89e3732fc2698cb28e77111c222873a9e130e6c1ea4f03863a33ea77dc2d51d493bce22184091f013b7676e85f89ddf3c242fb4ee98e261b147b54ee38aea1eb616a8f3a87970f2c021879b07f61eb220bc5ef082d))) (q (q (ReplayFast.packedGroup 6 0x1dc0d583b90e8e0134029846307f21ddc2f3825d08da09dc35187151eea17e2236c3f90086013c02681850bd1118e3bb825d0bce02340418051009e34ac5cb871d030e1aa43d78273085208dc62d824117fd0f46029804f08ba329c5fe43b980ee1d743bb82290f850d863d0808d0106014c028804f0eb608dc0e28bf518ae0f4462d435d84521d6a0d5c7930f9101de3c987c90eda01dc1ae83ad035610243d78d3906c106ae33985e70116020c029804f009a11b427c85310a561ecc3c6833b05620ee469f811f0f6e06ac23190808ce719cc3a3446d80a601341a0435d8eda1d1c1ae846d0ce71ddc22583f9085234ac3d7871b030e209a236c3ad0116020c029804f009a006419d82b1077211b408f43b9818a0ee469c87ae86bb1d1c3c980770eda010c027804d0f1e1d6c0e2835d0bd2022c041846d9a7206aa1aec0430eee014421481190f5e061c61740778eee01dc12e874680ef0eb41ae83611aaa177c3b68043009e013403b846d0bd308ec08f446d87f210b43e487471a561c4c826805300a21efc3dd858519450d86214801880ef1db4021824f17c60fe4214841d02321ebc236875d0eee34ac38986c50bd20034041835d00ee112402881c50a161dd40c387430e7e14c47b58b2f17560d843394775a1de34aa236c7af011e022c0298051009e1e843ba875b038a2fac61683d308da30c25f1c35d075a00621dcc4091e160ee23a1c777030e1dd43a1869d8ad21a7200cc053009a0d0429880188c8f0ffc323844b20251e4e12780428e7b039408f40439e4a1ddc5fd90b50f5e43e487a87930086179484b871b0dca3e6487e873d030e30ac5f150fd809e013487890fb821a08f287ad0b50f0e022c041841d21ea0a6c06e81aaa1f31e1c0458083009e0134212829b0246037c0d54bfb9e4a1e1c5fd879b21ef1094072829a9e4b2fec79287c8a1e71b1432a4f259e4a1ebc85ac78708523e6614d804d009e048c04581491d753dd627c83409857014c6aa8c3d009e2fb41e98c2a9e4b102423b87871eea43cc7928b03216a37e4615c77700a60144027804d1aaa1cfc5f68c3d18562d8c12e8f99172d3c96204844300a6013c20e8583053611740628f24a1e73dd43bb8787030a061c87990f5809e013420e8122a1e7013c026873f21e3037408e4f758812110c027804d1f3a0e6c38986c5076a03147ba844308123e74877c8270e3542d65818ef29e433c846034fb581d208f25fdcbfb0f0d33be2f6860a97f702346778535010608dc3bb808b00a2013c13587c30eda1d741148bfa99df1e1c7da808b0106013c026842d19de42d2876c6310b7143ae6fd8f10a0a3113c2464f198aba3c62809c3ff1ed53c0e22790509b4307a412c4b038bca179c3b148fb83460a3a27fc4ff11f62c0c28c8a1491f714342808a0e89ff22b447d84ff120534265ca8f031a092f9629f84f28537013414d4bd5849636825d1c2d1209d2e6622b83c89613109483343bb96d60eec1b54a0d88322d1a0a0ca0d028204f45ea4a0d973204ec5d14a0b94162c245f28b1c8e9710bc149c68119c50a0614086b70526283429088f885030a0450f901312190a0614082930a2622b21c5c38b0e950e261c483831a11309672d9030973b01840338b9c9783310c5e0813d184943a6487822313a1439e5ef848ea1cb0ffc56250e38bba177c54c50bd8bca42f25d7c06500c2019c5d750e18842379622783c8870f2b3c4d6822911bd012e02583871bc9437e088811b047943765668afb164227e45724c1b81aa0f1232ec01d0cb9058e1e68c0482c3102446740eb81d6058c0b0816f1835436e4118833104a0c7c4f050d987fe102446a50c784960a1a79fc11504793b360da8dc704a9226e4e1889b139d3a7624b81770919398e5028e9c9c5b111479f4e03834a02ca653cca707a63272527d0c71062111c5274d138bb6380a67ace2d051e068c7664bad88be27ea2cfccf508961124419417f9a26167c6524173812202140bf81731cc6374205ec5d9047a02f45c243dd8c4e188c1ee4ba180ca01845d6409b8142026c5d0437984b615ac1118e8281db0de40768372a1af15ac2b68a58a1ab0e3c7ae47238aca1c8a869c42520d135be2ee8d6ea1a30b4472d40ad815a197a867c41d023d3dde2f1850b0bf12a86550855f14592e3e7bb886c893f127c5c750cd871e0d52865c7cd0a3a202a864c3a11d79431e222844d10c9431659189110452274a4cbc9970896110c40150c39456156c51650c18ac22c7a85fc56f203e0c542a750bd8bce257285dc5eb12f9035606a80e3004140462b39010a14f42640164e258be23892219c43d086531e62b78c7895c715e4571406f896a01ba0dbc4b5036d054e2108152828f111c0a34ea3884a429a6cec62f1b39299622a8a648d5f028c357417188223a8a0a4c14902e1396e2b88e5aa03f15bc80f50159ece1f22758c04d1d6127862ef89e09823157460846a584b61a921b2c44706c93a1e2b690148ee315bc3b84e2188a238826dcc4451d0d2fde28a8bf69a0318cc6eb463d8a9e15541c9863c86d700f46dc42e780760a7c1b582e699e705f405d814f026d085e10b854d1cfd1a162c583051a9d0c66679868506420c645c54cf39a0233cc1938b8ca173174c18850b788a215e416883729c2f18c470b50b59cde0f5a34ec445057a) (ReplayFast.packedGroup 6 0x204e225843d10ad20465ef90708ff3184458547c9961e147447e47c39f06112c42f47c1952e147446447bf84ba3b723dcc3a709590dfe1bf87b910251e363c7878d102d1e8e1ec82548f431efc4108a111442158c49a85e70f461e840c287c11a2610e4223844d140e277c73a8573143a269c45747c18f7e097c41047bf8e4a1e863d08935030a284451088210f4626242b1825d03ba110450047a1926a179c5088a210f461e8438987bf131228840c280e91dda0ac45cc825b1d36108c7c98637214d1efe2f389ef131228042b18185087a1eee12d8d12881f103c86447b986fe111c4f247b78c62114424b47b39d361c4a3d7c6371a8d1ea60da8e368f4f18d4798479d83424292142c2850f3a204a3d1ca111dfe28823d0c5f90bce24d23b5c76b10251e76225844113c51e6e2c78591012d136e15384da8d1f1a3c27a4799888e344a231c45708c51e5e3b68d7e87a7100c1e947938a1628223c7c441089a27523c6c43f10211e2e3f3844112551e1e3c3844d088e275a3c3c819088a20423bbc0871aa51dd67c28b8a8ee705ec7f1476da0fe04da3b5c81f07fe20521ddc5e51a2501ee055807a800b00141dd4763800a306a3b0c00519e90dae002836a817b001405e40d5800a035231ec0050c791d760028e448eb700145cd41c9800a0722256c00509591d660028e508ea30014693474f800a2e123a6c0051cf11d1e0028e848e8700143a64295800a0a5239fc0051f711cf60028fa083ef00140fb4071800a01c236cc0050db1036600280d887b300141ec473b800a310237fc00515951b8e0028f488d4f00147a7469f800a376234ec0051da119b6002866c833f00140cf4673800a358a333c0051b29196e0028d648bd300146a64097800a025a010c005004111f60028d2488f70014697446d830e17421e9c45f1bf90f2e12d825f0ff10dfe225844310310d866e185c71fd1033622482bd0d3a17142e38edb01990d76215819d04250a6e0768075002635a2142c43d20dd0a0e22c8f7083bb179c68941d98a2e13f445341858c26280208ec0051a91039e285869e819f27b43a88a0e811f001471c408d83ca4182045c6131a89020e1648dbe80a700140738c90801b18c42d94005800a0034126805280ef0c746374053801a033c7b380051b3e1ea2028c5c30b963bba027c39b1d1d013612586351e5d00662bc8e34801b00343ae40178c660bb200acccd18ce134c672400d8f0e003420e83f9000a092c87b80770f5e1f2411e80c50f461db4695871321e61e72006c077000a092c87b800d0796014c0278f650b050036002824b05360314026804f0246061487b80770f5e00543cd800d0f42195436286e11d521e9a006c005049643dc00a879b0ed60a6c062804d009e048c0c2800d087201dc3d780530b06117423e86e10d8a0ed41cc8e250f72071423d4015800a092c14d80c5009a013c091818521ee003421c80770f5e014c00a858308ba11f437187151a563a243b0401596060614002805300a2013c0268e77199a319c5c08c0704fa076c65c8be704820f4c3b1400d86c243dc03b808b00a2076423683cb011e005400681dd03b6005c13f811918b5005e02890fb18cd003603b846d002a07640c283cb0f5e0014028804d001a005c00c828505061be40de852701061cec3d4847d0dc61c541bf9014810701340288005002a006414182850df207640068017037a131c04180750c460dea00cc00504960054028804d001a005c31480190df213140de4019811a020c11e810d003208ca00ac0050496023c08e835d03ae3234002863300290476002808d0106003400b811c86bb0144632411d851e0d74119408f811e0014026824b023a2d8a047c46d00ee17a4047808b009a046423987a9170517a603b846d0d4e0f2e1e5903c823b0614002804f009a17a4125811c8bd306147c58005009e01347fd446d80a6013c236858288f70144633446d80ee3d920ecc00504960762231ceb900590f462bb8e8a87730894580407780ee0d86125800486bb3ca40de4077885201da19fc31d189d0766002804f009a066c87841ab80da07fa067c42b00ef0014027804d034e048a00cc5770031010e281804280d703a45cc40438bc6156c2be8ede800b00143c3402b8c2639b2002c0430eda01dc1e881ab0bb6179c11d800500560b541dc836080571ddc02980510e9e1e643b9851d20fa159c76f87970af6149c27840058106023411780050eee014c028804f009a003437f85750a622c243c580790cd61d3c2b681d90f5e2d3412d8223005601ac0368445019e199c327805b16ae2c945b482411a9506ae1e8807703561e4c298833f0f3506ae03b804303560f443b68043084a0cfc29385330f720d7411d865a87a3003400b81bc87733f248708d54867f014c0268425067d0d86027804d084a1cf21aec043049e0d741b041ab849e1e6a03bc07701ba010c1dc81ab043e0eb40418053009a003400b81bd0dfe14c42ba83d100f23a9c2de43d1823200621dcc77703560ee411187588773089c3bb435d80861ddc127835d0f8106ae3c9876d00ee1f240218053009e01342f381ab030a04640ce87af0886102477985fb08ba1c4c2c186c506760ac47b587a283570374027804d023e10a420e87a30bce1ebc2218fa707f217ec38d86e50f5e0f4423d40778eda)) (q (ReplayFast.packedGroup 6 0x80c5c7844b14dd209e79a85170fa338b445a84470fa10dde22584491055080e00b85f50bb6209c2ba8b410d0a3dbc15882d9037231547448dbf06ee18646bf8127026a11d445390dd04b6264c407820313710dde4138e891b7e42f400b8f6f05b215d40dc8c550d0a2d047718fad1afe04d47db8475114e0ddc7f48c1b1186088c51a4e89904e005c7b782d9058e092c742c1b90e790dde2fa89230bce0ddc7f4496d8ac215ac4b64827904e35fc742876d0b1a05ec5704e8589f216da413c8271ba21db475d4e79807a0082276c0e509d923ee2b08b0a904f092c47d8827002d38e604881eb1c49209e11584f91b8a39fc4138e250ccd38be806847a91f7005c31984f905120a3c6e38175104e16dc2c688fa9c4b09a412a4dd99f52218a276c6311e0618ec2278e9d1dc23c7471782350baa175c2764ccd8c2225e25c2c56b0ac22a5249bcb85126e11343f54b85889611243f44891970a112c4484a878be241ca3e1cf830f862a1a5f5c3a11d4638944eac0f50959005e00b8bea903b061c6d147878ac224ba33ac0db13a916962ed85fb199a1c4a00bcdd9002e17d427c85a50f4219d43c3845701d20b940dd811d02663fd23c3c4f9002e37642fa85a50f4219d440e80171bb2169471c87870bea1e84498818518ce0f2c7998fe91cdb0fe417dc0e5089e0bec17289da9263113c83547879c7237641e585a50bea13e400b87a10cea319c0c285db0f0e1ca436089310bce3fa47368fba9cef06e423e4e6d9bb217d42d287a10946416400b4931925e24c43f389251cda24b2522c45701d20b941e189db874a047240ec81d0a3a291240ec9db089a2072736c06d1b720d1c4954e558ac215b44ec4a458f9e1134450485b830a281c823882090632914418843f10b529162268441148937662d28dd88ceb128c6b2431b8cea0c6c5c64d4f96fe0c8c66549e581763aea49cc44d088224e22d2ce3913ca005c27c85750f06128c82c8e55061a353c2d2858d1cfd353e1868d4e9cab162c2d885b69ca3215c21f882a948311045204e45832a047a71ccbd5002d37f622981b9023a014c0ce815d02ae190c05f811e802f005c6fe8a210a3a22ba6fec0171bb3146c290890e86c30ecc1b04c678ace158450c48d9889611244184017802e234c29089ee802f27946df801708160ffc4fd401793ca005c2fa800911b20f2c2908c6691b327946df8f6f056217d400488d90a4237f246cd0bd0bf61c4c36288d908961f8a46cc8d90767172c1d948d986c23dac2b088d88b4b09546bf817b0b49005e00b8dd913dd38d6125873c9bb3279400b8f6f056217d40048dd91bfb27ec323882084070d1c1b3401793ca15d46ec86331ede17d400484f9002e06e46fe8d7b040638d469c8d83026e38de048826915c137d62258df49c6b10bc12184e70b65386e14e82429bfb371481d81ce9bb327946dfcf6f0be2010425181b905461d0a42fc02d10bd365621e896089df072427746ff849609a41ec81a30dfd362631982890516064c3334d69821a044c1454d238596413a465c8cb0a162a72455c8ab0a16140c6914aa1a18615945504d3b807200f40ae42038946080c14e8fc49157159c45549c79a76147428589c6980f427416884a7180d359616d904e9ac715b44c84d55867a09247f582eb06ea022403a4d538c222c526a6c4491489352e086848c9a9335e419c4d4784c2247a465c8cb0a06233a46bcbe70a06232c1ff88d697cf233c1ff88da970b22c422687d2912311243e8488d913222344478be7112123b66a381610a062e14476416182c223c26a3c51d0a162bd42048a9c9a8b024404282329a7f142c58c4d3b921e140c44b4d2f8a062412509c61112152406480851d0a162a742218af49203240428188ed0886232a480c8f10886233a455c5611625142628485f5053222ac2858a128a13148428d85091201349e55c851d118743644614d258fc6142c4394cf5882a40124eac4f90f06132c2eb85d313a933363088ca78ac21af2648c5b10d71074678081d08d0f07ac105868698cf1f8c62dc25d113d315e12f880098ab13e437187470995310616a8fc89863161c7ae4c2f95ee142c4794c2d862a16ca254c2d5084a12a251ac5db08120ffc41d8d3b146930ae54f850b11a5306e548840314ed212e7f284091fed20ee425883a980f0dd484885b11ead062603a8e0903112ffe0c38c548ec707ac10585bc895313e43c184cb0bae12a43b14bfda122386c1ba4bfb88be2bda00bcd51002d2fde25480d497eb104c8364beb9b1239525f3c6110cb11cee162873a97c715ac31f4b6988122da45494b9b89fa145c8198b858812232a4e0c9c10a1622525c0c01f002606f2514c44d14512da628588c896af069c3a047938f2623aa5a6caeb11fa142c5824aeb89fa229628b89048f27142c57541d997ee07645fb8793114923ee319866711f6025a592c22d0b792c26221844911692c0e21f883889db162c2764acb8ade16142d94a6f91a6145c54d4a0994de2a1a461c8c30806231a453c4f90c6210a48389045168e229a16ec455074611f406a82dd079100d601a811e93db0afc39b49e5a10a148428a88fc93c718c42bb85b293af18c41799055091927561b583c6914f163404b48278b160c142784819887e28d21e9c43b07a51f263e485170a1e243a40ac56d1a75) (ReplayFast.packedGroup 6 0x176c35e8713037217ec461877f950e401c8044371802e0dc4254c4a9084a03943138e9e86e3058428e818f002e140c363836511fe18442f383708d8f156c47f8b4110e10d9600b83650b9b0b547c3866301b7036c1d1811c86cb058428e8503002e0d9448283c788a6067406e81570d6234ec2148b4110c201e475b8f7c86cb058428e850308da24120b0c18f02c225bc0c7877f02c22224016877f078e0d920b0c1610efe00b21b8c90111da3fa20b0c5e70efe063c00b85db0b9a1b1c0b080e521a6402c41883710d7a1c4c2fd8beb15191b1e47a85cd8efe0f1c1b285db0b9a1f04308818f0fb61dfc36384470d7a1c4c2f388ed0bf5223621e8d4c8fbf17c41838b5503151dfe3bf89310efe063c00b84f90bea22340ce84530fbe13ec2f883071a7606f471389448fbf063c3bf801710c21f7a446c46d031e1f7e69f890e8eff1dfc0c78ad3121d1dfe0c78ab1002e10a42e6888d01ba06742298a4502ae1ac469d8eb7123a1dfc5a080788eff005c0c784f911b6232c3e086110cb21f7c168904f216e15e43bf488d831e176c2e683c708da235c3ed88cb0f8217ec22586111c0122160749023037639da3efc8bd0a162972363c8f10a162bd21e3c18f002e0b540dc81bb08fa198c1e384f90faa10445fb83f90b9a1b1c7f486110f810f1e21c8a4f0af20f1a3eac2d5078a361c25380d48f83063c483850b16251b1e00b82d5037606e423e86630b9a063c27c84a31682361c52783f90fbd17360c7801711562d047d5446d831e005c2ed836508da2d047d5847b10c21f0428e8a131122188434c888d0faa1f4c458806d0b9a1b1c39347d58bb6188434c89e10faa22cc113872700da1b1a0fdcec903f51f0600b818f06ca11b4430847b16822ac480588d91f56176c3108fe90d521a643e0486189f2073a3e0cfab17ce21841ff8843133a1f0451648619f5621444d48a3b0f8301b448f82230d8f3b2c0fd446d88da185e28e850f11f911b60c7846d0c2e112c54b8517119d11ee21484f90496069c026847b19ea02e223dc04d04961e9c107805d046502e609180b917ad11b60c78017201611b41838a290f2d11b60c78ab108da306c7f4446d831e43021b2c01709f21f040e780170f82221428e8b41031e13e47d584a310c2176c236824b047a031406981b9023a1b8c180847b055e0d14509863f0e521b1c360836520a6234a1b2c7d511660d9446a48998bb618fc38a8f9d1fd2179c441446d831e005c3e08d27110a14745a08fab10c2176c4ba86a30c7e184447787dd08da22624bac7151f3a34ac4414885802e1f0427c8885039f4024543821b0372073a442c18f17ee2ae400b87c116823eac43087dfa0163fa23e0c861031e058428e850f11d623dc3e08885081225d20b0c861031e25bc2f38ac50c2205843ef8fe882c32bbc0b084090a2e2a5a577cbb715dd2b160c78b070a2e241a3efc18f19f11f6e3ef85030a3a1f6a544ce511483113452048db958a142c46d48658c6a209e0d38e208c2f3fcc435431f863e209c30b4861831e005c414886110ca2d0428787c290c321942818a890886112c4304a899512111c41f4b0396062104224882e9607112c2268a2a8c2f185c30f831f1606436a46cc8d9173504960d3812492eb179c825496592ca111c3f948718ab63d4a3efc7df0a1621c2444c975111125be4b785171111306e5f3851718352b4e28b8b0e951b2a3428b88f10806236a560c2bd0c8d23d60c788f4953b11045694a8d95de100c560486590ca210c2238a8c90cb110c225886491af235c28590e51539306e54b83ff1581301e2f285e712ad2fde2f285e712b525d62858974959328ec2af8ac8976f145c47840b9824a02e40914b9b945a113442143c188fa0f025c7c17b0e410f0e16b803d07910f0621283c3084a0f0406a4b6984aa2d2c1354b5782660082537c25704aa04c479380968a93306c2048548825b02dc0964a2981ee2fcc2c14a09834608b45db49c1a10e35fa45dc7dd00da22ea4d5c1b918a916966ca894686ef0ddc2d249679a8628220c7c18f1b7e15d473d483d8dc63a923bfc5d31bf2352420e811b1aa919d607489aa84070e74789418f89f2005c101818f0c6236fc1768575001a151c3188b57034e189c24a8c9300191696514883c831f169400b8dbf0cea0fe427c80170b4a080c3bf8f2d031d201612d825f10091dfe2bb8e5308aa0b3c3bf837b04923eca44bc9c109fa145c44b467589f215d477d878317ee419a1e3c675078d1e4e308879f08122bea344ca9f08122bda2d2c5a504062da22d2c5a50406005c27c8b4d1a4a30bc2238b9b031d16962d286330406005c27c87931e521a2422d494992ce10244a446898c6642c42ba86691a0216cc5378e370d1116961018b8f1052063e692825f1f5a1dec63585a5031e354a5cdcc07031300e40c44b69985e10246154793973617d45b487929b7f080c5a64793a0661e4a5c7c633002e13e42bb86690b661ae41c78b4d14df0b447048374916b250422489508407080c45a9057002d28d64b5840912a1251625784f2916b00b4101482b9056211c22488349057112c413c44d146113b66fa8945088e1faa101c2030872005c4158ee3116a209c21084f909d922d627c8577059e1dfc1bd8de71af20cf2415c2030872005c4158b411052229e3188f289057))))) (q (q (q (ReplayFast.packedGroup 6 0xe961ff83a51049151654d83ff15850e96820884c863f176c7b1825d209a15120dbc2fb002e06dc464831f074a112c2f385f90e321914690887a874b06dc18f88c9074a179c17d80170bf21c7435487130d2207fe4238aa90c36187c2e88227028a07fa18fc8c9036e26141d28d390c3617d418f48c985f618442b08ee48f77005c7fb87ba836f26141d282fb033a114c06e8157024e245c8078d39036e06e447188c9068a26be2bc845309520b2c17548e38c36245c4c2819d01ba34e435880690bce0bec00b85f90e261a4484148c98bce005c2fc87130daa184446481cd1f9e3b92464c5e7002e0dbc3dd41b7930a067406e89171a72403c17d83a50bce005c2fc871d0d5206dc103825504c226bc464843d123e238a464c91f119126be67c86111dc9245e4c289171347067406e86b10376267603c80871cfe26664e58254922f26140ce80dd08a6055c09383a50bce005c2fc87130daa245c52d8add1fe22a6a4c2c3a5005a261442a80170bce17e438985db108e1e845484985802e00b42f389428ee7158451381dc895307dc3b98020874b0bec25480e5074a434c227842307920b6c00b85e705623bac3088d3919f200d412d87c11a2500d622780e5033a29d401a43a5802e179c072844f08460f241588eeb18b20e941d18611023a260e47f8a89002e3fb43dd48ff889e108c072819d02ba1b6e0ab80310db512a607284a9019620de17d85e7002e00b412d86111e5a232a254c561002e0bec016883711fe184425449459a8e0952254c0170952077241bc25d128a21b23b5c5f5106e10143b54975802e184441581dc92df29cc20289ea92c306743db49578af210a45a082d1216e355c1248de7067522364468a2d087e2a02447ca8921a613fc202884d08822ab2400cd391511198e3318ab5081a27ca331c405142115165258403146d0bee2f385450cc6241c17d8611002e17e43898561101e223c4d047ff887a20023e6c7cd0ac218443ff888f84be3b7217dc42305f51ffe4ce899b1ff2223a35dc5750c6214c43358dd7102208ba331c6bb130a15142f380170bee1c4c4d785610daa184400b85db0ffe255c33140cb85b621fc4ed80ca92af200c6bf81271c2a315a4a2c61d20391aee2a286bb132e179c00b89438c22202e2b088078fe6344a35dc907084b039421282d5078a1aec4ed47a18c221e823e6c7cd10163fe4403493984b22d2c8434545805a18442f380170a8a241c49c85611a2610f44dc491d910e04723a0c0dd08a606740ab815d0852047c01890b7092a05f46f1403588a606742118b99123a00d22a2c02d033a179c00b85f90e261b5437d89070b5a24e42a2869301ba26b438986d50d8a187c7b582b10e8215e449fc45302ae049c1b98345039a26e23a0c61f0e261b147b5845302ae049c36a89831fe2264a2a2c453033a1d0421480dd02ba055c75b811f00620b4485b8b41068a27447a28545136524e64d085ad88a6067406f84232166055c5cc8eb705c224742d649078bce005c2fc87131e322712480c5e70e6923fe2f3891691eb005c48b48f19ade25c206dcf5505b6036c80d48ef8ac240720e7c527039d236e2b087be91b314c4004477382661dcc75d48d7888e1e52467c441087e20d2465c5611a250d862b68449056a0d82463ca2b005629fa459c55f127d22c63088937194d1fbe49c87e900561fba3ffc7ff13461e862b0904689ff17d43d040cd881203320ecc1d909fd22ae2f290ba90c3170c430489b8a4e402244cc527150d0d76229835c911311a45064887894e348a441c063173922062ed90e290ff0e8c53248718bba422a435c0451b950d9e2b58e8281df11341b340b7816e03ba433c525215d218630a907890bf10147d1483b9076102420188369027096c4cc47e584be1f92401c25f100520264209053109d1ff612f87fc8ff7096c12f87fa8fe7096c12f880e8fbf096c12f88088cc73a040ee895481ab035433147db928211343fb47d1901e11344c946758cea27ec1ff89ee8f8321b42208adc8e032a2c22388408d8f204c54d4675880a102c53b465984763dec25e46179a623aea25bcad50876110443344a9805a12a421d844710ad12a654e885e88f711ec225843d0fdd11ee4a184410fd511b63f9844112c10f1e1e38859087e20ba1e3c441089a290a162cfa91bb2113452640d585ae0b1406a847d1dc10d9685e8d1282c3176c31f8d130dce17142f285e7096e255a00bc0170e4a092c11e8d7f1c6e421a00bc36502c2063c00b846d08f60f1c12d89c688f705840c7802d08db1c0428e8c5b04b6432a1b2c5f5031e13ec1b2846d08f6005a236c18f08da05842fa825b113511b6287851d0bea063c27d836502c2005c12d847b11290d9630b83650a2e063c487437184be21d21b2c617031e058412f802d10d505860b085030a3a0d9444383650cea333400b84a909f2063c0b085030a3a0dc43638b4108da1f7c440887f0cb2220a33ac4a902c2140c28e8365110e00b423644a986e212a400b459388ae19d21b2c36506e3185c0b0436582c2147450987c1002e0dc43d686270b2613e416a8b4102c2140c28e86c706ca06ec44281b908fa1f541fc87d10a3a22623e0c7c102c2147450947c1802e0dc45a081610a3a0d943e08b09118e111445847c1802e0dc427c81610a06147436383650bce) (q (ReplayFast.packedGroup 6 0x96c48c4145893a05146a0417191e225c415e894082c3051c211844f01ca0f2415889310c2201c400b817121a625b401a82c502c105c6211844f01ca0f2415889310c2205140b0893111fe0b120a3c363028e05c403880cb005a13b21b1c17100e20d8c00b8071028e00b4477896486c728d465080e521a625520a3c17100e2184400b85f5028e032c35f83630efa2d044a485e31195051e2af843700e2184400b848103fe15740a34481886e01c430880170901157e21b817100e2184400b8ca101ca434c4aa84818f2a15744b8417180e219ec0b8836300e228d21b1c017086e18443804171886e12040388611002e1d0407285610f2a0fe41b281711d420ac41b18925081a24ea1b1c6110bb60d8c3f8895f068e03ba1b1c6110bb6157c39486c1081a0d8c49547418c2231046d489550e0315843ca46bf805a0b12240c071090219ee7eb8fbc890318440388145002e10dc3ca8a35002e01c421b8611028a1e541fc80e506ca3a8415888f0886f00b403882c584b61f920ffce31128d051e51a8794828b15742af893c80e305140ff8147019601c46d54147828a051c0ff80710bce005c2ed85f90e2a0f1c06e82c50c36187c21b88c6828b01c40a2867b09021f7c76985e7002e17e438c86450e2a176c31f8d212015120633d81ff0902032c0a384510bce051400b85f90e261b54038819d01ba055c80781270372096c5528fb703ba26bc6d68fce8cf7120469c814689033eb403884810fbe179c00b85f90e2a176c7db863e8903198c0a342c59e3a16b20a3c1ff00e200b40a382c501960e9638084430896218a0a3c071005a1f7c0a28afb0bce005c2fc871d0d521c4c33d8d7f024e0e9443b8187028e07cc13b43a58bce005c2fc871d0d5207743098877030e368c47240cb81ca032a18fc187090107fe03883a50e821f7c0ff8869063e110456d431f863e005c3fc81dc83ff01c43a083a5028a1f7c2f380170bf21c7435487130d221bac18f81ff08721edc3dd891f04461afa3ddc7dd089623323dbc0e50846417c1e4431f863e3fb23a0c3a50bce051400b85f90e3a1aa4038819d01ba1ac43a088f71b6e25123a0c3a5075f01bc33143a58bce051400b85f90e3a1aa4038802d074a21a457681871b4623da0ffc5e703fd0e963ef85e7002e17e4389856b1f3e005c74641ff802e07fa17dc5f90e261c54375887083ff2184689414b9cb21c4a0a2c9cd00e3179c00b8611028a052c03885f90e260ebc17d8bf5074a07fc3a0855b0f7e096c0ee877f887a21723a0c14500e20ebc17d814b17ea0e940ff85e7002e17e4389861110f63b4c3df41ff8bce005c2fc871d0d521c4c348861104b60dbc0ff81dc874b052c1d785e700e2005c2fc87130d2200b40ce845901ba05740348ed321050bee03883af19f2005c3bf85e70bf2096c17d87130e820e9447a477f875e179c03880170bf21c4c348814b01ba116467c802d033a057403490828e8318443df886c85f7052c0a285e7002e17e438986eb19420bea1d7c3af0296179c0388017028a18443a0829b0efe2154405477f8e820a6c5fa85e7002e184412d8a911196111c42347418aee39ea1d7c0710296051400b83af0536158465086111202096c3e181dc853715dc14d43af875e00b2131c741134101c6038814b120e0514650801704c6179c2fc87130e321bdc3e687738be2128c0cc85d9074e0472131c071028a052c00b85e7194234e44cb894280e3241c0a58145037206ec65085e7002e17d40168d391afe01c420c8133110e0b2c3dc85f90a7a1c4c38c89a105fe1b54346833b1e8a01544da826311251d0622587fe8537106422887b71c2e069414d80c0875f10644b041918a4e1dfa0a5c1450296198c0c883af1f5618442f38017100d198e0ce80dd0d6200e44ce41918296051449881910fe6099400b86111f5a07720c8c631083206421d7c93110550bee7c78a9a83f7415c00441b7895a14f20a5c1450c22005c0a5802d036e07ec425882903b907ee00b81fb081a3f940ee843920d507ee00b80e520d610e40ee8fed02e239520dbc5e704b6200c206840907961ff41d080e5048a05c41588eeb1009052e0a286110bce005c0a587f3036e20a47d68e80836f18442f3801720d610e42b08e808297052c0a28611002e36a412d8772829718442f380170ac200b44c687f31d01051617d81b707f2052c0a2845103f6036c1bb89570ce90dde0ce80dd0d62055c75b8741207107ee17d81b70bce005c2fc87130c220ddc12d81fb07fe0e9446d884c874b18442ae8eeb075e344a0fdc2fb036e052c0fd8a9b0bce0bec00b81b7029607ec5c28ef086ef005c17d81b7029605141fc85e70bf21c4c348819d01ba1ac43db806919f2420a0fdc14507f218442f3801701ca41a480d82b11dd600d412d81fb03ba0c7e69c8cf883f72004447414587f2179c00b85f90e3a1aa438986910c220c7c06d825b0ac2230c0ee891f0446368c130802d107605140fd431f8bce0c7c39a8966863f0fe42f380e520d2406c7bc86628297158417d81b707f220dc36d814b1cda096c4ba414b836e0fe42f382fb002e17e438986111fda0c7c0a586db074a1eec1bb8891934e22421d2c6eb0c221efc1d246db833a114c06e86db0d61052e308801701ca260c227814a863f3fb42f380170bf21c4c0168ef1063d) (ReplayFast.packedGroup 6 0x138c18c8a1c86c7006413685f5086d06ae12583f900321c0415880410d761c1c0dc8363103628644fa89e91152319c225873d1ed6089412f88870d92276434a81aa86c71c0412586bb06c610bc3d3804d041e08cc0448e73075d1c1e4ac82e886c70fe400c83628e031aec00c8a1d0d83092c1ad46bb84961b042fa8fdd085e13143d3804d041e08cc6be823d010a034c35d44e381a6138a37acdc51b8e0a22360c01904da10da149c24b002e17d46a887a70e95006600c8293049617d4331cd5106cb1e9c1b2464184961e9c863842f01710a4e1258019002e17d436086410cc6069c149466384961bd412586628c831b0400c85f50e02069c34086410a7a131c0dd81b90496005c2ed873d217a00742fb871309c60c64633885a8e031b0437dc24b07ad1bd63d3804d041e123c5ef823287af02e41eb82868da316b468746c1849600642fa842f0f4e01341078233047a35f404286bfa10e096235dced91ce91a0e2cf89271e663bba33dc1a7085e1a041258ce28cc7005c2fa82928c83006412580171fba337214cc299143d138e271863b854e35cc84a43d7824605cc1eb429f8e9a0a7c0dc82e88c3f18bc2e3c0ad1e1916b65008bad140d157613e80b90a7206e40dd873d1c12157426284bf098e180476085d908b60aac1ba407780ee31c2177c2ef14410636050818c86370c6c68445a5863a30322d1c5d70baa38ba2cfcccb1efe2dfa2afccdf19aa150c640417f82fe34421dac8bf068e239a085c50512050066085855d1446157400c85a51555006612587a70aba157c2d1821f0032167c555887d15a208f406283b48b472aac2d185a587fa2b421dac39b076a1b2434a855b14d6097c0d545a3955621f42258ead18222c422afcb230abb092c3d3842b1aa211ea085c24b02160d9621783218d023362085c24b0c5e15746ce80f1047a0d940858a5519ca2e1c50383270642332437e8cd28217092c317855d047a36740788d5b09f2157c2ad85a505de2cfc085821f0b46216c382410b82160a3c6e48d7d1789169666c8407080229da2afca2104963364203840114e515763178daf01a635a413481371afd13b6611813d177d12062ee8e18886f273421b848116420fe4276824b047a367c0d387a708f601747328213092a33cc12c44ed95f62f546cf8aa507f62b32240cb21049610b466c4437939a10dc59083f917aa092c3178d9f047a0d9423d846d88da27d44f483fb140511ee12581a701720132236c46d0e1e0ff455b446d8d062a2a21bcb2106c72f546cf862f04960d8c6458d5b047a04340888d69051e083c50e823301120c4c1d7cd4f19b90d8e125836319b10d960848f0c86c728741b184f9049608f4215862f04960314086828f043e2c7c1d28d9f06ca2adc5458aed0ac60ae47d8872c86cb367c1b28563152a2afc32a8adb0d8a117c74a43658b4e1c1436283650caa2a921b2ca711e9a2afa1b1ca1d0a4a10ac27c8d9f06c61fd44318875109e21043ee886f0bd60bdc2b3822510b2169c22f87070da23c221b1c24b047a18bc6b4824b021a0a3c10781111b3e149430084f9098e12fc70485d904662efc0428089132a2dfc629813d1a620c4c18e8c2886b733745bf832919890b1637a85f8853728cc2208824846b439c6f441b785b611542bc82e506f600e403a808906b636320b8c84708822a120b0c44f07923af4318863b1cc63a7411a41538fae10f43e941478bca206483a41458fb2110447040f38bca100c740407181e601c44bc40f380e2054c0b0847b06c60b1414d814702e210640a285f5033a037480780f30c86047c6fe80f5036d0d8e0a282c50af2051c1688d5700d22d040b0829b0ef642dc1a2861b00e2005c2fc87130d221bec841891a858b0584038814702a6198c49b416180e2054c308801706ca0584162856106c505860b0814506ca01c4308801716821dec16288ca82c30ebc038829b02c20d940a98611002e0b141b143af80e20a6c0b0836502e2051430880170bb60b146898ab10ef6248c44d857b0e110d9614d814702e210640a285f5033a0374331900f06ca37f400e81b7874e06dc4434365828e05143318071053615843088017168242dc3bd83451a2617e438986fb04b6246a1b1c79512a2102c49a429b8bea051c0a2817103f6054c03880170bb60a6c16288b10e2618442ed85f90ef641d44a087f71ede0d1c165c2b101dd05c6165815300e211ec0b842cb82e201c4165843d12c50b2e00b8171087205140a3837707f217f438c86450596054c03889151a422532165c17102a605140a380710bea1aec004847a82e305c43088071002e0b142b0836482e3054c0a281470c2201c400b819d08a603741bb815702ba0fe42b087950bfa1c4c0dd81330daa06e408e81710af20b2c1b1825b127d0d8e12d891482e301e404381eb1331054e0a281470c2201c400b8153058a032c49885610fb60d920b0c55b1165054e6d485ac828b051c038814502a616940388147028a054c1d7847a82a710e430d861f002e176c211893101ca0f24158815308da190437387ef21a61e2c42f895308821fb20a9c93111fe054c01a414580e205144b880171f8d05160388363002e01c40a38161028a01bc1624145828a05c44a8414592e20b140ce845301ba05140ab85c712a2049c4a090410dd21b4c69b907486c7))) (q (q (ReplayFast.packedGroup 6 0x421c0478d7e80f7092c26c822d09ce024c5ea809d1b8e01ec10f83970b561d642c583af0202337407f818f13ba207c4998a1500da07145a2409d849613642738093047a00f45ea80d3053e1afc1168d7d013a3092275c5f1039213da274cb81061d139e26c822d04960f646c444e381260e548438ef51afd136612584d880fb01f463b44d98c660a3c144817500321bfc11e80d3021a03ec26c830b07260c242db811d0a7513663198f8d18f2270224bcca516ee0c9c64b44339c360ba21ebc51f0a1a2c5a003c3a1000d0d9e0368366876b061427f8a0f103e27742ee881487330a7469a830f0b663f6a1c2c497091e11a415f437f84be01b472b436b88d2119c333432b876a2422192c1b30cdd0be61218e3f05570be4155832b064a2e2a085c10b12190d96255832e86c706e4251832f83321ee401041ed96ee2d240f68b708653076429d831b09fe0b044998ffd14290be61558cfb064e2e52177c5770b7a0cbc2dc42c189fe22b200cc72500310aae67b8b910652344214cc00905c500665ea80188523161480f87a9052d0a366bd8e39210d099e27f8a2284a335ac77b864c83b7302c2d28b5c838707ac0438091012a1cfa0d1c31b025b0bbc6758017053102f67048df2816f18bc677407d96da0c9c63740478496171a00cc01906c6092c3314019808e01f46ff80d301c200642b780b70346064c3ac837f040e023c48e8c50816f011c319824b051601f400c80b70b0e1bfa05bc56f0b6501f600c804700fa092c319856f016e068c0c9823d007a034c04e8289017a14ec25f87590aa231e434e40bd8ade16140e0409d849615bc2d5837f0362081c34f809d0e7902de12586330ade37fc147828b007a034c2d5837f0362081c39e86ff013b0d4c326407d8a5e092c319856f00fa068c0c98daf021a182c2e987592092154203ec52f0ade0d946ff85ab007a034c02dc20706fd011e02d80470032092c0d181a7032608f401e80d3021a023c1288681013a06e472d80bd053e139c32681e7012e163c2f9405b808e0064125823d007a034c047805b00fa396c14e811c80fb35ac824855703b63bda02dc07d0c82087c00c824b047a00f4069808f008e02740dc85711cb6247405e829f1c9219340f3805b046602dc26684e9010a0f5c727842f009a39d412984830202337407f8b5f16fa2e0c5ac812d16f504060c287cf11462284075c5df102902de1258047075d027600c8099849608f48248e250d7d01f61258047191622dc1338365003208f401e80d3011e016c82482690d7d016e2b88e5b04660a7c044909a808f092c023404b9ad6137c326404789da14f427584c5097e06ec0dc80190e7a0dac0f380470346064c04b858f06a6153a023c3d7003213ac276853d037606e439e836b047a138c26284bf098e12d41fc842f020211dc79e86350f4e013473a848300fa0a347328253087202642cf88af16fe09b426682910b3e08f406284f90ab2011c26c82af068a24d40e1804b0052016c325864f0d5a0b0404e8bc10866205a04ec38518422eec6028c3d027a02da025cc031772332466080eb00c2012a023c5590b3e011c1cc82ab0aba070c04e82a919b50276441809d05f2332a04ecc0318762ee4075809c8abb1a0c499455998c631a41c28c6089db006427584bf098a149427681e70c5e08f426381bb03721cf42ac810d0346064c30580970baa0d4c31e82ae8ab313ac29288b70aba0d92276c25502da099c74844eb803214fc29c824d095617b411e904916d6389476244e79cb615c42528e4902da35ac82d838f1e7a357412185ad19c10e96058897e86ff023c2a8436b9c9205b415584d886cb0934317828e851b38146e7828c83570afc24b40f3849618cc2e340199bfe03cc12580190326068c0d3810d1cde1a040d541db9f86139c153417f915e33745bf80ff83b6319200cc0190c66092c1458d7f02f6421a079c24b003218cc2e3817f04960d94125823d003237142d7817f09f2092c06980ff1afe03cc1d281010df503ce07d80f2864300f46b685d906d6129c0de40f3830a069c13e810d0d020dfc79089330fce24b4494878704be03ca07fc01901a608ac73f85af02fe3a2c07f8321074a09f412a43a5849618cc1458123074a10ba07fcbd701fd0c860bf80190b5600f423684eb1ad638241158e7f049613b40d3810d064113b65df8c3f06ea331466a855f09da0d7c41744eb807a11b4125859e88db131c38343a582f60afc745409d813a374a149c45b1d1506ae1258cd882ff006429780519c6e1e5a00cc1ab049600646a887a6803306ac1b1801908da10bc02883631aa2197c149808701122c742cb817e80a306ac1b1853f0a7a128c32184f9085e006423683a5049600cc766865f0b8e06e426284c7010e022431285eb06f6165c11e84e3018a13dc58f85e119ee13ac2ed8b430e261c543628809214601443cf44eb95460ad453143638496187a03bc07716d906ae0d5847b06c510de7d28e8086c70d8c12581ab00320e9421b823d007a034c33d81b90bd6090c27590b90dfa15622f5c185103628644fa88a918ce24bc50d825f0bd63c5a275c4a3048618ec27584e70ab20a746b987848ab311b4688904f002e298c551855915f119ee0d5824b07ae10dc1b18019141619ea21bc24b047a06ac1b1853f0a7a131c0dd81b90032) (ReplayFast.packedGroup 6 0xaf415b89ee8307065c049848f030618d414581970ccd1a7602e8e028d070c6c08d8cdc85e72f7c179467b833a08d4358464f8892102c15a864e8c97192c1ff8aa08cdf12942b88555186205b2331c6111599193e2ed83b30e2617dc2e18fee87671b141d9464b8c96156c2b28a388c972a841ff8ac88467204411946418c82100c20689fa8c83190450341a18342114c7a541178222045a320c405157918f62228eb285b30b6416381f68c7307a406c461f95ce016455445c78e32191438986ab0b8d17ae0e28a9e834f069c24a41a983521d622f4c8c1005623a20cac195034a1d622eac5c30c710ece1d986bc8b8f34742d083450af61932021c22900851706314815d033a18da2dfc4150f3916be46983ff11bd16b62b688348b53102c02c43218642344a2d2c8d311fa1f8c4608ac111bd165e27c82910501157e2b785850a5600322aecbd500e115662958aca89e3161414b901f036a0fdc2784557a11a42fc19d45538a263e3a2a1c5750a6219aa151c2a3025514262098ea089e72e9408f44ed81a639e20fcc22503f10ef62b383bc89d735ec0f5876c89d309645a5876c89cf056c7fa4239807208e2271c5670ada28b226ccccf1e5512b61118c868097149c02544a7837211ba075c0eb0fc1054e0a9844108962312237c747107910ce17b8c7487af0b5412243d188fa316202dd07f00b50ef61128ede876b13e472d8016873316fc32a419b8b52288a067c19b019d0e5e2ee872e871f15442a984b106a90e162b6856714cd02ae03a80ab05f90d8e3ac855085df15ac177433f9a961cda194cacd07fe2a92192c96f07fe102c4fb43218b8a05ca187c395213505c60b8844b0efd0c2e2c2830989563ffa17ecf5f21d90bbe2b68a5a85d3184c57442e596ce0cfc62542c38aee0b3c7b641eb812207ac5a542c1943627741a389fe855f0af42e0907a854b1ecc2fc429f97e633cc75d429d9cfe2da2147cddb1a6a153a146c2c30ae625a2143c09517d109f61d38e1e84cf17542e982ae822f00c408b815c847f2aa43998aa4845b2fcc5a3422b8c26258a0e4c2ff1451068e15282fd2135066e0cd81a3153106ce0ee897083470ad415c8a5883370adc15c8a2e8327097c12d880c81ab11f406a41738bba36420a1c1371d7504b67098adc824b1e6c278410d812e0c141a0410b84be20fa080c5670ad615b452b40f384d2095a05ec5670ad62c32054c77b0bf5011e57f8ae908be2b4201bc77b0bf1006601b80190c6a011a00cc24b015200dc00c86430336011c06e8ea6815303cc01b4019806e0064054861f0c862f54023862300663544056865f03720a1c04380890e7a08f400e84a70f72044429e8e2b123a3abc3268e7f017a298428483d7020102f629e8a8f19c502a601b861f050214fc66e409d88321e7201bc725006d01ee21982aa806f00dc12587a7006e069c03d822d045600dc31a824b00320a2c20c81232112397a03dc03704961e9c01b824b003201ec20c812480f700dc1258019007a01ec107827d046602742f4841901a6048c17983eb06410276103907f0c6a10641c2825880f7013401bc0191b3e01ec125809d017a18cc2bb803705de0a3c14481750216376c05487510b7102a605483748217092c11e8019049601ec05e80370c660a3c08680fb007a052414481431abe36041974037849608f408580bd00f615dc319809d17aa00dc01e8ddb06ea11b41cc410b849608f405e824b013a0064185866702e617c401e823f037a064c1928122817b02745ea807b0496042c11e824b007a376c05e829d1d0a1caa05ec24b06ea3be405e410b849608f400c809d02162f54125803d06c61cac01e853f1c4e06f437c81b3058219bc155410b849608f403d809d0216376c7048375053a3f6c187410b813a2f5403d824b003200f470485f1047e41fc38381c9095a0dd433783e51af2048c2b983a4813b01ec1258019025a18cc085828f051202740a1c5770c660ef42dc410b849608f45ea812d00f6042c069824b045a00f470481a303721cf448e85ab02860a3211fc5e901a60c820d1c5770c6614ec10387070b660dd41c787a2825b092c096818f807a08f2096c24b047a042c29e807b025a034c48e412d97aa042c29e8b8105d20c6c133410b803217c403d824b025a18cc1e8823d007a1bd4085801b036613ac27985ab0b161d82096c0190be2092c11e803d021606e40d981af17c9042e3ad80d3095901ee00c8d9f049601ec11e41018a7a042c5e88c891a160c2468b407b82020b9403d853d17aa092c00c803d031e376c0698fdb047e1d1c337846f05f21934096418f807a083429e80d306523f6c23781a3053e19340c7812c83470ca429e8e5b03450ca6171832885cb37fc00c82e5094600f40dc832e8613150c45d42e597aa040410f807b0a7e0ed417186c0847f3f6c274418f8a7a0eba085c50902150406125823d00f62f54080824b01c214f40e986f9031e034c00c8747115e0be433783ae831f0a04171823f19f504065ea807b0496006406980e10be20724256832f0bd206bc29f86f909e60b041ed82f881ff04743c1862705c901ee00c8d9f09b218cc03d8bd50456116c75c8ae0813b08f407d810d07e101ee27380930032092c11e803d00f60c24069873d023a1db46c0407b8496139c049823d007a0274069807b09c6)) (q (ReplayFast.packedGroup 6 0xe740e68435070203e40ff86771526346447540f980b2029c1af8bce808f14d409881270a5613e41d580f90be6047c2ec83f90932011c0e88b11025a1dec2fe87130daa0bbc7f488130e8a309c21a404786aa011c177870286ab0bbc38184b905d204bc1aa41c7824e15bc019804100263a2c69d81c71f9214d4235852b09f204642ab849907922c444b38d0f025b04b456143c9944e0a6486b82e9008e04bc25c835582e61ba480c87c685331dec1778d40838f1b6408c81c6831f035c10380330082004c10581b1031e18c43438343159615bc20a8c2d0679063e016856f01ae081c01e803900660104009820b031e0a6475384f106860cf42d9841d06290a6608c8342831f035c0c7820681af15d46f5820b0a6200b472d81b105b200b410585310aea06c472d86e3058e094c14c858701ae18942de82390cda014c0aa40d78a62396c06b86e2853316cc31280d6841736d40048207007201046da8299005a118c0048207007a00cc105853b17024124255901f1f0200641fb83550b6231e43128ea70206046481b83c906321a043684463853200b42b78463059e081a231cdb500110a666da800908a60a62105c20b0637114c3188f290533081c0ce8d3a85173d842d9415b8262056c103420b841636d42bb81b10d0e0b3c84f8206841706c4343828b0b12082c2db428b83621a1c14586251b6a00241038d3b0c66365c2db85870db10a2e6da802d08c615bc14c8e5b184a1d44019901f170216cc7b0831b03b20a2c67d47518ade15342d9474d85a2129484e8b410af2426c04481f71bda0dd23a5c51f0b4d1cee06f819d0d611cc606f834a87d7108483441ab8c6206aa1f1c3e307d635b2306c5ef0c191cbe26f8ef68e43088c11289a8853f0a7c24781498292262a38bcd390e150a2e508828b13bd1c2e15683548e1309541078b688e0f114439846098a4a1822380c223044e23e2075c8bf01d6234235bc81f044620520a0c141183205045cf8bd28d07159c6b1467b9ba216c423a465990f2205453346438ae20d3230ecb3712e5185685c86fd099507463098adc835f06bc0e845c581e24284657430193620c022e1c3450eb916be21680188b5315cc044834f01d9169653582bd1555166e145902a86e711541b9459783362c6a09dc13b1c29153e3cd8ece827f2b7c09f887289fb0e4c19d43638122024c2cd42958e760a52180c4211f92037c6d4867a8523076402dc4ab052100d601a822b00e215cc02884b5059e40c402d858916d10b262b982c912d10b3e22c80730e2d01ee22c80730e1500d6167805100f636a44d8803480f70c041678051033a08ac03885730bea12d4817836306a20a346b084ff0a7e190c03d436380a208ac03882cf06020674247902f0ae6116425a80dd02ae05f402d872103510c0616784290d6e12d42fa853f09fe08ac0388423083201440ce8573060240bc383430f82fa11d2180c2eb1ad61a0a16ec30f0a9d0b3e11580710ae601442fa87ae85870d4401042a59ada0082115c72500a107de2b9834f05d5068e18081a2838f0c0c19d41a986c607da0a2c56b02e5014625a81450f9201440a28071035212d43f984e903ca41240f482cf0456179c2fc81c70e261bac27e82a5058605c2115c5dd12f6222c3fb822b12c6158c11484411a790b3e02887f31372184c0a280511246179c16742a58fe60a92167c9d1113e203c4dc856308823c5a161c45108460b7432c4145859e17d40d4805100e215cc25a84f90a2e2bac2c284ab13c6165c39b8145061616dc6788e0b0586222c44f85af0ad63b92167c051035234e43f982cf054913f62b58e8c86c707a412a42cf8b8a170c2f3896b0fee1cbc2b5844702e50a960e384b70641071e30a861b0549014625a805082c30b3c0b04145828a111c7c441a9896a0d8c0d48517118106a625a8363035213f40e387fb0ad616a227ec4b51fda3cb43a58320838f2f5425a81c70ab20d8c43084fd0e991566395801889fb006408086330ab1071e1b184fd17aa071a27ec61d1be21c220e3c77b06c606a4529856b038e28c21b1c4fd0a1e145c1b1801917aa13f428b8017169a1f2418585a48b533cb419044fd835213f42b48f2d0fe60c8227ec56903523cb4190872f0bce17e438986eb097a0af45ea873e860b162c1828ca28573092c82441a98e0206a400b850f09fa145428b88bd1142157c45c41dd857216a20d4c1a90e021fec430856b128220d40ee8441149106a65ea81a902021c04430874d928220d44608a691056179c12f8f168e13097c41641a98e12006438080990e960c840d4816105620f1c4d287da8e97097c41a41a9926e22445814197832e06a2384c0991fd91c0602887010a1e145c1b1c36300e11c0602887010ad21fcc19088310fb61f442f382270e111c0602880710ade3afc028882b0fe61c020b0c42102c11d0603681c5174d1cfe12f88468e6f184c474473384be2102028c09900a11cbe12f87f68e5b4124274472b8a5613c2351c34503ca15521dbc2bd076d17562ed86a10d46175435e470f80da3d1a384c56916011c062b4832087470394284436389f2243c2788b4c85f7176c17d85c50b863c3a10ac56f012208541b1430b8a560c2a041c3a301051bee11288148d8315a42b18a688d7f092c3d3432190c20c8235dc63308c51ab611285a68517) (ReplayFast.packedGroup 6 0xe68f8201009230dc172823d020e076c0a082531712071c00182410eea244a0a0c1411106375203ec02300fa04d62ba90ec80fb008c31880e3094a31e403e8bdf08ea05f43398256821f150c00c40f3804602c62ba866a804702c407180230a62006429785230b6217cc38b40b1804612942ba84cb21aa0032011c4a50aea33c407186310aaa19342c385ab099603cc04b866701623ae4227802308ea360c4f68eba81e719342d58575094a132c0208cf1010a08bc0798019026a129a071c0e30aea0064298800d0a86105408740e3835614c407183b104ae0dcc12c43b1835614c407185751bd605e420c83f107ee040c326437393960a1c35383498832123a0d5c4a50aea18c4265866f00460ec412b89cb1dae16f2071c4a5003215d46f586310c52113c2348483090a3aec0d586170ee20ec46c185d916d209ac27c80e30bc207941dd87f3069226244d0840b1c750d262ed85f90e261c54348856d205217a2071c5751bd614c400c84a508d23aec071864d0b5618c43148523035e131c6c5844f06e62c6c1a483bd155621f44888a23056a01b41118bb2877b24844c3899f101a227415a874086931294318877106922da21ddc34904a90ec600c85750c6218a46f584a5089e132c6c181371ba216f21a4c373069229aa1b9c52f082d0d262ba84a50c6218a42278a31118207a40dd8023065e00644ef894114be264c6c98e0f01cd02ae2bb84c70a460d2401c80aa85b706c43b141b793a62bfc0c3887c81c719747c04083802e3baa03ac1b705b615e422a842301c6020c1bd8075181e0dca1d5c1c518c90e063e485fc858b178c16284d48673023c10a43378c563c1a196c4dd0e110c0e0e98c6482bb1d5c43380411c7d034619688668187005c1dd405d9dd2425a018c05d058e00c408e405d8062107419c82ff023900c662f8ecd113200c416884c3099201740ae80d1066203d42c18fdf05ba03c40388ecd018503461988b1b00e203d42c18fdf05b9030e85080c301a1057601980eb849603aa068cc7b1a2e134c68240c398fa1344683405d803a006c0198e3500620cdc19882d1003a006c07a805d0b060fd406180d102fa3e043ac864c818703d426483a90036057411d80c302fa1a1c32d8631075203d4061817d04aa0a1c23840318062057601980eb803a006c39e4031883a03d41d4803107e60eac1818e5b003a006c7668899006603ac2ba8ea50d7218c411d83811c79045646985eb12a103ae76688991cb603c41d4801b18be08ec3ea80eb163642841258231218a17146568c9b17ba0ec4553850711a103ae12580708063045472d8ecd1132317c2e990651ee6132c8278627047600c40ae8fb7049601c41188b1b218a17140758b350a0e19621d5ce5b1d9a226462f80f51f1a3dcc078824b046201c458d90c5214219942e2438182fa0e040104327808a0c9c050867907550d2e294834a85db354417643ab805235d210dc5750a5e3614303862b072a086c35c433386660f7c1ed84da869718ac79b42f9844a1a3a108c24d215200620f6c44f069506b62b387271d9634f20d3c531213e19bc72d4195814237520a4ccbb19660f3465c41038c621234081814900320a7c6d74149820601f41de8a228207123c0a4810304223bf2081c1030c621234229862720a2385c24785bd0a8614ac0d38b471d76065409b81ad19d9052624781a7029106b671484fc8293052411e4103891e042479f407d8c62414470b848f062e01f4056831705c6040c1d5407d862e0ef4318848d08a6414470b848f212602b40dd81ad05f211b42708523062e0be418c83930b56125c03e81951c4624440eb81ec87570c5c1d582e305550ef61de81a700310ef6247819500e10eae18b82e30a76137c18c41ad9b32040c1718d35098e090a081c2ab06321cbc0d68f070bde0e9c08183f28703175c061403f807e346a1bac01900e10d5620f860c868303946d7431b8c5a34ca18ac5ed1f950bce2b38fe085a7396c02081b906c90a661278fb484df17b429c4247849e192210dc5ed0c11085e25185250bda3f146ee809504360c343a941658a520592105c51d077907fe38089c3044a22520cbc1970bf1071e5c483191a3e046413782e4832f178c50b40d189da03420c7c5310aea35442dc41838c4641da07cc04701af08ac038404780260a5a011c013036218c40118eb91faa150c27540238c4e03e4298852b040e010401984290676004c06b8b810c62008c6c580470d3a16e43ac88890629011e06b907f008d03e631381b10cd60034343854b085203e2096cb8308622d7a07cc5870c622b2c07c810f09ba02bc4eb834107c20f9c2ec410f8b0e199c0cb80f302fa123a07cc2f32156137434f908f021e060a06bc1b109d5008e00981b10aee008c103800f05a600e41ba837b042e18942dc9001008f1cb41258dd10285004e0d8820b002615dc16782070047427429884a50d0d004e18d802d01ae081c01c803d2092004c0aa8257048e09ec75d401381ae082c0c7831b005a41247938207007200f401980410046004c0078253038e10e422b814d0e4a3c9c09881270a8214d429584f9008e0c5c20e833b023e423418183e907da0f9404b8fd30bb202cc24c821f01f20a6486b82e902e6096c4e940f9962207443bd82ef0bf2344c389871910261d1436286d50d1a)))) (q (q (ReplayFast.packedGroup 6 0x3c8a021c55d0086035c2a240438086030c20589fb01b6054c0a380030bb6198c1008853147a0e1c40a42018d7e01341078232818729dc021c1470006054c32580db00860ffc3cf80c307fe1cfa0a9c3290402036c0a3895702a6156c30885e507fe036c101876a8403036c1008a768407006402180170d2609746894201828e102c4ab89fa82a7036c0a38003064a255c0a380032016036c021864b02a60ffc421825f0185054e00188511476000c2ed890f102a087c35f872081b7036c0a3c55d0a91036e1fc813c8087010c03ac72500e1010e0b88043028e0fe403a85e5080a036c0a98083056203946f24153878e054c40d40db880a110406d83c713fa054e07283ea81b7005c2f2873480eb010c30d801704061274429844120ea3502021c3f90086080403a8849109a10fc06d829a80eb080422684411466036c556404380ea051c1fc83ff080a08342268441040a0a143638a2510ca2d04001826302a629f40218a80840b08143c785cd14810836106881710ae173441c420d887e083414286c7104621945a0800304c6054c41f804310850836102878d0b9a2a22102c0db0f8101d60a383c704060ffc2028205088221a403a8840840b27f44ab8ada8407213c2208aae8403214c2258a76828f12dc3208def040237bc4d88c411f922aec0a382b101063e42100c4450876103420189fb136228ca0fdc8af044a28820edd0492001072e1088230838f1a2c68c41ab847a04442cf41a794aa2bca0d1cd7704de0c6a047c133011e15cc12a8b8f0aa1065e2ba819580fa39ea09dc13b1d51063e2b18511056e3d020c6c40b0e7103462f686030c2a0eba052cf6f01a202920bec43f040505e622885a882df11241db4113889a044a0b5c4570e6105a62c78e7082cf005c21b415d88160d820a0c5df076504f62298376826b1594356412f8aca169a089c56d06d1043e0dd84a6820b18c419f41038962068a079c449055d03be215821281c7159431e40c185220a02052c575014a3dbc10b82cd02b902c65ab8d7a815f18942de40ab8a46016a052c529110e085a051c231193d02862fc87130e321a44322809b8dda0234808408199fa1a8c077407f858e3cea03ec0090026069a03bc24b18c9019e0e983aa80af14c486840498c5e16bc7e84045849e1c7a014c49d072d00962528efa80470b541da400585aa149c72d4003800601f41ba8004801b14bc46c4005801a14bc012852300fa001401183490b2d00960118005001a0094014848f0a4601f420c80b1062500a609a807d001a001401183490e5d00960028049000600941be835701c50096006852f0a46009458d80ab00fa00140248023000601142d5807f091e015c03382c10656131c68f84e11726167c03b8029020e044c0eb8201038a2d6c0b48b5080af003402285ab0c6201242ba8003020a33fa022c00d0a4600140248023000615d431884930b72083402b80af18e201140148d02808b02040228c4e8103400410240458142011423b8cff06b20d5c8008239003a024c5e58ba1057e375409e8c2880af02ac5c6800300920034297802500fa0b04055800500ae131c5c94057801a0124291800300fa14bc0128d07163611dc014852f06560b0402b80810afe2c82040c04500ce167433080810dbe1b742328581068e29aa03fc07f16ca02945ba407f8146028461a4029804615d40b3816b02de305c5f78deb02f1009606080af001a01242638005004615d43188f511a0601fc15485b909c200a464a8c6d1892075c1008167004a362c5e340298d5e0aa40148c71193a33fc62781d70402019c0b3886a80ff003429180030b564004106807f040a31c203fc023189e001468181670046313c057804508ee03040248239000640045d78005001a038c0ca80230136072c33f818d04ba087c24783f909f201fc130825481c70aa468140c1809201f400185750c6204141ab80b1812a022400c822e815f02ac5c6400d815e108c024842b0006106403e85750162174c26580c100e2291c0978fd905620fe400481931f9a0032060c07d003102c62ba80b1009202bc211807d05421762058c07d003215d425180030c6216f431485471c3902be0028023091d02ae055807d0aea18c46a885bc815701f400185750a46197c6a882fc80fb00140118494801b370c55540058006003400285750c6219ec03e852301560d8c2dc40ab8f0216e203ec005001a19ec058400d801a00145ef86730c62008c6fb4005800a0dac0874005800600148008708800b119c00180050c6215d467685b8800b17c47b784a30a4611a402485750c62196c2de80af19ea01f478e8783000901f602084a314f20cba006c0190aea14c4006404980463564024824f043501260fd80231ab2114400185750c62030470480ab0b79008e2ba8631114e122424281030b72000c8008e6704a9000e31887070376008c31880f30006150c0c7805f01c62f7c86f81028007008c2a18003115e03cc31880230aea14bc5b98543000637ac00c83cb1b1613e40248821032e1c542ed818513be11342b6863e809306144ee881f130e01b41118b290d6d000e31880230aea01f484085b901e6150c07184890906114c5b984a518f20c4c23b84c71726362c05987590032000c2a68b4a8007362c17281670aea12940d780770aaa0aa4001823b0b3d) (q (ReplayFast.packedGroup 6 0x1944874422b86660c32108c32f094606f2100c201003107e61d382ff0ea9076e1438e6a82c305841444197936e14220b8c3510e9905860ed825481d707e4794400f801e03aa0a0c93903620cba09cc62b1c1903360c386b28107129472d8ba31eb901de28382f280d723a44b1801d15d2020c500824f190a065a00ed07500d600740038adc803b01ac56c85db010628040dd81b900ee2b9c087801d019a3edc57280170ac217e4389904701622172066c083140214c40358ad9004a129472d8a851bde4274158866f0812292400985fb0ada2174389825f028101de474851d0ace0ee2035c8e920ea01ac5738077137208a478a87130e3a1a443548fc11d961bb203bc07712c501ae474800315ba145c83a85f50106280409c89b900d617e4542871302c21bac5248569019904e6001822b15b903360418a011d8e3e3c56f855f15c9020e09c8add11d203345748521010617f438986eb006a29ec5244139819a2ba44b185e711d2148404185fd0e321a3418b8019137201c407380a115be02ac57340cd819a17b40b2831700322b9c4dc813911d208a42158ad90106194c10841398106093c66c40cd845e23a2041c08315d2102c2068405150a2b644988ab281070d04542840707fa2b641238ab280d705c409c8ae9006a29242b482bd00d603346f88ab314022b7c1858ae520ea020a121c5351c0d08be56f8963038a06fe127830282e30eb413281bf075a05c41ae8dee82730eb409c8ae9045e00d4132422f848608bc524424395ce04e4574850f0ac60af412d82fa845f04e40dfc03515d104e625a81bf042204e47db41bf95ce23a42898563075a06fc5728db510ba05c412e8edd09021c1450090250afa093c6428ade837f06fc108cdb510b906fe25a81398272093c396414b8ace061c823814a832f019c56f407791d201dc5748211032e071456f40d584960c0a03bc0d51d9a01da06ac22b15ba06e400c88e9037e071456f8527168222645248ab301aa2b642018e8715ce18cc2ba90b10e561a143b187a281ab00642f3822b15ba23a40e28adf168206fc44c8ab3037206ec06a8003150a0994573839b07fe14745b08eee832f09341088302831f14dc29e84c70675041e5fc810718fd063626c80031301052e35085d080cb177c725406384be0812030c43d035900163af80610e26063c0a58f770f7a018c3b785e71a5617e428b85210f8a1ed43c4830b000600142a440638296018438990270edd0186348806300c2019412d818d03e9063e0a5806304da01c2031c779029608ac3da81970ebe000c0c7822f0296018c3d587b113f21e92117c14b00063ddc3de84a30a461ec469687891ffe28fc2c68ddc832f063c0a5876f0ebe409c3e2418f8ef2063c0cb814b04561ed20cbc7c5029606ec0dc80190bea018403286330aea3a2c0cb90b10a623d6c0fc80170ec62ec20fcc003094a009484e845a831f1c4c34885670ebe018403281f88297052c3bc875f045e088c12e806100ca07d434b867d1cfa1f2c0c7824f04861f141a580670f79090e03087650ed2000c6bb834b04861d9a0c7c2230f96093c0a5859d046208bc5988b33031e11043d5422f845e1d22121c7bd09f2126c1bc42338bba1ad20c7c25b00c201940c7422f9b6a1f2a0c7c5670b290636111875e82971f2c07cc5af009d033628a818c80d7179482e83ff1d25001e01a8051019a15ac2ed822f031e01ac52f800701f21c5435d89c904b600ac56f40f9a12e36a4563406b81f2001e066856b096a1f2400382b1029617f42fc83f91b6642f2003c4b50f920334074818f08ae15ac035800707f2139c7c983811e0a049c389825b04561b544dc8e151359063e11780cd0ad6294c57b80f915fa143c4798225031e281c2c98abd0bca2c02117c56b1be1033602880d7019a011c11940cd845608bc01a824304b626fc11589930a1e03344d042438a1e37bc2b58320846708ac6f7856b006a08cc6f888a5064108ce2b5825b1be212d44dd899b131e225c066422f845637bc2b5890f0a2e00d4190825b1a5226f4066899080e711642b982eb06f601cc161421b80a223f457889c510da061c1118da304ea0dfa10bc551219a1552109c6f906b622ba106c04100660cea102c49b0a020512101c8ab15a106960d88c131b01051e0a38e4282a70f6412b4147872239842968d66809f0934027413f898e393206dc4ab0716153427b40b784861bf4155404f8c5e183c02785350031013e09f862f0c1e006429980db009e37ec78380b711fa195c37886cb17aa054a05bc0b703a6013c0a383ab12d5051e317860f003214cc05b81d3009e051c31780b701b6013c6fd8f070cae1bc403386cb12ba19545ea895082a7237c479865511a5051e4b883ab11f9036e06d804f1bf618bc30784f9034a2f540a9849b028e43045548399097106960a984b51b6a1cb20a9c62f0c1e00642998b0e828f04fc57e40db809e18bc05b8f0712b6074c1d5890e809f08f402780b701ca2a7a027c62f016e3c1c563862f016e183c27c8dfb003214d4299804f01b504fe317860f003214d4783820081b700641cd8b19160a2bdc2b180db0de21b2c0b7882714bd036e25e8f8f057a2c5479e8a5e809f0fec22186550d921b0c36286ef0da61b8458c8b050ac612f47c784b9057a2c542e48a5f009e0a0c09f40c3834a) (ReplayFast.packedGroup 6 0x2b638c8645094a35940688683044a1d2a02fc1bb0372227c06380cc801b0dd406b80d109f2148428d8027121d002e005800d0bea337429e80d706ea06ec0dc8113098e0064005823101ce0034068859f015a017c4e5815d0cea04ea0aec1b903760d941ba413b83563052089c3650095039e006801901a208844d0840b0bee1c4c36280d1081643ac03540b58fd2207449d4069814228b2006c0d706ea06ec0dc80c700320344006800b045e02d42fc87130e321c4438e86910d8a1a3432286cd0d5201a43f98273019a078c0ef809b155225ec20580e704822c641088acf0c3e0c741b640cd8142243a034c5f5037606e406385f90e3a1aa43898691045e08ec2b884590b8201a412d8fc11d9607d2063c77b042242f205ac22f044227442b38b008017035c1ba80190bea034400480ab00061dec05a85f90e261c64388871b00d61b1436a868d0dee1a6c37280cd113e248c4d0880f139226fc02c8f11018e071409d82bb0566078418e84d70b9e128400540cd81a202d400c87f30ef617e438d86e503fa03343f1831f11e5003606b801901a207740ae8265001a148c00185ad006e1c4c38e86ab0d52044c2b6823282bb077406b801901a20574006852300061fcc796877b0baa17e438986ab022607f432788350467294c40e88c083fb00643f980cd11a5044e4c989a1101e0ad4089415d83ba035c0dc81bb003217d4068853d045e084485e85f90e3219140ae889f0e9627420aec5f90e261b145808aa914d2096c0ae41dd81ae06ec1ba8571094a00640688e5b004e3abc734823104ca08bc32685e1167215ec76f8aa913a225ec446840b1dc9035e2fa80d10396014428a800703ba035c29f80350d8207f41718233033a03743588c4d208608e43778c990e3209c42fc82fb0bce22d2119c59b01a108862f3892283bb03440e58515003201ac0fe89a108160774365871b1dce248a0fec1cb00a203a40e5800700a20064038803b8846369c39d816b07ba175c173803b0aaa07a41e841fb881a146c2b3822708fd072e00c89c5003201c42fa80c1037e25c42f385f90e261a440e5826104aa079400986ed161d072e2f385f90e3a1aa448f88fc837f00744b840c189f20302083c571215a041a0c4c59f01a1061629985710995060e28280d082db12942b88e4902da085c03f903f04a905fe1ec8a6e8047146c01180d082cb039486940eb8a6215d484e8b4105a2221c252818903062ff2057c63301d5007602889c5003a014405788fc803b0144038816509f205fc43681850f9212ac14b858513c62bc400e818707a62b0c0da8dc0830b01444368a5b089a2014038817f0bb60bbc0c2869903a218820c2c06d06fe07f411381e5052e2c3a0bfc051160905962f380510bf21c7435487190c8a1c4c36a807102ca20144368b0504e609dc130818704ae2bc4093817f1a422c3a0bfc56f203e3afc1a2801d039a2a6a0b2c051044623f206ac1c501a9052e0018deb09d1041e0da9034807f04cc4e582870d4e00fa068c10701a2052c316824f0856182c2f68a16817302e412b414b8032052a0a0c09f1b5e13b407084af0281052e4c4817f01a217b40b288af037e284451082290bba052c068818504b60a646f781ac837f052c0688185008a0a645108def13de07ec2ef825b0359052e503817f01a2061441081bf142201140e58a2103f6052c1278b30837f061c12f8447115e03442f68185037e3da43548232837f0594510417f942e041e26688af126a07140df80d181a2006480b40d194460dd4511810709fe041c511856f01a10236179808d14d9046628e80a0820f00644c48a23115e041c51080030012009c29180cc804f006402d8026820f22bc28e89350bce0282068ca1104de001a064cdd10b623bf427940b58816098a052c61308821af2024cb2702322caa013c027008a0124004800304b60332013c0270c4a000c45780a5081a101420588d520d62a42052c905115e01240388e5b056212940018045001236ec389871b0d8a1b9447987e317fe23046b28da4809301c472d84a50aea0a3c0e98003113e27244df89891246142c7bb8671038a10342198c750e3208ec5ec8c7f05ea1a34083811903be02d461982210191009e0018575205a01242528e5b051e0bb42d9857b014a1dec068889f139226fc4c489230a163ddc33881c5081a10cc63a871104760b145b78bd905e21a6c08385cf0942009c05a800a81a302943bd8003008a00242ba87f301a222bc47987e3081a061c68a8b9681a3011400487f3014a000c066c77b044603447bb80af0e3a1fdc066896a81a3285c57b8873081a321a057c0e71c1e3dda052c575009212942da902d008a00240018b1b014a06dc488897d14460714111850d18ca30cc77e8c5c814b01144e940498aea01242ba8629015e0b6c76a825480930d8c2d94045808a14bc02440458a5e18ac6e682850aea02946488045084e14bc3158dcd014a090c2ba82851aa240b425282890542176412780d102fd0a262978887049e3e6c08e40458a5e0112142c52f0aea18ac2de40a5814a3662141c1291a1909d60c185b8827b10a409e40d781ae15bc137cdeb00a109962b6826484db184c03542658ace29a2131c40d152109360038af0848f34e41518460800b0014193400b800a002a064c005019100060028000845f))) (q (q (ReplayFast.packedGroup 6 0x25c458280d50039005e00b800d000e072c01f855f095617d401280430be20c1c02a807117e2163c2c885bf08a62da4103819f1a75010e00b8007039600fc02e802508521b6a012c017001a001c0e5803f0abe05842558ecd004a28fc1004025802e058400b8007039600fc27c8043180e17e438c868d004a008a021c017000e072c01f8307082a13a41068206807f017400b800d007e0264021403f8e4a00fa038ce2709c2121a02ac30709560c2451f85a309c900fe01f8017000e072c6d48def00ba0034185810103a201543e481b280ab001c5e4403f80ba005c0068023000e00fc1268ac30806015201fc0070ab2011c01f405d802e003402e807100ea0ae412c40758e4a1db2038c017001a0174134815c80bb003402e801716d201c40b0845902b501c600b800d000e072c02e826b037e15cc03d828d0351017625580870122079c2a74055800e296c7438b0e8087001c01fc21b14b5005e00b800d0ae217d40058b410f5a3cec0218055007e18dc22d862880ab06e400681bb0ae2002c03f8e34808700342b8800b00fe2d04255821703ce06ec0dc8021002e003c083857100fe3cec2938b41037208c401f82831b161cf411d84290d3a010c722810c808710a42b88f3b0a4e0cc41168124802f00340058b410e5500360388bd500aa00340388075002e01747d285f90e261b1400581cf00860334016873301ae0ac402c806a81af00b45a08d8b0372149c00b8f3b0c46092c5e181c303de320a066c055001a01d402e8fa50016073c0218b41002e17e43898def00e2035c7d58167025e2a9202ec0d700ea00b4308800b019a017412f887a819b035c7698075005a184402a800d1bde005c0118b41039e010c3ca825f1d0e20d202ec0751bde005c0668ab100b9033602a800d094601d4005909d0a463eb40668fff215a2262066cdef002e010c3ca405d9da6344a006c00d00e201d46f78017004600b406b80370e261c54066861900ba042c1b8405d805a186400b80370e26176c08b8017006e1c54016805c819b37bc2ed80cd025f1b146f78dff0b961e4c79c411790f61e8457e410b8bb6428c43b405d8ef6176c02e80dfa14621ca06bc075005a01c406f8054801b01c403a8def00aa005c01185db152200dc38987190dee00b400680d701bf15d40c8829281af1e7c11f836f0d7a042c24f8732819b3b4c35e407580ea002c432807080eb01d4229805500e218d406b80cd098a18a206bc453022e1e72066c07500aa01c41a684c90f3a002c20a85bb067a2f7c1c8830f034101d603588cf00ea01547d68fb70006005c01185db1a26179c55887f70df6250203ac0550fe6002c0dd81b9009901762be820a80ab001c03a886d000e2c2c02a805d074201d43fc85db00d603346c58a5b170201b41a3800b06b22ef4208823b05960f12066c05502ca035a057c44100d50176005804300ba015403a8b81000e1fe400b81651fda235c6c5806b06b22c2c5788a5b08422f3202ec05500ea001c5ea880480ab01d4003805504be21b202ac055000e1fe400b81b300ea001c3634055800e23ea012c42908f61afc02a821f03c5008e0b58477004600b400b8a1312161f8c2b0825f0f32179c44540238016037c2fa8023004a243c03e80ae804b008c44585e701be05ac2ed8567004a0ed42fc87130e321c543558645019a059402e88d2819b159c460812f0b4215ec32683451b7207c42f4405d8daa15c43a68345069e01ac39b81cd208e049c3f18dbd02a5009644585e701be05ac23b82b105a2131c16a88c11bde234c204805d0bf6237c2e382d31a5d008e44585e701be05ac23b889f004a243c066850300460ed44828def11a60ac408384091132017446f4025913e037c252857102d617d42ed807d1d4a009484e8d8b0fc60ac446988c1030e02040368409009106ae23e83d6832303ac0054023804602820b5c00711fa05ac038800b0372129447985cd0006243c44f888b11a6179c06684f90a060ed45d18905056200fc0c887e30c8e237a0b5c00b01be06ec0dc88f3009b003c237824b009a080206fc00711f903760018200809b000c007873d009a1afc37182ff0392083c7ed8ba503b9029621c83c11bdd014622a8f94806b0294035400780a212d40038453033a035c01a842901ba1b6c3588d3b03563df403c403b9b52037c25a819d084605ac180873b007601bc11a41e1824e04cc12985c30399077620a833a835700e40de83e3091d00fe16384a50ae206e408e8053042e00fc16c405f88ae05941e18295003e12cc02f416180a206fa033c0671635057615c82548277096c3c88113817a34e486b404980922cb2073c24b02c1031e6638cc30862307a056c31906760342046cc410015017e0d88216809703d41f682a4804f012c128400d92961e843f5400b801a035c1ba84a50bea002c01384c700be02ac0dd81b908fa039428485f30bb1017e06b800d0016009c1ba80190bea034429e805f015a08842fc87190c8a1c4c34884c7110a227c3f9808c815b034406b801906ea003400580270bea14f402f84c7014207ec2f390bd081e25aa02fc1bb0372044c1188ab1121e17e438c868d045e131c54181e2804f003406b83750032009c02f80ad13a200641188223195102b606b801906ea0034005802700be06ec0dc80c70bf208c405682291951) (ReplayFast.packedGroup 6 0x602025c5750f060e841f9804b07dd00260728e990c4a01c478e85750f060d041768009051602c408f812107e205dc13f85bc8163039407a80fe8037006c0d24071884a03940588341082236cc0388bd500f901c61a084111b6602bc05380970936059403880e9081e01ac1588613072d03a62088db30682029c04b849b02ca01c41d08bd501d20ac412240e989761bcc354804d008602646d140d99f8e003202ac25f00a9018e057804d00c6008a059cb4b1d8902c62088ea105ae0e844ea8f1e811f00442b8804680c3189c023405d8e4a00440dd8047001615c401684c909820a740dc809501620d5c4f8813c808f1c9400b804300760104113806b003e009421e85df0c2606b201dc1950021007e22b80110376221421280e9059a06e400c84a8802301ac309803b0022017439280a70ad61774021825b0f22013200bc25b0085004600b801f012e00440de401f80761c948538637008e00b200bc03b20060b3a008c03b00c2009403586130e4a429c31b802d014e15ac2ee80110036007c6d081e90eba06a4093834503c2036436b825b0dce13d400b40618e4a00ec801808f005900ee392803b001600fc035843f0c26013405385dd0166010a01dcdeb00820d34021822704b601ac30980a70bba00ec030802481b310f45a9400b8c4615cc005408f9f2e0b2406c8639011e368208ac5670081044e080804c8207025c081804c821b060c081890e821700bc22f8036820f011402640818bbe0202068c32301a1040e28680d08203146406840e785ee034206fc40101a1035e28f80d081ab144406840cf8c662c92018c531006103362528184818b141c17c40bd8c66006450480e71d9a0c141ec40af815e008a05bc019013102d605b80d080cf162c6c74007800e019a059c007027502a60038112814f001c58840a5800e0632050c0070405026600381b6812f001c58d408d800e1692041c00705d101fe003819a80fb001c0c9407b800e033a03cc007070901d600380bc80e7001c8624071800e435a037c007214101a60038fd880bf001c7d7405d800e294202cc007139d015600387e080a7001c419404d800e2442021c00713a501060038b22807f001c5354037800e2b42017c00715fd00ae003897c804b001c5554023800e21f2010c007117d007600388dc802f001c44e4013800e2342007c007108900360038b208017001c0378fbf1621001e007800d0016004c00384530c8606ec0dc801702e2014c25440178026002c00780070372114c00b90630dc5005e0078013001a17d403e8007011a190c2528571002e176c1da80370e261c5436a801d0112426c1a28021024e01ac38581cd0bc2138c4d0806904b600aa010c00d0026003c00e8007010a190c75d401d801a004c2b8800b0bea003c03e800708a606ec03c8e47023a040c314801d09ce05642458a04803b00342fa800f002601f4005800708a606ec03c8e47023a05b40f38571002e1294098809706a60b740c54007801a002c00985f5001e01f42b8800721320b440fb8dbd02fe18da003c5f5001e0034009807d00d6001c2b8800b07f2017c00e8409002e008c57b8afd044a009451a401d8bea003c006801300fa005c03580070ae2002c1fc805f11da00dc38c864500462aa409a8a30800f005c2fa800f001a004c03e80a90e261b1401180071e22023454f8aa9044a00944a84007818a00fc062823d002606ec00b85f5001e003403e80a90e261b1400e8571001612940d783170a82008c003802100b20d14158802f0e9a193484d8b4f06fa01e4053835f176a2ea45e781d702361dd201fc041007e08f412b827b131500fe01f800e8083003c020803f826617d4007800d002601f40058023011a04740b8803e8083003400985f5001e01f4011815708b2115c01fca311d0e2aa2010c0c50bea003c006801300fa005c02c82b1076a00dc38986d5039a049c01086372132262c0aa803900f2021475d401d801a002c00985f5001e01f42528571002e3f6c6a283a519e2426c5d28eb5068a2b8c1fb8f5d00d6020c0c783b507f200dc38986c50daa007478889e703990076006800b0026003c2fa807d04623f6c252857119e23ad4571801721363d741da8023043e00dc38c868d03be2f5408a4013801e004c00e87250461007600e80218e4a003a00ec0070026005c2fa84fb0a6e07fc6544013801e003400e80210ade41fc009825516d20a1c4e5821d042a0ce41c784b3008201ca010c00d0ade003c6cd8ec320fe2e040098e25042e09642eb85d3029a054475880b30eb2070200ec00f001a0074761801304aa096413c814f0479007600780130e11003e00e80170ef6002c0068023001e00844bb87f71246142c7bb822301421c4c38e897b0d221aa400180eb06fe02d2010c00f003a005c3bd800d00460084001822f004a272408c8b18804b142c0e28e111eed008600e800f0fe6005c00681d3037206ec252877b0016008c05281ab0042142c0e28f770e321a340ef822f1d4a03ac2988f43165e2eac0f98d1280431fcc00b8023139221cc57b86890959003e006801d037615c40058021001e26aa010c01d037206ec005804d003a06e40dd800d0016005c01185db014a003c1258021021e0c0c0b8826500d600dc30987130e2a00940e287f7208e25aa012c0df1631007600b8023000e)) (q (ReplayFast.packedGroup 6 0x197c007401d8006189430582670586116a00dc0031b5e006414f8eaa8023000c6d7801900220a7c0018341049e068c69c82e30c5a19246d780ef020a04245c08147031100460018daf049e00646da800916d2003607082068017002c2f78337028203dc29c8ebb1a623902005c23d01fa03ec75b80b88013021c3bb865f0245001e1df813e80070034005800700121094008801b0006010c01b804d004600bc11180df0ca5006e003800d019601e4005823100e6004403e80af000e00342128041009a035c30e4011803e001a006c0110042001c00481650022003400580a700fa15ac01b801b01be00ba00dc00700120284006806b0216184c00880af003a029c2ee86bd006e1b3c1ea400d8022002c03e80af000e059405380e5195607b41588029001a006c2118455004900a600380e510fe0594008800902f203041868d39003a002c039853f014500962bb86311c2e030c1c680ec803b004400e8021804600fc0058043014e177413688150446013200ec021003a002c0038165014e010c02080d50d49007600e800d04da029c24e800b00fa001c0b280af009a04040a2401d801601f40038165015e029c00480250052025c07384f5003900a6053856b0bba001c004901f1a720d14035810b01160e7c01b40258dce09b4005807d015e029c2ee8be2804300841308577000e09541038db700a10086020802100ea002c03e80af014e010c6908e8d0e090086053800702ca044a00dc2811add003e05a84c70159002e5ea8007809a001c0078507012e002c00c8513014e2d0401f805d1b16008c036824b177d003e007801b004a013401880070b3a002c01b8201073600bc17983fb17c1006e02680250bbe001c112800b0032008400d81cf1682149c01f824b0e4a037459e8023005e097c071401b8056013400d800a804300ac0268007014e008406280968043029c018800b00320174011825f01b2002c00c805d0046097c053857b009a001c11284ab00523b3c010803f0b920d9a014c2b900150086053857b006200a4767808d1ae1001e0268041004200cc015800b0c661bd400c8007060a3622019c033000e00aa019c00b0c661bd400c83050dfd00b6218806a8043092c005c02d008200940058023008609742ef800b015e00b4039826d0359002e023800b011e00844d18010806300cc012402d806234e401a8069008600c401685771bde00a4012804d0bbe1af43508da3008e026201acdef008600c40168029004a01342ef8223006a0a5c03581e50c2634f201ac04d008600c40168577012e00d40538e5d0076026201ac0250bbe00a484f8039004600d43504039a13e015c02680b71b4500ce21e806a805b01f422c802c806300c403e804d005200fc0218025004601b40078d8b006e00cc001802f01320fec6d186a100923b72019c03f00da010c11180250052029c046870f20421a642e4806480630184016c03b0022188c79440298ada00fc014856b014d00a600780290ac20032014c0290082000c02b842f0d02015c00c82190156041c04b8251005a31cc0e2802a805b015c03f40298b3a0452010c08f0059005e5fd8ac6802733740688b7e801f003c047802d013a003c047802d008e189c00680110aea15e431180290bbe005c3088009083206740208025007e1244224872308ba01ac369817c801f004c007804d0056006e1258006801f003c02080af001e004c03e80730462006c01485df01060454010402980120092010c097009a02bc03e870d0c8a1a5428380630086026c053401b812e01a402f806f01e22cec3868645008201dc02640138ee6003c0578009014e220403a8021001a01a400d807d0e1a004c37785530099006e010809f0be2006c2ec84af09da37fa00dc3a900350086007807500122204255819900d6184c05981e52092092c03980af00fa34f2009c90f0f220162007c0290ade003c2f8809f0ee6407c2c2830b09560a5c2ec805b0032066482481e903ce06d406d83651d2e05a4276803904560f94064874f04e9003e0148013001e00640258ec2801f00a4009806b0c261294007856f001200840758ea5056200940118081007d008604b804d0206010c04c802b0446071c6d14013814e025c035861300c5003e04b80290ade02bc00480031a7202a40a580a7110201ac24d8613001e2d8403e8b81206204ac0b9803309f2076420a8342801f184c057800f0e1a1ca437786cb004208140094021893612e41ce850102de0082007c49b00aa1404007839d01e6097c029400f84be003a014c0090062000c69c80a5005202c403880968053029c057801900f601f4014403180621dcc83f801b9afe006c0f581368063019c004809700e202f40188d7f021e02fc05d829d0eee433a05ec00d009a158403e8069016e009401180431dba0b7a038c06900c6029a033c069003218cc03880a700ce018c04b4067803218cc03880671b1602f2033c0190a5618cc2bb866900ce033c80087a2816317c4004824680e300240018f2901d6116a025c0090006015c22d4029801a01a40144009801201c465080e5032d0026058804b068201c4004801900e608c465440b181ca1424261800900e20d041d0810d1eb2025a004c0090097131c1d1400981ca142420982e101ca3c740388e990c4a130c17680090be2253c025847102ee) (ReplayFast.packedGroup 5 0x3049e000c003813900060014003800100320d04009842d190a04a44e5828704d636c411b859902f608f45a58d8101a613b40fc8ac7002e0034004800a801b000c82486e30199002600781a7047e0fec64789c904522c62000c007000600640008d9f001236c400240098006000420d8d9f0bde00640fc8005025209ac11e8d5f02f6360401e8742800b003465b40018006133400c800d0002006c0278e33000a1664143839507260522002c0030036013c0008019099a0754632800d001e0054124800903b60e442398d5d197e32e465a8de102be30e410484cf070632c40028cbd066a2de2004c003099a000400d80150492013c00c800d00123adc0948c1d196a00b465d40098002006c00a8019099a0754632800d002e133c0048cb918020f3c65d4009800600640ea8c6504120924027800f050e09ac6f0815f02f605d403580c7001233846738cd718860cd41c18005025900260048010802f302467483cf19c90056001804f003213340ea8c65001a003c78d812903b6005a000c003099a00042168003003200340278e330b320a1c65b40018006006400680010036013c0948cb68003000c000842d00060034007804f03b632da000c4cd001e0054124801b157a000466d847919b10006001804f003200340008cbf003a311a000c0031c66013c00c84cd03aa319400684cf003e0cd41c48cb70006013c00c89cb04d608dc0af8175191a2fb40008b62803f00640068cbd188a00760ba826a803710b400140158006006426681d518ca00340078bdb157a3c6c216800318ca013c00a847904d605d461e84d3188d005e632801517b60f3c0b140098012071400b401980060244009823d1d7636d4843401381f2000a008cad712d500360018007085a000c11e803d04c209540d882570176001c00686e30a661d1c7f3860e801b08f4130800d04a9003e00380031aee36d46d780d30a6600f410380b28017377c482400991be117c47940078006002c00c824f047a034c003865f010a050a003c003049e0024003800f00263342007c003049e001c00780130006093c0048b7a801f000c127800901a2332a005cdb500050026001824f0006001c1aa8003047a00f40038019043200242f683130dfa022432f832d042500261538311212a3f0c04989e509dd001e001801900121814300823d007a107c0698007212a18ec04a81b116d1001e00180090c0a08f40888601000e0622004c003003200241278db50015002600180190682093c6d78db501c2034c0088045062a06e408e84c7098a12fc13e801b00120a74013801d0c5217fc156909b0112))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26146 : (runProg 6 (evenMask 217) (s26146,get4 s26146 0) p26146).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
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
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h22 h28 h40 h63 h64 h69 h76 h82 h84 h86 h90 h91 h93 h94 h104 h109 h127
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s26146 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4983 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1135 7),(R (R (R Z5686 u63 63) u109 109) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2247,(R Z7248 u28 28),Z2247,Z2247⟩,Z3105⟩,⟨⟨(R u7 Z317 7),(R (R Z5092 u84 84) u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1650,(R Z5765 u109 109),Z1650,Z1650⟩,⟨(R (R Z2480 u40 40) u64 64),(R (R (R Z7647 u28 28) u40 40) u104 104),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3470⟩,⟨⟨(R u76 Z576 76),(R Z5184 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1794,Z5854,Z1794,Z1794⟩,⟨Z2670,(R (R Z7823 u40 40) u104 104),Z2670,Z2670⟩,Z3823⟩,⟨⟨(R u71 Z749 71),Z5589,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1992 7),(R Z6844 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z2849 u63 63),Z4486⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z5001 u63 63) u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u22 Z1183 22),(R (R Z5706 u63 63) u127 127),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2279,(R Z7355 u28 28),Z2279,Z2279⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R u7 Z339 7),(R Z5127 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u65 Z1694 65),Z5783,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2522 57),Z7717,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3615⟩,⟨⟨(R u76 Z596 76),(R Z5441 u91 91),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1827,(R (R Z5871 u63 63) u127 127),Z1827,Z1827⟩,Z2686,Z3868⟩,⟨⟨Z800,(R (R Z5616 u63 63) u127 127),Z800,Z800⟩,⟨(R u121 Z2112 121),Z6939,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R Z2899 u40 40) u64 64),Z4614⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z5017,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1358,(R Z5726 u109 109),Z1358,Z1358⟩,⟨(R u62 Z2358 62),(R Z7449 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3324⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1736,Z5804,Z1736,Z1736⟩,⟨(R u82 Z2593 82),(R Z7741 u28 28),(R u82 Z2593 82),(R u82 Z2593 82)⟩,Z3677⟩,⟨⟨Z657,(R (R (R Z5463 u63 63) u91 91) u127 127),Z657,Z657⟩,⟨(R Z1869 u104 104),(R (R Z6609 u40 40) u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2719,Z4094⟩,⟨⟨Z919,Z5638,Z919,Z919⟩,⟨(R Z2183 u122 122),(R Z6998 u28 28),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u57 Z2936 57),Z4722⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5037,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1553,Z5747,Z1553,Z1553⟩,⟨Z2405,(R Z7589 u28 28),Z2405,Z2405⟩,Z3388⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R (R Z5165 u84 84) u109 109),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1758,(R Z5832 u109 109),Z1758,Z1758⟩,⟨Z2646,(R Z7763 u28 28),Z2646,Z2646⟩,Z3759⟩,⟨⟨(R u7 Z707 7),(R (R Z5482 u91 91) u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1943,(R (R Z6774 u40 40) u104 104),Z1943,Z1943⟩,(R u62 (R u22 Z2781 22) 62),(R Z4330 u91 91)⟩,⟨⟨(R (R Z994 u18 18) u28 28),Z5663,(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨Z2226,(R (R Z7147 u40 40) u104 104),Z2226,Z2226⟩,Z3018,(R Z4919 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4987,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1148 7),Z5693,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2254,(R Z7256 u28 28),Z2254,Z2254⟩,(R Z3119 u122 122)⟩,⟨⟨(R u71 Z322 71),(R (R Z5099 u84 84) u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1654 u94 94),Z5769,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2493,(R (R Z7680 u40 40) u104 104),Z2493,Z2493⟩,Z3505⟩,⟨⟨(R u76 Z583 76),(R Z5188 u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1802,Z5858,Z1802,Z1802⟩,⟨Z2674,(R (R Z7834 u40 40) u104 104),Z2674,Z2674⟩,Z3829⟩,⟨⟨(R Z779 u12 12),(R (R Z5597 u63 63) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u7 Z1997 7),(R (R Z6851 u40 40) u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2855,(R (R Z4511 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5005,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1200,Z5711,Z1200,Z1200⟩,⟨(R u76 Z2286 76),(R (R Z7378 u40 40) u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z362 71),(R Z5134 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u65 Z1701 65),(R (R Z5787 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2542 121),(R (R Z7725 u40 40) u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3619⟩,⟨⟨(R Z620 u29 29),(R Z5445 u91 91),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1834,Z6057,Z1834,Z1834⟩,Z2697,Z3876⟩,⟨⟨Z804,Z5622,Z804,Z804⟩,⟨(R u121 Z2125 121),(R (R Z6966 u40 40) u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z2909,(R (R (R Z4646 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5021 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1365 u28 28),(R (R (R Z5731 u63 63) u109 109) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2365 62),Z7461,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3351⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z5151 u84 84),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1743,Z5811,Z1743,Z1743⟩,⟨(R u82 Z2605 82),(R Z7747 u28 28),(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3712⟩,⟨⟨Z679,(R Z5468 u91 91),Z679,Z679⟩,⟨Z1885,(R (R Z6726 u40 40) u104 104),Z1885,Z1885⟩,Z2744,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨Z930,(R (R Z5646 u63 63) u127 127),Z930,Z930⟩,⟨(R Z2188 u122 122),(R (R Z7011 u40 40) u104 104),(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u57 Z2942 57),(R (R Z4730 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,Z5043,Z247,Z247⟩,⟨(R u93 Z1582 93),(R (R Z5751 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2434,(R Z7594 u28 28),Z2434,Z2434⟩,Z3422⟩,⟨⟨(R u90 Z485 90),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1762,(R (R (R Z5837 u63 63) u109 109) u127 127),Z1762,Z1762⟩,⟨Z2657,(R Z7767 u28 28),Z2657,Z2657⟩,Z3775⟩,⟨⟨(R u7 Z716 7),(R Z5492 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1950 u40 40),Z6807,(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u62 Z2789 62),(R Z4359 u91 91)⟩,⟨⟨(R u93 Z1067 93),Z5668,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2233,(R (R Z7165 u40 40) u104 104),Z2233,Z2233⟩,(R u57 Z3033 57),(R Z4955 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4991,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1165 71),(R (R Z5697 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2270,(R (R Z7283 u40 40) u104 104),Z2270,Z2270⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u71 Z330 71),(R Z5118 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1659,(R (R Z5773 u63 63) u127 127),Z1659,Z1659⟩,⟨Z2503,(R Z7695 u28 28),Z2503,Z2503⟩,Z3528⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1815,(R (R Z5862 u63 63) u127 127),Z1815,Z1815⟩,⟨Z2678,(R (R Z7844 u40 40) u104 104),Z2678,Z2678⟩,Z3858⟩,⟨⟨Z788,Z5605,Z788,Z788⟩,⟨(R u71 Z2021 71),(R (R Z6874 u40 40) u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2864,(R (R Z4550 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5009,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1230 u84 84) u86 86),(R (R Z5716 u63 63) u127 127),(R (R Z1230 u84 84) u86 86),(R (R Z1230 u84 84) u86 86)⟩,⟨Z2310,Z7420,Z2310,Z2310⟩,(R u126 Z3304 126)⟩,⟨⟨(R u71 Z368 71),(R Z5138 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1712,(R Z5794 u109 109),Z1712,Z1712⟩,⟨(R u121 Z2550 121),(R Z7733 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3642⟩,⟨⟨(R u93 Z628 93),(R Z5451 u91 91),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1848,(R Z6493 u28 28),Z1848,Z1848⟩,Z2704,Z3881⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z5626 u109 109),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z2151,Z6980,Z2151,Z2151⟩,Z2922,(R (R Z4671 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5026,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u76 Z1439 76),Z5736,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2388 126),(R (R Z7479 u40 40) u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3357⟩,⟨⟨(R u76 Z467 76),(R Z5155 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1750,(R (R Z5816 u63 63) u127 127),Z1750,Z1750⟩,⟨Z2623,(R Z7752 u28 28),Z2623,Z2623⟩,Z3719⟩,⟨⟨Z687,(R (R (R Z5472 u63 63) u91 91) u127 127),Z687,Z687⟩,⟨Z1903,Z6741,Z1903,Z1903⟩,(R Z2767 u125 125),(R Z4154 u84 84)⟩,⟨⟨(R Z966 u84 84),(R (R Z5651 u63 63) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2198,(R (R Z7029 u40 40) u104 104),Z2198,Z2198⟩,(R u57 Z2948 57),(R Z4910 u84 84)⟩⟩,⟨⟨⟨Z288,Z5048,Z288,Z288⟩,⟨Z1620,Z5757,Z1620,Z1620⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z7613 u40 40) u104 104),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3428⟩,⟨⟨(R Z518 u12 12),(R Z5175 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1768,(R (R Z5842 u63 63) u127 127),Z1768,Z1768⟩,⟨Z2662,(R (R Z7787 u40 40) u104 104),Z2662,Z2662⟩,Z3782⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5498 u63 63) u91 91) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1969,(R (R Z6824 u40 40) u104 104),Z1969,Z1969⟩,(R u126 Z2803 126),Z4422⟩,⟨⟨(R u22 Z1090 22),Z5673,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2237,(R (R Z7197 u40 40) u104 104),Z2237,Z2237⟩,(R u121 Z3058 121),(R Z4959 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4995,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1172 71),Z5702,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u76 Z2275 76),(R (R Z7302 u40 40) u104 104),(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u62 Z3183 62)⟩,⟨⟨Z334,(R Z5123 u84 84),Z334,Z334⟩,⟨(R u1 Z1674 1),Z5777,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2507,Z7710,Z2507,Z2507⟩,Z3534⟩,⟨⟨(R u76 Z591 76),(R Z5437 u91 91),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1820,(R (R Z5867 u63 63) u127 127),Z1820,Z1820⟩,Z2682,Z3862⟩,⟨⟨(R u76 Z795 76),Z5611,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z2083,(R (R Z6896 u40 40) u104 104),Z2083,Z2083⟩,(R Z2876 u127 127),Z4578⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z5013 u109 109),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z1234 u84 84) u86 86),Z5721,(R (R Z1234 u84 84) u86 86),(R (R Z1234 u84 84) u86 86)⟩,⟨Z2348,(R Z7444 u28 28),Z2348,Z2348⟩,Z3317⟩,⟨⟨(R u65 Z415 65),(R Z5143 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1726,Z5799,Z1726,Z1726⟩,⟨(R Z2582 u18 18),(R Z7737 u28 28),(R Z2582 u18 18),(R Z2582 u18 18)⟩,Z3651⟩,⟨⟨Z652,(R (R Z5456 u91 91) u109 109),Z652,Z652⟩,⟨(R Z1865 u104 104),Z6527,(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R Z2715 u84 84),Z3963⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z2162,(R Z6993 u28 28),Z2162,Z2162⟩,(R Z2928 u104 104),Z4702⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5032 u109 109),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z5741,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R u126 Z2394 126),(R (R Z7583 u40 40) u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3382⟩,⟨⟨Z473,(R Z5161 u84 84),Z473,Z473⟩,⟨Z1754,(R (R (R Z5822 u63 63) u109 109) u127 127),Z1754,Z1754⟩,⟨Z2640,(R (R (R Z7759 u28 28) u40 40) u104 104),Z2640,Z2640⟩,Z3738⟩,⟨⟨(R Z702 u94 94),(R Z5477 u91 91),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1922 u69 69) u109 109),(R Z6754 u28 28),(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,Z2772,(R Z4178 u84 84)⟩,⟨⟨Z977,Z5659,Z977,Z977⟩,⟨Z2216,Z7105,Z2216,Z2216⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z4914 u84 84)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u86 86),Z5054,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨Z1637,(R Z5761 u109 109),Z1637,Z1637⟩,⟨Z2461,(R (R Z7624 u40 40) u104 104),Z2461,Z2461⟩,Z3446⟩,⟨⟨(R Z545 u91 91),(R Z5180 u84 84),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1788,Z5848,Z1788,Z1788⟩,⟨Z2666,(R (R Z7809 u40 40) u104 104),Z2666,Z2666⟩,Z3801⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5505 u63 63) u91 91) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1974 u104 104),(R Z6839 u28 28),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u126 Z2815 126),(R (R Z4467 u63 63) u127 127)⟩,⟨⟨(R u22 (R Z1099 u18 18) 22),Z5678,(R u22 (R Z1099 u18 18) 22),(R u22 (R Z1099 u18 18) 22)⟩,⟨Z2242,Z7225,Z2242,Z2242⟩,(R (R Z3093 u28 28) u64 64),Z4979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4984,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1137 7),Z5689,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2248,(R Z7249 u28 28),Z2248,Z2248⟩,Z3107⟩,⟨⟨(R u71 Z319 71),(R (R Z5093 u84 84) u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1651,(R Z5766 u109 109),Z1651,Z1651⟩,⟨Z2481,(R Z7650 u28 28),Z2481,Z2481⟩,Z3471⟩,⟨⟨(R u76 Z578 76),(R Z5185 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1796,Z5855,Z1796,Z1796⟩,⟨Z2671,(R (R Z7824 u40 40) u104 104),Z2671,Z2671⟩,Z3824⟩,⟨⟨(R u71 Z751 71),(R Z5590 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1993 7),(R Z6845 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z2850 u63 63),Z4498⟩⟩,⟨⟨⟨Z35,Z5002,Z35,Z35⟩,⟨(R u22 Z1193 22),(R (R Z5707 u63 63) u127 127),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R u76 Z2281 76),(R (R (R Z7357 u28 28) u40 40) u104 104),(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z340 7),(R Z5128 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1695 65),Z5784,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),(R (R Z7718 u40 40) u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3616⟩,⟨⟨(R u76 Z597 76),(R (R (R Z5442 u63 63) u91 91) u127 127),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1828,(R (R Z5872 u63 63) u127 127),Z1828,Z1828⟩,Z2693,Z3873⟩,⟨⟨(R u76 Z801 76),Z5618,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u121 Z2117 121),(R (R Z6941 u40 40) u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z2900 u64 64),(R (R Z4618 u63 63) u127 127)⟩⟩,⟨⟨⟨Z88,Z5018,Z88,Z88⟩,⟨Z1361,(R Z5728 u109 109),Z1361,Z1361⟩,⟨(R u62 Z2360 62),(R Z7450 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3333⟩,⟨⟨(R Z436 u89 89),(R Z5148 u84 84),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1739,(R (R Z5806 u63 63) u127 127),Z1739,Z1739⟩,⟨(R u82 Z2596 82),(R Z7742 u28 28),(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3707⟩,⟨⟨Z663,(R (R Z5465 u91 91) u109 109),Z663,Z663⟩,⟨(R Z1870 u104 104),(R (R Z6611 u40 40) u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2735,Z4098⟩,⟨⟨Z922,Z5640,Z922,Z922⟩,⟨(R Z2185 u122 122),(R Z6999 u28 28),(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u57 Z2938 57),(R (R Z4726 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5038,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1558,Z5748,Z1558,Z1558⟩,⟨Z2406,(R Z7590 u28 28),Z2406,Z2406⟩,Z3412⟩,⟨⟨(R u76 Z481 76),(R (R Z5166 u84 84) u109 109),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1759,(R Z5833 u109 109),Z1759,Z1759⟩,⟨Z2647,(R Z7764 u28 28),Z2647,Z2647⟩,Z3760⟩,⟨⟨(R u7 Z710 7),(R (R (R (R Z5487 u63 63) u91 91) u109 109) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1945 u40 40),(R Z6783 u28 28),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u62 Z2783 62),(R Z4334 u91 91)⟩,⟨⟨(R (R Z996 u18 18) u28 28),(R Z5664 u109 109),(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨Z2228,(R (R Z7153 u40 40) u104 104),Z2228,Z2228⟩,(R u57 Z3020 57),(R (R (R Z4920 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4988,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1158 71),Z5694,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2256,(R (R Z7267 u40 40) u104 104),Z2256,Z2256⟩,(R Z3120 u122 122)⟩,⟨⟨(R u71 Z327 71),(R (R (R (R Z5101 u63 63) u84 84) u91 91) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1655 u94 94),Z5770,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2499,(R Z7688 u28 28),Z2499,Z2499⟩,Z3510⟩,⟨⟨(R u76 Z584 76),(R (R (R Z5189 u63 63) u84 84) u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1808,(R (R Z5859 u63 63) u127 127),Z1808,Z1808⟩,⟨Z2675,(R (R Z7835 u40 40) u104 104),Z2675,Z2675⟩,Z3830⟩,⟨⟨(R Z780 u12 12),(R Z5600 u109 109),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u71 Z2016 71),(R (R Z6858 u40 40) u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2857,Z4514⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5006,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1217,Z5713,Z1217,Z1217⟩,⟨(R u76 Z2287 76),(R Z7413 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u71 Z363 71),(R Z5135 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1703 65),(R (R Z5788 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2544 121),Z7728,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3620⟩,⟨⟨Z621,(R (R Z5446 u91 91) u109 109),Z621,Z621⟩,⟨Z1838,(R Z6063 u28 28),Z1838,Z1838⟩,Z2698,Z3877⟩,⟨⟨Z808,Z5623,Z808,Z808⟩,⟨(R Z2131 u109 109),Z6969,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z2911,(R (R (R Z4647 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5022,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5732,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u62 Z2367 62),(R (R Z7463 u40 40) u104 104),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3352⟩,⟨⟨(R Z462 u12 12),(R Z5152 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1744,Z5812,Z1744,Z1744⟩,⟨(R Z2607 u122 122),(R (R (R Z7749 u28 28) u40 40) u104 104),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3713⟩,⟨⟨Z680,(R Z5469 u91 91),Z680,Z680⟩,⟨Z1894,Z6729,Z1894,Z1894⟩,Z2758,(R Z4142 u84 84)⟩,⟨⟨Z938,Z5648,Z938,Z938⟩,⟨Z2189,(R (R Z7017 u40 40) u104 104),Z2189,Z2189⟩,(R u57 Z2943 57),(R (R Z4731 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u22 Z263 22),Z5044,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5752 u63 63) u127 127),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z7595 u28 28),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3424⟩,⟨⟨Z493,(R Z5172 u84 84),Z493,Z493⟩,⟨Z1763,Z5838,Z1763,Z1763⟩,⟨Z2659,(R Z7768 u28 28),Z2659,Z2659⟩,Z3776⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5493 u63 63) u91 91) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1957,(R Z6808 u28 28),Z1957,Z1957⟩,(R u62 (R u22 Z2790 22) 62),(R Z4362 u91 91)⟩,⟨⟨(R (R Z1072 u69 69) u86 86),Z5669,(R (R Z1072 u69 69) u86 86),(R (R Z1072 u69 69) u86 86)⟩,⟨Z2234,Z7189,Z2234,Z2234⟩,(R u57 Z3034 57),(R Z4956 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4992,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1167 71),Z5699,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u76 Z2272 76),(R (R Z7284 u40 40) u104 104),(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 Z331 71),(R (R Z5119 u84 84) u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u1 Z1663 1),Z5774,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2504 u104 104),(R Z7696 u28 28),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3530⟩,⟨⟨(R u76 Z588 76),(R Z5432 u91 91),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1816,Z5863,Z1816,Z1816⟩,⟨Z2679,(R (R Z7845 u40 40) u104 104),Z2679,Z2679⟩,Z3859⟩,⟨⟨(R u76 Z790 76),(R (R Z5607 u63 63) u127 127),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u71 Z2022 71),(R (R Z6875 u40 40) u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z2872 u127 127),Z4554⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z5010,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z5717 u109 109),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2316,Z7421,Z2316,Z2316⟩,(R u126 Z3305 126)⟩,⟨⟨(R Z386 u104 104),(R Z5139 u84 84),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1714,(R (R (R Z5795 u63 63) u109 109) u127 127),Z1714,Z1714⟩,⟨(R u121 Z2551 121),(R Z7734 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3644⟩,⟨⟨(R u93 Z631 93),(R Z5452 u91 91),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1852,(R Z6495 u28 28),Z1852,Z1852⟩,Z2706,(R Z3903 u84 84)⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z5627 u109 109),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z2157,Z6984,Z2157,Z2157⟩,(R Z2925 u104 104),Z4674⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5028 u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1487 93),(R (R Z5737 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 Z2390 126),(R (R Z7481 u40 40) u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3372⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1751,(R Z5817 u109 109),Z1751,Z1751⟩,⟨Z2632,(R Z7753 u28 28),Z2632,Z2632⟩,Z3733⟩,⟨⟨Z689,(R (R Z5473 u91 91) u109 109),Z689,Z689⟩,⟨Z1909,(R (R Z6743 u40 40) u104 104),Z1909,Z1909⟩,(R Z2769 u125 125),(R Z4162 u84 84)⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R Z5652 u63 63) u127 127),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2207,(R (R Z7063 u40 40) u104 104),Z2207,Z2207⟩,(R u121 Z2955 121),(R Z4911 u84 84)⟩⟩,⟨⟨⟨Z291,(R (R Z5050 u63 63) u127 127),Z291,Z291⟩,⟨(R (R Z1628 u28 28) u64 64),Z5758,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2452 u127 127),Z7614,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3430⟩,⟨⟨Z519,(R (R (R Z5177 u63 63) u84 84) u127 127),Z519,Z519⟩,⟨Z1770,Z5843,Z1770,Z1770⟩,⟨Z2663,(R (R Z7798 u40 40) u104 104),Z2663,Z2663⟩,Z3783⟩,⟨⟨(R u71 Z736 71),(R Z5499 u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1971 u104 104),(R Z6829 u28 28),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u126 Z2806 126),Z4430⟩,⟨⟨(R u22 Z1092 22),Z5674,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2238,Z7199,Z2238,Z2238⟩,(R (R Z3069 u91 91) u127 127),(R Z4960 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4998,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1174 71),Z5703,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2276,Z7304,Z2276,Z2276⟩,(R u62 Z3191 62)⟩,⟨⟨(R u7 Z335 7),(R Z5124 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u1 Z1675 1),(R (R Z5778 u63 63) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2509 57),Z7711,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3572⟩,⟨⟨(R u76 Z592 76),(R Z5438 u91 91),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1821,(R (R Z5868 u63 63) u127 127),Z1821,Z1821⟩,Z2683,Z3863⟩,⟨⟨(R u76 Z796 76),Z5612,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u57 Z2086 57),(R (R Z6912 u40 40) u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z2877 u127 127),Z4582⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5014,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5722,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u62 Z2351 62),(R Z7445 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3319⟩,⟨⟨(R u65 Z418 65),(R Z5144 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1727,Z5800,Z1727,Z1727⟩,⟨(R Z2585 u18 18),(R Z7738 u28 28),(R Z2585 u18 18),(R Z2585 u18 18)⟩,Z3665⟩,⟨⟨Z653,(R Z5457 u91 91),Z653,Z653⟩,⟨(R Z1866 u104 104),Z6529,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R Z2716 u84 84),Z4078⟩,⟨⟨(R u90 (R u82 Z910 82) 90),Z5633,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z2171,(R Z6994 u28 28),Z2171,Z2171⟩,(R Z2929 u104 104),(R (R Z4706 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5033 u109 109),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u62 (R u22 Z1515 22) 62),(R (R Z5742 u63 63) u127 127),(R u62 (R u22 Z1515 22) 62),(R u62 (R u22 Z1515 22) 62)⟩,⟨(R Z2396 u109 109),Z7584,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3384⟩,⟨⟨(R u90 Z476 90),(R Z5162 u84 84),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1755,(R Z5824 u109 109),Z1755,Z1755⟩,⟨Z2642,(R (R (R Z7760 u28 28) u40 40) u104 104),Z2642,Z2642⟩,Z3739⟩,⟨⟨(R Z703 u94 94),(R Z5478 u91 91),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1923 u69 69) u109 109),Z6757,(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,(R u62 Z2774 62),(R Z4182 u84 84)⟩,⟨⟨Z980,Z5660,Z980,Z980⟩,⟨Z2217,Z7126,Z2217,Z2217⟩,(R u62 (R u57 Z2966 57) 62),(R Z4916 u84 84)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u86 86),(R (R Z5055 u63 63) u127 127),(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,⟨Z1638,(R Z5762 u109 109),Z1638,Z1638⟩,⟨(R (R Z2475 u40 40) u64 64),(R (R Z7625 u40 40) u104 104),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3452⟩,⟨⟨(R u76 Z573 76),(R Z5181 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1791,(R (R Z5849 u63 63) u127 127),Z1791,Z1791⟩,⟨Z2667,(R (R Z7810 u40 40) u104 104),Z2667,Z2667⟩,Z3803⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5507 u63 63) u91 91) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1976 u104 104),(R Z6841 u28 28),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2825,Z4470⟩,⟨⟨(R u22 Z1100 22),(R (R Z5679 u63 63) u127 127),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2243,(R Z7238 u28 28),Z2243,Z2243⟩,(R (R Z3094 u28 28) u64 64),Z4980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4985,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1141 7),Z5691,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2250,(R Z7250 u28 28),Z2250,Z2250⟩,Z3117⟩,⟨⟨(R u71 Z320 71),(R (R Z5096 u84 84) u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1652,(R (R (R Z5767 u63 63) u109 109) u127 127),Z1652,Z1652⟩,⟨Z2484,(R Z7651 u28 28),Z2484,Z2484⟩,Z3472⟩,⟨⟨(R u76 Z579 76),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1797,(R (R Z5856 u63 63) u127 127),Z1797,Z1797⟩,⟨Z2672,(R (R Z7825 u40 40) u104 104),Z2672,Z2672⟩,Z3827⟩,⟨⟨Z758,Z5591,Z758,Z758⟩,⟨(R u7 Z1995 7),(R Z6846 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2852,Z4506⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5003,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1195 22),(R Z5709 u109 109),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R u76 Z2283 76),(R Z7359 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u7 Z342 7),(R Z5132 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u65 Z1698 65),(R (R Z5785 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2538 121),(R (R Z7723 u40 40) u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3617⟩,⟨⟨(R u76 Z598 76),(R Z5443 u91 91),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1832,Z5987,Z1832,Z1832⟩,Z2694,Z3874⟩,⟨⟨(R u76 Z802 76),Z5619,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u121 Z2119 121),Z6960,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z2902 u40 40) u64 64),(R (R Z4619 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5019,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1363 u28 28),(R Z5729 u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2362 62),(R Z7451 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3335⟩,⟨⟨Z440,(R (R Z5149 u84 84) u109 109),Z440,Z440⟩,⟨Z1740,Z5808,Z1740,Z1740⟩,⟨(R u82 Z2599 82),(R (R (R Z7743 u28 28) u40 40) u104 104),(R u82 Z2599 82),(R u82 Z2599 82)⟩,Z3708⟩,⟨⟨Z667,(R Z5466 u91 91),Z667,Z667⟩,⟨Z1871,Z6718,Z1871,Z1871⟩,Z2740,Z4114⟩,⟨⟨Z926,(R (R Z5642 u63 63) u127 127),Z926,Z926⟩,⟨(R Z2186 u122 122),(R Z7000 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u57 Z2939 57),(R (R Z4727 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5039,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1574 u29 29),(R (R Z5749 u63 63) u127 127),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2425 u63 63),(R (R (R Z7592 u28 28) u40 40) u104 104),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3413⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z5168 u84 84) u109 109),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1760,(R (R (R Z5834 u63 63) u109 109) u127 127),Z1760,Z1760⟩,⟨Z2652,(R Z7765 u28 28),Z2652,Z2652⟩,Z3762⟩,⟨⟨(R u7 Z713 7),(R Z5488 u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1948 u40 40),Z6786,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u62 Z2786 62),(R Z4343 u91 91)⟩,⟨⟨Z1023,Z5665,Z1023,Z1023⟩,⟨Z2230,(R (R Z7163 u40 40) u104 104),Z2230,Z2230⟩,(R u57 Z3021 57),(R Z4953 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4989,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1161 71),Z5695,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2259,(R (R Z7273 u40 40) u104 104),Z2259,Z2259⟩,(R Z3121 u122 122)⟩,⟨⟨(R u71 Z328 71),(R Z5116 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1656 u94 94),Z5771,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2501 u104 104),(R (R (R Z7692 u28 28) u40 40) u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3512⟩,⟨⟨(R u76 Z585 76),(R Z5190 u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1813,Z5860,Z1813,Z1813⟩,⟨Z2676,(R (R Z7836 u40 40) u104 104),Z2676,Z2676⟩,Z3833⟩,⟨⟨(R Z783 u12 12),Z5601,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u71 Z2018 71),(R (R Z6864 u40 40) u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2858,Z4534⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5007,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1228,Z5714,Z1228,Z1228⟩,⟨(R u76 Z2288 76),Z7416,(R u76 Z2288 76),(R u76 Z2288 76)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z365 71),(R Z5136 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u65 Z1704 65),(R Z5790 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),Z7729,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3633⟩,⟨⟨(R Z625 u29 29),(R Z5447 u91 91),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1846,Z6087,Z1846,Z1846⟩,Z2700,Z3878⟩,⟨⟨(R u1 Z823 1),(R (R Z5624 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2136,Z6975,Z2136,Z2136⟩,Z2913,Z4666⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5023,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u90 Z1433 90),Z5734,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2368 62),Z7466,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3353⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z5153 u84 84),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1746,(R (R Z5813 u63 63) u127 127),Z1746,Z1746⟩,⟨Z2613,(R Z7750 u28 28),Z2613,Z2613⟩,Z3716⟩,⟨⟨Z682,(R Z5470 u91 91),Z682,Z682⟩,⟨Z1898,Z6735,Z1898,Z1898⟩,Z2761,(R Z4146 u84 84)⟩,⟨⟨Z940,(R (R Z5649 u63 63) u127 127),Z940,Z940⟩,⟨Z2194,Z7023,Z2194,Z2194⟩,(R u57 Z2945 57),(R Z4908 u84 84)⟩⟩,⟨⟨⟨(R u22 Z267 22),(R (R Z5046 u63 63) u127 127),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1606,Z5754,Z1606,Z1606⟩,⟨(R Z2449 u109 109),Z7605,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3425⟩,⟨⟨(R Z514 u12 12),(R Z5173 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1764,Z5839,Z1764,Z1764⟩,⟨Z2660,(R (R Z7771 u40 40) u104 104),Z2660,Z2660⟩,Z3778⟩,⟨⟨(R u7 Z722 7),(R Z5495 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1959,(R (R Z6813 u40 40) u104 104),Z1959,Z1959⟩,(R u62 (R u22 Z2792 22) 62),(R (R (R Z4366 u63 63) u91 91) u127 127)⟩,⟨⟨(R u22 Z1079 22),Z5670,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2235,(R Z7192 u28 28),Z2235,Z2235⟩,(R u121 Z3046 121),(R Z4957 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4993,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1169 71),Z5700,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2273,(R (R Z7285 u40 40) u104 104),Z2273,Z2273⟩,(R u62 Z3181 62)⟩,⟨⟨(R u71 Z332 71),(R Z5121 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u1 Z1666 1),Z5775,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2505 u104 104),Z7705,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3531⟩,⟨⟨(R u76 Z589 76),(R Z5433 u91 91),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1817,(R (R Z5865 u63 63) u127 127),Z1817,Z1817⟩,⟨Z2680,(R (R Z7846 u40 40) u104 104),Z2680,Z2680⟩,Z3860⟩,⟨⟨(R u76 Z791 76),Z5608,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u71 Z2023 71),(R (R Z6876 u40 40) u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z2873 u127 127),Z4562⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5011 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1232 u86 86),Z5718,(R Z1232 u86 86),(R Z1232 u86 86)⟩,⟨Z2318,Z7437,Z2318,Z2318⟩,(R u126 Z3306 126)⟩,⟨⟨(R u1 Z389 1),(R Z5141 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1723,Z5796,Z1723,Z1723⟩,⟨Z2560,(R Z7735 u28 28),Z2560,Z2560⟩,Z3645⟩,⟨⟨(R u93 Z637 93),(R (R (R Z5453 u63 63) u91 91) u127 127),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1854,(R (R Z6513 u40 40) u104 104),Z1854,Z1854⟩,Z2709,Z3923⟩,⟨⟨(R u65 Z849 65),(R Z5629 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2159,(R (R Z6987 u40 40) u104 104),Z2159,Z2159⟩,Z2926,(R (R Z4691 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,(R Z5029 u109 109),Z141,Z141⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z5739,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R u126 Z2391 126),(R Z7578 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3373⟩,⟨⟨(R u76 Z470 76),(R Z5158 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1752,(R Z5819 u109 109),Z1752,Z1752⟩,⟨Z2635,(R (R (R Z7754 u28 28) u40 40) u104 104),Z2635,Z2635⟩,Z3735⟩,⟨⟨(R Z699 u94 94),(R Z5474 u91 91),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1919 u69 69) u109 109),Z6746,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,(R Z2770 u125 125),(R Z4166 u84 84)⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R Z5655 u109 109),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2210,(R (R Z7077 u40 40) u104 104),Z2210,Z2210⟩,(R u121 Z2956 121),(R Z4912 u84 84)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u86 86),Z5051,(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨(R Z1630 u64 64),Z5759,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R (R Z2453 u109 109) u127 127),Z7616,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3443⟩,⟨⟨(R u76 Z523 76),(R Z5178 u84 84),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1771,Z5844,Z1771,Z1771⟩,⟨Z2664,(R (R Z7803 u40 40) u104 104),Z2664,Z2664⟩,Z3784⟩,⟨⟨(R u71 Z739 71),(R Z5500 u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1972 u104 104),Z6832,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u126 Z2809 126),Z4462⟩,⟨⟨(R u22 (R Z1097 u18 18) 22),Z5676,(R u22 (R Z1097 u18 18) 22),(R u22 (R Z1097 u18 18) 22)⟩,⟨Z2239,Z7216,Z2239,Z2239⟩,Z3071,(R Z4962 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4999,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1175 71),(R (R Z5704 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u76 Z2277 76),(R Z7353 u28 28),(R u76 Z2277 76),(R u76 Z2277 76)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u7 Z336 7),(R Z5125 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u65 Z1689 65),Z5780,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2512 57),(R (R Z7713 u40 40) u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3611⟩,⟨⟨(R u76 Z593 76),(R Z5439 u91 91),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1822,Z5869,Z1822,Z1822⟩,Z2684,Z3864⟩,⟨⟨(R u76 Z797 76),Z5614,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u57 Z2089 57),Z6926,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2878,(R (R Z4586 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z5015,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R Z5724 u63 63) u127 127),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R u62 Z2354 62),(R Z7446 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3321⟩,⟨⟨(R u65 Z422 65),(R Z5145 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1729,(R (R Z5801 u63 63) u127 127),Z1729,Z1729⟩,⟨(R Z2586 u18 18),(R Z7739 u28 28),(R Z2586 u18 18),(R Z2586 u18 18)⟩,Z3672⟩,⟨⟨Z654,(R Z5458 u91 91),Z654,Z654⟩,⟨(R Z1867 u104 104),(R Z6563 u28 28),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R Z2717 u84 84),Z4082⟩,⟨⟨(R (R (R u82 Z913 82) u84 84) u86 86),Z5635,(R (R (R u82 Z913 82) u84 84) u86 86),(R (R (R u82 Z913 82) u84 84) u86 86)⟩,⟨Z2173,(R Z6995 u28 28),Z2173,Z2173⟩,(R Z2930 u104 104),(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u62 Z1516 62),Z5744,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2401,Z7586,Z2401,Z2401⟩,Z3385⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z5163 u84 84),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1756,(R (R (R Z5827 u63 63) u109 109) u127 127),Z1756,Z1756⟩,⟨Z2644,(R (R (R Z7761 u28 28) u40 40) u104 104),Z2644,Z2644⟩,Z3754⟩,⟨⟨(R Z704 u94 94),(R (R (R Z5480 u63 63) u91 91) u127 127),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1924,(R (R Z6759 u40 40) u104 104),Z1924,Z1924⟩,(R u62 Z2777 62),(R (R (R Z4186 u63 63) u84 84) u127 127)⟩,⟨⟨Z989,Z5661,Z989,Z989⟩,⟨Z2221,Z7127,Z2221,Z2221⟩,(R u62 (R u57 Z2970 57) 62),(R Z4917 u84 84)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u86 86),(R (R Z5056 u63 63) u127 127),(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨Z1640,(R Z5763 u109 109),Z1640,Z1640⟩,⟨(R Z2477 u64 64),(R (R Z7626 u40 40) u104 104),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3456⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1792,(R (R Z5851 u63 63) u127 127),Z1792,Z1792⟩,⟨Z2668,(R (R Z7811 u40 40) u104 104),Z2668,Z2668⟩,Z3806⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5508 u63 63) u91 91) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1977,(R Z6842 u28 28),Z1977,Z1977⟩,Z2826,Z4478⟩,⟨⟨(R u22 (R Z1101 u18 18) 22),(R Z5683 u109 109),(R u22 (R Z1101 u18 18) 22),(R u22 (R Z1101 u18 18) 22)⟩,⟨Z2244,(R (R Z7243 u40 40) u104 104),Z2244,Z2244⟩,(R (R Z3097 u28 28) u64 64),Z4981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4986,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1146 7),(R (R Z5692 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2253,(R Z7253 u28 28),Z2253,Z2253⟩,(R Z3118 u122 122)⟩,⟨⟨(R u71 Z321 71),(R (R Z5097 u84 84) u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1653 u94 94),Z5768,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2486,Z7672,Z2486,Z2486⟩,Z3498⟩,⟨⟨(R u76 Z582 76),(R Z5187 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1799,Z5857,Z1799,Z1799⟩,⟨Z2673,(R (R Z7826 u40 40) u104 104),Z2673,Z2673⟩,Z3828⟩,⟨⟨Z774,Z5596,Z774,Z774⟩,⟨(R u7 Z1996 7),(R Z6847 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2854,(R (R Z4510 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5004 u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1197 22),Z5710,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R u76 Z2284 76),(R (R Z7372 u40 40) u104 104),(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z361 71),(R Z5133 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u65 Z1700 65),Z5786,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2541 121),(R (R Z7724 u40 40) u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3618⟩,⟨⟨Z599,(R Z5444 u91 91),Z599,Z599⟩,⟨Z1833,Z6043,Z1833,Z1833⟩,Z2695,Z3875⟩,⟨⟨(R u76 Z803 76),Z5621,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u121 Z2123 121),Z6963,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z2904 u40 40) u64 64),(R Z4642 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5020 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1364 u28 28),(R Z5730 u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2364 62),(R Z7452 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3337⟩,⟨⟨Z447,(R Z5150 u84 84),Z447,Z447⟩,⟨Z1741,(R (R Z5810 u63 63) u127 127),Z1741,Z1741⟩,⟨(R u82 Z2602 82),(R Z7745 u28 28),(R u82 Z2602 82),(R u82 Z2602 82)⟩,Z3710⟩,⟨⟨Z676,(R Z5467 u91 91),Z676,Z676⟩,⟨Z1879,Z6720,Z1879,Z1879⟩,Z2741,(R (R Z4118 u63 63) u127 127)⟩,⟨⟨Z928,Z5644,Z928,Z928⟩,⟨(R Z2187 u122 122),Z7009,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u57 Z2940 57),(R (R Z4729 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5041 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u93 Z1581 93),Z5750,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2432,(R Z7593 u28 28),Z2432,Z2432⟩,Z3417⟩,⟨⟨(R u90 Z483 90),(R (R Z5170 u84 84) u109 109),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1761,(R (R (R Z5836 u63 63) u109 109) u127 127),Z1761,Z1761⟩,⟨Z2656,(R Z7766 u28 28),Z2656,Z2656⟩,Z3763⟩,⟨⟨(R u7 Z714 7),(R Z5489 u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1949,(R (R Z6788 u40 40) u104 104),Z1949,Z1949⟩,(R u62 (R u22 Z2787 22) 62),(R Z4347 u91 91)⟩,⟨⟨(R u93 Z1064 93),Z5667,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2232,(R (R Z7164 u40 40) u104 104),Z2232,Z2232⟩,(R u57 Z3022 57),(R Z4954 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4990 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1163 71),Z5696,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2269,(R (R Z7278 u40 40) u104 104),Z2269,Z2269⟩,(R Z3123 u122 122)⟩,⟨⟨(R u71 Z329 71),(R Z5117 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1658 u94 94),Z5772,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2502 u104 104),(R Z7693 u28 28),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3515⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1814,(R (R Z5861 u63 63) u127 127),Z1814,Z1814⟩,⟨Z2677,(R (R Z7843 u40 40) u104 104),Z2677,Z2677⟩,Z3854⟩,⟨⟨(R u76 Z785 76),Z5603,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u71 Z2019 71),(R (R Z6869 u40 40) u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2863,Z4546⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5008,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1229 u84 84) u86 86),Z5715,(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨Z2289,(R (R Z7418 u40 40) u104 104),Z2289,Z2289⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1706,(R Z5792 u109 109),Z1706,Z1706⟩,⟨(R u121 Z2548 121),Z7732,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3635⟩,⟨⟨Z626,(R Z5450 u91 91),Z626,Z626⟩,⟨Z1847,Z6443,Z1847,Z1847⟩,Z2703,Z3879⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z5625 u109 109),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z2147,Z6976,Z2147,Z2147⟩,Z2917,(R (R Z4670 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5025,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5735,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u126 Z2386 126),(R (R Z7469 u40 40) u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3355⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R Z5154 u84 84),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1749,(R (R Z5815 u63 63) u127 127),Z1749,Z1749⟩,⟨Z2620,(R Z7751 u28 28),Z2620,Z2620⟩,Z3718⟩,⟨⟨Z685,(R Z5471 u91 91),Z685,Z685⟩,⟨Z1900,Z6737,Z1900,Z1900⟩,(R Z2766 u125 125),(R Z4150 u84 84)⟩,⟨⟨(R (R Z964 u84 84) u91 91),Z5650,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2196,(R (R Z7027 u40 40) u104 104),Z2196,Z2196⟩,(R u57 Z2946 57),(R Z4909 u84 84)⟩⟩,⟨⟨⟨Z269,Z5047,Z269,Z269⟩,⟨Z1614,Z5755,Z1614,Z1614⟩,⟨(R (R Z2450 u109 109) u127 127),(R (R Z7607 u40 40) u104 104),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3427⟩,⟨⟨(R Z515 u12 12),(R Z5174 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1767,Z5840,Z1767,Z1767⟩,⟨Z2661,(R (R Z7777 u40 40) u104 104),Z2661,Z2661⟩,Z3780⟩,⟨⟨(R u7 Z723 7),(R Z5496 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1968,Z6816,Z1968,Z1968⟩,(R u126 Z2800 126),(R (R (R Z4367 u63 63) u91 91) u127 127)⟩,⟨⟨(R u22 Z1084 22),(R (R Z5671 u63 63) u127 127),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2236,Z7195,Z2236,Z2236⟩,(R u121 Z3047 121),(R (R Z4958 u91 91) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4994 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1171 71),(R (R Z5701 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2274,Z7300,Z2274,Z2274⟩,(R u62 Z3182 62)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z5122 u84 84),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u1 Z1672 1),Z5776,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2506 u104 104),(R (R Z7707 u40 40) u104 104),(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3533⟩,⟨⟨(R u76 Z590 76),(R Z5434 u91 91),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1818,Z5866,Z1818,Z1818⟩,⟨Z2681,(R (R Z7848 u40 40) u104 104),Z2681,Z2681⟩,Z3861⟩,⟨⟨Z794,Z5610,Z794,Z794⟩,⟨(R Z2024 u104 104),(R (R Z6877 u40 40) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R Z2875 u127 127),Z4570⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5012,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1233 u84 84),Z5719,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2320,(R (R Z7439 u40 40) u104 104),Z2320,Z2320⟩,(R Z3315 u127 127)⟩,⟨⟨(R u1 Z398 1),(R Z5142 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1724,Z5798,Z1724,Z1724⟩,⟨Z2581,(R (R (R Z7736 u28 28) u40 40) u104 104),Z2581,Z2581⟩,Z3647⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R Z5454 u91 91),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨Z1859,(R (R Z6515 u40 40) u104 104),Z1859,Z1859⟩,(R Z2714 u84 84),Z3955⟩,⟨⟨(R u65 Z856 65),(R Z5630 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2161,Z6990,Z2161,Z2161⟩,(R Z2927 u104 104),Z4694⟩⟩,⟨⟨⟨Z160,(R Z5030 u109 109),Z160,Z160⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z5740,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R u126 Z2393 126),Z7581,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3375⟩,⟨⟨(R u90 Z472 90),(R Z5160 u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1753,(R Z5821 u109 109),Z1753,Z1753⟩,⟨Z2637,(R Z7756 u28 28),Z2637,Z2637⟩,Z3737⟩,⟨⟨(R Z701 u94 94),(R Z5475 u91 91),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1921 u69 69) u109 109),Z6753,(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,(R Z2771 u125 125),(R Z4170 u84 84)⟩,⟨⟨Z976,Z5656,Z976,Z976⟩,⟨Z2213,Z7096,Z2213,Z2213⟩,(R u121 Z2961 121),(R (R Z4913 u84 84) u109 109)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5053 u63 63) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5760 u63 63) u127 127),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2454,(R (R Z7623 u40 40) u104 104),Z2454,Z2454⟩,Z3445⟩,⟨⟨(R u76 Z526 76),(R Z5179 u84 84),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1773,(R (R Z5846 u63 63) u127 127),Z1773,Z1773⟩,⟨Z2665,(R (R Z7808 u40 40) u104 104),Z2665,Z2665⟩,Z3789⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5502 u63 63) u91 91) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1973 u104 104),(R (R Z6834 u40 40) u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u126 Z2812 126),(R (R Z4466 u63 63) u127 127)⟩,⟨⟨(R u22 (R Z1098 u18 18) 22),Z5677,(R u22 (R Z1098 u18 18) 22),(R u22 (R Z1098 u18 18) 22)⟩,⟨Z2240,(R (R Z7222 u40 40) u104 104),Z2240,Z2240⟩,(R Z3092 u64 64),(R (R (R Z4965 u63 63) u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5000,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1182,Z5705,Z1182,Z1182⟩,⟨(R u76 Z2278 76),(R Z7354 u28 28),(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u62 Z3193 62)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u65 Z1692 65),(R (R Z5782 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2518 57),Z7716,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3613⟩,⟨⟨(R u76 Z594 76),(R Z5440 u91 91),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1826,(R (R Z5870 u63 63) u127 127),Z1826,Z1826⟩,Z2685,Z3866⟩,⟨⟨Z799,Z5615,Z799,Z799⟩,⟨(R u57 Z2095 57),(R (R Z6927 u40 40) u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2885,Z4594⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5016,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1355,(R Z5725 u109 109),Z1355,Z1355⟩,⟨(R u62 Z2356 62),(R (R (R Z7448 u28 28) u40 40) u104 104),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3323⟩,⟨⟨(R u65 Z424 65),(R Z5146 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1735,Z5803,Z1735,Z1735⟩,⟨(R u82 Z2590 82),(R Z7740 u28 28),(R u82 Z2590 82),(R u82 Z2590 82)⟩,Z3675⟩,⟨⟨Z655,(R Z5461 u91 91),Z655,Z655⟩,⟨Z1868,(R Z6565 u28 28),Z1868,Z1868⟩,(R Z2718 u84 84),Z4086⟩,⟨⟨Z917,(R (R Z5637 u63 63) u127 127),Z917,Z917⟩,⟨Z2177,(R (R (R Z6996 u28 28) u40 40) u104 104),Z2177,Z2177⟩,(R u57 Z2935 57),(R (R Z4718 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5036,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u62 (R u22 Z1520 22) 62),(R (R Z5746 u63 63) u127 127),(R u62 (R u22 Z1520 22) 62),(R u62 (R u22 Z1520 22) 62)⟩,⟨Z2402,Z7587,Z2402,Z2402⟩,Z3386⟩,⟨⟨(R u76 Z479 76),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1757,(R (R (R Z5831 u63 63) u109 109) u127 127),Z1757,Z1757⟩,⟨Z2645,(R (R (R Z7762 u28 28) u40 40) u104 104),Z2645,Z2645⟩,Z3756⟩,⟨⟨Z705,(R (R Z5481 u91 91) u109 109),Z705,Z705⟩,⟨Z1931,(R Z6769 u28 28),Z1931,Z1931⟩,(R u62 Z2780 62),(R (R (R Z4187 u63 63) u84 84) u127 127)⟩,⟨⟨(R (R Z992 u18 18) u28 28),(R (R Z5662 u63 63) u127 127),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨Z2223,(R (R (R Z7132 u28 28) u40 40) u104 104),Z2223,Z2223⟩,(R u62 (R u57 Z2971 57) 62),(R Z4918 u84 84)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5091 u84 84) u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1649,(R Z5764 u109 109),Z1649,Z1649⟩,⟨(R (R Z2479 u40 40) u64 64),Z7628,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3469⟩,⟨⟨(R u76 Z575 76),(R Z5183 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1793,(R (R Z5852 u63 63) u127 127),Z1793,Z1793⟩,⟨Z2669,(R (R Z7818 u40 40) u104 104),Z2669,Z2669⟩,Z3821⟩,⟨⟨(R u71 Z748 71),Z5588,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1990 7),(R (R (R Z6843 u28 28) u40 40) u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2838,(R Z4482 u109 109)⟩,⟨⟨(R u22 (R Z1102 u18 18) 22),(R Z5685 u109 109),(R u22 (R Z1102 u18 18) 22),(R u22 (R Z1102 u18 18) 22)⟩,⟨Z2245,Z7244,Z2245,Z2245⟩,Z3102,Z4982⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26146 ok26146)
