import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s13386 : Store4 := (node (node (node (node (node (lf 155653) (lf 101167217918100) (lf 3195139) (lf 882806691161735176)) (node (lf 1302667) (lf 47834058006599) (lf 1008906381418037302) (lf 936830093333495828)) (node (lf 972865490509791368) (lf 14698569923) (lf 136351522258996) (lf 972886377069330494)) (node (lf 15235113123) (lf 7181475939) (lf 136354475147360) (lf 15235113123))) (node (node (lf 1597587) (lf 16711622839) (lf 3178773) (lf 7674737322161552801800)) (node (lf 5436088337) (lf 57729259986953) (lf 136354475335776) (lf 828750302701420570)) (node (lf 1286173) (lf 48934106488855) (lf 136351656575030) (lf 1286173)) (node (lf 101166882275464) (lf 62129454243941) (lf 5682263782215928414216) (lf 101166882275464))) (node (node (lf 319495) (lf 12550815898) (lf 3178801) (lf 828747003226963980)) (node (lf 10182836931262867980292) (lf 1712331) (lf 1116994972638724124) (lf 891800694129475616)) (node (lf 4228112411) (lf 122610245066955) (lf 136352327565376) (lf 4228112411)) (node (lf 4228243499) (lf 62129856913457) (lf 7674521149379438624776) (lf 4228243499))) (node (node (lf 1400971) (lf 106115221553312) (lf 1008892087498440732) (lf 675621314945531924)) (node (lf 10256632915856606773254) (lf 16040714443) (lf 136353669611564) (lf 7969885249331675054128)) (node (lf 12953329821) (lf 1008928926708908190) (lf 1117019165652992084) (lf 12953329821)) (node (lf 3959873587) (lf 7986798647) (lf 747672309095251976) (lf 3959873587)))) (node (node (node (lf 77978150488493595035746308) (lf 30239992635415) (lf 3178761) (lf 972878683709308936)) (node (lf 1433735) (lf 126457193447558) (lf 136351925231674) (lf 720658410730946582)) (node (lf 85231410240267290920763402) (lf 48933972254741) (lf 1116994974383554614) (lf 891820485338775620)) (node (lf 12148056197) (lf 57731139264581) (lf 136354877751398) (lf 12148056197))) (node (node (lf 1409359877) (lf 1515701) (lf 3211543) (lf 7674755336560062316552)) (node (lf 14027202705) (lf 48933166948361) (lf 7517011979) (lf 792718200973688858)) (node (lf 18143888187405) (lf 48934106603593) (lf 136351924797498) (lf 18143888187405)) (node (lf 32438613270563) (lf 61030076604459) (lf 7231790284410349322248) (lf 32438613270563))) (node (node (lf 1368199) (lf 35738356244535) (lf 3162443) (lf 7305631306099873546252)) (node (lf 99516339626131) (lf 14027366541) (lf 136349911531548) (lf 101166210678822)) (node (lf 14966595743) (lf 122060489179290) (lf 136353669611592) (lf 14966595743)) (node (lf 11745452199) (lf 62129386946608) (lf 7305604282303086018568) (lf 11745452199))) (node (node (lf 9887580933094851559428) (lf 15235326147) (lf 16643358727) (lf 720657308400746516)) (node (lf 10134659209) (lf 1712209) (lf 16643817516) (lf 12348883006)) (node (lf 123708011454621) (lf 53332622835744) (lf 136354475016278) (lf 123708011454621)) (node (lf 12148170899) (lf 16712130743) (lf 7674593206973476683784) (lf 12148170899)))) (node (node (node (lf 1138823) (lf 9076626847213796245654) (lf 3178765) (lf 891787497708175368)) (node (lf 7600842271574581133446) (lf 48933166964805) (lf 16644137032) (lf 7305793441184017317910)) (node (lf 102814874558611) (lf 119311307530437) (lf 136351656362038) (lf 7969930297422576746566)) (node (lf 10847144907794593103878) (lf 57181383442468) (lf 6124949611188743929864) (lf 10847144907794593103878))) (node (node (lf 4630683653) (lf 16711688377) (lf 3326231) (lf 8191291192222633558024)) (node (lf 10134659219) (lf 57729796874249) (lf 126453166194790) (lf 7305658338692754096160)) (node (lf 720662262378037388) (lf 16711885013) (lf 1117019163908161594) (lf 720662262378037388)) (node (lf 26941055131685) (lf 58830449360938) (lf 7969660047360073564168) (lf 26941055131685))) (node (node (lf 1187977) (lf 4362584096) (lf 3318163) (lf 792710504392294412)) (node (lf 14295474325) (lf 5302214727) (lf 1117019161894895644) (lf 7674755353052736733222)) (node (lf 35736342749213) (lf 53332690001951) (lf 16643817544) (lf 35736342749213)) (node (lf 62126769446957) (lf 64877763379250) (lf 7305631303900850290696) (lf 62126769446957))) (node (node (lf 385041) (lf 14161633475) (lf 98962757812235) (lf 81370840285204)) (node (lf 14563942549) (lf 123159329751184) (lf 1116992775226048564) (lf 936857586492899398)) (node (lf 8265006124671624773776) (lf 123710025179297) (lf 16643915862) (lf 8265006124671624773776)) (node (lf 12550824099) (lf 16712122584) (lf 8781397851398063046664) (lf 12550824099)))) (node (node (node (lf 1204363) (lf 12416639157) (lf 3211535) (lf 7453367386077380771848)) (node (lf 5435957261) (lf 57729796874311) (lf 9328951382) (lf 891795196571336726)) (node (lf 8043492070650799079562) (lf 118761551708308) (lf 100062672486454) (lf 999907975907491910)) (node (lf 12416589989) (lf 57731273252903) (lf 7674476113383164837896) (lf 12416589989))) (node (node (lf 13221666949) (lf 34088820293674) (lf 3211553) (lf 666609714825691148)) (node (lf 12013756563) (lf 14698537163) (lf 16644137072) (lf 87967910051872)) (node (lf 87971467526284) (lf 52232909840411) (lf 1117009268706017344) (lf 87971467526284)) (node (lf 24741830492172) (lf 16040911055) (lf 6124994647185017716744) (lf 24741830492172))) (node (node (lf 352267) (lf 12953518256) (lf 3187075) (lf 7674737324360576057356)) (node (lf 99516339626117) (lf 14966989007) (lf 136351656099884) (lf 936849888971980842)) (node (lf 10625756950164884652048) (lf 15101321435) (lf 136353669627988) (lf 10625756950164884652048)) (node (lf 105564995960976) (lf 1728691) (lf 7674584199774221926408) (lf 105564995960976))) (node (node (lf 81605370723245044590002182) (lf 14295801989) (lf 136351522578484) (lf 7969885233938512265236)) (node (lf 14563942537) (lf 6107619411) (lf 1117009267900710964) (lf 111063023288394)) (node (lf 11476967587) (lf 123709958062240) (lf 136354072494170) (lf 11476967587)) (node (lf 3557179412) (lf 2015470) (lf 7231916385199915925512) (lf 3557179412))))) (node (node (node (node (lf 286725) (lf 828761849185206420) (lf 3227907) (lf 891813890416492552)) (node (lf 1433739) (lf 56630687899719) (lf 100064887128118) (lf 972858890352525332)) (node (lf 972878685320429716) (lf 14698569875) (lf 1117019163505508404) (lf 108858631045182)) (node (lf 1351717) (lf 7181492323) (lf 136354877718628) (lf 1351717))) (node (node (lf 1597603) (lf 12953526453) (lf 3195157) (lf 7969885227341442498568)) (node (lf 9731940489) (lf 57729796874309) (lf 136354475368544) (lf 720660606935629850)) (node (lf 18143888236565) (lf 52232641372183) (lf 1116998273186922554) (lf 18143888236565)) (node (lf 101166882259080) (lf 57731273498697) (lf 5903624711100845686792) (lf 101166882259080))) (node (node (lf 581639) (lf 12550750362) (lf 3350935) (lf 693631312589963276)) (node (lf 10182981046450943836164) (lf 14027415693) (lf 1116998271173656604) (lf 936836690403262496)) (node (lf 4228112407) (lf 122610245066907) (lf 1117019164310814784) (lf 4228112407)) (node (lf 4228243495) (lf 62129789796432) (lf 7969669054559328321544) (lf 4228243495))) (node (node (lf 1663115) (lf 4765294659) (lf 136349911965724) (lf 828747003763834900)) (node (lf 10256777031044682629126) (lf 14966972615) (lf 16643702828) (lf 891809490222497840)) (node (lf 15100813469) (lf 1843297) (lf 136353669791828) (lf 15100813469)) (node (lf 12282405043) (lf 7986667575) (lf 7231871349203642138632) (lf 12282405043)))) (node (node (node (lf 1106053) (lf 34638307581975) (lf 3211529) (lf 999900281473581064)) (node (lf 1695879) (lf 126457663250566) (lf 136352327884864) (lf 792716001950433302)) (node (lf 85232590831888008332066826) (lf 48384216547396) (lf 1116998272918487094) (lf 936856481612562500)) (node (lf 98967120789636) (lf 55531981545509) (lf 136354877800550) (lf 98967120789636))) (node (node (lf 2483101701) (lf 16711622837) (lf 3227927) (lf 7969903241739952013320)) (node (lf 1543675923) (lf 57729259970569) (lf 16644104292) (lf 891797393312825370)) (node (lf 17594132414484) (lf 53332287348809) (lf 1117012566838296634) (lf 17594132414484)) (node (lf 58827831877675) (lf 60480320979018) (lf 7305577260705321746440) (lf 58827831877675))) (node (node (lf 1630343) (lf 1581121) (lf 3195211) (lf 720652913172807692)) (node (lf 117110136283283) (lf 1712269) (lf 1008892085552283676) (lf 7674728331454972461094)) (node (lf 10671579287) (lf 120410617757850) (lf 16643702856) (lf 10671579287)) (node (lf 16040452267) (lf 811091) (lf 7969687068957837836296) (lf 16040452267))) (node (node (lf 10537279629) (lf 13624729795) (lf 16644104236) (lf 720657311219318804)) (node (lf 12416458903) (lf 62128917192777) (lf 136354877718572) (lf 891820490707484740)) (node (lf 15100813457) (lf 436900846807679008) (lf 16643817558) (lf 15100813457)) (node (lf 12550856883) (lf 2023655) (lf 7969741112153366380552) (lf 12550856883)))) (node (node (node (lf 1204359) (lf 1107986125593821334) (lf 3195149) (lf 936823494652968968)) (node (lf 1140957193) (lf 57729259987013) (lf 116557292945492) (lf 882787997316579350)) (node (lf 120407060603027) (lf 117112149942421) (lf 1117012566569861174) (lf 936857581124190278)) (node (lf 12282355879) (lf 55531914428452) (lf 828739306377019400) (lf 12282355879))) (node (node (lf 9463472261) (lf 2039993) (lf 3195163) (lf 936823496263729160)) (node (lf 10403094675) (lf 57730333745161) (lf 136354878021734) (lf 747685506053357600)) (node (lf 87971467575444) (lf 16711950553) (lf 136351924961338) (lf 87971467575444)) (node (lf 24741897609229) (lf 1957999) (lf 8191020976244990836744) (lf 24741897609229))) (node (node (lf 1138699) (lf 35738289045536) (lf 3342687) (lf 101164465848332)) (node (lf 12147925125) (lf 6375989323) (lf 136349911695388) (lf 8191291208715307974694)) (node (lf 53328528793629) (lf 105784551419033653416149022) (lf 136354877718600) (lf 53328528793629)) (node (lf 11215908654132681342992) (lf 2023635) (lf 7674566185375712411656) (lf 11215908654132681342992))) (node (node (lf 647185) (lf 1613893) (lf 98965375451188) (lf 7305793440084505690132)) (node (lf 14563844233) (lf 1728595) (lf 1116994974249336884) (lf 972886383511928902)) (node (lf 2617548835) (lf 123710025113761) (lf 136354072395866) (lf 2617548835)) (node (lf 12550824083) (lf 16712122552) (lf 828755799051681800) (lf 12550824083)))) (node (node (node (lf 1335435) (lf 136901614297269) (lf 3244303) (lf 7674728314962298044424)) (node (lf 2214731785) (lf 44535120453641) (lf 16644104278) (lf 936831192845123606)) (node (lf 8043618172539944263818) (lf 117112082825364) (lf 136351656476726) (lf 936859780147445834)) (node (lf 101166882275492) (lf 4353927054535982596166) (lf 7969624018563054534664) (lf 101166882275492))) (node (node (lf 1105927) (lf 34088820293658) (lf 3244321) (lf 666609717644263436)) (node (lf 14161240211) (lf 14698504387) (lf 136349911187484) (lf 7305793446681575456800)) (node (lf 2214846487) (lf 50033349713947) (lf 136352327450688) (lf 2214846487)) (node (lf 26391299260428) (lf 16040911023) (lf 828744803935240200) (lf 26391299260428))) (node (node (lf 614411) (lf 12953518240) (lf 3219847) (lf 891789699013197836)) (node (lf 117108525670533) (lf 16040730831) (lf 136351924568108) (lf 101166479114282)) (node (lf 123705863954589) (lf 15101321423) (lf 1117012568583127124) (lf 123705863954589)) (node (lf 1466419) (lf 135255098540210) (lf 6272640657369000624136) (lf 1466419))) (node (node (lf 1187979) (lf 116561454579844) (lf 954863185889493046) (lf 8191246162823429537812)) (node (lf 14564139169) (lf 14698586323) (lf 136351522144308) (lf 972891881070067792)) (node (lf 12013838499) (lf 123709957996704) (lf 136354475049056) (lf 12013838499)) (node (lf 29140413874196) (lf 2015454) (lf 7674638242969750470664) (lf 29140413874196))))) (node (node (node (node (lf 286731) (lf 99517749035156) (lf 3293443) (lf 909828288926007304)) (node (lf 1695883) (lf 98531217821735768159698950) (lf 136351656763446) (lf 999880488116797460)) (node (lf 1269787) (lf 981901281160872082) (lf 136351522308148) (lf 7674737355146901635140)) (node (lf 55528894341157) (lf 15504007363) (lf 16643866724) (lf 55528894341157))) (node (node (lf 7158066364012550996100) (lf 12953526453) (lf 3227925) (lf 8191246156226359771144)) (node (lf 11879587985) (lf 44535120437257) (lf 126450683117579) (lf 747682204699901978)) (node (lf 18143888236557) (lf 1777753) (lf 136351924682810) (lf 18143888236557)) (node (lf 1400875) (lf 62129454243913) (lf 6124985639985762959368) (lf 1400875))) (node (node (lf 1122439) (lf 102816283967642) (lf 3211591) (lf 828750301761896460)) (node (lf 12147925139) (lf 13624713357) (lf 136349911416860) (lf 936838889426518052)) (node (lf 6375596055) (lf 122060489244874) (lf 136352327614528) (lf 6375596055)) (node (lf 11879702695) (lf 62129789796400) (lf 675614717875765256) (lf 11879702695))) (node (node (lf 1155085) (lf 5033746499) (lf 100064886702124) (lf 693635710636474388)) (node (lf 10256777044239291965446) (lf 16040714439) (lf 136354072313900) (lf 936845486496284720)) (node (lf 106113677893777) (lf 53332622901328) (lf 136353669840980) (lf 106113677893777)) (node (lf 12550840499) (lf 2040055) (lf 7305658325498614562824) (lf 12550840499)))) (node (node (node (lf 1138821) (lf 1107986675685277862) (lf 3227913) (lf 101164197412872)) (node (lf 1433759) (lf 1035941177349128326) (lf 9328836680) (lf 909828289865531414)) (node (lf 85232590957989897410068490) (lf 48384216547348) (lf 136351656247350) (lf 972885278631592004)) (node (lf 30239724199971) (lf 57731139018789) (lf 16643915882) (lf 30239724199971))) (node (node (lf 1409392645) (lf 16711622837) (lf 3277079) (lf 909801898499457032)) (node (lf 1812111379) (lf 57730333810761) (lf 16644137060) (lf 891797395594592282)) (node (lf 88521223397525) (lf 53332287332425) (lf 1117015865373229114) (lf 88521223397525)) (node (lf 102816082649251) (lf 60480320978986) (lf 7453151213295266594824) (lf 102816082649251))) (node (node (lf 1122313) (lf 35738356162593) (lf 3211615) (lf 7674584201973245181964)) (node (lf 10537312389) (lf 1613965) (lf 1117015863359963164) (lf 7969885243834116915238)) (node (lf 14966579355) (lf 1826911) (lf 136354072313928) (lf 14966579355)) (node (lf 16040452263) (lf 811059) (lf 6125039683181291503624) (lf 16040452263))) (node (node (lf 10537246853) (lf 14161600707) (lf 16644137004) (lf 747678908983590932)) (node (lf 10805747849) (lf 15101206735) (lf 16643866668) (lf 936856486981271620)) (node (lf 15101075617) (lf 53332220182560) (lf 136354877718614) (lf 15101075617)) (node (lf 12282388643) (lf 2023607) (lf 8191102041038283653128) (lf 12282388643)))) (node (node (node (lf 1335431) (lf 106115288719541) (lf 3244301) (lf 74773770518536)) (node (lf 2214731789) (lf 40136939708425) (lf 136353670062164) (lf 7674737329858134196246)) (node (lf 120409073885339) (lf 119311307415701) (lf 1008906379203444790) (lf 8191327255104513048646)) (node (lf 15503646887) (lf 57181383196708) (lf 7231754255613330292744) (lf 15503646887))) (node (node (lf 11074084997) (lf 1531963) (lf 3244315) (lf 8191327221019652587528)) (node (lf 10403111059) (lf 1663051) (lf 16644137066) (lf 792721502327144480)) (node (lf 87971467575436) (lf 136354476007636) (lf 136351925010490) (lf 87971467575436)) (node (lf 26391299309604) (lf 62129856929895) (lf 666607518621007880) (lf 26391299309604))) (node (node (lf 106507) (lf 4362469408) (lf 3285391) (lf 936825693676224524)) (node (lf 14295408773) (lf 6375989319) (lf 136349911744540) (lf 936839988938145830)) (node (lf 53328528777233) (lf 12913153249393488019486) (lf 16643866696) (lf 53328528777233)) (node (lf 12953460911) (lf 2023603) (lf 720650714149552136) (lf 12953460911))) (node (node (lf 385055) (lf 55531042054213) (lf 98963160465419) (lf 882786897804951572)) (node (lf 14564139157) (lf 5839167571) (lf 1116998272784269364) (lf 999907981276201030)) (node (lf 2886000675) (lf 123709622460577) (lf 1117019166055645274) (lf 2886000675)) (node (lf 1482805) (lf 136905708208312) (lf 765686707604766728) (lf 1482805)))) (node (node (node (lf 1597579) (lf 12953526455) (lf 3260687) (lf 7969876220142187741192)) (node (lf 3288473609) (lf 57730333745223) (lf 16644137046) (lf 972859989864153110)) (node (lf 8043618171440365453450) (lf 118761551593620) (lf 1117019163639726134) (lf 972891875701358672)) (node (lf 96768164659336) (lf 1108016365720846502) (lf 630578721601978376) (lf 96768164659336))) (node (node (lf 73735) (lf 32438948806682) (lf 3162407) (lf 7305586270103599759372)) (node (lf 1220629) (lf 981897982089117834) (lf 1116991674103791644) (lf 882793494874718240)) (node (lf 6375612447) (lf 51683154083866) (lf 1117012567240949824) (lf 6375612447)) (node (lf 3288719399) (lf 131407076245678) (lf 7231799291609604079624) (lf 3288719399))) (node (node (lf 1155211) (lf 12953452704) (lf 819740903416971292) (lf 936825695286984716)) (node (lf 117110136348821) (lf 13893198023) (lf 136352327270444) (lf 891809487940730928)) (node (lf 15100813471) (lf 15101321375) (lf 1117015867118059604) (lf 15100813471)) (node (lf 3691421747) (lf 2023543) (lf 6494001586253917896712) (lf 3691421747))) (node (node (lf 1187975) (lf 47833655337027) (lf 100064886964278) (lf 891794097059708948)) (node (lf 14564139145) (lf 14295916739) (lf 1117012566435643444) (lf 114361558171728)) (node (lf 15235063971) (lf 123709555343520) (lf 1117019166458298464) (lf 15235063971)) (node (lf 3557064724) (lf 1949918) (lf 792708308187611144) (lf 3557064724))))) (node (node (node (node (lf 286739) (lf 101167217803412) (lf 3318163) (lf 936849886690279432)) (node (lf 1302663) (lf 113263053914246) (lf 136351656796214) (lf 7305631311597431685142)) (node (lf 50031738724379) (lf 1744981) (lf 136351522357300) (lf 7969885260326791331908)) (node (lf 12148056227) (lf 15504007331) (lf 16643915876) (lf 12148056227))) (node (node (lf 872488965) (lf 136902151184565) (lf 3162391) (lf 891787499989942280)) (node (lf 14027071633) (lf 57730333745221) (lf 7114358795) (lf 828755800259641370)) (node (lf 15944730714125) (lf 53332287348821) (lf 1117009268303364154) (lf 15944730714125)) (node (lf 32438747504683) (lf 62129454227529) (lf 828743704423596040) (lf 32438747504683))) (node (node (lf 1237127) (lf 102816283967642) (lf 3260743) (lf 720652910354235404)) (node (lf 14295408787) (lf 1712325) (lf 1117009266290098204) (lf 909828290939273254)) (node (lf 10805829787) (lf 122060489244826) (lf 136352327663680) (lf 10805829787)) (node (lf 16040468655) (lf 62129789599792) (lf 6125012661583527231496) (lf 16040468655))) (node (node (lf 80999653353768227677749252) (lf 14161584323) (lf 7113900043) (lf 828750302298767380)) (node (lf 819742003734659206) (lf 16040845519) (lf 136354475016236) (lf 111063023042622)) (node (lf 123705863938193) (lf 53332622901280) (lf 136354072313942) (lf 123705863938193)) (node (lf 12148170915) (lf 16712130791) (lf 7453232278088559411208) (lf 12148170915)))) (node (node (node (lf 1597573) (lf 1107986675685277846) (lf 3293449) (lf 882780298319216648)) (node (lf 1695903) (lf 44535120453701) (lf 16644104264) (lf 101165136936982)) (node (lf 102815008792731) (lf 46734747664404) (lf 1117009268034928694) (lf 999906876395864132)) (node (lf 10846928735012479320070) (lf 57181383442500) (lf 5534653800828964536328) (lf 10846928735012479320070))) (node (node (lf 2483200005) (lf 1581241) (lf 3293463) (lf 7969930263337716285448)) (node (lf 1812127763) (lf 48933703852041) (lf 126450951569419) (lf 738678306798600224)) (node (lf 88521223397517) (lf 15101272277) (lf 136351924912186) (lf 88521223397517)) (node (lf 95668988559498) (lf 60480320782378) (lf 7674512142180183867400) (lf 95668988559498))) (node (node (lf 1188959098322862084) (lf 4362584112) (lf 3277151) (lf 7674593209172499939340)) (node (lf 12147990677) (lf 114362766885004) (lf 136349911646236) (lf 891803992664358950)) (node (lf 1318945) (lf 53332690034775) (lf 136354475016264) (lf 1318945)) (node (lf 1450033) (lf 679987) (lf 7231844327605877866504) (lf 1450033))) (node (node (lf 702640716170477700) (lf 15235342531) (lf 98965375221812) (lf 828759098391920660)) (node (lf 12416458901) (lf 15101206673) (lf 16643915820) (lf 107764488405060)) (node (lf 123708011454609) (lf 123710025179345) (lf 16643866710) (lf 123708011454609)) (node (lf 12282388627) (lf 16577781943) (lf 747672311913824264) (lf 12282388627)))) (node (node (node (lf 1597575) (lf 12416639157) (lf 3162383) (lf 7305793433487435923464)) (node (lf 3288473613) (lf 48933703852103) (lf 123154362794070) (lf 7969885235038023893014)) (node (lf 6862900449933387776138) (lf 118761551708356) (lf 1117015865104793654) (lf 972886378143219782)) (node (lf 8486322024707295297670) (lf 61029942616135) (lf 7305541231908302716936) (lf 8486322024707295297670))) (node (node (lf 10000375941) (lf 34638576050203) (lf 3277083) (lf 972852293282758664)) (node (lf 14161207443) (lf 12175256455500754599946) (lf 16644104304) (lf 891800691847708704)) (node (lf 86321998758028) (lf 1794139) (lf 136352327336000) (lf 86321998758028)) (node (lf 26391299309580) (lf 62129856929871) (lf 5903633718300100444168) (lf 26391299309580))) (node (node (lf 221195) (lf 106115288670369) (lf 3252619) (lf 7305793435686459179020)) (node (lf 14295670933) (lf 14027448519) (lf 136351521865772) (lf 792726997066711082)) (node (lf 53330676293661) (lf 12913148743045081579550) (lf 16643915848) (lf 53330676293661)) (node (lf 12953460881) (lf 1859763) (lf 6493992579054663139336) (lf 12953460881))) (node (node (lf 647215) (lf 14295802051) (lf 98965375549492) (lf 7674737328758622568468)) (node (lf 12416458889) (lf 6107603027) (lf 136351522029620) (lf 108864000032838)) (node (lf 11208532131) (lf 123709958062288) (lf 136354072445018) (lf 11208532131)) (node (lf 3557179428) (lf 16510730462) (lf 7305676339897124077576) (lf 3557179428)))) (node (node (node (lf 1335443) (lf 1515703) (lf 3293455) (lf 882780300735184904)) (node (lf 3288604689) (lf 48933166964745) (lf 136354072715354) (lf 999881587628425238)) (node (lf 8043618172539877081226) (lf 52232775720983) (lf 136351656525878) (lf 999917871512141912)) (node (lf 101166211170440) (lf 1108012517094375590) (lf 5534689829625983565832) (lf 101166211170440))) (node (node (lf 188423) (lf 12550815914) (lf 3309863) (lf 675616916899020812)) (node (lf 46732801187861) (lf 14027415749) (lf 1116992773615435804) (lf 7674737335355692335136)) (node (lf 2080595991) (lf 50033282596890) (lf 1117015865775882304) (lf 2080595991)) (node (lf 7449485359) (lf 62129856913489) (lf 7305586267904576503816) (lf 7449485359))) (node (node (lf 1269899) (lf 106115221553312) (lf 85770967367708) (lf 999876090070286348)) (node (lf 117110136283269) (lf 14966972619) (lf 16643588140) (lf 909823886718648368)) (node (lf 123708011454623) (lf 14967070927) (lf 136353669742676) (lf 123708011454623)) (node (lf 3959857203) (lf 7986798679) (lf 828753600028393480) (lf 3959857203))) (node (node (lf 1302673) (lf 56629748359235) (lf 981884783653765174) (lf 909808495569223700)) (node (lf 828750302433935496) (lf 14295916691) (lf 1117015864970575924) (lf 118759604682840)) (node (lf 11476983971) (lf 6913040483) (lf 136354475098208) (lf 11476983971)) (node (lf 101167217918116) (lf 3162371) (lf 101164197068808) (lf 101167217918116))))))
set_option maxRecDepth 524288 in
private def p13386 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1142d98047029e04043d5836f0f411eae022879b0f431e842d746158f2a18543d5461b8526186a3d5c7a706c91ea607a86068de71bcc159829f0ded1bce37982a10dfd1bbe37782ab052a1bda377c6eb05421bba376c6f1052a1bb222dc12908b51e9e3ca82eb096d039610581c301c91856195849a82fb05f410586148f4b0bdc185445b80d2116c06147a38096011430182990c191e8602580450b6a0a642d5422184420fd23cfc04b008e01142e282990b7d1e7602580450baa0a642e8479b811601f4178479983ba1e5e17a840e8f2b0f9411983f2821702b4093810a8f270fb41fc434386861cf205bc0b701cd1e46059873c8f1f0d641fd478b820e08f23c4c10706791cee1f283f08db30fac1fb46a784ea1a8e1c0838e8cc7086439a448387da0fea240c3b507060eaa22ec32f0ec504c6098873b091104c6117845d0e5604c223fc22f0e5504c622e813108fe1dfc24f447f88da1a8c23181e1020e08f425a447d830a06d222ec73b08da08bc25a84b90946021403d82f100c21174175849088f70f841c183d088cb0f741fc445d83561b621fac3e507e504c6117806300be0fd4240846508fe191c23d847d02620d341a4413180ba017c19382f506ce053c18680bd02621174091866288cb017402f84650f161172232c1070f1212021fac487045e0fd4351845d020e120c23243f5845e018c02f847f06960f4c19983f48907018402f86a70356120a3c6c16d02051e2e0b081348f131d4c23e478783ba07e2351c05d00be1a8a3c2c0bd026d1e0e0c28748836706cc0d886508f030e041c8477f80c6017c1ac83488d4705a409a464780c6017c3234669817a07e2323c2fb069518e61a6833c847b06ac11e423b83c208ea1ffc63907fe19a409386468c7318e4351466380ba017c35086410252198a11dc10704751df60b0825a8ccb092412846438032020407346398cca04a432143ff8246049431c4239835608e2020c04102e60ffa052c0a5029202423bdc2f706791de61c08392849f0744127451986fe0e0c28c44178802102a01fc03f082d1d0e1c283ef07b50b760a580b501cd09ae16e826a81cb04ec3a180e48eef07ac11f472b86661caa3bac16d04b51dce17a832706191dc61bf83908edf08c4395476d819e08023b5c0d7044a0802146c0b3022d09ae135828c8ed3015402c8767830a06e23b2c1d105d60e9c1e4476385f60c623b0c1e504891d7e17d831a8ebb0aec1a2425f822a0d1a06dc0db0635059e117825e82b7059c0ad80908eb70ecc1fe475987660fe2257c1df047905e60bc81ae894b12bc25283b180b601641d8441b8446081a1d8c3810761001620d800503211d5e0e3875585b60ef23a3c3430d8d02e605c81e5022d1d160a1820b01c11d060598147025a045a08dc117023602ec1a24405880a0642373c33706c109be137826d07b5042602c81c1021110fe21f86e68e7f078c0ff40b18162039a21cc15900d2104c21c472985c60a2a22dc425082911663a3815888af0b8c143445583c208ea229c0e3084e1082033c067082a1146206804e8847108c027426984d2099c1ed42d383ba07da015c04100550a161698284889f04ec22844078276101a156c2af0559042e02b810a821b015c086406780aa019a071c03f01c5039601f80e481c300fc07042b780b60ada034c05500d1002622b8008884b115c212418f88b2063a1ffc45907fd112622c84488887110c229440388aa113a200c45b0801002620180088803100400443ff87fe00220c0c0610301072603081c8832f01240cb41af80c206ba073c04701cd01be02e806e8d8f017c394411980be046208bc05f022d047602f811c8513012c144428b80960a2a346c09d0e890a36025828c887f1b1c105868c880b0024202843e88a302ac070441d83be0f4219dc33b07a10646020819080f3107403c444b83aa0242220c20b02f9013e01e804e885f116c225441780f21d0407142bd80c60af2000c20b0001103e1f183d0880f00f4071418f882e01e2015c4070321000e1058002800f00f4015804e8007070c000c03d0002114421f818f000e000c2204001807a103c21780008867002403c873f0801106620c8078821308dc03c843302111d4e17c834f0679101622884048ea3077c0fc474f843e08323a6c16904b91d2e0ef823a81470bdc1e84033814600ca01bc07f010200da3a4c1df03ed1d1e21d840d88ae10323a2c0410052013a209c45b082500ce02e803300dd106e20d8078850b099419182848003013c00080e08e871d0403c417d82fa01e2215c45708551d062158457083505f620e817d01c1109e22c8426886f115421b443d88b210f2219c4330e7f116c20c411b80be046a220c0e1009e108e21384590811107e22d8422880f10fc03c8407083d047e02f80b5023d074e0e980790882116420b4037806e01ba39ec05f023d1cee1f2823107e51ce60e7824e8e6f0bd4186473583c608020bdc17b00491cce11481e501ae0802398c3e507f11cbe120824303e206ba0c0c181039606ba396c16500d604d20e4c1c9035d18be19482f5061510b6216862f0532188a216c2ad0c660a7431042ad855a0a5c313428780960a1a0bec455085905ee0bd817d07b51cae1f283f48e5302ec08c472785fa0bfc012472583a20f22391c1e1049208e2390c1d10369) (ReplayFast.packedGroup 6 0x5420586ef0d921a3c37e80ab057e1be41328175035e1b6a001c1450646038a000c04b0142000437780a10096000437b82b1058e1bc2000c0030142012c06181590c12056407280a104ae02ac025804900020acc367868d0812109c3a2870284af012c023860a82b303ec001409d83a20952000c09d0096012402386970d9a1c040de80008187095c061414388060a9415587128187022403e81d88007028406180030096056436040038096192404980470d0e012435886b70286000a0acc2b105561afc16486ba8187030c3d380a105620d54072809b00520c7c02580470d31030e1aa81590142039402586f1008e012c34a813b0156026c0148315009e0abc2058363083e030c183861c86ab0564072807d0096002c090812906aa01bc32c435581ca048405082b10252012c229865a863f04ec15742ad8f4e11820acc1590276028407280470096026c014869905561a4402782c9081618f4209806882b31e6c05080e5013600a40ac8451087505661b180a10136056402580e501420b2c09482c70cae0aac32d40a18096011407280470c0616fc05582ad063e174409d80e3085610ec1aa80a10c42128404a849289430d8c022804b008e16fc09d81590252124e165859681430d8c022804b008e16fc09d80ab01c610ac21d807d001602840ac8121025201bc2cb445380fa002c0374069825201a20bac05902ea1002210c02d00d30254034431f8096011418f80fb0c450c7e022804b063e0c1c18486850c2d0c7e022804b008e0c9405e808700260c7c210859708a6172408c812f0201114e022804b017a0c7c210859700fa002c03780450096011c2df80ab027e038c214841f0842165c09080c300620b3430b4421808a012c02385bf015610842e4813f08a610d2210c02d008a012c02385bf015601242f280870026046409080c30842109c25b431f864a1d8c24942ad808a012c18f862109420ab43114435805a049c0614425884a10d2250c4a106a912de3a28610887304a421c431f86aa039405e831f09430ccc02580450c4e12dc1d384aa863f0c7c02280470201116e04a845a863f011402580470b7e0dcc1ba8625063e188a1aac79b008a012c31082858f2a1e9c25040ef8096011414280ef0c2d0a1622c861f051e18ca077c6210546189a072c28501ca012c02280ef0c02180a077c28501de012c022835501ea16aa22cc2990c350d56072828506aa03ba223c047008a11162de82930b890d561aa8045052603d42d44355808a03d42da42af88b2013a142c35505560a141578679009619f2157c0e5055d100e37a870486ab012c07282850dd603bc07a8672855f012c377428581ca012c37780ef01ca0a5415080f50ce9039630a80ef01ea0abc2d982d501de012401d8677088a167c191828505421a0433682bf05920dd433f863b0cd6016c04980e50ce10a16191814506c60b540248045007616bc2d285b5057e0e642d68285088e100c1aa459f808a011c2cf82a10cc1111633b82af0b66185407784450542022c03e82f10d01111602282d5010e0124023803b002616bc2cf85a5057e0b242d682650b6a0e641428445085e0adc19b83390b42046407d81388cef16cc022829b053216d22d9c04b008a0b1c33d86770b6616aa33dc6150cf303d4077463783561c8a30ec2330669185616380450c2a18743d586068c3b185414d87a28c2b011402586030e221bc2306c15706d9182e34b82b30d31182637082b30dc516c6119849a892f0a74153861681df012c02280ef092e16ac2d8829d0b69125e077849705420a7c3414497809619e4159867c81df0abc18a804b092e1bcc1a6808b00fa03ba24bc34d011601f424b80ef81de0de41784497809601143018609053a183214bc04b008a187414b42a985521c1c159870885530aa433d442d852a0a8414f870c862b012c0228315055a10b43058620885b0a7414f8632862b0c5430a860a862b012c022842d0c6d0abe18a8497055e0a6c150829f0e3a0a5414f82a1058e1c3230ec29f0c2b0a8414d871c855f0c5424b804b055e0c5424b804b0c2a1c5c15582c70e0d185624b82b30c2a0c5430e837300961b04381804700961a6409d809b0092000c367461d80961c5415987188c17012c15740018286000224bc3150096011424b842d0c4e012c0228297885a18dc0258045085a0a5c31942918c4e0a4430f4497862a012c02282c7092e169e311861d052618da24bc2c70096011424b8617054e189a24bc04505220a7430f43158c2a125c02283150b4e0dbc07a860a8b4f125c18a85a70dda011407a860c8f4307ac12046ed808a0a643d445a7862a169c24b43158c2a125c18a829505560a94139804b0dda0dbc38c46ed809603d437643158c2a125c025831506de03d43d086f10f570a8437e47a180960a6c388c2b10ded1bd61588708862b012c18a80f50de90c561508711062a1c3a388c70f0d0b005c005827a8c03183414986008c2b18542d1467b85561c5a2d3c04b008a03d430142af8b4e0abc15887168b4f1c441598712892f012c02284970b56169c33b85b3856219f22d3c4970c2a011402585ab0cf619f4159867906de168e3ca84a0892f022c03e849705360a8414f86830d021a141b782f0892f01142d980470b3e169c30a87a10b4603ec2d88297064216bc1b984968f43)) (q (ReplayFast.packedGroup 6 0xa0c1cd413d84ea18ba09dc0bf0f0d04ae05f830c82130f2c185410189aa02fc2b240ef84ea1de2072c3a70d4d038e0ab80e185d60db2061c1570255030617a800280830ff41fd83eb008102ee1f283fa815b0cb4193854a81570f3c0fc40a183960ff204fc32d09ed02560a08108800b0254002403b85d200ea04dc0ad0869022e150845880ef10b4154407587421dc2017c14d005d01ce067866280e305343a3405581a20c6a027c055009d01a61ea823e80b705b41bc405982d20dea02ac0550952129c02d8059075e12041d984a500cf0fac1fc40558ed2015202bc1eb041901561d88466809f11d41d8847080970794120404185c2072c1de403f874e0e942c1403b8536050a018c3a1074e154a009c027002500be05d8342805b0bec1a3402b870e0092014c17f0391004e0498066801708b41f9400982ee065a003c057015e04fc219400383ba0f42000c0470002000c0038009053e0a8434e4009808e01142e1829d0b89001e02380450006012c0008007001203ec2db40098542011c07d8688800f001c02380030002002414d82a10f361a6a004c0e50006011c02280090b1e04a40a78007017a04e4156879b0b8100260228003008e00040048045008e0b24222400780060004072800700160a841b78375008e004c014813d0d3d00a6023868880270a841ba80470d120a8414a804700261a4c02382c90c7d004e04d802906c604a4157400b800e000c00082c7088d001e02380450006001c004c79f0b81001e0008003008e0a6c150869a800b00b421c4003800a004c001832f0d09000e00080e50096004c0018005000e0a1407d80ab008a00ec00b800b04f60cbc0048031058e18a42e9805b04ca00ac038809f0bf6066431985d9073200bc0b98404805704ec168805b0156011401f85fb033218cc2ec839902e600ac0e18612807f04ec13282d100b6022c0438045007606f401f8041064610bc31886e7056d00c602480450bd20b242c840098016005c13d830701560124022802d0012116c2e64009811601f4022803b00120bc42e94009805a0154055813b012a002403440078026001415f8003009603ec07280ab00020124022803b058a00c4003804f0bd2174c09d8129012a1084004c415082610ac02080e300ee09f4004404f81ca00b40018013009603ec04c879d02761e9c21c40078006000402280068063011402a80078b320a642ce40058006004c02580fb01ca02ac0008049008a00ec003804f00ea0284002813b058600c42f185f90b2a06f404f81290842104c0204031858604ec05580450076098c0188293018201dc0398041082601a42ce40c1858601142ce8049008a00ec00485ee814300040098003009e01d4003804b01f603940558049008a00ec05082d10182178c2e785f90c1e06f409d809f0881030602282930baa0a4c02285fd0526012402285ef013e04ec0558045007606f40be40a1808a028201fc13b013e00fa03ac07500b6011416180a18c320a4c316407580aa01142ca82930b39010621480410831013e00180ee80830a0407140078096022403e822f03b1001602285cf05261752001c013009603ec000829505420014001800705921af2003c00300020a84009804b01f601243598003000203940148013009602ac00382a101f600ec32580930082066435740078006004c025800101ca03ec00382a10d69001e055868d0812109c3a282a10d71000e002800105420a5407280130f3604ec04d802901560d8c1b7804f0872001c001865e809f026c164842300061c3a003c09b0845001600080e50052004c02580fb014201d404d8007000a013c14d829500921b2c055808b010e102421384490006101c369827d05020b141b086d1066e0ada002c00501360a8414d8295005202ac01d870b0d8a013c0b984090816109c16284070e3609f402d8400800b00ec002829b0542066437240058276026c055868d037a10242068427087a101c14182810009001e14d82a1000e1974150829b00921b540c1809b00520302003c09b05420a6c01480ab009200ec00386d500821b12003c09b05360124327864d000e102421387450ca903060278129005202ac01d84090816109c20f844f018208240fb404180aa010203ac29b05421b0a020c1730082001c13e8416808305cc02a8093000e1024213843d0082038c13f8075032102861b180fb05360a8403e800b0d860284090812900de1972050c13b013600a4157401380020a5c0728045017a011c08080a106e60004009804b01860004150829f0e3d0286000804b0142030e19185b0814300042d18013053e039414d80bd008e0114080814f06d5004e0008013064216c4025401381ca02f402380450202000414b800101ca1e6c0558087008a004c1b183730c6a051416a8323000610c40b1844308be0d4c19b81190b96049c19c859b058618aa025c045009602843d186068143011402580010c0203940228047009616ec05580010592164c01682bf0c0a099406184290141030e02480450bbe022401d801502ea06bc2f940a18096011407280490bbe011c2dd80ab0e8a17fa004c02d00aa02ac09d8069012a1054208842b0012063c0c680e080970004025829b0542028404986ef0dfa0b2432940a181ca00a4027800105420a6c07280290112012c02480470076) (q (ReplayFast.packedGroup 6 0x5e1828065002e02241ec8319062e036c13b82c7042604b41be408980ca103404f823f002a06b40e583f907a60c5c06d82770111005600a806d06ee0df41ad815a860b01941978016858b141c1d384f6835f0e8c2c54015802a06ba155c3c503fd005e00b82ab05890b0e27082c309f10b160f581e507aa076c1ec830500ca097c1d883fb069a0414162811106790c1627c850509f613c41c0879685870824287425f86b2097a155c06507aa0aaa0a0c3b502810aae19983f084c713bc0c2850681df139427e80ef0a99043e082833c813f043c1204017886a0aac00b83e504c604441f283ed07ba027c27684d9055b0e04001409f886a0f9413183ed00ca10340c28241020a043c19e833f069a0ad415682730142027c10484848143028411f42ad86161de42b142ab855a0aac00b83e507d6141426b85030322141a155c065055605a4111825a8557005c1f2811107d60f9415584ed09de13ac1da823f034a10b2155c241020a01941f583e5047e0694155858d067a0d343ad842c85570b0c0e88255067a053c1a683fd06f6072c3aa411185ee0aaa00bc065086a04442068016858715140c88542855b10d40328111081a098c00bc241002e06041fc4269835e08fa131c3e507d615dc2bc84e50aea06461d083b50361005e08783d3060a005c1348271013e04be1d7823e813f01b4167812f00d60dec1ad809080db0bbc176809080d30f64218406587160644036879509da01a403283d9013d0646036806503ca04de3ca850480db0e0403281eb03b61e54159806d09b2138c21184e480db1e5403281db03ca07ac1c0806907b20acc15684f109f60f8c0c884fc80570e1401540658f2a01b409b8263026e1e54036806900ca139a122c2c3004906e613b831a826f01b43ca84ff00d2037408ac229040103ae117825a80cb1ddc06880eb034a04e40328766813f06140fe81f7017a0f3409b831a80db10241a981150f2a105c184806d020a06e2036c337013e09140c284e305f201b204fc3cb0702027c2b74245866e0b4c20741b98f2a105c08a8309048a06940dc838106d6061426c842709c506e627681b90a3d0dae184879507021e041d6836b05a613621b5c1b507820daa184c79509ae13d4283876509ed04561a98795082e090408a8308878b061c0c4802480d301a41c5c7950af60ec408281150ae61d4c2b542e985d214121b5c50704121482184c2c509f906c63c083c5036210b204fc06d07021d4c2bb406d86e6100a034c41900d21e542ae87950afe15a427f806d06a6145a036c2f507020dca034c43308321e54036809f00d20c9c2b784e3030a1de418481fc80d31e5404f8353058a0dac3d28381071601a21b5c2c505ee0c3405e836b05a60dcc0c284e286d71444207834f020a0dac1b3409f89f613f404f834f06ce1dec3b9814f062b0414208406d886610643ca81150f4210e418a8795083210cc21c81150f420e04036818509c61e6426c406d8f2a04543d082d3090e121421a83d900da0d2a21cc1150f4213c427d850507c60bd41c083d103b610d2219c4190f2a10ca21ac115048110ce2ac84e109f206142198105022a1d4c2ad44338f420b4c287440f8a22100e3a98512856704541d8405783d60acc02b406d822a0aec0368402837306140dc437383ba103a0fdc18500e906360828132819b07ec1b980cc826f09cc1c940cd81a20632036c0cd00da04da218c0db04ee100a216c381075910ae39882e7017510a61d18770884f0774211c2f9081d108611583f4883f0a0c38b4227844e0fd220cc1e5082f08a43b640c187060f840604415876a104e0e883c4882302f4099440b869a120a204c22f0ef9084e1208243042607c4044421380be004420240ad842602b4204421388161572044c0890425103602f82408817153c1948568881315641958548880f0e0c1da83ac811302240d744058482090c030840284af017c03082428427100c012811182220902075c3ed042608fc0758256880707c40f980248803017c02e813686a707ac1f68353047d0ec6121824100c20f541d8419983320fea1d8c72f04860ebe0e583f8842707ac1f682b304250e2617383f8830308fc0c083da870f034414e434385e60f3c1a1420f87de083a1b9c3d306220fc2142c28503ed0b961728286868719a418d41fb86620d0a0dcc1dd03f606e4032878486d7053c099427d83a209f21aac1d1078d01a6169851e80830104034435380521d3a0ddc18303750d0e068831c863f0cc43b7431589da0ba6104851e85ab06143bc42ad830a0ab2162c51304121392161c3ef070e0f6a159c029047d0ab60fd82ad07250abe13986a28387087c0e142ad84e602f418d42ab85f21562154c2f7053f0bd42b3429d82c204e214bc38907a10a4e13a830a838706540e1428583b608fa077c18501dd007e08c801f035d0a060c2878084ff0c9439d427d82ae0952108c3ef0421098e28b820909cd095e0148056845b0e8c353420f832a1d3a104c18505a50726170809083870fbc02b41bd8f0e145a055c0bf015506661ea8240815702ac187406980d20fea0c8c2f907a1063e1d3855481b709e406d418d86620c620bfc32f06f105f63a0837882ef0004247417583ba07ea0b9c195041902d6107814b016a0462053c0a705e105661bf8002828b0dfc1d0838e8283) (ReplayFast.packedGroup 6 0x12403e8087058e168c07f806f0172053c0bd848f0956126c1b68367072a0a3c1528351069e17242d5809b0b2d05ee1cf8030804f009c319817b0e25004e06b80128077035c3b583d90631009e01d80270c4d06be3b583d9037106a629a83a70a49063e2c2818f0b19069e1ed8303060200920d0c5210a8e092429a419d8b0215c4193856482e301fc04782f0815302a417840a589060854052415d87aa0f5c1ce414b87da1e3a0a1c273068502561758094827f041c085411f80621bfa085c24908a9035614382e305120b9436c40c7818e035401240278532009a010c2bb004101160a5811e806b011401a40098012068204dc10b084a026a05bc21d024902c605b80b1063104c60c981950779049e1fe80fd0eae0972092c0a507f5045e1d7839082270cac008410d87d60d6c1dc83f6814b096c12c80a507f103f61f583fa810301ec0408170807b08a406b831907b20bf417f803c81cf078c089824481a702cc08c403f84de0a22018c031007e161c01f81ae815f08a404f409984f20c6a04bc1e30432034c101406380c601240e681c8812b0ed4049c3a5078502160128727037100c62a880310aad01e61a382bc80c30b7c13840098012068a029c539098602fc27a404d87fe01340938666809b0934093866e808705741bc403d878a080a013c29b051e187a00ec0dd0801006e083813480270ba40094011869e0d92006c1ab0859001e0038085003a0a1a003c00d0022001c10d8052802300341e5801108421222008c00d00260044210848a80270f2c0984011800e020c00d8197001a017c0088421090e078412480430452121c1f08083000e006c0cb864300c6017c21f84ad06fe0cec24f83d105e60d2a008c00d000e10842594007801a1084008804d001a004c1e58643090e122401e808300f6018c02e806100be04c4236848b049212e40ec81d10d521b5c36e86510dbe1a2c0d481a705a209940498027000d004e1e58489042e06540d0819f08da073c0c181ad096900363ca8013001a122c10e822b0f2a014e08b84b280970e0c1da81ab07590036125801300221e54026808300f612e40ec800d09660e84256400d801a006c0ca819c8027004c00887950316122c25c806100be091c23683d507f20ecc1aa82b10921004e3ca818b091612e424384890492004c39c824900be01e402586a8802700443ca818b0916121c2448249097211e4029801300f30744236401380ba018436b82d30ca206cc00940538916092439c404b88f2041c24f864702761252021c6ab07321a9200cc2a1028500460088019095a12441d384b880331cec07e83f48023004402580190442045a00cc2210965004602580110106006c0cb806300c2006402185e7048617c41cb84b080330064021c3990085006600c80438f2a12ca00cc0190102020c00d81970086039c2dc40438106006c0cb80630bce0b4402e859100be171c03085db008602140408053015e04fc15b85ed0bc2070411b8323064217ac04a8361066e043421b8079012e02642ee87570bd102561b783710bd2173404c812501290c8e24683a309310ade02f85c7027e018c2f3826505a20c8c19c8357089a10bc15b42438bb60ea42f8422b87de0f320c5c2570261012e030805f07d6012c3ca822b079a062c1218130831707d40c543cd832a0e7c1eb820c845707d4117818b891612e4041807b001a006c0ec846d03160cfc0e885d680970fac02583f5045611cc23b83a708dd012e02f84b508f2012c1e6822302e604c21e6c48b07d2085c1e643e980be012c2448061090e09242fa81ab08d90f36041807b032a07640d043cb80c2017c3b040118f2a017c2e480610bee004400e800d0c22101411b8488822f12b41d1849080430084180834b022e0d121d7c3cd03ed0dae05f84c48417133405f855c83331b24347820b0dd105260a48147033109fe21580bb0e6209fc12d434183561c82138c27106820af20b9c1e302e5029617380a485af05341204141874a0502093c2d7024e0daa1c5c2170e7d0b5e094836a81130f4c044428b85ae0a2a1b5c64502461902093c1270d410cfe256846d030a11e208bc14d022d0cce197837c86130d641a3430581ae081a10dc21b07d20fca174c2150e690b1e0238045058d06760c5819c85ab0f5421a42c782c2034407f4295820e1d4a0bdc2950e1500d601a817a85870b1c16142cb87d60eec1fc42c78466147a161c72b0a3d0ae6197831884a70744129429f85720d1213fc259014b071c052425f87f2071c3a6405b865e016a109c35906f507be03b85a6839708e42b7411383c61d0a00bc113002d06d60f28200835b06ac0da4135835612ba087c10f09ad04b6088829f0ab5043e27981ab0a090326064802481df079c0f48024814307b40f78024813f033c103408987b20832034c1ef0419005e1818346802b005c192806903d6103403287770f26027c0e5801480d3005c19280a1035a11ac23680ef011201a41ec831681df1384271832909bd028620c8017035a0ba40328325042604b416180a107b2097c07782cb0222058c1bc8135069a043a050c065064a084c09681770586103421a809f048201b407781050142044431c412d825a0192109c08907b20c5c0bb827300d212d416a8478835b09fc00b412d864a04b20adc4eb030a140a096c16306f9)))) (q (q (ReplayFast.packedGroup 6 0x492012c22901ae021c01883050306061c0c48025096a01f423684b3032212b20e7c2830d59049609283f8839b147403a8520815302a403e41cb8ad6157c3b9857a839314c42688575027e14720e3c5410a5e133c28d8573047614bc124851a838b16142c3858302fa101a0e1c1c30a8105f60be85848387146c2c2852f0c6e13a20e0c4c9098e04f426741bb861a06d6287856309c218dc293401786b2005c1ec83d50369069e1c9877906fe16220cbc1a7032d06e61b883fa8363151c2a081b10a8506d60668308807300e400240e981d2067a0c9c3ed032608320c0c18101721e3c10183d30e820c220d9c24101a6023413441b18a8a064426e41af8ac61384293850f0c6e14e20d1c36f05820d12077c0ef0405063e0ab825282fb14bc0d584e8824b071c0ec411f874e15c206ec0dd072903be0f381a3031e067a03fc5290396138a004c08d0012023403f81d881531e0403a8588814f0aa4186407d8b1a1e042c34077892a128c193849c807307bc03b8497014d004e009807c804b03bc0124027807209ea00cc019004d029e03b8290804b0094100407d80fa089c0548335015a08941f580a70df6047c2518124823f089408f82eb09220492053c17d014d047e11284b9024902a61128335015a047a053c0a9014e0982084c27502120e3a005c3e70015069e0e683f8831f07140cb40c983ca03220c0c3d50f1d021e17e81b8801f0f7c04340018302032420b8023001e0e1412083db00021b1a04cc3d903720262024c01d013609dc024409983ce009404c80ee83030b5c07e40c9845203240da417d85b20b6c36c411987d61e3a06cc22f0249026e06c8189030e026a06cc1ff040e0364077409b813603bc100408b83c21e2a020c3eb076201041fd83f9029a046200cc0190116185c1518620819b1e3c0664135820a04d208ec3ed02ed037e151830a81ab0cbc0b6837c804b037c01240c781aa0c6418b8277018d035617e80d5018e09e418e40b381660472065c48305ce1e4a037c2f500dd0096065802481cf0fbc0ca821f00d2025c073417387760ee4048405787da015a015c02b0001059e180875c82c70fbc0b940978312025a081c16d02cd02be06b845c808b058c09980450205010e1ae8042807b0cbc01e4005800a02bc18f8005015e004c2a881a7092202da0a0c3eb0069004e06b8012815f060439d853703021cec2ab817d0aa202bc0a08031058a070c0c7850c828305040d3c50d09ee063e10484de82fb02bc3998004815f060439d853703021cec057818102fa155c2a7818f098905f6002817d015e1314292854b0a9a041c17c878902160d340d9417d85f61d8c184835902f906060028181066214da0c0c0050662155c002832f0302153c0c7c157013a137a0c0c0af098900be068802e82f70d741de83fc819b05dc39e402f819a0f4c0b0802f0265033618d82cd053900be01783fa815f02bc0028065014b03440b1832f014a04e2057c005019a124405740dd8ef2063a057c0af0aa203740bd84f681bb13dc3a48524815f0014042c41703ce07a406e80af031202120bdc18509bd029618e82c906f90016052800504ae0604118817a8303069c05681a7066a02940028257030204941f5811e830308bc002415183ae054208cc071023207cc0c041a7800a05b4075404186b20102000c001034d00d60008034818f0004063417b800209fa092c001024900f6000803c8057000401540e78002039a042c00101090546000844a81df0004077406d800201b2050c001014104be00083c48123000404840258002009206ac0010e4d001600287950a9100163ca854b000a04bc05680a505ea0c3405e80d509ee08a40da412f800a01940524005814a15440bd854b05ea00142aa84f707020dcc28680b587da07ac3d0821f0f1e02d2002c00105ea0d8c0f283cb0aae14dc2aa84c509be07440c8809d0aa6053c0a883eb025e0014186832506f20df41ae806c800b02f400281bb040905ee2a880150149046e05f873681ff046c1a440a58f2a06c405285510a92155c0d7834d06b2153c056854b05ea0d942aa84df035610b41d983bf0f2603fc0bd41af8aae0704241850d03c2152426f80ad0a960bd41f1806f035d0706241850d03c20fec1e984df061204140e041b38906143205bc3ed016d06c63ca852482bb102c3c440a58f2a029208bc185022d02962a4815d014a001c01881b30a1a137c2a88007006206c410482c4838308f42aa41b387d602de00080b6836300041f58223024902960ae85510a4a153405284f709be0a042aa40a58aae0bdc24880a50a1a078426f81af8aaa05ee1c081b107a20ecc232417786ba0fea0aec5490a9a149417b855102f6063c01885370702155c0bb850d032a137c0e881ab035a0eb40c1838d030a0ecc18784f702ba02f410b820282f714942ab85370aaa05dc286814182821e4a0bbc1e1049208e426f41418766104c26f40ff83c21432052c00107da029206ac36b0a9103260628001055501061fd83d300820d1205cc35906f1026e00080d90191021e1c1814080fb08943ba4047876a04da000c047000208cc247406f852e0c2a024c0dd06360f64100404787ea05da01dc2fb0d8d00d612b8124802708bc183876b083600ec009818907b20f541eb81e903060c941978331035e0f1401a80d5008e) (ReplayFast.packedGroup 6 0x156c27c85590a1e158c1c18426801f02b41f283eb00ee033403c80a70186025402f80730ad2003c2a7407387ca0fac03b83b5010601cc175809281070f941f580c100ed017e03b83350aaa017c04183a50e2d025606183e507d601dc03f8563012a1522061c3e50aca0f942c680cd014e0f941f5807703ba11ec17a8570814f01e406683e5015a0fb4287851f07ca0fac03b838307da144417a83dd01860b5420e850880f30f941f5807701ae033405683ed01a6143c06780a703be14240328078819f0f941f5807701ae04b406740d786fe0e0c2c240d3819a0f9409681dd019f0f741e840cd87ca0fac03b80010a0e140426b8191026d032e09b80c9845a13da062c56f00ba1dca061c511023612fa056c3e5015902ee2c382630ee102e6297818509e500661f6837b06b60062035c1650e5a01ac3c8813881670e241fd401f8762096401a825b03aa0f540a4801f047d01b616583eb02ee01b2057c22f015e052412d40af845e054412c406180c20fda054c7950a71013e02781d281470cb4084409f8f2a153204dc0390af5013e000804e813306f4045409782d60bbc199408d8002141a045c79509fd021e2a385810c1a1352042c7950a5900e608c803880c713b41da84ee807300e405c82130f1e0f4c0d1403982960d6405d83fb07fa0f4c1d9834506120ad416e814702d6018c0428039006201dc0cc82c30a320eaa01cc2bf06ea09ac07b8038810b0d6405d83fd07f60f4c1848147068a018c16e8377000a00c404280fb0331021603b82c30a42003c2884047808e141a037c06f09b1020e2aa82830add01be037851a810305bc0af82cb021a024203fc7950ab901ee19b82bc806700cc167407780f614c403b85430b1613ac0e885830002140c0ad847d034a0a1203ec3fb07f20d341d98369049a0f1a03dc0010a06160c0ad874880ef13ac03d80770a3a08242c140778002140c2c1815b00ee1d24298407b8002140a03cc4bf017e143a024c0490a01016602c84d680ef07ac20680b680e71e542a5406f830a000427840698076034c15c405f8e5209ac144826d0689017626980bf0ac5016627080bf097501360c283408093141c1d08502808b032c08e803d82a2040a015c2fb06be0a7a010c169024e016200ec751062a1d2a00cc10303ae07540c58090802f00640024013802614441ef851c80270f841f1856c801715ec26781570a810026046808f02f5000600483eb001607941e5800080170024005801303c6005c00e8021045200240ca83eb00d2025c39a80bd007a061c03b802a807b078c004819501d20842010c00905f6191c07340138042004c00b81c3035e02b400282750c5e047c08440258f020f040d64021803a035c3af8273002608a432380990406060c06e81c2803b005c0108073003a009405e8189010e02b403e40258cc600861148013003a008404f8183038606bc011c00504ea0372010c01d002e004c03c401d8452012411480d70026005c00e805f00ba01ec041846309160204010401d81ae026406b8114802f005c11481630011005e011801d002e105a00ec02300120fac114876d019e01140f4801c8047002400980230232009426e84c30a16148c29e808b0a89009607781c3036a009401e80e5000900f616184d3027e15da012c06f0a51008e0098229007a0c142368489091612e425a8183068100860ec804c803b06e406681328013108400481e5082e00240f28013004a00740d88229040207fc05e8183048204140e581890186160403a857c803b00240f283cb04520324100802303660d640b34009801201cc00480cf0012004c00e840104520804103809b07b2076c0c1802105760d2c08281c300fe03c403a851d021606c203fc53509de068411c858c804306bc15481c3036200840e6824900fe02a40d383e3052d0076004801d010901f6053812480f306bc1548013038e02b401fc2930009008629885090a4e14ac1bf83e101450026004803f0042052c03e80bd01ae01e40e54077893a125403b8736807f00240f183ed00fa02cc06b80af030600fa057c38b001101f63318008807f03c401f807d0852001203ec56d0ac201be09e8004807f133c2c185730ad6041c0028031007e073a004c009030601f40108013015e031406b812f0efe01ba057c0090306004c05780e300df01bc2a0854300ea151a037c0f1036a070c079858b0ae214840ce877107be078403740f380ea134428e84eb0afa09240c740f18a6214bc03a853481c702bc004818300fa004c3b1875f000a00c41928273072a1504267858701c615ea057c009030601f400980af036207140da81a700a309d4002400980a202f4114830500fa004c00481cb031203c429d853f0ee614e2078c087036a03c42b887730b0103c6079857d074203c2079c1570ee6138c288824904a503c62be84e7082a15fa03cc00500620cd4056828902121c5c2b082830ab1002605e8229060a0084009818106b20c9407980f106f606c40dd800905da0bcc146807901fd062626384c90ee61332092c5590ab60a542ae40878a4e14a43b9852c80fb009400980ef000a021c0e48005038201f40a282750a4e143c09f855a81df135429a81a10a4208ec2bc405184520142043c5410a7604f429c407d8a5e146c09f857280a3080c0f383d5032e004c077819b00a2)) (q (ReplayFast.packedGroup 6 0x641e4815502a60edc0df804e803b002c3c080088027004c117800304b2096c01a81d507a60f5411f802902f2067c07c80ed0631004e0008013001201dc0058031017600741da8018803b000403b808900e9006604883c2801b138c0fd85708007000c0008047001a13ca001c003001b007411780188007003400180850a4e00ac0224003803a000c006802b0082016c293400d83be00340fc802b003a000c105400d804600f4005800d001100f601581f509c201643b984e28057102400e40258a0e098c3a440238002159400582630045007600e8025011a04043a887870a6a0d4c2904025800200ac27c84fb007a009400e8001005612f427c84fb05ea135c040834d000209f404e808b02460cf403c402b801200ac1c0800a80570074012802b098e00fc03f827d09c100fe00e802b098e01e4088855906e6143c1a9815d0a4d00ae01583cf05ea07e400e80bf099100ae00e804b017e1324015803f0015012e0048025061e0c3401e805d09c601b420940258002007402980a9007a020a00ec02d004a0074000804b09e6002426d800b0172064403b809b03ed012e0008009008e002c3c1805109c1009601685350002141c3a4800104c6002a00ec02d014601cc00e84dd01460074025850a801b0614012800c803b028c053800900de092400e405180a2027a037c4d9035601bc39040a7814614240fa84db01720b4a051c0a3005a000427940a3800213d427885070492093c26b4045808a1dcc29440418082004a050c08b0f06139a023c001008d026e0ed820e812313bc04984e681130614024407d8016098c04d850680d70dfc1c9814504c5018e3c184ee803f007c0094047846a0122022c4c1017e149a009c07700160dfc000803100c611e402284fb002601ac023839a80c7002c03b803100fa01d40c28001067e0dfc02284e3002601ac031839a80fb000405d405b8a5200f60158736800705b423f84090122000c05f8463011200f402d807c8007000423c8003011200f61ad803c8123040c02d8495011205441ad807c81130d74048405b80b60d6c1ae822f017a022419780b10f19022611780bd0f2604c404482b8813f0e041c986a300d2098a04dc1750a41025616c86e6812305b40014081810202440a7800387f605fc00140918a0e027426b408189ae12f40458157013a141a03ec00307f50016151800480db0a9c002406b85060012034c3a70009009e13380268093141c004804900bb0ecc1da806700ed01260878009085a002a01cc4bb02ae1372004c001026e002c004818509d9002600580390a8a12d4004856f0b1a001403a813d00ee158c00fc06d01a9002600580390a8a012425a800900ba14cc117801f015d01760008749026d00e62c6804909a600e42bf827d09d900e602e8039009202d2025c1dd0095017628f800b000204dc10484ec807301a42bf803900ba15bc17c804909a600e402e8533020e1e241a6810b0906147a034c0690092134c0ab85330cca147a034c04909a6055c2b78483069a0d9c032c32b0009012e0fb8185001501260168533000204dc2768783001500b600a800a80430bec02e401b8ebe0172005c00b007201742b582f900420294002855f0652000c00d85410eb201f2010c00b007201742b582f90002140426780210abe04ac015c32900090086005803900ba15ac17c80210a5e133c01c805d020e006c2a0810b02ba146a010c00b00720cbc0218069095a031c26780010a02006c2a081f109d2161c0e880490a36091c3c38255034a04a40db400b803615ec010804b00160014015832b0ad500ae00280e10b0d008602e857b0ad6001408982eb0b0d006e0008501095a00ac297801b099e02040be8161004215ec03284af01a20632010c0a50042000c1ad835d04be01ac048401b805a026c02e802b0242000400d402d805614bc000850109d2161c032800505d615ac14a832b00ba0d941a68585026a00b2025c2b30a5e02042a0809b095a13a42c2817d0b0e019417d805501b61c8c13b851b00960284107401d84a2053c00e4081810215ec03282fb070e0b3402a408186c6026a03ec4e90abe161c1aa80df0825019627480030b0e12b406c807c80570004280808100ca12b411780af0032007e015801e810312b405b851b007201742b582f9010201dc06b837281030204075407d8a82093c03e809385d60012013c313004d020e3ca853a80f300e402e401b8b0a1404267852f003613a202fc58704c61e0202ec7950af2139404f8573074e000408b84fc8097012c03b4049843e0fb408e832f012e031c1fd81ed06b6064c0484019800600d2007c18509e9002600487950ac500263ca8001026e0174269800901560e340fe4009800204dc00480c50afd00261108001026e002405180048013132c09d85148007012400183e507da0fac03b800f007204b402f83dd000a00c4004828b00f200641b783fd0eae040a03cc5110ade0ab42b540198652107a004c00f00060fac004816d003101261f28001026e017c28083eb019201da001c3ed001e00e41f2812d07d601dc00083dd00f2000c27a80470092104c26b400380ee035c04180030a35020e03b815907420b0c28583b50826136203cc3e507d60fb402f807300ee0004065850080e7161c290820909dd017e007803900020f941f683eb00ee) (q (ReplayFast.packedGroup 4 0xc400780150002045c26d400180160004007800500ee005400683df03be0dfc001806b02860f42002c00f0002002c0098005010613ec294857109c601340044005800a003c00580150012001c00b828109ce02440328011000600841578054802f06a40348062800f000c0528005801e000c00580150012001404b8017000e0a042364005801e0004005800501420212002c013001e00540058065000a01a4049828100720db2002c00b0002004c04f805f000a021a00bc32f008605cc033401580020122007c00b002a000c1e98001001d0056001801500420bf400e832f06220064005800900060bf401083d9005a006c1fb845705ae0254019801680370ecc21681a50035007600180010016002400e831d04e6027a00ec003002a0bf401083d9005a009c00e803b04810076047804302e200dc03d82ce80370f6411f401980f60b8403040158002000c005800f801e0c5c139809f0011003e0098003065e0c94000802d0016002404f8273063602f407a8057013201f4049836d00d200e4392800f0f01004e001800100260fac004800b003200540a08041076203f4059814d013e01c43738273062e03d400d40198002002c00c81a900d2009200cc00b0002000c00e8263067e007c044802f09c6139c032809108d2002412584bb06da) (ReplayFast.packedGroup 0 0xc119800080070fd4000c00b000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13386 : (runProg 5 (evenMask 217) (s13386,get4 s13386 0) p13386).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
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
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h60 h61 h64 h76 h84 h95 h100 h102 h107 h116 h118 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u117 := (R u126 (R u118 (R u102 Z2806 102) 118) 126)
  have u120 := (R u126 (R u118 (R u102 Z2812 102) 118) 126)
  have u114 := (R u126 (R u118 (R u102 Z2815 102) 118) 126)
  have u86 := (R u126 (R u118 (R u102 Z2818 102) 118) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s13386 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1337 u94 94) u122 122),Z3319,(R Z6840 u28 28)⟩,⟨(R u71 Z324 71),Z1770,Z4344,(R Z7165 u116 116)⟩,⟨(R u76 Z594 76),(R u121 Z2126 121),(R (R Z5406 u60 60) u114 114),(R Z7778 u95 95)⟩,⟨(R u65 Z856 65),(R u57 Z2512 57),(R (R Z5850 u60 60) u120 120),(R u65 Z856 65)⟩⟩,⟨⟨(R u65 Z32 65),(R u84 Z1429 84),Z3412,Z6864⟩,⟨(R u7 Z343 7),Z1828,(R Z4666 u60 60),(R Z7297 u28 28)⟩,⟨Z652,Z2198,(R (R Z5506 u60 60) u120 120),Z652⟩,⟨(R (R u84 Z1021 84) u116 116),Z2667,Z6732,(R (R u84 Z1021 84) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z1496 u94 94) u95 95) u125 125),Z3545,(R Z6922 u28 28)⟩,⟨(R Z461 u12 12),(R u118 (R u102 Z1953 102) 118),(R Z4977 u60 60),(R Z7472 u116 116)⟩,⟨(R u7 Z719 7),Z2332,(R (R Z5641 u60 60) u114 114),(R u7 Z719 7)⟩,⟨(R u7 Z1143 7),Z2885,Z6759,(R u7 Z1143 7)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z1658 u94 94) u128 128),Z4094,(R Z7051 u116 116)⟩,⟨(R Z514 u12 12),(R u71 Z2019 71),(R (R Z5275 u60 60) u86 86),Z7714⟩,⟨(R u76 Z796 76),(R Z2449 u107 107),(R Z5781 u60 60),(R u76 Z796 76)⟩,⟨(R u57 Z1248 57),(R u57 Z3033 57),(R Z6809 u95 95),(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),Z1355,Z3351,(R Z6844 u28 28)⟩,⟨(R u71 Z328 71),(R (R Z1815 u100 100) u107 107),(R Z4416 u60 60),(R Z7200 u116 116)⟩,⟨Z620,Z2151,(R Z5429 u60 60),(R Z7801 u116 116)⟩,⟨(R u84 Z904 84),Z2563,(R (R Z5864 u60 60) u117 117),(R u84 Z904 84)⟩⟩,⟨⟨(R u1 Z37 1),(R u84 (R u76 Z1434 76) 84),Z3424,Z6869⟩,⟨(R u71 Z370 71),Z1833,(R (R Z4683 u114 114) u120 120),(R Z7344 u95 95)⟩,⟨Z663,Z2244,(R (R Z5557 u60 60) u107 107),Z663⟩,⟨Z1028,Z2735,Z6740,Z1028⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1554,Z3661,Z6939⟩,⟨Z472,(R u102 Z1963 102),(R (R Z5027 u60 60) u107 107),(R (R Z7595 u28 28) u116 116)⟩,⟨(R u71 Z740 71),(R (R Z2345 u110 110) u125 125),(R (R Z5670 u60 60) u100 100),(R u71 Z740 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z2904 u54 54) u64 64) u184 184),Z6772,(R u71 Z1167 71)⟩⟩,⟨⟨(R Z269 u38 38),(R u65 Z1695 65),(R (R Z4245 u60 60) u86 86),(R Z7073 u95 95)⟩,⟨(R u76 Z574 76),Z2030,(R (R (R Z5301 u60 60) u86 86) u114 114),(R (R (R Z7739 u28 28) u95 95) u116 116)⟩,⟨Z800,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R Z5800 u60 60) u107 107),Z800⟩,⟨(R u121 Z1271 121),(R u121 Z3048 121),Z6813,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1391,Z3372,(R Z6849 u95 95)⟩,⟨(R u71 Z333 71),Z1820,(R (R Z4508 u60 60) u100 100),Z7265⟩,⟨Z631,Z2164,(R (R Z5479 u60 60) u107 107),Z7823⟩,⟨(R Z940 u20 20),(R (R (R Z2582 u54 54) u58 58) u178 178),Z6718,(R Z940 u20 20)⟩⟩,⟨⟨(R u1 Z44 1),(R u84 Z1438 84),Z3430,Z6875⟩,⟨(R u65 Z415 65),Z1837,(R Z4696 u117 117),Z7416⟩,⟨(R Z700 u110 110),(R u76 Z2284 76),(R Z5579 u60 60),(R Z700 u110 110)⟩,⟨Z1077,(R (R (R Z2744 u54 54) u61 61) u181 181),Z6744,Z1077⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z3756,(R Z6983 u95 95)⟩,⟨(R u76 Z479 76),(R u7 Z1990 7),(R Z5049 u60 60),Z7618⟩,⟨Z761,Z2408,(R (R (R Z5696 u60 60) u100 100) u114 114),Z761⟩,⟨Z1197,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6786,Z1197⟩⟩,⟨⟨(R u7 Z305 7),(R u65 Z1703 65),(R Z4291 u114 114),(R (R Z7143 u95 95) u116 116)⟩,⟨(R u76 Z585 76),(R (R Z2081 u100 100) u120 120),(R Z5325 u60 60),(R Z7749 u28 28)⟩,⟨Z808,Z2487,(R (R (R Z5814 u60 60) u107 107) u120 120),Z808⟩,⟨(R u121 Z1279 121),(R (R (R Z3118 u116 116) u122 122) u128 128),Z6817,(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u76 Z1423 76),Z3384,Z6857⟩,⟨(R u7 Z338 7),Z1824,(R (R Z4600 u107 107) u114 114),(R Z7276 u116 116)⟩,⟨Z647,(R (R Z2185 u110 110) u122 122),(R (R Z5495 u114 114) u117 117),(R Z7830 u116 116)⟩,⟨(R u84 Z1007 84),Z2623,Z6726,(R u84 Z1007 84)⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1469 u30 30) u61 61) u157 157),Z3470,(R Z6892 u95 95)⟩,⟨(R u65 Z430 65),(R u102 Z1899 102),(R (R Z4724 u60 60) u120 120),(R (R Z7459 u95 95) u116 116)⟩,⟨(R (R Z704 u94 94) u110 110),Z2310,(R Z5615 u60 60),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R u127 Z2868 127),Z6751,(R (R (R Z1101 u30 30) u54 54) u150 150)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z1654 u94 94) u95 95) u128 128),Z3866,Z7017⟩,⟨Z483,(R u71 Z2012 71),(R (R Z5220 u60 60) u86 86),(R Z7647 u28 28)⟩,⟨(R Z780 u12 12),(R u127 Z2430 127),(R (R Z5759 u60 60) u107 107),(R Z780 u12 12)⟩,⟨(R (R Z1232 u86 86) u120 120),(R u121 Z2963 121),Z6801,(R (R Z1232 u86 86) u120 120)⟩⟩,⟨⟨(R u7 Z317 7),(R u102 Z1756 102),(R Z4308 u60 60),Z7154⟩,⟨(R u76 Z590 76),(R u57 Z2095 57),(R Z5380 u60 60),(R (R Z7757 u28 28) u116 116)⟩,⟨(R u65 Z843 65),(R (R Z2503 u110 110) u128 128),(R (R Z5835 u60 60) u120 120),(R u65 Z843 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),Z6831,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R Z1338 u122 122),Z3321,(R Z6841 u28 28)⟩,⟨(R u71 Z325 71),Z1773,(R Z4356 u117 117),(R Z7168 u116 116)⟩,⟨(R u76 Z595 76),(R u121 Z2128 121),(R Z5410 u60 60),(R (R Z7780 u95 95) u116 116)⟩,⟨Z864,(R u57 Z2518 57),(R (R Z5855 u60 60) u114 114),Z864⟩⟩,⟨⟨(R u65 Z33 65),(R u84 Z1431 84),Z3413,Z6865⟩,⟨(R u71 Z361 71),Z1830,(R Z4668 u60 60),(R Z7298 u95 95)⟩,⟨Z653,Z2207,(R Z5519 u60 60),Z653⟩,⟨(R (R u84 Z1022 84) u116 116),Z2669,Z6733,(R (R u84 Z1022 84) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z1497 u94 94) u95 95) u125 125),Z3613,(R Z6923 u95 95)⟩,⟨(R Z462 u12 12),(R u102 Z1954 102),(R Z4989 u60 60),(R Z7481 u116 116)⟩,⟨(R u7 Z722 7),Z2334,(R Z5645 u60 60),(R u7 Z722 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z2899 u54 54) u64 64) u184 184),Z6760,(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u1 Z1663 1),(R Z4116 u60 60),(R Z7058 u28 28)⟩,⟨(R Z515 u12 12),(R u71 Z2021 71),(R (R (R Z5283 u60 60) u86 86) u107 107),(R Z7716 u116 116)⟩,⟨(R u76 Z797 76),Z2454,(R (R Z5784 u60 60) u117 117),(R u76 Z797 76)⟩,⟨(R u121 Z1265 121),(R u57 Z3034 57),Z6810,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1358,Z3352,(R Z6845 u28 28)⟩,⟨(R u71 Z329 71),(R (R Z1816 u100 100) u107 107),(R Z4464 u60 60),(R Z7239 u95 95)⟩,⟨Z621,(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z5441 u60 60),(R Z7810 u116 116)⟩,⟨(R (R Z915 u86 86) u114 114),Z2570,(R (R Z5866 u60 60) u120 120),(R (R Z915 u86 86) u114 114)⟩⟩,⟨⟨(R u1 Z38 1),(R u84 Z1435 84),Z3425,Z6870⟩,⟨(R u1 Z389 1),Z1834,(R (R Z4686 u60 60) u114 114),(R Z7363 u95 95)⟩,⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z2247,(R Z5564 u60 60),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1032,(R (R (R Z2740 u54 54) u61 61) u181 181),Z6741,Z1032⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1606,Z3663,(R Z6944 u116 116)⟩,⟨Z476,(R u118 (R u102 Z1966 102) 118),(R Z5038 u117 117),Z7607⟩,⟨(R u71 Z742 71),(R (R Z2346 u110 110) u125 125),(R (R (R Z5678 u60 60) u100 100) u107 107),(R u71 Z742 71)⟩,⟨(R u71 Z1171 71),(R u57 Z2945 57),Z6775,(R u71 Z1171 71)⟩⟩,⟨⟨(R u102 Z288 102),(R u65 Z1698 65),(R (R Z4246 u60 60) u86 86),(R Z7080 u116 116)⟩,⟨(R u76 Z578 76),Z2047,(R (R Z5305 u60 60) u86 86),(R Z7741 u28 28)⟩,⟨(R u76 Z802 76),(R (R Z2479 u64 64) u176 176),(R (R (R Z5805 u60 60) u107 107) u114 114),(R u76 Z802 76)⟩,⟨(R u121 Z1274 121),(R u127 (R u121 Z3055 121) 127),Z6814,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1393 u95 95),Z3373,(R Z6851 u95 95)⟩,⟨(R u7 Z335 7),Z1821,(R Z4554 u107 107),(R Z7270 u116 116)⟩,⟨Z632,Z2171,(R Z5486 u60 60),(R Z7825 u116 116)⟩,⟨(R u84 Z948 84),(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6721 u28 28),(R u84 Z948 84)⟩⟩,⟨⟨(R u65 Z62 65),(R u84 (R u76 Z1440 76) 84),Z3443,(R Z6876 u116 116)⟩,⟨(R u65 Z418 65),Z1838,(R Z4704 u60 60),(R Z7421 u116 116)⟩,⟨(R (R Z701 u94 94) u110 110),(R u76 Z2287 76),(R (R Z5582 u60 60) u117 117),(R (R Z701 u94 94) u110 110)⟩,⟨Z1082,Z2825,Z6745,Z1082⟩⟩,⟨⟨Z194,(R (R (R Z1630 u30 30) u64 64) u160 160),Z3757,(R (R Z6999 u28 28) u116 116)⟩,⟨(R u76 Z480 76),(R u7 Z1992 7),(R (R Z5052 u60 60) u117 117),Z7624⟩,⟨Z762,Z2423,(R (R Z5700 u60 60) u100 100),Z762⟩,⟨(R Z1203 u20 20),(R u121 Z2956 121),Z6788,(R Z1203 u20 20)⟩⟩,⟨⟨(R u7 Z306 7),Z1712,(R Z4292 u114 114),Z7145⟩,⟨(R u76 Z587 76),Z2083,(R Z5338 u60 60),(R Z7750 u28 28)⟩,⟨(R u1 Z814 1),Z2489,(R (R Z5826 u60 60) u114 114),(R u1 Z814 1)⟩,⟨(R u121 Z1280 121),(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z6819 u28 28),(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1424,Z3385,Z6858⟩,⟨(R u7 Z339 7),Z1825,(R (R Z4614 u60 60) u107 107),(R Z7285 u116 116)⟩,⟨Z649,(R (R Z2187 u110 110) u122 122),(R (R Z5497 u60 60) u114 114),(R Z7835 u116 116)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z2634 u179 179),Z6727,(R (R u84 Z1018 84) u116 116)⟩⟩,⟨⟨Z88,(R (R (R Z1470 u30 30) u61 61) u157 157),Z3471,(R Z6899 u116 116)⟩,⟨(R u65 Z431 65),(R u102 Z1902 102),(R (R Z4935 u60 60) u86 86),Z7461⟩,⟨(R u7 Z710 7),Z2313,(R (R Z5623 u60 60) u107 107),(R u7 Z710 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R u127 Z2869 127),(R Z6754 u28 28),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z1655 u94 94) u95 95) u128 128),Z3868,(R Z7020 u116 116)⟩,⟨Z484,(R u71 Z2013 71),(R (R Z5233 u60 60) u86 86),(R (R Z7650 u28 28) u116 116)⟩,⟨Z788,(R u127 Z2435 127),(R Z5766 u60 60),Z788⟩,⟨Z1235,(R (R (R u121 Z2964 121) u122 122) u125 125),Z6806,Z1235⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z1762 u100 100) u114 114),Z4332,Z7155⟩,⟨(R u76 Z591 76),(R u121 Z2115 121),(R (R Z5388 u60 60) u107 107),(R Z7759 u28 28)⟩,⟨(R u65 Z845 65),(R (R Z2504 u110 110) u128 128),(R (R Z5841 u60 60) u114 114),(R u65 Z845 65)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),Z6834,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z1339 u94 94) u122 122),Z3325,(R Z6842 u28 28)⟩,⟨(R u71 Z326 71),Z1791,(R Z4362 u60 60),(R Z7170 u116 116)⟩,⟨Z599,(R Z2131 u107 107),(R (R Z5413 u60 60) u117 117),Z7798⟩,⟨Z882,(R u121 Z2547 121),(R (R (R Z5858 u60 60) u114 114) u117 117),Z882⟩⟩,⟨⟨(R u65 Z34 65),(R u76 Z1432 76),Z3415,Z6866⟩,⟨(R u71 Z368 71),Z1831,(R Z4675 u114 114),(R Z7323 u95 95)⟩,⟨Z654,Z2242,(R (R Z5530 u60 60) u100 100),Z654⟩,⟨Z1023,Z2672,Z6735,Z1023⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1498 u94 94) u125 125),Z3644,(R Z6936 u28 28)⟩,⟨(R u76 Z469 76),(R u102 Z1957 102),(R (R Z5000 u60 60) u100 100),(R Z7559 u116 116)⟩,⟨(R u7 Z723 7),(R (R Z2342 u110 110) u125 125),(R (R Z5648 u60 60) u117 117),(R u7 Z723 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z6762 u116 116),(R u71 Z1161 71)⟩⟩,⟨⟨Z247,(R u1 Z1672 1),(R Z4196 u86 86),(R Z7059 u95 95)⟩,⟨(R Z518 u12 12),(R u71 Z2022 71),(R (R Z5290 u60 60) u86 86),(R Z7725 u116 116)⟩,⟨Z798,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R Z5786 u60 60) u120 120),Z798⟩,⟨(R u121 Z1268 121),(R u127 (R u121 Z3045 121) 127),Z6811,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R Z1389 u95 95),Z3353,(R (R Z6846 u28 28) u116 116)⟩,⟨(R u71 Z330 71),(R Z1817 u107 107),(R (R Z4480 u100 100) u107 107),(R Z7251 u28 28)⟩,⟨Z625,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z5452 u60 60) u100 100),(R Z7813 u116 116)⟩,⟨Z928,Z2576,(R (R (R Z5869 u60 60) u117 117) u120 120),Z928⟩⟩,⟨⟨(R u1 Z40 1),(R u76 Z1436 76),Z3427,(R Z6872 u116 116)⟩,⟨(R u1 Z392 1),Z1835,(R (R Z4688 u60 60) u114 114),(R Z7381 u116 116)⟩,⟨Z679,Z2253,(R Z5570 u60 60),Z679⟩,⟨Z1060,(R (R (R Z2741 u54 54) u61 61) u181 181),Z6742,Z1060⟩⟩,⟨⟨Z141,Z1614,Z3752,Z6954⟩,⟨(R u76 Z477 76),(R u118 (R u102 Z1969 102) 118),(R Z5040 u60 60),Z7614⟩,⟨(R u71 Z746 71),Z2401,(R (R Z5685 u60 60) u100 100),(R u71 Z746 71)⟩,⟨(R u71 Z1174 71),(R u57 Z2946 57),Z6780,(R u71 Z1174 71)⟩⟩,⟨⟨(R u102 Z291 102),(R u65 Z1700 65),(R (R Z4248 u60 60) u86 86),(R Z7105 u116 116)⟩,⟨(R u76 Z583 76),(R u102 Z2058 102),(R (R (R Z5308 u60 60) u86 86) u117 117),(R Z7743 u28 28)⟩,⟨(R u76 Z803 76),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R Z5809 u60 60) u107 107),(R u76 Z803 76)⟩,⟨(R u121 Z1276 121),(R u127 (R u121 Z3057 121) 127),Z6815,(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1421,Z3375,(R (R Z6854 u95 95) u116 116)⟩,⟨(R u7 Z336 7),Z1822,(R Z4584 u60 60),Z7273⟩,⟨Z635,Z2177,(R Z5490 u117 117),Z7827⟩,⟨(R u84 Z952 84),(R (R (R Z2586 u54 54) u58 58) u178 178),Z6723,(R u84 Z952 84)⟩⟩,⟨⟨(R u65 Z64 65),Z1447,Z3445,Z6878⟩,⟨(R u65 Z424 65),Z1871,(R (R Z4716 u60 60) u117 117),(R Z7442 u116 116)⟩,⟨(R (R Z702 u94 94) u110 110),(R (R Z2289 u100 100) u107 107),(R (R Z5584 u60 60) u120 120),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z2826,(R Z6746 u116 116),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z3823,(R Z7004 u95 95)⟩,⟨(R u76 Z481 76),(R u7 Z1995 7),(R (R Z5054 u60 60) u120 120),(R Z7625 u116 116)⟩,⟨Z773,(R Z2426 u63 63),(R (R (R Z5703 u60 60) u100 100) u117 117),Z773⟩,⟨(R u84 Z1213 84),(R u121 Z2957 121),(R Z6791 u116 116),(R u84 Z1213 84)⟩⟩,⟨⟨(R u7 Z314 7),Z1726,(R Z4299 u117 117),(R Z7150 u116 116)⟩,⟨(R u76 Z588 76),(R u57 Z2086 57),(R Z5350 u60 60),(R Z7751 u28 28)⟩,⟨(R u1 Z823 1),Z2498,(R Z5830 u60 60),(R u1 Z823 1)⟩,⟨Z1288,(R (R Z3120 u122 122) u128 128),(R Z6820 u95 95),Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u84 Z1425 84),Z3386,Z6859⟩,⟨(R u7 Z340 7),Z1826,(R (R Z4616 u60 60) u107 107),(R Z7288 u116 116)⟩,⟨Z650,(R (R Z2188 u110 110) u122 122),(R Z5501 u60 60),(R Z7844 u116 116)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z2661 u116 116),(R Z6729 u116 116),(R (R u84 Z1019 84) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z1472 u30 30) u61 61) u157 157),Z3498,Z6910⟩,⟨Z440,(R Z1923 u117 117),(R Z4950 u60 60),(R Z7466 u116 116)⟩,⟨(R u7 Z714 7),(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z5630 u60 60),(R u7 Z714 7)⟩,⟨(R u7 Z1135 7),(R (R Z2874 u117 117) u120 120),Z6756,(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z1656 u94 94) u95 95) u128 128),Z4064,(R Z7029 u116 116)⟩,⟨Z485,(R u71 Z2016 71),(R (R Z5245 u60 60) u86 86),(R Z7698 u95 95)⟩,⟨(R u76 Z791 76),(R u127 Z2437 127),(R Z5772 u60 60),(R u76 Z791 76)⟩,⟨(R u57 Z1239 57),Z3018,Z6807,(R u57 Z1239 57)⟩⟩,⟨⟨(R u71 Z319 71),Z1767,(R Z4336 u107 107),(R Z7156 u116 116)⟩,⟨(R u76 Z592 76),(R u121 Z2117 121),(R Z5395 u60 60),(R (R Z7761 u28 28) u116 116)⟩,⟨(R u65 Z847 65),(R (R Z2506 u110 110) u128 128),(R Z5845 u60 60),(R u65 Z847 65)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),(R Z6837 u116 116),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1340 u94 94) u122 122),Z3326,(R Z6843 u28 28)⟩,⟨(R u71 Z327 71),(R (R Z1813 u100 100) u107 107),(R Z4364 u60 60),Z7195⟩,⟨Z609,Z2136,(R (R Z5415 u60 60) u120 120),Z7799⟩,⟨(R u84 Z892 84),(R u121 Z2548 121),(R (R (R Z5860 u60 60) u114 114) u120 120),(R u84 Z892 84)⟩⟩,⟨⟨(R u1 Z36 1),Z1433,Z3422,(R Z6867 u116 116)⟩,⟨(R u71 Z369 71),Z1832,(R (R Z4679 u114 114) u117 117),(R Z7333 u28 28)⟩,⟨Z657,Z2243,(R Z5549 u60 60),Z657⟩,⟨Z1025,Z2678,(R Z6738 u28 28),Z1025⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1499 u95 95) u125 125),Z3647,(R Z6937 u95 95)⟩,⟨(R u76 Z470 76),(R u118 (R u102 Z1962 102) 118),(R Z5019 u60 60),(R Z7591 u28 28)⟩,⟨(R u71 Z733 71),(R (R Z2344 u110 110) u125 125),(R (R Z5650 u60 60) u120 120),(R u71 Z733 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z2902 u54 54) u64 64) u184 184),Z6766,(R u71 Z1165 71)⟩⟩,⟨⟨Z268,(R u65 Z1694 65),(R (R Z4239 u86 86) u117 117),(R Z7072 u28 28)⟩,⟨(R Z545 u107 107),(R u71 Z2023 71),(R (R Z5296 u60 60) u86 86),(R (R Z7735 u28 28) u95 95)⟩,⟨Z799,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z5794 u60 60) u107 107),Z799⟩,⟨(R u121 Z1270 121),(R u121 Z3046 121),Z6812,(R u121 Z1270 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1390 u95 95),Z3357,(R Z6848 u95 95)⟩,⟨(R u71 Z331 71),Z1819,(R (R Z4506 u60 60) u100 100),(R (R Z7255 u28 28) u116 116)⟩,⟨Z628,(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z5471 u60 60),(R Z7815 u116 116)⟩,⟨(R Z938 u20 20),(R (R (R Z2581 u54 54) u58 58) u178 178),Z6714,(R Z938 u20 20)⟩⟩,⟨⟨(R u1 Z43 1),(R u84 (R u76 Z1437 76) 84),Z3428,Z6874⟩,⟨(R u1 Z398 1),Z1836,(R Z4695 u117 117),(R Z7409 u116 116)⟩,⟨Z680,(R u76 Z2281 76),(R (R Z5575 u60 60) u114 114),Z680⟩,⟨(R (R Z1072 u86 86) u117 117),(R (R (R Z2743 u54 54) u61 61) u181 181),Z6743,(R (R Z1072 u86 86) u117 117)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z3754,Z6966⟩,⟨(R u76 Z478 76),(R (R u102 Z1972 102) u110 110),(R (R Z5045 u60 60) u114 114),(R Z7616 u116 116)⟩,⟨Z758,Z2402,(R (R Z5691 u60 60) u100 100),Z758⟩,⟨Z1182,(R u57 Z2947 57),Z6785,Z1182⟩⟩,⟨⟨(R Z294 u86 86),(R u65 Z1701 65),(R Z4268 u100 100),(R Z7118 u28 28)⟩,⟨(R u76 Z584 76),(R u102 Z2071 102),(R (R (R Z5310 u60 60) u86 86) u120 120),(R (R Z7746 u28 28) u116 116)⟩,⟨Z804,Z2485,(R (R (R Z5812 u60 60) u107 107) u117 117),Z804⟩,⟨(R u121 Z1277 121),(R u121 Z3059 121),(R Z6816 u116 116),(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u84 Z1422 84),Z3382,Z6856⟩,⟨(R u7 Z337 7),Z1823,(R Z4594 u107 107),Z7274⟩,⟨Z646,(R (R Z2183 u110 110) u122 122),(R Z5492 u60 60),(R Z7828 u116 116)⟩,⟨Z969,Z2619,Z6724,Z969⟩⟩,⟨⟨(R u65 Z66 65),Z1461,Z3446,(R Z6879 u116 116)⟩,⟨(R u65 Z428 65),(R Z1893 u38 38),(R (R Z4722 u60 60) u120 120),(R Z7454 u95 95)⟩,⟨(R (R Z703 u94 94) u110 110),Z2295,(R (R Z5596 u60 60) u100 100),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z2828,Z6749,(R (R (R Z1100 u30 30) u54 54) u150 150)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1649,Z3854,Z7009⟩,⟨(R u76 Z482 76),(R u71 Z2010 71),(R (R Z5206 u60 60) u86 86),(R Z7634 u95 95)⟩,⟨Z774,(R Z2427 u63 63),(R (R (R Z5705 u60 60) u100 100) u120 120),Z774⟩,⟨(R u84 Z1225 84),(R u121 Z2962 121),Z6795,(R u84 Z1225 84)⟩⟩,⟨⟨(R u7 Z316 7),(R u102 Z1743 102),(R Z4304 u120 120),Z7153⟩,⟨(R u76 Z589 76),(R u57 Z2089 57),(R (R Z5361 u60 60) u100 100),(R (R Z7752 u28 28) u116 116)⟩,⟨(R u65 Z840 65),(R (R Z2501 u110 110) u128 128),(R (R Z5833 u60 60) u117 117),(R u65 Z840 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6822,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u84 (R u76 Z1428 76) 84),Z3388,(R Z6861 u116 116)⟩,⟨(R u7 Z342 7),Z1827,(R Z4644 u60 60),(R Z7290 u116 116)⟩,⟨Z651,Z2196,(R (R Z5504 u60 60) u117 117),(R Z7849 u116 116)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z2663 u116 116),Z6731,(R (R u84 Z1020 84) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z1495 u94 94) u95 95) u125 125),Z3505,(R Z6915 u116 116)⟩,⟨Z459,(R u102 Z1951 102),(R Z4964 u60 60),Z7469⟩,⟨(R u7 Z716 7),(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z5636 u60 60),(R u7 Z716 7)⟩,⟨(R u7 Z1139 7),Z2884,Z6757,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z1657 u95 95) u128 128),(R Z4086 u107 107),(R Z7034 u116 116)⟩,⟨Z486,(R u71 Z2018 71),(R (R (R Z5256 u60 60) u86 86) u100 100),(R Z7699 u95 95)⟩,⟨Z794,(R u127 Z2441 127),(R (R Z5777 u60 60) u114 114),Z794⟩,⟨(R u57 Z1242 57),(R u57 Z3032 57),(R Z6808 u28 28),(R u57 Z1242 57)⟩⟩,⟨⟨(R u71 Z320 71),Z1768,Z4340,(R Z7161 u116 116)⟩,⟨(R u76 Z593 76),(R u121 Z2119 121),(R Z5401 u60 60),(R (R Z7764 u28 28) u116 116)⟩,⟨(R u65 Z849 65),(R u57 Z2509 57),(R (R Z5848 u60 60) u117 117),(R u65 Z849 65)⟩,⟨(R (R Z1336 u94 94) u122 122),Z3317,(R (R Z6839 u28 28) u95 95),(R (R Z1336 u94 94) u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13386 ok13386)
