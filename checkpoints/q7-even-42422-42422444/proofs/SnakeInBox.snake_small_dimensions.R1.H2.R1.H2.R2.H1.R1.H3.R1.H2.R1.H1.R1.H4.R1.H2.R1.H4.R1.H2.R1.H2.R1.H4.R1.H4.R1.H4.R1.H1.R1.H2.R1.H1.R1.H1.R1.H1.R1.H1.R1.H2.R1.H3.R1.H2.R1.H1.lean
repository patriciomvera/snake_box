import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s29909 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 11274616843) (lf 90117) (lf 90117)) (node (lf 810742502202319010) (lf 8264898035527627112476) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 6912925767) (lf 102261292957754) (lf 6912925767) (lf 6912925767)) (node (lf 62129856929895) (lf 1044949472155140108) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1155211) (lf 837764098019508268) (lf 1155211) (lf 1155211)) (node (lf 26941055131661) (lf 8264952085320225423400) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 131948912361556) (lf 7449747535) (lf 7449747535)) (node (lf 974903) (lf 891795194289569814) (lf 974903) (lf 974903))) (node (node (lf 14027202705) (lf 128652189450342) (lf 14027202705) (lf 14027202705)) (node (lf 132504104607889) (lf 9150503889449974857772) (lf 132504104607889) (lf 132504104607889)) (node (lf 122610110881943) (lf 7305577260705321746440) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162407) (lf 7969786163542802956324) (lf 3162407) (lf 3162407))) (node (node (lf 990879889489084556) (lf 12214648886) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11584834534455804051482) (lf 8855446060660679245876) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1585320401457315872) (lf 8781541966586139164680) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3473751) (lf 1044953872617635888) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1335431) (lf 13690830859) (lf 1335431) (lf 1335431)) (node (lf 819750800968704134) (lf 7527082315773431414812) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 5973254153) (lf 963875879145603136) (lf 5973254153) (lf 5973254153)) (node (lf 62129856716849) (lf 6272613642368306118676) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6346382602072256233604) (lf 1116987273641295883) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577741) (lf 864783494277496872) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845519) (lf 1080987063388242016) (lf 16040845519) (lf 16040845519)) (node (lf 1941725) (lf 8191327228716233981974) (lf 1941725) (lf 1941725))) (node (node (lf 1220629) (lf 10469818396) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 1116987273641754668) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348821) (lf 7674539163777948139528) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244337) (lf 7305703377987562766374) (lf 3244337) (lf 3244337))) (node (node (lf 14966595743) (lf 117660629778496) (lf 14966595743) (lf 14966595743)) (node (lf 35738356244535) (lf 7527136373262611120182) (lf 35738356244535) (lf 35738356244535)) (node (lf 1013430876934635680) (lf 666609714825691148) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3408231) (lf 999913472794427454) (lf 3408231) (lf 3408231)))) (node (node (node (lf 4630618117) (lf 1138790) (lf 4630618117) (lf 4630618117)) (node (lf 128104447402149) (lf 8633895967397272535068) (lf 128104447402149) (lf 128104447402149)) (node (lf 129206509461699) (lf 9150639008433912496192) (lf 129206509461699) (lf 129206509461699)) (node (lf 1085498367650955440) (lf 7305793440084505690132) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1433745) (lf 100062269456395) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 7527082324569524437036) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353681) (lf 134705744773128) (lf 132506252353681) (lf 132506252353681)) (node (lf 3227913) (lf 1044949473094664218) (lf 3227913) (lf 3227913))) (node (node (lf 118209782210711) (lf 131952670539816) (lf 118209782210711) (lf 118209782210711)) (node (lf 134152566636692) (lf 9150404814656219037748) (lf 134152566636692) (lf 134152566636692)) (node (lf 14967087259) (lf 7674593206973476683784) (lf 14967087259) (lf 14967087259)) (node (lf 3309887) (lf 7674737338654227218470) (lf 3309887) (lf 3309887))) (node (node (lf 864779649745649808) (lf 819284) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12953452704) (lf 1053942375477051446) (lf 12953452704) (lf 12953452704)) (node (lf 13208400238163494748198) (lf 6272586616372495335436) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3391859) (lf 7969930297422576746566) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1237127) (lf 1116978477548142603) (lf 1237127) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 9150449837458353291292) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871693) (lf 1008923970718318676) (lf 130305886871693) (lf 130305886871693)) (node (lf 1859763) (lf 6272613643467817746454) (lf 1859763) (lf 1859763))) (node (node (lf 5435957261) (lf 123154631229524) (lf 5435957261) (lf 5435957261)) (node (lf 91882494649641645491191824) (lf 837764094328520748) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12544308436063486623764) (lf 1071950177655177258) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3277079) (lf 7305793446681575456800) (lf 3277079) (lf 3277079))) (node (node (lf 1286173) (lf 112162266251316) (lf 1286173) (lf 1286173)) (node (lf 4362526761) (lf 8633941016587685855284) (lf 4362526761) (lf 4362526761)) (node (lf 6376054863) (lf 882780298319216648) (lf 6376054863) (lf 6376054863)) (node (lf 3293515) (lf 7674728333653995716650) (lf 3293515) (lf 3293515))) (node (node (lf 12013887651) (lf 835684) (lf 12013887651) (lf 12013887651)) (node (lf 14161633475) (lf 1080963973644058678) (lf 14161633475) (lf 14161633475)) (node (lf 131407411962059) (lf 7453250294686092181516) (lf 131407411962059) (lf 131407411962059)) (lf 3416479)))) (node (node (node (node (lf 155659) (lf 12080701492) (lf 155659) (lf 155659)) (node (lf 810742502202318980) (lf 6715389547731715719196) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 113263053914246) (lf 963872581550260282) (lf 113263053914246) (lf 113263053914246)) (node (lf 7584211023) (lf 7305586274501646270484) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155085) (lf 94563637493771) (lf 1155085) (lf 1155085)) (node (lf 33538393350181) (lf 7527091329569755938856) (lf 33538393350181) (lf 33538393350181)) (node (lf 6375989319) (lf 1008923970986836054) (lf 6375989319) (lf 6375989319)) (node (lf 16712130775) (lf 127553415659542) (lf 16712130775) (lf 16712130775))) (node (node (lf 1812111379) (lf 1117024658312331376) (lf 1812111379) (lf 1812111379)) (node (lf 8855301943827497320592) (lf 94564845781036) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122609976631495) (lf 5682272789415183171592) (lf 122609976631495) (lf 122609976631495)) (node (lf 3309863) (lf 972867685371592740) (lf 3309863) (lf 3309863))) (node (node (lf 2214846491) (lf 105565599039546) (lf 2214846491) (lf 2214846491)) (node (lf 12550750362) (lf 1080962874132447284) (lf 12550750362) (lf 12550750362)) (node (lf 123710025212065) (lf 8191327221019652587528) (lf 123710025212065) (lf 123710025212065)) (node (lf 3408225) (lf 936856480001851454) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597579) (lf 1138772) (lf 1597579) (lf 1597579)) (node (lf 2751782949) (lf 810733701679185948) (lf 2751782949) (lf 2751782949)) (node (lf 1477229061658411016) (lf 1116998268757901376) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 202317723467824) (lf 7674566191972782178324) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 7527046286980775231620) (lf 864790088797028363) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062944631225090188) (lf 92365688307752) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510223437) (lf 8855491120846208843872) (lf 6510223437) (lf 6510223437)) (node (lf 210014640652350) (lf 6125039693076896153626) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 99516339626117) (lf 94569274638376) (lf 99516339626117) (lf 99516339626117)) (node (lf 6863008549520194945170) (lf 8855491092258906521644) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526963769431) (lf 6125057697579801018376) (lf 66526963769431) (lf 66526963769431)) (node (lf 3473717) (lf 8781442903887011250214) (lf 3473717) (lf 3473717))) (node (node (lf 1318945) (lf 128655746220096) (lf 1318945) (lf 1318945)) (node (lf 4228341815) (lf 864791190724673590) (lf 4228341815) (lf 4228341815)) (node (lf 7181492323) (lf 7674512144379207122956) (lf 7181492323) (lf 7181492323)) (node (lf 3391851) (lf 127557845057598) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221568645) (lf 16107266160) (lf 13221568645) (lf 13221568645)) (node (lf 128104984289445) (lf 837755298235498524) (lf 128104984289445) (lf 128104984289445)) (node (lf 1679437) (lf 1053954470104957004) (lf 1679437) (lf 1679437)) (node (lf 811091) (lf 1044942875622146068) (lf 811091) (lf 811091))) (node (node (lf 1695883) (lf 1053944574500093963) (lf 1695883) (lf 1695883)) (node (lf 11745452199) (lf 810742497772208172) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898670224) (lf 765688910319009804) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3244301) (lf 765699901744300064) (lf 3244301) (lf 3244301))) (node (node (lf 963870386419851398) (lf 102266124582956) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 3691307031) (lf 8264979113515059462196) (lf 3691307031) (lf 3691307031)) (node (lf 122060556288154) (lf 765686707604766728) (lf 122060556288154) (lf 122060556288154)) (node (lf 3547567) (lf 7969930279830390702118) (lf 3547567) (lf 3547567))) (node (node (lf 1008911880453079184) (lf 16643981396) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12953452704) (lf 963870382527004726) (lf 12953452704) (lf 12953452704)) (node (lf 136355549880488) (lf 7674539165976971395084) (lf 136355549880488) (lf 136355549880488)) (node (lf 3539315) (lf 1044953874094030918) (lf 3539315) (lf 3539315)))) (node (node (node (lf 9740061023700435124228) (lf 810740301231980584) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 102815948431523) (lf 6862963506918730334248) (lf 102815948431523) (lf 102815948431523)) (node (lf 130306155323533) (lf 1080981565829988436) (lf 130306155323533) (lf 130306155323533)) (node (lf 958565) (lf 6493992586751244533782) (lf 958565) (lf 958565))) (node (node (lf 3288604689) (lf 128652189450324) (lf 3288604689) (lf 3288604689)) (node (lf 106114751783081) (lf 8633913990591875072044) (lf 106114751783081) (lf 106114751783081)) (node (lf 1761367) (lf 5460866824533992112136) (lf 1761367) (lf 1761367)) (node (lf 3277083) (lf 1044943975939096608) (lf 3277083) (lf 3277083))) (node (node (lf 18143888187405) (lf 12080414772) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120705077) (lf 9150503893848021368884) (lf 8120705077) (lf 8120705077)) (node (lf 15101321375) (lf 972852292208803848) (lf 15101321375) (lf 15101321375)) (node (lf 3457357) (lf 882802288551772208) (lf 3457357) (lf 3457357))) (node (node (lf 29140078370853) (lf 15704342630) (lf 29140078370853) (lf 29140078370853)) (node (lf 5704884293) (lf 1116992771199909942) (lf 5704884293) (lf 5704884293)) (node (lf 1071986469458690218) (lf 882782497342472204) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3539325)))) (node (node (node (node (lf 548899) (lf 12214919222) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 774704904525938716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436399685) (lf 8855446063959214129210) (lf 5436399685) (lf 5436399685)) (node (lf 132507192090799) (lf 6125012668180596998164) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 81000834017446539126980612) (lf 1008900883859898412) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11068316686594672508940) (lf 819747497869492264) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14027448519) (lf 117654590095446) (lf 14027448519) (lf 14027448519)) (node (lf 2039929) (lf 1044942875756363798) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 100066027552796) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 963864884968865836) (lf 3691421747) (lf 3691421747)) (node (lf 135804116066455) (lf 675614715057192968) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195179) (lf 7674737337554715590692) (lf 3195179) (lf 3195179))) (node (node (lf 2080595991) (lf 123157785346106) (lf 2080595991) (lf 2080595991)) (node (lf 4094124077) (lf 7084387493895012302902) (lf 4094124077) (lf 4094124077)) (node (lf 123709890961617) (lf 1071984263790706696) (lf 123709890961617) (lf 123709890961617)) (node (lf 3514795) (lf 1071964470836232254) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 15033491552) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751782921) (lf 6863008536317934354460) (lf 2751782921) (lf 2751782921)) (node (lf 12175328513094792527882) (lf 8855446067257749012544) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 132507191877809) (lf 7969732111551181389844) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 647185) (lf 98962757812235) (lf 647185) (lf 647185)) (node (lf 3288719399) (lf 8855446054063609479208) (lf 3288719399) (lf 3288719399)) (node (lf 6510223377) (lf 1080992560946430052) (lf 6510223377) (lf 6510223377)) (node (lf 3252619) (lf 7305631313796454940698) (lf 3252619) (lf 3252619))) (node (node (lf 98966046916740) (lf 105564391079976) (lf 98966046916740) (lf 98966046916740)) (node (lf 4094074901) (lf 7084369478396991160372) (lf 4094074901) (lf 4094074901)) (node (lf 8120901717) (lf 7305649318299359805448) (lf 8120901717) (lf 8120901717)) (node (lf 3277113) (lf 972868784883220518) (lf 3277113) (lf 3277113))) (node (node (lf 10625756967207516225552) (lf 117661435084876) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 35738356260897) (lf 9150449851752004452406) (lf 35738356260897) (lf 35738356260897)) (node (lf 55531981545509) (lf 8781316788803793485836) (lf 55531981545509) (lf 55531981545509)) (node (lf 3285391) (lf 7969885260326791331908) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074183301) (lf 774704900767711243) (lf 11074183301) (lf 11074183301)) (node (lf 1044931881915957412) (lf 9150422815860589019164) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 44535388872717) (lf 1008918473428697164) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023669) (lf 1044943975133790228) (lf 2023669) (lf 2023669))) (node (node (lf 1433759) (lf 105559827677195) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 7084369473998944649260) (lf 1450033) (lf 1450033)) (node (lf 1761491) (lf 1103489670777962516) (lf 1761491) (lf 1761491)) (node (lf 3244303) (lf 882793492458749984) (lf 3244303) (lf 3244303))) (node (node (lf 10404224882845061103626) (lf 123156845821996) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 100617260679318) (lf 8855274923874838855732) (lf 100617260679318) (lf 100617260679318)) (node (lf 1810637) (lf 792708305369038856) (lf 1810637) (lf 1810637)) (node (lf 3293511) (lf 1044957170481479718) (lf 3293511) (lf 3293511))) (node (node (lf 2885984291) (lf 128657222615126) (lf 2885984291) (lf 2885984291)) (node (lf 5033746499) (lf 9150548930943806783542) (lf 5033746499) (lf 5033746499)) (node (lf 1925227) (lf 7231844329804901122060) (lf 1925227) (lf 1925227)) (node (lf 3424633) (lf 8781650092559614853200) (lf 3424633) (lf 3424633)))) (node (node (node (lf 756683911430455428) (lf 963862688294420520) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 6862972516324592599178) (lf 8633850937998068514856) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707800064226900869260) (lf 1053965465221333076) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007221) (lf 7231871356900223533078) (lf 2007221) (lf 2007221))) (node (node (lf 10805715085) (lf 123154631262304) (lf 10805715085) (lf 10805715085)) (node (lf 97318390276241) (lf 864785692092792876) (lf 97318390276241) (lf 97318390276241)) (node (lf 52232641372183) (lf 6051162634893771505672) (lf 52232641372183) (lf 52232641372183)) (node (lf 3490077) (lf 6494001601647080685604) (lf 3490077) (lf 3490077))) (node (node (lf 10478020865789331144716) (lf 136351522422836) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11511308769138041061416) (lf 98962892292148) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 14967038111) (lf 7674728314962298044424) (lf 14967038111) (lf 14967038111)) (node (lf 3391829) (lf 127555160490032) (lf 3391829) (lf 3391829))) (node (node (lf 55528357404677) (lf 136355146301546) (lf 55528357404677) (lf 55528357404677)) (node (lf 55531042086981) (lf 7896071256936496496698) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175177963) (lf 1071933684510605324) (lf 16175177963) (lf 16175177963)) (lf 3441023)))) (node (node (node (node (lf 1335429) (lf 12483387450) (lf 1335429) (lf 1335429)) (node (lf 100617059377319) (lf 9150359765465805717532) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436399625) (lf 1080966172667330618) (lf 5436399625) (lf 5436399625)) (node (lf 1080995317913600174) (lf 7305604288900155785236) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 95118293049477) (lf 1053936877918584843) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577771) (lf 837761896513224744) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966972619) (lf 1117010363385954390) (lf 14966972619) (lf 14966972619)) (node (lf 136905708437720) (lf 8191246163922941165590) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14161207443) (lf 10469670940) (lf 14161207443) (lf 14161207443)) (node (lf 12550840499) (lf 8634085127377715462188) (lf 12550840499) (lf 12550840499)) (node (lf 9076770979996205891734) (lf 8191029983444245594120) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3506477) (lf 1044953871812329508) (lf 3506477) (lf 3506477))) (node (node (lf 6375596055) (lf 131953878499386) (lf 6375596055) (lf 6375596055)) (node (lf 4362575901) (lf 8264979114614571089974) (lf 4362575901) (lf 4362575901)) (node (lf 1013431976714764496) (lf 6051198665889813790732) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3457381) (lf 127556636950590) (lf 3457381) (lf 3457381)))) (node (node (node (lf 2483101701) (lf 819211) (lf 2483101701) (lf 2483101701)) (node (lf 3288670217) (lf 7896026204447548293148) (lf 3288670217) (lf 3288670217)) (node (lf 13758980291) (lf 1116998268758032448) (lf 13758980291) (lf 13758980291)) (node (lf 132506789224625) (lf 7231916391796985692180) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 81605370723245044590002182) (lf 1116991671687872523) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 9150666016837537234984) (lf 4228243499) (lf 4228243499)) (node (lf 132505178595533) (lf 1117021358502264934) (lf 132505178595533) (lf 132505178595533)) (node (lf 3514795) (lf 999883785980330010) (lf 3514795) (lf 3514795))) (node (node (lf 10256777031044682629126) (lf 123156577386536) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 99517816152213) (lf 819754094939258932) (lf 99517816152213) (lf 99517816152213)) (node (lf 136354476007638) (lf 1044925282630533128) (lf 136354476007638) (lf 136354476007638)) (node (lf 3473723) (lf 7305793449980110340134) (lf 3473723) (lf 3473723))) (node (node (lf 106113677893777) (lf 131955086458956) (lf 106113677893777) (lf 106113677893777)) (node (lf 4362575921) (lf 963870381587464246) (lf 4362575921) (lf 4362575921)) (node (lf 1603345245796859940) (lf 6493929530858903093260) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3457393) (lf 1044949475913236548) (lf 3457393) (lf 3457393)))) (node (node (node (lf 188423) (lf 85771235786780) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 8265006121918684200988) (lf 1400875) (lf 1400875)) (node (lf 1495239061920055308) (lf 1117004865827799116) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2023651) (lf 1044953870738587668) (lf 2023651) (lf 2023651))) (node (node (lf 1187857) (lf 112156897542155) (lf 1187857) (lf 1187857)) (node (lf 62126769446953) (lf 819749696892747820) (lf 62126769446953) (lf 62126769446953)) (node (lf 1728659) (lf 936836691275677728) (lf 1728659) (lf 1728659)) (node (lf 3227925) (lf 972865486348337184) (lf 3227925) (lf 3227925))) (node (node (lf 10537361555) (lf 136350985551916) (lf 10537361555) (lf 10537361555)) (node (lf 135252212498582) (lf 7896071253637961613364) (lf 135252212498582) (lf 135252212498582)) (node (lf 14832738461) (lf 7969786148149640167432) (lf 14832738461) (lf 14832738461)) (node (lf 3490121) (lf 936842186350641194) (lf 3490121) (lf 3490121))) (node (node (lf 15235063971) (lf 15033221216) (lf 15235063971) (lf 15235063971)) (node (lf 15235326147) (lf 8855446061760190873654) (lf 15235326147) (lf 15235326147)) (node (lf 1630363545428901930) (lf 7969732107153134878732) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3187075))) (node (node (node (lf 106507) (lf 810742494416699399) (lf 106507) (lf 106507)) (node (lf 8633913991695749628042) (lf 7084360464600666636328) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695823) (lf 128649974808660) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 6494019608349008805910) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456905) (lf 128649974808587) (lf 11879456905) (lf 11879456905)) (node (lf 132503030833297) (lf 8633941012189639344172) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511432038389123694614) (lf 5682263782215928414216) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3244321) (lf 7969759141945038684196) (lf 3244321) (lf 3244321))) (node (node (lf 121506840682645) (lf 12214501430) (lf 121506840682645) (lf 121506840682645)) (node (lf 1531963) (lf 963869283015376948) (lf 1531963) (lf 1531963)) (node (lf 53332690018337) (lf 7674737322161552801800) (lf 53332690018337) (lf 53332690018337)) (node (lf 3539285) (lf 7969876242132420296752) (lf 3539285) (lf 3539285))) (node (node (lf 99517413531813) (lf 6862945485923151052828) (lf 99517413531813) (lf 99517413531813)) (node (lf 13222035588) (lf 8633941019886220738618) (lf 13222035588) (lf 13222035588)) (node (lf 16175177901) (lf 7674737324360576057356) (lf 16175177901) (lf 16175177901)) (lf 10469212171))))) (node (node (node (node (node (lf 155653) (lf 11275427880) (lf 155653) (lf 155653)) (node (lf 774711505958748292) (lf 756690506016423964) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 98531217821735768159698950) (lf 102261427175482) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211051) (lf 1044953870201716748) (lf 7584211051) (lf 7584211051))) (node (node (lf 1269899) (lf 864785690750451723) (lf 1269899) (lf 1269899)) (node (lf 33538124898341) (lf 8855247895680004816936) (lf 33538124898341) (lf 33538124898341)) (node (lf 5302214727) (lf 136347495743572) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 909809593067487254) (lf 7986798679) (lf 7986798679))) (node (node (lf 7674638256168252833928) (lf 1080992560946429963) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7084346957107568115856) (lf 963864884029325356) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 135804250415303) (lf 7674512142180183867400) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211559) (lf 882795691482005540) (lf 3211559) (lf 3211559))) (node (node (lf 990878240020267148) (lf 128655075131446) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11584825526706189451290) (lf 9150593965840568942644) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1585320401054597152) (lf 1044946173351772168) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3490135) (lf 1071984266475061296) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597575) (lf 13691347020) (lf 1597575) (lf 1597575)) (node (lf 819750800901554310) (lf 810733700471226396) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5973352457) (lf 1008911876090396736) (lf 5973352457) (lf 5973352457)) (node (lf 202317723713616) (lf 720657308400746516) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 7526974222789667537028) (lf 1116987274916986924) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 792728653582860428) (lf 9150449844055423057960) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712209) (lf 1053965465221382240) (lf 1712209) (lf 1712209)) (node (lf 16376496348) (lf 1044953870872805398) (lf 16376496348) (lf 16376496348))) (node (node (lf 46732801187861) (lf 128653330300956) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388627) (lf 1053936877919060012) (lf 12282388627) (lf 12282388627)) (node (lf 5973401685) (lf 1044919785072312328) (lf 5973401685) (lf 5973401685)) (node (lf 3260721) (lf 7674638259462424887334) (lf 3260721) (lf 3260721))) (node (node (lf 10671579287) (lf 123158187999296) (lf 10671579287) (lf 10671579287)) (node (lf 4362592315) (lf 864791189650931766) (lf 4362592315) (lf 4362592315)) (node (lf 1859683) (lf 7231790286609372577804) (lf 1859683) (lf 1859683)) (node (lf 3424615) (lf 127557308121150) (lf 3424615) (lf 3424615)))) (node (node (node (lf 9463472261) (lf 15704342539) (lf 9463472261) (lf 9463472261)) (node (lf 128104984289447) (lf 8855256896282189807644) (lf 128104984289447) (lf 128104984289447)) (node (lf 15772278987) (lf 9150666030031676768320) (lf 15772278987) (lf 15772278987)) (node (lf 1085497268139327664) (lf 7453367392674450538516) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1695889) (lf 100064618659894) (lf 1695889) (lf 1695889)) (node (lf 11879702699) (lf 810742496564248620) (lf 11879702699) (lf 11879702699)) (node (lf 1080987069898670284) (lf 666609718516678668) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3260681) (lf 1044953871141240858) (lf 3260681) (lf 3260681))) (node (node (lf 819742003734659206) (lf 136350717116456) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1499191) (lf 7084387492795500675124) (lf 1499191) (lf 1499191)) (node (lf 14966939803) (lf 7969741112153366380552) (lf 14966939803) (lf 14966939803)) (node (lf 3350935) (lf 7969885243834116915238) (lf 3350935) (lf 3350935))) (node (node (lf 1008894837821505680) (lf 835668) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1581232) (lf 1080963973643927606) (lf 1581232) (lf 1581232)) (node (lf 13208400242012120989734) (lf 693631312589963276) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3424627) (lf 8191291226307494019142) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1368199) (lf 1116978478823964700) (lf 1368199) (lf 1368199)) (node (lf 90068884532267569981440010) (lf 85768752889884) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121510062301381) (lf 117654455763028) (lf 121510062301381) (lf 121510062301381)) (node (lf 1728691) (lf 720658407912374294) (lf 1728691) (lf 1728691))) (node (node (lf 2214731785) (lf 6711574539) (lf 2214731785) (lf 2214731785)) (node (lf 91882494649641645491159056) (lf 8264979109117012951084) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 102762974708232082422267924) (lf 114357061681214) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3293463) (lf 7969876233336327274528) (lf 3293463) (lf 3293463))) (node (node (lf 18143888236565) (lf 12080283700) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120705079) (lf 8855301945472603127860) (lf 8120705079) (lf 8120705079)) (node (lf 6376054815) (lf 891787497708175368) (lf 6376054815) (lf 6376054815)) (node (lf 3342667) (lf 7969876238833885413418) (lf 3342667) (lf 3342667))) (node (node (lf 15235113123) (lf 15704342628) (lf 15235113123) (lf 15235113123)) (node (lf 15235375299) (lf 1116992771199893558) (lf 15235375299) (lf 15235375299)) (node (lf 131407411962027) (lf 7969759128750899150860) (lf 131407411962027) (lf 131407411962027)) (lf 3441021)))) (node (node (node (node (lf 286731) (lf 12080021515) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 6862963500321660567580) (lf 1368103) (lf 1368103)) (node (lf 117661100425350) (lf 9150548933142830039098) (lf 117661100425350) (lf 117661100425350)) (node (lf 7449960551) (lf 8191029990041315360788) (lf 7449960551) (lf 7449960551))) (node (node (lf 42334217805837) (lf 94567328809004) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 819747496795750440) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 8634085150467459645526) (lf 7449731143) (lf 7449731143)) (node (lf 16712130743) (lf 1071939182068744214) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812127763) (lf 92369446043676) (lf 1812127763) (lf 1812127763)) (node (lf 8855301943827497287824) (lf 1053936877918912556) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 135804653068487) (lf 5903633718300100444168) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326247) (lf 1071946878650138660) (lf 3326247) (lf 3326247))) (node (node (lf 2214846487) (lf 112162668904506) (lf 2214846487) (lf 2214846487)) (node (lf 102816283967642) (lf 1116991671688282164) (lf 102816283967642) (lf 102816283967642)) (node (lf 123710025179345) (lf 1044953869933281288) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440993) (lf 972885277557686334) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1335443) (lf 14362402902) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 8633886960198017777692) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 9150548936441364922432) (lf 1663051) (lf 1663051)) (node (lf 132507192107217) (lf 6272631656766815633428) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 139271) (lf 918833285130780683) (lf 139271) (lf 139271)) (node (lf 1062946280693858444) (lf 963862686079828008) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7583965261) (lf 128649974825060) (lf 7583965261) (lf 7583965261)) (node (lf 210014640521278) (lf 6272613645666841002010) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 810733704834072708) (lf 98967321215016) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1482805) (lf 9150638997438796218412) (lf 1482805) (lf 1482805)) (node (lf 8120901719) (lf 6493992579054663139336) (lf 8120901719) (lf 8120901719)) (node (lf 3522869) (lf 882796790993633318) (lf 3522869) (lf 3522869))) (node (node (lf 53330676293661) (lf 131954281152576) (lf 53330676293661) (lf 53330676293661)) (node (lf 96111964126363120197550110) (lf 864791190858891318) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15772442819) (lf 7969660049559096819724) (lf 15772442819) (lf 15772442819)) (node (lf 3441003) (lf 1071975465952673854) (lf 3441003) (lf 3441003)))) (node (node (node (lf 10000375941) (lf 16643981319) (lf 10000375941) (lf 10000375941)) (node (lf 128104447385737) (lf 8264979100320919928860) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388921925) (lf 1080976068271833164) (lf 44535388921925) (lf 44535388921925)) (node (lf 811059) (lf 7674737328758622568468) (lf 811059) (lf 811059))) (node (node (lf 1302663) (lf 1053944576715079738) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 8855247897879028072492) (lf 16040452267) (lf 16040452267)) (node (lf 1080987069898653840) (lf 792710508083281932) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3293453) (lf 792721499508572192) (lf 3293453) (lf 3293453))) (node (node (lf 7896026205551422750854) (lf 105564659515436) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638307581975) (lf 837768493448773684) (lf 34638307581975) (lf 34638307581975)) (node (lf 120960373571738) (lf 7674611221371986198536) (lf 120960373571738) (lf 120960373571738)) (node (lf 3211591) (lf 8191291208715307974694) (lf 3211591) (lf 3211591))) (node (node (lf 1008911880453062800) (lf 123159664394326) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1597507) (lf 963870382661222454) (lf 1597507) (lf 1597507)) (node (lf 16108036264) (lf 6051252709085342334988) (lf 16108036264) (lf 16108036264)) (node (lf 3252619) (lf 8781623065464292442182) (lf 3252619) (lf 3252619)))) (node (node (node (lf 92918464454789) (lf 819747500218302504) (lf 92918464454789) (lf 92918464454789)) (node (lf 129205167038635) (lf 7084324435803647606824) (lf 129205167038635) (lf 129205167038635)) (node (lf 130305886822541) (lf 1117010363385823316) (lf 130305886822541) (lf 130305886822541)) (node (lf 958549) (lf 7231862349700968775702) (lf 958549) (lf 958549))) (node (node (lf 5436088337) (lf 136347495596043) (lf 5436088337) (lf 5436088337)) (node (lf 132503030849705) (lf 8855274919476792344620) (lf 132503030849705) (lf 132503030849705)) (node (lf 52232775721031) (lf 5534653800828964536328) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293467) (lf 1044949473497317408) (lf 3293467) (lf 3293467))) (node (node (lf 33537319477261) (lf 12080431156) (lf 33537319477261) (lf 33537319477261)) (node (lf 8120606761) (lf 963869282075836468) (lf 8120606761) (lf 8120606761)) (node (lf 123710025162959) (lf 127552476135432) (lf 123710025162959) (lf 123710025162959)) (node (lf 3490125) (lf 891809487940730928) (lf 3490125) (lf 3490125))) (node (node (lf 55528357437477) (lf 16107044966) (lf 55528357437477) (lf 55528357437477)) (node (lf 6778626117) (lf 8855491097756464660534) (lf 6778626117) (lf 6778626117)) (node (lf 1071986469458493610) (lf 936825693676224524) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3359103)))) (node (node (node (node (lf 1106053) (lf 12214255627) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952419553286) (lf 774704904660156444) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5973270597) (lf 9150593969139103825978) (lf 5973270597) (lf 5973270597)) (node (lf 131957436268750) (lf 6272586620770541846548) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 95118293082253) (lf 94564711235595) (lf 95118293082253) (lf 95118293082253)) (node (lf 11068316684945203691532) (lf 819747498003709992) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14966989007) (lf 1053959967663226966) (lf 14966989007) (lf 14966989007)) (node (lf 1693419988264583256) (lf 8781532967083465801750) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14161191059) (lf 102265050841116) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 9150548925446248644652) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571270) (lf 7231799291609604079624) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3309867) (lf 7969885242734605287460) (lf 3309867) (lf 3309867))) (node (node (lf 4228112411) (lf 12483067962) (lf 4228112411) (lf 4228112411)) (node (lf 4094124061) (lf 7527109351664846848054) (lf 4094124061) (lf 4094124061)) (node (lf 123709890961569) (lf 5534689831825006821388) (lf 123709890961569) (lf 123709890961569)) (node (lf 3375461) (lf 936857579513495614) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1089541) (lf 15033171979) (lf 1089541) (lf 1089541)) (node (lf 3288670245) (lf 7084369465202851627036) (lf 3288670245) (lf 3288670245)) (node (lf 113813212455107) (lf 9150593972437638709312) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507057856721) (lf 7305658332095684329492) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 385055) (lf 98965375451188) (lf 385055) (lf 385055)) (node (lf 4228259887) (lf 92365822656552) (lf 4228259887) (lf 4228259887)) (node (lf 7583965201) (lf 1117021358502264932) (lf 7583965201) (lf 7583965201)) (node (lf 3318163) (lf 7674566195271317061658) (lf 3318163) (lf 3318163))) (node (node (lf 810733704834072708) (lf 112161460944936) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3557072917) (lf 819754093865517108) (lf 3557072917) (lf 3557072917)) (node (lf 8120967257) (lf 7674584199774221926408) (lf 8120967257) (lf 8120967257)) (node (lf 3309881) (lf 999890383050096678) (lf 3309881) (lf 3309881))) (node (node (lf 106113677910173) (lf 123158993305676) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362592305) (lf 918834385179476022) (lf 4362592305) (lf 4362592305)) (node (lf 1603345245797105732) (lf 5682272791614206427148) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3375473) (lf 1044943978355015748) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13221666949) (lf 774704907143184412) (lf 13221666949) (lf 13221666949)) (node (lf 1044928033423917192) (lf 7527136358968959959068) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1495239061920104516) (lf 112157031956556) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2007267) (lf 7674755343157132083220) (lf 2007267) (lf 2007267))) (node (node (lf 1695903) (lf 1053947873035026443) (lf 1695903) (lf 1695903)) (node (lf 35737416605737) (lf 819749695819005996) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134467) (lf 1103500665894404116) (lf 14430134467) (lf 14430134467)) (node (lf 3260687) (lf 891800691847708704) (lf 3260687) (lf 3260687))) (node (node (lf 102815008792731) (lf 11543543852) (lf 102815008792731) (lf 102815008792731)) (node (lf 135252212596902) (lf 9150422829054728552500) (lf 135252212596902) (lf 135252212596902)) (node (lf 1810589) (lf 7231916385199915925512) (lf 1810589) (lf 1810589)) (node (lf 3342663) (lf 1071984265803972646) (lf 3342663) (lf 3342663))) (node (node (lf 2886000675) (lf 131955757547606) (lf 2886000675) (lf 2886000675)) (node (lf 13356277955) (lf 1008906378800791606) (lf 13356277955) (lf 13356277955)) (node (lf 61030076604459) (lf 7305631306099873546252) (lf 61030076604459) (lf 61030076604459)) (node (lf 3449251) (lf 1044957173836922968) (lf 3449251) (lf 3449251)))) (node (node (node (lf 92368171745412) (lf 92368305684520) (lf 92368171745412) (lf 92368171745412)) (node (lf 8633859947400709554314) (lf 9150359772062875484200) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854109071898132620) (lf 1080987063388209236) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023543) (lf 7453232285785140805654) (lf 2023543) (lf 2023543))) (node (node (lf 11879456909) (lf 123154631278688) (lf 11879456909) (lf 11879456909)) (node (lf 132503030833321) (lf 8265006130714777223212) (lf 132503030833321) (lf 132503030833321)) (node (lf 103367511432038939215151174) (lf 6124949611188743929864) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3522845) (lf 7674593222366639472676) (lf 3522845) (lf 3522845))) (node (node (lf 10478020867438799912972) (lf 102266795671606) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1405189058061565992) (lf 1080962874132299828) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 1008928926440472734) (lf 7969876220142187741192) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3424597) (lf 1071953475719905328) (lf 3424597) (lf 3424597))) (node (node (lf 88253503491431971867082756) (lf 136355548954736) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13691822274) (lf 8265006138411358617658) (lf 13691822274) (lf 13691822274)) (node (lf 15906726093) (lf 7674728317161321299980) (lf 15906726093) (lf 15906726093)) (lf 3473791)))) (node (node (node (node (lf 1597573) (lf 12886007872) (lf 1597573) (lf 1597573)) (node (lf 6715398561535624495238) (lf 6715425576528734748700) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5973270537) (lf 1116994970223165498) (lf 5973270537) (lf 5973270537)) (node (lf 131957436039342) (lf 7674539170375017906196) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 112710479093893) (lf 1053936880133685292) (lf 112710479093893) (lf 112710479093893)) (node (lf 130303739125925) (lf 7527136365566029725736) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040714443) (lf 9150639020528540401750) (lf 16040714443) (lf 16040714443)) (node (lf 1121531563521933528) (lf 8191291199919214952470) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12013756563) (lf 117658213859356) (lf 12013756563) (lf 12013756563)) (node (lf 12148170915) (lf 8855446056262632734764) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061472918) (lf 1044917586049024008) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3522861) (lf 765703200279183398) (lf 3522861) (lf 3522861))) (node (node (lf 6375858207) (lf 136351925076026) (lf 6375858207) (lf 6375858207)) (node (lf 4094074925) (lf 837769592960401462) (lf 4094074925) (lf 4094074925)) (node (lf 1013431976714764448) (lf 6124985642184786214924) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3506533) (lf 1071965570347876414) (lf 3506533) (lf 3506533)))) (node (node (node (lf 4630585349) (lf 1138788) (lf 4630585349) (lf 4630585349)) (node (lf 10920688686960707141640) (lf 8264961085922410414108) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 129206375243971) (lf 1053947873035337792) (lf 129206375243971) (lf 129206375243971)) (node (lf 1085498367919587536) (lf 7305703368091958116372) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1187979) (lf 864791188308672519) (lf 1187979) (lf 1187979)) (node (lf 7449468971) (lf 6715425585324827770924) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353741) (lf 1117024657037197414) (lf 132506252353741) (lf 132506252353741)) (node (lf 3383707) (lf 127553684095002) (lf 3383707) (lf 3383707))) (node (node (lf 10256777044239291965446) (lf 11275108392) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 134152566751396) (lf 819754095073476660) (lf 134152566751396) (lf 134152566751396)) (node (lf 16644776150) (lf 6494001586253917896712) (lf 16644776150) (lf 16644776150)) (node (lf 3522875) (lf 7674728331454972461094) (lf 3522875) (lf 3522875))) (node (node (lf 123705863938193) (lf 136353133035596) (lf 123705863938193) (lf 123705863938193)) (node (lf 4362575905) (lf 1008906378532257846) (lf 4362575905) (lf 4362575905)) (node (lf 61029808136231) (lf 7305586270103599759372) (lf 61029808136231) (lf 61029808136231)) (node (lf 3482023) (lf 1044953873959813188) (lf 3482023) (lf 3482023)))) (node (node (node (lf 319495) (lf 1008892087766876188) (lf 319495) (lf 319495)) (node (lf 58827026571307) (lf 864776897073512476) (lf 58827026571307) (lf 58827026571307)) (node (lf 114912724082885) (lf 1053954470105104460) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023635) (lf 5903651740395191353366) (lf 2023635) (lf 2023635))) (node (node (lf 1140957193) (lf 1053954470104891403) (lf 1140957193) (lf 1140957193)) (node (lf 91880723694654925561987088) (lf 819749697026965548) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 46734814781461) (lf 792723702222815268) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162391) (lf 999887084515213344) (lf 3162391) (lf 3162391))) (node (node (lf 12550643867) (lf 100067638165556) (lf 12550643867) (lf 12550643867)) (node (lf 4362526773) (lf 8265006135112823734324) (lf 4362526773) (lf 4362526773)) (node (lf 1826911) (lf 8191147077034557440008) (lf 1826911) (lf 1826911)) (node (lf 3162443) (lf 972870983906476074) (lf 3162443) (lf 3162443))) (node (node (lf 11476983971) (lf 128657893703776) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 9150593966940080570422) (lf 13624729795) (lf 13624729795)) (node (lf 1630361895557480490) (lf 1044925282898968588) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3219847))) (node (node (node (lf 221195) (lf 810742494416699403) (lf 221195) (lf 221195)) (node (lf 1417261) (lf 7527082322370501181480) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 131948912345172) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 765694404186161174) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940553) (lf 131948912345099) (lf 14026940553) (lf 14026940553)) (node (lf 106114751733905) (lf 8855301941074556616748) (lf 106114751733905) (lf 106114751733905)) (node (lf 119311441748167) (lf 5903624711100845686792) (lf 119311441748167) (lf 119311441748167)) (node (lf 3277089) (lf 7231916400593078714404) (lf 3277089) (lf 3277089))) (node (node (lf 121506572181645) (lf 117659958689846) (lf 121506572181645) (lf 121506572181645)) (node (lf 34638710399019) (lf 8855401024664405458996) (lf 34638710399019) (lf 34638710399019)) (node (lf 53332689952801) (lf 7969885227341442498568) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359063) (lf 7674737344151785357360) (lf 3359063) (lf 3359063))) (node (node (lf 95119098552453) (lf 7084306414808068325404) (lf 95119098552453) (lf 95119098552453)) (node (lf 112163408068740) (lf 8855301948771138011194) (lf 112163408068740) (lf 112163408068740)) (node (lf 15906480301) (lf 7969885229540465754124) (lf 15906480301) (lf 15906480301)) (lf 10470121500))))) (node (node (node (node (node (lf 286725) (lf 11543830572) (lf 286725) (lf 286725)) (node (lf 810740302977712260) (lf 9150341751067296202780) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 118211393151171) (lf 1080966172667183162) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129856929839) (lf 5682272796012252938260) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1400971) (lf 918828887084204043) (lf 1400971) (lf 1400971)) (node (lf 24741897609229) (lf 6863008542915004121128) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 1080992560946430036) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 972859988790198294) (lf 7986798647) (lf 7986798647))) (node (node (lf 1204243) (lf 1080992562758418538) (lf 1204243) (lf 1204243)) (node (lf 8855301943827497320616) (lf 1008900880974118956) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 119311441649815) (lf 8191020976244990836744) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227943) (lf 891802890870964260) (lf 3227943) (lf 3227943))) (node (node (lf 990879889489035404) (lf 131953610063926) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12550815914) (lf 98962892423220) (lf 12550815914) (lf 12550815914)) (node (lf 123710025212121) (lf 7969930263337716285448) (lf 123710025212121) (lf 123710025212121)) (node (lf 3318163) (lf 891820483057057854) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 1106004) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 8264952078723155656732) (lf 1384489) (lf 1384489)) (node (lf 1477229061658427460) (lf 105559827841088) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 202317723713584) (lf 7231844334202947633172) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 7527046280383705464964) (lf 819754091852234763) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062946280693907620) (lf 918826688598081576) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6510223439) (lf 1080987063388258400) (lf 6510223439) (lf 6510223439)) (node (lf 7449862207) (lf 8781623039076013375510) (lf 7449862207) (lf 7449862207))) (node (node (lf 10182836931262867980292) (lf 131951865233436) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12550824099) (lf 1080958476085936172) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882133) (lf 6125039683181291503624) (lf 66526426882133) (lf 66526426882133)) (node (lf 3309873) (lf 8191147093527231856678) (lf 3309873) (lf 3309873))) (node (node (lf 14966579355) (lf 12885721152) (lf 14966579355) (lf 14966579355)) (node (lf 4362592311) (lf 7896071254737473241142) (lf 4362592311) (lf 4362592311)) (node (lf 6913040483) (lf 7305577262904345001996) (lf 6913040483) (lf 6913040483)) (node (lf 3457383) (lf 1071971067906097214) (lf 3457383) (lf 3457383)))) (node (node (node (lf 10000343173) (lf 15704612970) (lf 10000343173) (lf 10000343173)) (node (lf 128104447402121) (lf 9150404801462079504412) (lf 128104447402121) (lf 128104447402121)) (node (lf 15772246211) (lf 112156897607756) (lf 15772246211) (lf 15772246211)) (node (lf 974947) (lf 7674728321559367811092) (lf 974947) (lf 974947))) (node (node (lf 1302667) (lf 864793387331960843) (lf 1302667) (lf 1302667)) (node (lf 11879702695) (lf 8264952087519248678956) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322190992) (lf 1103463281961631756) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3293449) (lf 738678303980027936) (lf 3293449) (lf 3293449))) (node (node (lf 963857191810515078) (lf 98967589650476) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228309031) (lf 7527109350565335220276) (lf 4228309031) (lf 4228309031)) (node (lf 122060556353738) (lf 8191102041038283653128) (lf 122060556353738) (lf 122060556353738)) (node (lf 3473729) (lf 8191246172719034187814) (lf 3473729) (lf 3473729))) (node (node (lf 1008911880453079196) (lf 15704342612) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1581216) (lf 1116992771199762486) (lf 1581216) (lf 1581216)) (node (lf 136905372803241) (lf 7231817308207136849932) (lf 136905372803241) (lf 136905372803241)) (node (lf 3473779) (lf 1044949476047454278) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1630343) (lf 774711504212951080) (lf 1630343) (lf 1630343)) (node (lf 102816082665643) (lf 6641602578033813061672) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306155323589) (lf 117654589980756) (lf 130306155323589) (lf 130306155323589)) (node (lf 1108019663920054450) (lf 1044923084546768918) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 3288473609) (lf 9328951380) (lf 3288473609) (lf 3288473609)) (node (lf 97318524526761) (lf 837764095402262572) (lf 97318524526761) (lf 97318524526761)) (node (lf 12544308434414017740820) (lf 118755108257854) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3195163) (lf 1044942876427452448) (lf 3195163) (lf 3195163))) (node (node (lf 18143888236557) (lf 117659824472116) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120623145) (lf 9150449850652492824628) (lf 8120623145) (lf 8120623145)) (node (lf 15101321431) (lf 909801896486092808) (lf 15101321431) (lf 15101321431)) (node (lf 3391821) (lf 7674737340853250474026) (lf 3391821) (lf 3391821))) (node (node (lf 8338730055520019054755) (lf 16107044964) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 1053942375477198902) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407411765419) (lf 7305703363693911605260) (lf 131407411765419) (lf 131407411765419)) (lf 3473789)))) (node (node (node (node (lf 548875) (lf 12080734260) (lf 548875) (lf 548875)) (node (lf 56628540153895) (lf 7084324429206577840156) (lf 56628540153895) (lf 56628540153895)) (node (lf 117661570228358) (lf 1008908577824047162) (lf 117661570228358) (lf 117661570228358)) (node (lf 7449927727) (lf 8781325800401094754324) (lf 7449927727) (lf 7449927727))) (node (node (lf 80999653353768227677749252) (lf 963864884028997643) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538124849165) (lf 7896026211044618059816) (lf 33538124849165) (lf 33538124849165)) (node (lf 7449862223) (lf 8855446079352376918102) (lf 7449862223) (lf 7449862223)) (node (lf 16577650871) (lf 7305793441184017317910) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659219) (lf 94568469331996) (lf 10134659219) (lf 10134659219)) (node (lf 8855301943827363070096) (lf 1080958476085788716) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 122609976533143) (lf 6272568599774962565128) (lf 122609976533143) (lf 122609976533143)) (node (lf 3522857) (lf 7305793448880598712356) (lf 3522857) (lf 3522857))) (node (node (lf 4228128799) (lf 12482936890) (lf 4228128799) (lf 4228128799)) (node (lf 4362575931) (lf 9150639001836842729524) (lf 4362575931) (lf 4362575931)) (node (lf 123710025179297) (lf 8781623031379431981064) (lf 123710025179297) (lf 123710025179297)) (node (lf 3473761) (lf 999906875724562494) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1597587) (lf 14362435670) (lf 1597587) (lf 1597587)) (node (lf 3288670247) (lf 8855247889082935050268) (lf 3288670247) (lf 3288670247)) (node (lf 12175202411205714526218) (lf 1008911876358930496) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 132507192074449) (lf 6493992585651732906004) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 253969) (lf 918833289358835764) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 9150548923247225389096) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 131948912361572) (lf 62128917192781) (lf 62128917192781)) (node (lf 210014103650366) (lf 720660606935629850) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 85771907383428) (lf 100066832859176) (lf 85771907383428) (lf 85771907383428)) (node (lf 3557187605) (lf 9150666019036560490540) (lf 3557187605) (lf 3557187605)) (node (lf 6510288981) (lf 738665109840494600) (lf 6510288981) (lf 6510288981)) (node (lf 3178809) (lf 891803990382592038) (lf 3178809) (lf 3178809))) (node (node (lf 10625612834976808796176) (lf 136352327729216) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1581121) (lf 8633941017687197483062) (lf 1581121) (lf 1581121)) (node (lf 15772442787) (lf 8191020978444014092300) (lf 15772442787) (lf 15772442787)) (node (lf 3457387) (lf 130857453862974) (lf 3457387) (lf 3457387)))) (node (node (node (lf 11074117765) (lf 16644104312) (lf 11074117765) (lf 11074117765)) (node (lf 128104984289417) (lf 8633913981795782049820) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535388921869) (lf 1117004865827668044) (lf 44535388921869) (lf 44535388921869)) (node (lf 679987) (lf 7969885233938512265236) (lf 679987) (lf 679987))) (node (node (lf 1433735) (lf 1080966174479351866) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 9150395803058917769260) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 127552745021452) (lf 1728595) (lf 1728595)) (node (lf 3162383) (lf 7305703374689027883040) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 11543412780) (lf 1269787) (lf 1269787)) (node (lf 100617327796375) (lf 837768493582991412) (lf 100617327796375) (lf 100617327796375)) (node (lf 122059885199514) (lf 1044928581165465608) (lf 122059885199514) (lf 122059885199514)) (node (lf 3227975) (lf 8191327237512327004198) (lf 3227975) (lf 3227975))) (node (node (lf 1335331) (lf 14362116182) (lf 1335331) (lf 1335331)) (node (lf 4765294659) (lf 8634040096878999814198) (lf 4765294659) (lf 4765294659)) (node (lf 16644907176) (lf 6272613637970259607564) (lf 16644907176) (lf 16644907176)) (node (lf 3375481) (lf 1044957172628963398) (lf 3375481) (lf 3375481)))) (node (node (node (lf 756683911430455428) (lf 819747494782369803) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129205167055019) (lf 774711500521963560) (lf 129205167055019) (lf 129205167055019)) (node (lf 8707854109071898132676) (lf 123152013983828) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958517) (lf 1044925283570057238) (lf 958517) (lf 958517))) (node (node (lf 5436219409) (lf 136348770959444) (lf 5436219409) (lf 5436219409)) (node (lf 132504104607919) (lf 9150422824656682041388) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232775720983) (lf 5682227753418909384712) (lf 52232775720983) (lf 52232775720983)) (node (lf 3440925) (lf 8191327234213792120864) (lf 3440925) (lf 3440925))) (node (node (lf 10477894764999764770828) (lf 128654940913716) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8120705065) (lf 1008905279020630068) (lf 8120705065) (lf 8120705065)) (node (lf 123710025162911) (lf 1071931485487349768) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244369) (lf 972874282441359408) (lf 3244369) (lf 3244369))) (node (node (lf 55528894308389) (lf 16643981414) (lf 55528894308389) (lf 55528894308389)) (node (lf 6778691653) (lf 7527136375461634375738) (lf 6778691653) (lf 6778691653)) (node (lf 1062978719843958954) (lf 972854491232059404) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3383707)))) (node (node (node (node (lf 1138821) (lf 12214951990) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 8633850931400998748188) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4765294601) (lf 1080966172667314234) (lf 4765294601) (lf 4765294601)) (node (lf 131957436268718) (lf 693635710636474388) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 112710479126669) (lf 94567328940076) (lf 112710479126669) (lf 112710479126669)) (node (lf 11068316686594672459788) (lf 9150404808059149271080) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 16040730831) (lf 1080981565830103126) (lf 16040730831) (lf 16040730831)) (node (lf 136905775456473) (lf 7674737329858134196246) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10403111059) (lf 105563585773596) (lf 10403111059) (lf 10403111059)) (node (lf 3959873587) (lf 1008900881242652716) (lf 3959873587) (lf 3959873587)) (node (lf 8191327264458147414166) (lf 7305586267904576503816) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3375405) (lf 8191246171619522560036) (lf 3375405) (lf 3375405))) (node (node (lf 6375596059) (lf 12483084346) (lf 6375596059) (lf 6375596059)) (node (lf 4362575925) (lf 837769591886659638) (lf 4362575925) (lf 4362575925)) (node (lf 123709890896033) (lf 5682263784414951669772) (lf 123709890896033) (lf 123709890896033)) (node (lf 3391845) (lf 972886377069330494) (lf 3391845) (lf 3391845)))) (node (node (node (lf 872488965) (lf 15033524320) (lf 872488965) (lf 872488965)) (node (lf 26940786647049) (lf 7527091322972686172188) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893214411) (lf 1053947873035321408) (lf 13893214411) (lf 13893214411)) (node (lf 132507057856689) (lf 1044926382947483668) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 647199) (lf 1053941275965161483) (lf 647199) (lf 647199)) (node (lf 7449485359) (lf 1053934678895804456) (lf 7449485359) (lf 7449485359)) (node (lf 101553901350691461298487312) (lf 1117024657037197412) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3416479) (lf 1044926383350136858) (lf 3416479) (lf 3416479))) (node (node (lf 98966516703364) (lf 11274977320) (lf 98966516703364) (lf 98966516703364)) (node (lf 33538661720085) (lf 7896026217641687826484) (lf 33538661720085) (lf 33538661720085)) (node (lf 136904298930391) (lf 7969732104954111623176) (lf 136904298930391) (lf 136904298930391)) (node (lf 3359035) (lf 127554489401382) (lf 3359035) (lf 3359035))) (node (node (lf 123705863954589) (lf 13691027532) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362592289) (lf 918834386253217846) (lf 4362592289) (lf 4362592289)) (node (lf 1603345245797105700) (lf 6051207673089068548108) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3408241) (lf 8781541999571487998020) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13221798021) (lf 918820095219302428) (lf 13221798021) (lf 13221798021)) (node (lf 1044931881915957384) (lf 864776895999770652) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1495239061920104460) (lf 1053954470105088076) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2007251) (lf 7969930269934786052116) (lf 2007251) (lf 2007251))) (node (node (lf 1695919) (lf 112159514853452) (lf 1695919) (lf 1695919)) (node (lf 62125695672361) (lf 7896026213243641315372) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134419) (lf 134705744871444) (lf 14430134419) (lf 14430134419)) (node (lf 3293455) (lf 909815090625626144) (lf 3293455) (lf 3293455))) (node (node (lf 10671595675) (lf 11543560236) (lf 10671595675) (lf 10671595675)) (node (lf 135252212596886) (lf 7527136372163099492404) (lf 135252212596886) (lf 135252212596886)) (node (lf 15101305037) (lf 7305703361494888349704) (lf 15101305037) (lf 15101305037)) (node (lf 3408201) (lf 7969786166841337839658) (lf 3408201) (lf 3408201))) (node (node (lf 11208532131) (lf 136353804124246) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 1008906378935009334) (lf 13624713411) (lf 13624713411)) (node (lf 1630363545429098570) (lf 7674566187574735667212) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3473785) (lf 1071984269159415896) (lf 3473785) (lf 3473785)))) (node (node (node (lf 92368641532038) (lf 92368037265448) (lf 92368641532038) (lf 92368641532038)) (node (lf 8633913991695816810634) (lf 6715425583125804515368) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8707854107422429315212) (lf 1117015860944044116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 991351) (lf 7969741119849947774998) (lf 991351) (lf 991351))) (node (node (lf 14026940557) (lf 1053965465221333003) (lf 14026940557) (lf 14026940557)) (node (lf 106114751766673) (lf 864785693166534700) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511405016791359471638) (lf 630578718783406088) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178785) (lf 8191102056431446442020) (lf 3178785) (lf 3178785))) (node (node (lf 88521223397525) (lf 105565330604086) (lf 88521223397525) (lf 88521223397525)) (node (lf 1405189058732671016) (lf 1116991671688134708) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 1843297) (lf 1044942874816839688) (lf 1843297) (lf 1843297)) (node (lf 3473749) (lf 7305793455477668479024) (lf 3473749) (lf 3473749))) (node (node (lf 99517145063587) (lf 6346436651858344083484) (lf 99517145063587) (lf 99517145063587)) (node (lf 112163408068740) (lf 864793389747929146) (lf 112163408068740) (lf 112163408068740)) (node (lf 15906726061) (lf 7969876222341210996748) (lf 15906726061) (lf 15906726061)) (lf 3506559)))) (node (node (node (node (lf 1138823) (lf 12885426187) (lf 1138823) (lf 1138823)) (node (lf 783718705347707014) (lf 6862999529118679597084) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5973352517) (lf 9150639005135377612858) (lf 5973352517) (lf 5973352517)) (node (lf 131407344681134) (lf 8781343814799604269076) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 112711552835717) (lf 1080958476085461003) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390243469) (lf 864783493069537320) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 123152148234336) (lf 14966972615) (lf 14966972615)) (node (lf 136905574121688) (lf 1044949472826228758) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 14161240211) (lf 123155772080156) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 94564845912108) (lf 12148170899) (lf 12148170899)) (node (lf 9076798001593970114710) (lf 5903651732698609958920) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178801) (lf 1044928583178731558) (lf 3178801) (lf 3178801))) (node (node (lf 10805829787) (lf 112163071557696) (lf 10805829787) (lf 10805829787)) (node (lf 4094074909) (lf 837769593094619190) (lf 4094074909) (lf 4094074909)) (node (lf 1013431976714698912) (lf 6272559594774731063308) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3539301) (lf 127556905418814) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1409392645) (lf 1106022) (lf 1409392645) (lf 1409392645)) (node (lf 97318121824421) (lf 819740900799725596) (lf 97318121824421) (lf 97318121824421)) (node (lf 15772262603) (lf 1080969471202213952) (lf 15772262603) (lf 15772262603)) (node (lf 1085498367919587504) (lf 7969786154746709934100) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1187975) (lf 864791188308672523) (lf 1187975) (lf 1187975)) (node (lf 4228243495) (lf 6862999537914772619308) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556881) (lf 9150666053121420951658) (lf 123709085556881) (lf 123709085556881)) (node (lf 3178761) (lf 1044942876024799258) (lf 3178761) (lf 3178761))) (node (node (lf 84023517546408279781031942) (lf 11275124776) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 134152566751380) (lf 8633895980591412068404) (lf 134152566751380) (lf 134152566751380)) (node (lf 136354476007638) (lf 7231871349203642138632) (lf 136354476007638) (lf 136354476007638)) (node (lf 3162431) (lf 7969876236634862157862) (lf 3162431) (lf 3162431))) (node (node (lf 123708011454621) (lf 14362001492) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362477601) (lf 100062269702198) (lf 4362477601) (lf 4362477601)) (node (lf 13208400242012121219142) (lf 6051225687487578062860) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3506545) (lf 8781623064364780814404) (lf 3506545) (lf 3506545)))) (node (node (node (lf 581639) (lf 1053928081825431563) (lf 581639) (lf 581639)) (node (lf 58827831877675) (lf 864776897207730204) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323595) (lf 1117004865827815500) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023603) (lf 693636810148102166) (lf 2023603) (lf 2023603))) (node (node (lf 2214731789) (lf 1053954472319729740) (lf 2214731789) (lf 2214731789)) (node (lf 91882494649641645491191848) (lf 7084387488397454164012) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 48933972254741) (lf 134705745002532) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211543) (lf 127554086748192) (lf 3211543) (lf 3211543))) (node (node (lf 12550627475) (lf 102266661453876) (lf 12550627475) (lf 12550627475)) (node (lf 3691421737) (lf 864790091213045812) (lf 3691421737) (lf 3691421737)) (node (lf 6510338135) (lf 1044931879700398088) (lf 6510338135) (lf 6510338135)) (node (lf 3195211) (lf 127554757836842) (lf 3195211) (lf 3195211))) (node (node (lf 12013854883) (lf 131956428636256) (lf 12013854883) (lf 12013854883)) (node (lf 14161600707) (lf 100062404050998) (lf 14161600707) (lf 14161600707)) (node (lf 131407546245347) (lf 1044926382410612748) (lf 131407546245347) (lf 131407546245347)) (lf 3375485))) (node (node (node (lf 352267) (lf 810742500255236140) (lf 352267) (lf 352267)) (node (lf 26941055131685) (lf 810740297540993064) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 136347495727188) (lf 5436465223) (lf 5436465223)) (node (lf 974951) (lf 792716001950433302) (lf 974951) (lf 974951))) (node (node (lf 11879587985) (lf 136347495727115) (lf 11879587985) (lf 11879587985)) (node (lf 132504104607913) (lf 9150449846254446313516) (lf 132504104607913) (lf 132504104607913)) (node (lf 119311441748119) (lf 6051198663690790535176) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293473) (lf 7305703376888051138596) (lf 3293473) (lf 3293473))) (node (node (lf 720662262378037388) (lf 123157516910646) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 34638576050203) (lf 9150548929844295155764) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287299617) (lf 8191246156226359771144) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408215) (lf 7969885249331675054128) (lf 3408215) (lf 3408215))) (node (node (lf 99517145063557) (lf 7527028272577902870556) (lf 99517145063557) (lf 99517145063557)) (node (lf 13691822212) (lf 9150449853951027707962) (lf 13691822212) (lf 13691822212)) (node (lf 1080994218401956012) (lf 1044943974596919308) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 11274616839))))) (node (node (node (node (node (lf 548869) (lf 11543863340) (lf 548869) (lf 548869)) (node (lf 810742502000967812) (lf 6641602571436743295004) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 963883583311200390) (lf 1116994970223018042) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584211047) (lf 6124994653782087483412) (lf 7584211047) (lf 7584211047))) (node (node (lf 1663115) (lf 918828891312324652) (lf 1663115) (lf 1663115)) (node (lf 33538124898317) (lf 7084369471799921393704) (lf 33538124898317) (lf 33538124898317)) (node (lf 7449731147) (lf 1117021358502264916) (lf 7449731147) (lf 7449731147)) (node (lf 7986667575) (lf 999881586957074454) (lf 7986667575) (lf 7986667575))) (node (node (lf 1543675923) (lf 1117021359777448042) (lf 1543675923) (lf 1543675923)) (node (lf 8855234388183685070992) (lf 94564711563308) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135804250415255) (lf 8781316786604770230280) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260711) (lf 936838887815757860) (lf 3260711) (lf 3260711))) (node (node (lf 1302559) (lf 136351656640566) (lf 1302559) (lf 1302559)) (node (lf 12550815898) (lf 1116991671688265780) (lf 12550815898) (lf 12550815898)) (node (lf 123710025212113) (lf 1044949471886704648) (lf 123710025212113) (lf 123710025212113)) (node (lf 3375457) (lf 909834881834975294) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1335435) (lf 688139) (lf 1335435) (lf 1335435)) (node (lf 26940786663461) (lf 810733701544968220) (lf 26940786663461) (lf 26940786663461)) (node (lf 1477229060987322376) (lf 105559962058816) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 1657386792661942320) (lf 7305631310497920057364) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 7527046286980976582794) (lf 837768496066019380) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062946280693907596) (lf 918826689671823400) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62128917192783) (lf 1117015860944093280) (lf 62128917192783) (lf 62128917192783)) (node (lf 210014640652382) (lf 6051252716781923729434) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 99516339626131) (lf 136349911810076) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550824083) (lf 1116987273641771052) (lf 12550824083) (lf 12550824083)) (node (lf 6510288983) (lf 720650711330979848) (lf 6510288983) (lf 6510288983)) (node (lf 3424565) (lf 1044931881713664038) (lf 3424565) (lf 3424565))) (node (node (lf 14966579351) (lf 12885737536) (lf 14966579351) (lf 14966579351)) (node (lf 4362592287) (lf 8265006136212335362102) (lf 4362592287) (lf 4362592287)) (node (lf 7181475939) (lf 7453151215494289850380) (lf 7181475939) (lf 7181475939)) (node (lf 3359083) (lf 999917870841004094) (lf 3359083) (lf 3359083)))) (node (node (node (lf 11074084997) (lf 16107233392) (lf 11074084997) (lf 11074084997)) (node (lf 97318121808009) (lf 7084387479601361141788) (lf 97318121808009) (lf 97318121808009)) (node (lf 8634004080183119200394) (lf 112157031825484) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 974931) (lf 7969876226739257507860) (lf 974931) (lf 974931))) (node (node (lf 1433739) (lf 102260219002891) (lf 1433739) (lf 1433739)) (node (lf 16040468655) (lf 810742497637990444) (lf 16040468655) (lf 16040468655)) (node (lf 1080978823360118928) (lf 720652914045222924) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3195149) (lf 1044926383752790048) (lf 3195149) (lf 3195149))) (node (node (lf 963870385950048390) (lf 100067101294636) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4228309015) (lf 837768492375031860) (lf 4228309015) (lf 4228309015)) (node (lf 122060556353690) (lf 1044926382142177288) (lf 122060556353690) (lf 122060556353690)) (node (lf 3522881) (lf 1044946175365038118) (lf 3522881) (lf 3522881))) (node (node (lf 8265006124671624773776) (lf 16107044948) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12953452704) (lf 8265105215404137693238) (lf 12953452704) (lf 12953452704)) (node (lf 16644964585) (lf 7305604284502109274124) (lf 16644964585) (lf 16644964585)) (node (lf 3506547) (lf 8191327255104513048646) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1122313) (lf 810740295393411083) (lf 1122313) (lf 1122313)) (node (lf 129204361732267) (lf 6715389554328785485864) (lf 129204361732267) (lf 129204361732267)) (node (lf 121510062301325) (lf 1053959967663112276) (lf 121510062301325) (lf 121510062301325)) (node (lf 991349) (lf 6272631657866327261206) (lf 991349) (lf 991349))) (node (node (lf 5435957257) (lf 128649974677515) (lf 5435957257) (lf 5435957257)) (node (lf 106114751783085) (lf 837764095536480300) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544308436063486509076) (lf 130857453920366) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3244315) (lf 7969885240535582031904) (lf 3244315) (lf 3244315))) (node (node (lf 15944730714125) (lf 123157382692916) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362510377) (lf 918833285667848244) (lf 4362510377) (lf 4362510377)) (node (lf 15101321423) (lf 936823494652968968) (lf 15101321423) (lf 15101321423)) (node (lf 3440973) (lf 1044953872214982698) (lf 3440973) (lf 3440973))) (node (node (lf 1351717) (lf 16643981412) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 1080963973644075062) (lf 1613893) (lf 1613893)) (node (lf 1071986469458690250) (lf 7969786150348663422988) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3506557)))) (node (node (node (node (lf 286739) (lf 12214255623) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 774704903452196892) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 963883583311200390) (lf 8634085135074296856634) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 132507192090831) (lf 6051225691885624573972) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 81000833945388945089052676) (lf 1008900880973791243) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068316686594672508964) (lf 8264961092519480180776) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14027448523) (lf 9150593984532266614870) (lf 14027448523) (lf 14027448523)) (node (lf 136356019486902) (lf 7674728322658879438870) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 10403094675) (lf 98966515908636) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 1116987273641623596) (lf 1466419) (lf 1466419)) (node (lf 135804653068439) (lf 6493929528659879837704) (lf 135804653068439) (lf 135804653068439)) (node (lf 3162411) (lf 7674728330355460833316) (lf 3162411) (lf 3162411))) (node (node (lf 6375612447) (lf 117660227125306) (lf 6375612447) (lf 6375612447)) (node (lf 4094124085) (lf 9150666023434607001652) (lf 4094124085) (lf 4094124085)) (node (lf 123710025113761) (lf 1044957168468213768) (lf 123710025113761) (lf 123710025113761)) (node (lf 3490145) (lf 127556502716478) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597603) (lf 15033171975) (lf 1597603) (lf 1597603)) (node (lf 26940786663433) (lf 9150395794262824747036) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291179273090748661770) (lf 1008911876493148224) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192074417) (lf 7231862348601457147924) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 385041) (lf 1008905281906409524) (lf 385041) (lf 385041)) (node (lf 3288719403) (lf 1008898682353614888) (lf 3288719403) (lf 3288719403)) (node (lf 7584096337) (lf 136347495743588) (lf 7584096337) (lf 7584096337)) (node (lf 3187075) (lf 7231844337501482516506) (lf 3187075) (lf 3187075))) (node (node (lf 98966516703378) (lf 102265856147496) (lf 98966516703378) (lf 98966516703378)) (node (lf 4094074917) (lf 6863008549512073887796) (lf 4094074917) (lf 4094074917)) (node (lf 66526963769429) (lf 7231862342004387381256) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227961) (lf 909818389160509478) (lf 3227961) (lf 3227961))) (node (node (lf 10625756950164884652048) (lf 13690896460) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4362592317) (lf 8855301946572114755638) (lf 4362592317) (lf 4362592317)) (node (lf 128658095751330) (lf 1044916486805815308) (lf 128658095751330) (lf 128658095751330)) (node (lf 3506539) (lf 7674737355146901635140) (lf 3506539) (lf 3506539)))) (node (node (node (lf 13221601413) (lf 16644137080) (lf 13221601413) (lf 13221601413)) (node (lf 792726454291169416) (lf 8855274910680699322396) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 42336231399437) (lf 963882477154910284) (lf 42336231399437) (lf 42336231399437)) (node (lf 13651122103079349665842) (lf 8191246162823429537812) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1695879) (lf 1116994970222805003) (lf 1695879) (lf 1695879)) (node (lf 1071953480082866342) (lf 6863008545114027376684) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 5839167571) (lf 1103472078591655956) (lf 5839167571) (lf 5839167571)) (node (lf 3211535) (lf 7969786161343779700768) (lf 3211535) (lf 3211535))) (node (node (lf 85231410240267290920763402) (lf 117659287601196) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135801968320663) (lf 8633913994989921583156) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843421) (lf 8781415865796572561416) (lf 1843421) (lf 1843421)) (node (lf 3260743) (lf 1044953871946547238) (lf 3260743) (lf 3260743))) (node (node (lf 2617548835) (lf 14362132566) (lf 2617548835) (lf 2617548835)) (node (lf 5033730115) (lf 8855401025763917086774) (lf 5033730115) (lf 5033730115)) (node (lf 136355549880488) (lf 720652910354235404) (lf 136355549880488) (lf 136355549880488)) (node (lf 3408249) (lf 1044953874765119568) (lf 3408249) (lf 3408249)))) (node (node (node (lf 79174032212100) (lf 864783491727163403) (lf 79174032212100) (lf 79174032212100)) (node (lf 129205167022243) (lf 774711501729923112) (lf 129205167022243) (lf 129205167022243)) (node (lf 8117504253868195217548) (lf 123152148201556) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2040053) (lf 747680005676646422) (lf 2040053) (lf 2040053))) (node (node (lf 9731940489) (lf 123152013983755) (lf 9731940489) (lf 9731940489)) (node (lf 106114751766697) (lf 7527136367765052981292) (lf 106114751766697) (lf 106114751766697)) (node (lf 48934106488855) (lf 5903588682303826657288) (lf 48934106488855) (lf 48934106488855)) (node (lf 3473693) (lf 1044953871543894048) (lf 3473693) (lf 3473693))) (node (node (lf 10478020867438799962124) (lf 131953475846196) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1405158271735988264) (lf 98962758074420) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 14967038159) (lf 7305793433487435923464) (lf 14967038159) (lf 14967038159)) (node (lf 3375445) (lf 999895880608235568) (lf 3375445) (lf 3375445))) (node (node (lf 55528894341157) (lf 131957099724906) (lf 55528894341157) (lf 55528894341157)) (node (lf 6778560517) (lf 864793388674187322) (lf 6778560517) (lf 6778560517)) (node (lf 1071985919098699946) (lf 127552744570892) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3408255)))) (node (node (node (node (lf 1204357) (lf 12483354682) (lf 1204357) (lf 1204357)) (node (lf 100616656707747) (lf 8855211860285916020764) (lf 100616656707747) (lf 100616656707747)) (node (lf 5973352519) (lf 1116994970223149114) (lf 5973352519) (lf 5973352519)) (node (lf 1080995317913600174) (lf 7231817312605183361044) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 112711552868493) (lf 94567328956460) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292645) (lf 7084387486198430908456) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 1053959967663243350) (lf 13893198023) (lf 13893198023)) (node (lf 136905708437736) (lf 7969885235038023893014) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 12013723795) (lf 112160655638556) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 1008900881376870444) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061571222) (lf 7674521149379438624776) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3457325) (lf 7969930278730879074340) (lf 3457325) (lf 3457325))) (node (node (lf 4228112407) (lf 128655343566906) (lf 4228112407) (lf 4228112407)) (node (lf 4362575917) (lf 7896044233139708969014) (lf 4362575917) (lf 4362575917)) (node (lf 123709622460577) (lf 5903624713299868942348) (lf 123709622460577) (lf 123709622460577)) (node (lf 3424613) (lf 999907975236206654) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1409359877) (lf 1106020) (lf 1409359877) (lf 1409359877)) (node (lf 2751766537) (lf 819740899725983772) (lf 2751766537) (lf 2751766537)) (node (lf 129206509478091) (lf 1080969471202197568) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507057660081) (lf 7231889370199221420052) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 647215) (lf 1080962874132037643) (lf 647215) (lf 647215)) (node (lf 3154468903) (lf 1116985074618515496) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573325) (lf 1080992560946430054) (lf 123709085573325) (lf 123709085573325)) (node (lf 3482023) (lf 972862187813453850) (lf 3482023) (lf 3482023))) (node (node (lf 10256632915856606773254) (lf 117659019165736) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 93091568025196665124454420) (lf 8264961099116549947444) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15034163414) (lf 8191093033839028895752) (lf 15034163414) (lf 15034163414)) (node (lf 3391803) (lf 1071947978161766438) (lf 3391803) (lf 3391803))) (node (node (lf 123708011454623) (lf 13691043916) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738356162593) (lf 918834386387435574) (lf 35738356162593) (lf 35738356162593)) (node (lf 13134604253569890156580) (lf 6272568601973985820684) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3441009) (lf 7969930296323065118788) (lf 3441009) (lf 3441009)))) (node (node (node (lf 73735) (lf 85767544340491) (lf 73735) (lf 73735)) (node (lf 1044931881915941000) (lf 7896071240443822080028) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1495237412451287052) (lf 1080976068271964236) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007219) (lf 8191327227616722354196) (lf 2007219) (lf 2007219))) (node (node (lf 7600842271574581133446) (lf 1008918476045942860) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62126769446957) (lf 8264961094718503436332) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728707) (lf 765696606900404250) (lf 1728707) (lf 1728707)) (node (lf 3326223) (lf 936836688792502304) (lf 3326223) (lf 3326223))) (node (node (lf 102814874558611) (lf 131952938975276) (lf 102814874558611) (lf 102814874558611)) (node (lf 1107986125593821334) (lf 864790090139303988) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101304989) (lf 7674638242969750470664) (lf 15101304989) (lf 15101304989)) (node (lf 3457353) (lf 882798990016888874) (lf 3457353) (lf 3457353))) (node (node (lf 11476967587) (lf 15033204832) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 8634085132875273601078) (lf 14161584323) (lf 14161584323)) (node (lf 1630363545429098538) (lf 7231862344203410636812) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3506553) (lf 1071984269562069086) (lf 3506553) (lf 3506553)))) (node (node (node (lf 92368641532036) (lf 1053934681110429736) (lf 92368641532036) (lf 92368641532036)) (node (lf 8633913990596238000266) (lf 6862999535715749363752) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8707854109071898083468) (lf 6845923412) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8121147495) (lf 1044926383081701398) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715081) (lf 1053965467436007520) (lf 10805715081) (lf 10805715081)) (node (lf 132504104607917) (lf 864785693300752428) (lf 132504104607917) (lf 132504104607917)) (node (lf 103367511432038939215052822) (lf 1044912088490803208) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3211553) (lf 1044926384021225508) (lf 3211553) (lf 3211553))) (node (node (lf 86322065875085) (lf 112162400469046) (lf 86322065875085) (lf 86322065875085)) (node (lf 1405189058732654632) (lf 8265105214304626065460) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 53332690018385) (lf 8781532959386884407304) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490133) (lf 7674728336952530599984) (lf 3490133) (lf 3490133))) (node (node (lf 99517413499043) (lf 6715371533333206204444) (lf 99517413499043) (lf 99517413499043)) (node (lf 112163408068740) (lf 864793389882146874) (lf 112163408068740) (lf 112163408068740)) (node (lf 16175177933) (lf 1044942875085275148) (lf 16175177933) (lf 16175177933)) (lf 10470088732)))) (node (node (node (node (lf 1204359) (lf 13691314252) (lf 1204359) (lf 1204359)) (node (lf 819747502366670982) (lf 7084360458003596869660) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5436383241) (lf 9150666026733141884986) (lf 5436383241) (lf 5436383241)) (node (lf 1974385) (lf 6051252713483388846100) (lf 1974385) (lf 1974385))) (node (node (lf 112711552966797) (lf 1080958477897957420) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577765) (lf 7896071247040891846696) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714439) (lf 1053965465221365856) (lf 16040714439) (lf 16040714439)) (node (lf 25502318652) (lf 8781587010278994346006) (lf 25502318652) (lf 25502318652))) (node (node (lf 7748434236364146507923) (lf 10469802012) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550856883) (lf 1080958476085919788) (lf 12550856883) (lf 12550856883)) (node (lf 1777753) (lf 6272586614173472079880) (lf 1777753) (lf 1777753)) (node (lf 3211569) (lf 7231916401692590342182) (lf 3211569) (lf 3211569))) (node (node (lf 10805829783) (lf 12885590080) (lf 10805829783) (lf 10805829783)) (node (lf 4094009373) (lf 9150422830154240180278) (lf 4094009373) (lf 4094009373)) (node (lf 1013431976446263456) (lf 6493920523659648335884) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3359079) (lf 972891874627551294) (lf 3359079) (lf 3359079)))) (node (node (node (lf 2483134469) (lf 835595) (lf 2483134469) (lf 2483134469)) (node (lf 92919941079177) (lf 819740900933943324) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893198019) (lf 1116998268758048832) (lf 13893198019) (lf 13893198019)) (node (lf 1085498367919390896) (lf 882786895388983316) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1302673) (lf 963870384875814966) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 7084360466799689891884) (lf 7449468967) (lf 7449468967)) (node (lf 132505178579089) (lf 127552476585992) (lf 132505178579089) (lf 132505178579089)) (node (lf 3211529) (lf 1044943975536443418) (lf 3211529) (lf 3211529))) (node (node (lf 118209782145171) (lf 128654135607336) (lf 118209782145171) (lf 118209782145171)) (node (lf 1098977826827436180) (lf 8855256909476329340980) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16644833497) (lf 7305658325498614562824) (lf 16644833497) (lf 16644833497)) (node (lf 3244351) (lf 1044942876830105638) (lf 3244351) (lf 3244351))) (node (node (lf 123708011454609) (lf 15033172052) (lf 123708011454609) (lf 123708011454609)) (node (lf 11806208975238779502624) (lf 100062403919926) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 13208400242012121219110) (lf 6125012663782550487052) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359091) (lf 8781560015069509140550) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1122439) (lf 1080949681804935196) (lf 1122439) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 8855301932278463594524) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082829) (lf 9150639015030982262860) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859795) (lf 8191048005539336503318) (lf 1859795) (lf 1859795))) (node (node (lf 3288473613) (lf 1117004867103031372) (lf 3288473613) (lf 3288473613)) (node (lf 91882494582086001678942224) (lf 7527109346167288709164) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12544308436063486623812) (lf 93466340605994) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3227927) (lf 1071944679626883104) (lf 3227927) (lf 3227927))) (node (node (lf 6862900449933387776138) (lf 105565196386356) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120623157) (lf 864790091347263540) (lf 8120623157) (lf 8120623157)) (node (lf 6510338079) (lf 8781442887394336833544) (lf 6510338079) (lf 6510338079)) (node (lf 3244363) (lf 1071950177185021994) (lf 3244363) (lf 3244363))) (node (node (lf 15235080355) (lf 136354475212896) (lf 15235080355) (lf 15235080355)) (node (lf 15235342531) (lf 1053942375477182518) (lf 15235342531) (lf 15235342531)) (node (lf 130307900137643) (lf 7231889365801174908940) (lf 130307900137643) (lf 130307900137643)) (lf 3391869))) (node (node (node (lf 614411) (lf 837764092583575563) (lf 614411) (lf 614411)) (node (lf 33538393350187) (lf 7896017203845363302440) (lf 33538393350187) (lf 33538393350187)) (node (lf 6376005711) (lf 128649974825044) (lf 6376005711) (lf 6376005711)) (node (lf 974935) (lf 882787994900611094) (lf 974935) (lf 974935))) (node (node (lf 14027071633) (lf 136348770959460) (lf 14027071633) (lf 14027071633)) (node (lf 132503030800529) (lf 918828887621337132) (lf 132503030800529) (lf 132503030800529)) (node (lf 122610110881991) (lf 7231790284410349322248) (lf 122610110881991) (lf 122610110881991)) (node (lf 3227941) (lf 7674638258362913259556) (lf 3227941) (lf 3227941))) (node (node (lf 990879889489084564) (lf 12214632502) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11584834534455804051498) (lf 1008905279423381556) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1585320401457315920) (lf 1044943974328483848) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424599) (lf 7969930285327948841008) (lf 3424599) (lf 3424599))) (node (node (lf 99517413499013) (lf 756690504942682140) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 1008908577555513402) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 7969903243938975268876) (lf 1957999) (lf 1957999)) (lf 11275395112))))))
set_option maxRecDepth 524288 in
private def p29909 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x64c02d834b026d44ee01782068813007c0168408a27306842c681c2a26f16340e2440f80ca103a87ec22f21f91cfe853873ea26b15cc87cc4d10a9541ee07f84c68e831e143a04705857a016c0c990f90e0a41ea739c34900091c1638287cb0e7d1d8e1a283471ce51d0e3a18762a2670e8c56751318106069488f512f805a005c1fc512d81f2425a806c047201944ae0cf80d6a25300bc1fd512783aa080a038c06300e2087284ad09504c544460248ff88da7016c88840b98da602e2892c36517f901c600c8070a247034c065840880df02fc065806ea243040424880d6a23f040484ec49301ad1b7e51883a5148d1b4631c85ca80ef012412680768d9b015c05c80570d9a1b443ec87cb0d7a1b7c84e8068a23b0edc0d6511b8b1a146288cc07d2199445e031840ca22b439c0d8510787a2441a850d0a101711f6e15b907a8e971d2c3aec7db0eb9444e04282c301ad44461a28214a21f03f40e150a38172428c09c510d80c60b1406b510b86960012884c49b0c39420684080b88daf1b5c05c51078ba610c2882c27d05b5440e36680b8a2030bf41e350ff841208423e0c7e10f82193a87ec0e500092a161d18a84972f0e945cb50fb80ae08ac01c8068a1f30df41d550f78d821c82843c0e3045e0ac40024709876e0b8a002c05700061e14384820f001e0014843400380ae1b143718002a143428410950f58c720c1a845c0b9211606c2389c7850e2543ce03081a70a0205123a9c7430ea51b3e36780b8a1e30b1c31d50efa19e06b2876c0bf060504de085813684bf0df412f503180c640c2875c07d04bd1cde3f08736a1d3015c071818b035a04dc873d0a70df11b2e38987850d95430604080f3053a4302872c96d21c727140918922a1c306a41e25071858a086a036c0bf019601b235cc6b90eed40c616290708fa31f4c3e846d58daa02e23b8c7e10ee11c3e387903105b5437e33f855d0d55437602180ef202d1cd618a83a907011aee35d8734a1b7011c03950d9892a035a86bc04500e542de07790b6a12b02e484a8710a1ab1f643875033808e40ca869c1d30b760852868c7cb0e09433e37c86c18f961b02866c0590172428c09e50cb8fda1cd216fc711215a0b7a363c7db0d8d41de83b82de9fe7193c34f8ff30f7d43263f586aaa18f199c83287eb8d3e3fcc3f550c59fc21e4a861d01f0b691f8e3f1869ea183013405050bf8fb61c42850d0a10e0942f60de83c8a1770fac81050b981be0a2c16f50b78102010c05050b58da202e23a6c7cb0e9942ce1e884f1080542c64f5860b13dd1c9602290188d63016439246af80b2039411c80b90d9a1b4435786b10d7a1b7c001c069000604da805c047201542be36390ad8fb61c7a036c04500d942ae043848f01ad42a685180b88e4b1c9405c50a78f961b7a852c6031281428e36f90a18f961b42392c6d3204e04da359c6b30e491b6e3ec86daa0eb01a405c90750d791ba63d886e8a13f0ccc495509d844a086c1a18136a137064409b5099877a0b6a380c7d90e01425e02f806c8dcb1f6c37250958fb61b3a849c6f5035d424603e82af077a423e074908ca103420436a508d835a02e4845d0750de9422608681428dc31b843d88706a10f04dc03490858db61f6435e508380b204da840c20f20ff1acc384507d8fde1ea63f087a884131c2405c86b30da908061008019041141ee0e9820ea0f30b6c83bc0b90e3a41d63ec86cca0e709241e4507183aa086a039c05f00e541be3f987b98c4a1ade35b87b8a0db19d43548fe39fc61a4a7fdc0491ff541ae24e8598a0d307740ef8664a087156482146b98d721f5a833c6770d25419633a86aaa0c71a4c33390618d6a1f3a82cc67120b11aee35d87dd8fba1a7a82fc4af20bb1f7c2bf505b8d0610042795059862e0cf282bc68b0d3141562c087df8f121ad635a87df0d3d407634086aa8e4f1a7c80e8726a0a7154435146998cde1a623e1c7c30c9d1dce3e98772a0a306f42d0504f89e61dbc3bdc7ed0ef541361c38389064a09ca825c7d30e4d412618082ed01ad411e015802d0b5d41160f182cb04e5410e0dc8095030141063298ff4a07f0b24139503d8be6154421e846ca0771a9c31184cb8fd61fb43d944c38986030c26550398cd6148c26784dea06f005c01683f4a06b1434284811ea067017c1258072867719c419d50318fb21c7239ec7d90e7940be06180d3038540b620b8d7ea057019420450298e9e409e3d886e0a04b0c6419d50238192033c01850218cd216e480fc69f0f2e40763e987e28a2b145403284970811101e0328497080d406e2fb85fb163d395e31d8643058e128406b4e4f8aaa11ca705ce571c1613bc727501981ee405e02f806ea02b043409641cb8aaa11da0e2c1cb017e0712809c5fb0d451a76337869ca023163c807c4930991403602f80f9048e01c2805c05f049601c2804c0fd0611401e163861a8a37146c32d8514a00b165435150038b0e1a8a800c4911fff01941e984089ffb12442644ffb80be03ec0384ff980be03ec0374ff78922101a7fac5590d453fce3f687dc9fe3076c1384fef8f9e1e563f087949fdb0a3c7f5c69f0e2e1eec3f24fe98caa3f9e2fd8fe58aaa1a8a7f1c7cd1fc31fb43f54fdf85ae18a21d0c31507420e341bf4fdd83b60b241114fdb8a4e12a47ec46938cce1a4a7ecc4010849) (ReplayFast.packedGroup 6 0x16d42df92258f0a1e4a911c78f0fe948862688546826b043c0af412f826a005c097521f8c061aa290ec5f10d45486e1ed902aa4331e443d543fd8bf60fce1f9801b07f9485e3e492158d6e18a2909c0f5014948463bb87e4a41f1a2434c520d887a46ba905c319071548263b887950b66192426f429180f201f4148520786320cfa902c3190679480e2a8809f02b6060a900c68d0a3947fe3468354a3fb0bf431e51fb9fd60a4a8fcc7c90f5a176a8fbc6710d4547d6135838a8bb3180c2ec51f3870e195c35151f1837a0f128f7c551087a15128f6c55323cd47ae3b8855d23d31e242bf51e782b6151a8f2c77309c1478e379869ea3c307e48cd51df8f3e1f728eec6510d4506d60dd81b501ad0a4616b82908e731c5c39c51db824605c28ecc2f7078d475e13585e8a3ab09ac1c251d386320e128e8c3130705473e0eb82729e5f01fc03c8f2ea39b01fc03e91c8a3770bbc1e14f2f895a11523b1d1bb0ec60d2479751cb8926130406b51c98b4e176a377c5f50d4505b603d807f00f205b422a87690ddd471e02d87510e9a41fc85a800b0421427604080f101ad3ae62a8854a9cbf1e943e24e5d9cba064484e4e5d9cbe39740cc8eb89cbf065c0c9819b1cbd071e07f81c6a13b06540c98e86a053068407f909c8f87016427887c3205204f28e2c2b3076e0eaa8e1c2b3076e1b543a083aaa383155c0c251bfa37e3df42108f74a37f105420d8f78a37b010c05151bb8ec63a0a8dcc56f09a215128dbc1a3022a057a8dac5fb08e943d612490f4a3670d1c84151b182360c640af407781f201da8d7c4d10a9e15942a251ad821e06740ba815ea3570804101831b067904760af811d0a8946a613e81d105bd469e02983f8a10301ec02d82bd032642028a1c5ad228546961ef83dd0cc9425603e82b906fa42528d1c0f90fb146862aa846ca33f1244815519d893e40aa8cdc317067546663938336a32f069c0a151958be617b28c9c3492105424e36d9092a323005480b518f858e0c0a8c6c2c70c5e0c1a8c5c225212d46261a287daa257018489551878c6e1a8a0e3c58f038d461631c84c8a3070df40c9814ea30304b409a8111067545fe07c90168c1f183c06b517d89d205128bdc5f5055145e601b8068a2ef0514016840ea2eb06bc04786c70ded45ce1ec83f8a2e3005c80b516f806a059487746d98d760dfa092c3d3081d023604681250db21b22867d0cf035d45b624e840ea2a7454c3ed516b8e621c1a8b4c34921351b2e14286caa2cf187c2e551658a1a103a8b1c02f0409458624884c4a2bf18cc351515d87a60fd28adc66f0d454566278813ca2af1d6c8495155893e3ffa8a9c7070e620dba16fc2af05be09828a8c02b022e0cf4103514f8db6426a8a6c3d307f144ee2fa82a68d9700fc0e8808d0d960982387c07d04fa07443875121808e425a883c0ff03850f661ec83d70cc9440e0349085213543fe3c7857ea1a741fc3628068a1671dac3f250a1808e405a843d0d10fb540b60a287ed8d1a0d4a1a8c3510cba0d62366c0630d991c3e157870e8fd3006c89d47e780b643fa3f0c05b21411f66022901684bf01f412f470985661c223e9c07f220d1f2e02e90d28f87121485947bf80ca44823ddc18b210d1ec6211902c80d3015c03445b78cd216da0a7c07b029d083e02d820e812301e4048426180fa09820a8c07b02a1023603c808c885f01fc217440380ba100a10ac05b0429084602d82108427016c109413d80b204f209cc059027104ee02c813a885b01fc216408f80f2023a19bc66d066d138e33584e289cf19ac27344e58cd61392270c66b09c1098e03e8262886301fc21844df8cd6137a2dcc6690b7116ce33485b28b6b19a42da47a38fa61f0a3cbc7d30f451dfe3e9877e8f231f4c3cb47658fc21d92397c7cb0e5d1bfe3e586fe8db31f2c36c475b8fb2440a3a4c7d90eb51d1e3a487468e771d2439d472b8e921caa38dc7490e351c363a4870c8de71d24379478f8f221e3a3c1c7910f051dde3c887768ed71e443b547598f221d62378c7910de11eb63dd87ac8f4b1eec3d247698f761da23abc7bb0ead1e663dd87988f4f1fb43df479f8fda1e9a3c2c7ed0f3d1cce3c287328e631ec439846fb8f621bea34fc7e90d3d1f963f3869e8f931f9434f464f8f92193a3e3c7c70c9d1f163e2864e8f7f1efc32750ef81c6015c877514b86fa064c15c83aa8fb7016c3ed509b8216016484d514981de010c84b51178922445a838c06320e141160429044a07f021481f4ff780ca3fda7fec0fb1ff9404607f90108153020405440a58102029219fc671067d086e031821a888f021c223422380c6088a10fc063043d0876031821c8443018c1104279810a09e2138c08504e109ce042827284eb021413a4ff1810a3fc213bc08504ed050e0308142829301840a4414b80c2052a03ac05f00e9028e04080a28143020405040a78102029a0a3c061028d05160308144867b19c419e43418ce20d0234bc66f0d2d1a6e337869a82bf020c0af440b80ca102a206c065081940963389024880f0f6c203514781f6402a80cc04920313f760318fdc8e1f1c3c13050efa1de01a28a2c19f2113018484451438b5600c28a0c5f30d451c5e3dd8716a15b0acc07483b705b51c161a287048e2342b438841ada1ce06b289fc047203144f62fd846c826f)) (q (ReplayFast.packedGroup 6 0x22be3b5879a9147022c3e4876908b1225e3468512912b17ec04f82a691230e5c0f582d3052921ce3ca88198f6a0f0c1688624902b182c2df46878b961a5a30cc7910f6d0ca640c881506521864343880690c70d2479b468791661fec34388b30752218c12e884511221a642a78872912303240638087010a19647304873804a0054096927f010e020c2a4858d10e5218e343927f010a3c6c1a48e7a8c330ca44598815115e032406380851146218c4488e210aaa24247118619252a241a448c8df011623fc46f80810052005447683fb07e20ea46f44329915e0ca4427488b8cd60c549474329a53a0ca2416c1eb0b710ca6194882c8f8f15443e348878956188a432c5a50cd23fca429c63507850ca619488530ab6216e04380830aa61522429c853102921660c4916e90ab15643e3485389d21a1c93f80c9018a15cc1d486bb9d0e0d247994687818e009c111432989d22054043808311ba1a5c34c851f065215242a5855b099a198c3e386871122214c44588870d760e4c33584ad20b91a1e34b86990f8e032405d80810052005426283f50d0e216447088d5011612a46f983eb11c91a1e3e3839119ae1a1a3e3c0c90176021c0408029002a0fe423784750c661322343c66b0a3e1a1c18a88f320b61df43e085a511e10ca627488dd0d32147c40a8687062a02040148015010a1a842a883f50652224442d88e111ae0fa4045866b099e1f1c6ef825d11ed1aee27480c9018e00a400a80271116221c44f85c5112a0fec10d8865112e103c1f8820d08023ce2194c55109d2237434c851f102a0ca4429888b110e0e4c33584cf0fca1ddc75484de8653154435084e911ba1a6428f8687062a49fc06280bb010e0204042839110aa0ca432f86630bda335c42c88e90116097466486ba99af19ac908929e90ab15441c886a1010e021446a866b099e1f947f987770b4648a42f688548653020c043854d0ab60e4434c832919ae19a44724cd78a3e1f943c788ad895215fa194c6990a3e19bc01280270cd6133c7f987e50b461ddc332922909be0ca409088ac91bb032406280870106196c2b9854c915b1f943c787c90e2e021c041833d0682198c0f3854d0ab641542bf81a908a20f24168829490ab0e4433585510fca1e3c42a88dd024609744568e5b19ad4a7e26785212452137c090833d253e048c1f48854a53f0fa4456529d818a02ec94085532537070c1e24eb78a6a483a457c8af102938862aa8e20915f201c4578391010e020c75b8548a5333f843544e23810e020401480150be6388a94ac3a924694a3e1d48eac915f201c94792950a9e22ba94bc3f10b6522be2a888e110b60c541c8866724fe020404288d701160d7c457929711ee09746db83471d594a5e3508087010a17b4478866107e20cec0f39020a52b22cc41a47c7810e02142f688f10b460fc43e392938eee137a948c55908e54a3e9478814a18f156c863528f900e199c1c886b50f9e14cc33d86929cc317b42f785f10c351aee1c886bb1cc14a2e17e83c29cc30c540b0839104ba3ab41c183471b6e05940e18e609d530fc444a4e5b810e020c0908163067a1604331855b0a9938862fb8e209c470fe423a48739b9a388c1be88729c0b1e643944db38102021417b928a916702040418e048de7387c0b28d9882e31a7c379817090e702040418db31c4521a643481e903de21ca434c86903d622ca710c087010212ec2394e138b4e16d26e6c0851c2637340b281671c4137367098081010a36740b18dcc9c0b155c0de818090531fec406812310511de639587789b7f02040128015010604c40be4db39b7e0d2c7028e5b02d236ca708c03500d136fe04080831d5238440b48dbea51b1f2435b862299af0214041838319ae1aea945c5f9054d4a263dc87c8a50f1f24942c7990b653aae0f5922a9c27020404280831b823aac0b48e12a4fb1fac3544ead87221b62399c73306dd388e04080831b87370c93e8e2302ce373a6e1cdc31d591cce39986c4a50740341e44eb78ab60ea48634ded9d6e3b640b28deca503021c04190f8a4ff009406281428d731ae42704dc982d2058c6e447a38f461fc28f2d1e50fc5385690884de9b8738540b48dc2a4fb058c0b28da0a4f70b240ed821ca4f342148415277847a449a554c2c503aa08f410e4aa595520fac55252758c161ad43f792668db3097436c41e183c2078c332527383aa090410e474b89060f44201874b086149c62c68572a4df111c936c551244149ae03f84850eb549a615e819b2169499e33e86a8a4cb03f40d080d6a4c7127c20652618c7212442634f2785860a5c0eb82709abb49846ae82311e4d448607b9120a4c308b411c8d46a4bf0fb481051e789a2479a92ec5a70b6d496e226844b1b45496631292578d6e1f5292ac0ff01e236a2929c5d3235149460288130a49f03040e4524d8be617a2925c10702163652851c0592145492602a8030a48f030c06086188e230abc16d871121d5491615781d104fa0982921c0d5018601c2920c62105c548fe0d18115029548f627f923b893a103290dc497243542a60c590a9027548e612c8384a46f0a84186c0f301490c1618680c1060948d612e86031ebd48ce1e281790d4548c618f8384a45f156404f8184a45b29241cc8bee9ceb0d1c73a522b8b4a16d2914c4cf0a421382913c5a50c0e) (ReplayFast.packedGroup 6 0xcd628f88850cda01fc03c83f108ae1d9c3b487910ee6139c26f84db066a1f220b7c8850d4201ec03f807900fa239c2fa888911c60e6c0f782930e321bc43b58455094616740d481bd02de215a477c5f511f1223e442807f00f201f447a85f5111e23bc8efc39b11b707bc14993190e3117662ec888500fe01e43d7876b11b312ac22a48b7837a23da442c8850cda23642fd85f70be6224c47d88f90736477c2ecc07f00fa176245ac31f06a5221645a88b70bea17cc44248b7916a19b446d85fb116e22628fdc62903520b441e448db8cda236c45bd1cd0b4e1eac3d687910f920cbc2da48b58cda01e403e81ef073647ea455d317263a21ec45b88ab0be622c445a8669239a169c3d5879f264122de98e887b263e22dc98b88b107d601fc03c84ab08aa1d9c3c8876b0cd216e414487e4a63b01fc03c85f50bf64c72990c7910b6a0a243ee531f80fe01e498f531780fe01e498b88b7263f17c42fb931d916a22ac458931ba39a1ebc98cc76b07d6115a98bd319116a4c5c98c88b50f521ed43018624a63317cc45588b107d601e42f988ab116201fc22b87670f2216cc2d2883ea62f47344585315858a0882869c1d5043d02be1a4930a806f0d241188107006e02bc84180b3015a434c10940af806e08c4371902720fe1b0c10980af00d14c4e3318356a6230c641c35031847a40c2987c0f5014d4c3613e90aca617073c114820ea4ff074c93f5309871e0e344af522da45a0e341c98a5494af0e341c98a56a60f0da44ae530587e2497296cc39d073e2b32965c9e513720fc44e3505388324b623d8d0531b0e1ec46c55053a596414a62ecc8307e231720d6c6190c49042e085816501ba06b2981c1cf057a083a8dec0ef23794c06124829725ff075c10152fd834a04d27f1c6751fc61a9a97dc52f20c540fe0ed903ea5f30af41a287e0a5ef03dc03a41ad83160ed40d691b2a5eb17cc2d5843b0bcd4bce18185f906154bc607e81c103920c0c18592ef8aae43fa30ac1d50445184e30980d50c294bb613582a4a5d71964329865f048641a4162821ca5d3013c05052e78092405a95ac0f925694b9603a80730186006c20752e38b4a1e243ca85b2a55716ec95552e18ab206128bac03d22e91f7e3ef8582a5bf164435152dd831603a485152db87da148c7d852d99f66107c7e2517582d245d268bc4111a2d1eee1a587baa19f433c03452d78516024296ac25d07414b4e30385bca5a3181c1d29266a59f3ecc2108fc8a59b105420d8fbaa597106c20c8fcea58b35fc2098d74a30b104c6aa50ff8bf21a8a832c0cf017a18cc22e84c6a0a73f142118fc88e9f1d3c3a69027216a002409c4fd78ce23fd27e8c75d0e053ac615e910a9b8f371c75881671ba5371e0b481631b8d3f0e36d90829e9719d43534d7d887a179a67dc5fb013e11da67cc3a320c933be6778cfb19d2059467c4cef9afa33bc0b38d1c9afb05a40b18cec9a3307bc2dc487186c21ffa1acc3591a321a5c4388d7c9e8b16942d94f25899e416a68ccf2506b234643ff82311e8934662e28d189e8b0d6403280630046004c20c841f07f23ce2792c35900ca018c02f80230026209468c85c50ffe20f41fc883707da35bc69e822d0b76354c3178d769d3715448fb4d0180ca340474cc419083e3902680c06500be33fe680841119fd3626011801307f135f6032805f1f9a10646c74d458d121a5a68cc831095e211a461c4cf09bd21d634592b890e3033c06586890ae521ae3ff92c51021205e032806100be362468c84ef1af90d661ac806500c6018402f8f450a36205c6c48d191a8a35f41a484ef20ae22fa40bc3590d320d647a2806100ca146c06780bd0d161a7479288170b8a132474d8e991185205e438886b10ea100440b4f25819e02f4031823104723d2c8c28f249e8b033c065920f0ae539c610a86e102791e1e06780bd098a414c06780bd099217dc26246bb9f9a16ec7eb4359907a1aec34a851f00c6018401180131062209433e857f0f0e3f8435586a70c0e0d6442388110b8a1ffc41b83f9041a0fb41a38e709d37033c06680bd00ca018c264861b1e963f0c2dd8fd09d33018c0308e9a902f019403180611d320d247a246bb819e032c964881121fe1a5c32e86890ae6032c05e806300c21aec1d48817070e0f140ad81c2a1ff2044418851f10360e9480e90ff0fe94b263458696a58f004c01085fb040d4b16106883ca587154c35152c1907a100441552bf825a0d0295ec8110ffe0d7440452bb8ab204b295cc06300c20c5c1ab51e991d247a295bc4cf20b615fc3bd87869d373d2c1a48e9aa56b093403a51c5831a4712959c3b3045a0b8a958c31f070d4abe2828144a55b073c955c2bf04214aa60248072a54f408c81552a581a6030c0e452a38186030430e508d831a0ed484652a1a0d2086a94fc0a11fea029294ec191021604f2947c4d307c6199293fc2b7042945be2a8843523713cde33890129e67126c2f083e3088d3c6e0da88f69d5325a448f8e5b824627026efc7f7104a048c4044cd780c2051401280d69993018c10e802701ad24263468664920f0fb447fc5a70b6523de2ab859c91e713442a2921b0a3923c61f585b291db19d434948e98a5a23961f6920889b7192426d85b691470e7c45148e18d42237e0c0817f0096029246bc43d08e923562d285b308a6))) (q (q (ReplayFast.packedGroup 6 0x4dc63e487e30f32412c19b864b0b691ebe091937724b91eae9b8879a88af0c7c918868b207e0d4a146c3f10f561ebc3c8876b260a0a3422b53a98aba1a9a9d3c68b06a52dfe2978b7ea74b056c95853a38b52182c8fc50f18a6623e23c1d0f10c85137e3c787830eee19fc267855d09bd225e2688896a74303440e04e158cd63852829c39b03de19ac3e4879920a54e469c89230a73f0e5c959539d82b60e1a9cdc35f13054e663459384a72f19ac29888f8a72b12ec31d539385fe0bac06b5391a07e22d2959c66b25661f8a9c7c457115e16da9c6c04d01514e2e32e869694570fc433587e50fc628ac3b5879108ae0a1498244558aa611529c4c4cf09c14e1e0a68546a70b171434b53838b52182c2ea53818116115a37fc39f07322afa0f9c6ff03e54dfe1ca839b15e14df63c89304a6af0134051533fa66a2dd49ab8c28a66b4cfc99a537b8b4e23c29bbc79b0f3a1cac3bb9377066d4de61ad8bdaa6ef193427253758a5e19ac47c53739fde23b29b8c77709cd4dbe90488f487c70f8c2d7536d86ca29e29b5c54f0d454da60f6922aa6cf12a44695365873a247a9b1c48f088d4d861798642a4234844273535f899e47929aec3f111854d6e1ed8497088d4d667cf8f9508223e2a9abc35b17894d562d390c2a6a7123c26453518356275a9a7c63f05e617329a6c48f0b314d2e29989d6a69306ac49153478f561e4447f53458cce19a45c35343a35a166a9a0c369133d4cfe1b4835f17454cf617782aaa677134c01853398f3e1eca99bc681074a1aa299acb5706c62cca995d32b16b542ce2aa915a91cf42cc4735333845216fa998c7770f354cbe32f86590a254cb607f84c8a6570d8c59b5329873a0e545305327945e0e645b251e3a5ae23b20b9d1e302e54c962d29286a64712bc3ef53218f524c7e3da8622a63b19f430386a6a637070c1e45319990a181c63f5317857a2352980c6970d3a1a2429b4ca58c06182c6524c818c06182c64044f38c06182c5c444df89be13cc208857ea5db135433252d787da48243e752d382462452967c05507f14ace3c88906a4e3444c1e1526986d624fa930c2f50555490606881c8a3f310042de51e78c063f8a8efc3ed207147463bb87d711d941b6301906ca36719b409191e491f70da447d51758f5a1fcc35451518c0e499a87ec19d01ad292e1c7839d149543d62a8915aa1c7148c4e550a980b242a2867c9a10802269a859c38f073a293284cca2d07262d4284ad2190b69414e1f6925ca08b0d944ad501d8f9e1a4a477c8ef16860e4c50f4ff186be0dac4964a559fe20e741ca8a549fe3288c1cc8b569ecb12bc3144f61895e485a797c52718c539ce2938c669c470bdc1e14d4b83b60b2413c4cfb939214a44de4a49871e0e745244bad92e22d3e4af836312b528ae2d391f892070e3c1ce8395148d05c6335839d024605c247dc35f175923e635a88f58f9e23b2477c399071a2872473cb4f072628aa471c0e3219d23860c9909491bb04348a848db81ba45d246cc67d25a5235e15992b291ab08c473948d387d62352468c0ed2481232602d9268918f03a484c47c383321f0a462c2b121f922ae07d87d89143128c829489d8bea4bb244cc03f25ad224e96692ce832b06540a8488f8aa2235a446c10124c122260d09270910b040487a4883832e46ca12fc2b904bd1c2607487088fa7120c3e947cb85761f2a2efc5530bbd21fe02a930090af156467d48518aaa388a421c68911b920fe166822290730e9480e47678aa6479a0e3c1a1038d0cd61c783348e73178c822471985923fc238bc05507ed0a467b28f61082a352a0b6c2910be205b447d88ab110a01e403f807d0bea477c44e45df82b6152222ac15b0a8e198c1c5433580f601f48e8429182da22ac442807f00f201f419a84550522236c47c4455915605b419a84548bb3128416580d688ab19b403f807d107e16a48fc433587360a44442807f00f20cd498d8892866b221403f80790bf24c6c47d4291920617e444c416d915605b4421416f895a15fa0b6c16d1156177c2fa82910ab617641c7839b02de21fc38b87690f1a056c44485d908aa221422483350e32223c256857f0a4214bc446920f11411c6635081bd0b42060407a88e08e2f176422a85f5110a01fc03c845707e222222efc8ab0cda42cc455888500f201fc22b8719104d0a462ec88850cda01fc03c82910f921da446c4291872a20e42fa88d282db22ac0b687670bbe0a441ca838f11890a463b385df0bb201ec03e829111a623142fa831311061ce41c142918bb21c5c42185f505211c5e3b488508523221403f807908ae1c64463888910ae1c5c1484767910a01fc03c88d90bb205bc3b3488380f201f4441829311a11d9e3b487669087176442145df8bb21a840ad85470a92198c1c585df108520e61ca839b11051c661f8883882db22ac2ec888502da223c79787690e322144350815b0a8e2176331838690a3215c42885f51191215e336838f0f9121463b3838f073621fa3b3c66d0f911c662ec866d02de1f22378c2ef078d05be1ce839b10ba17d4428416d9156176444286a10de216642cd84a3035203fc0de816d02dd0a4e0f7829282db1124455812f02da17d4053871902461fe238cc07f00f201f46ce85df1b4d05b642e90e302d91bc62ec816f066a20e222ac8ef1125) (ReplayFast.packedGroup 6 0x3a3c68984191d1949664c3835d1285144e28c91970a252d3e9df8b4ea49f056c2a551e78aae1a8a5c7cb4127392d8633f867d19312d0632e8698967b0f4c20548fb8b4e1752230c25521420942193d3df064e4e7418c831f11f64e742308b3d273a0c641938b4106d24e7c5c78aca96834e7418c8663064e1a448f6855b1682479c5b14b3d864e4e7418c831f266923ee47d836306d22cf247dc8fb16c12e3e83683b30f452e3633c906296fb2cac19d4b7589a64a3c1f247a38c0649644764327a73a0c9c230c657271e493a193d39d08c20a0ca0f87a3050606f42ab8319064e4fe23d1c31f06320c3c3d18b41863e4fca3d1c66916ca2dd45c68b8f16fa2d042d38603099e19fc3d153f982b650f2230c461249f0c6419386630506155c0ad91ed0a96159c9275337802a04c49fc47a38f464cda8fcc60123f11186141855722b61974331815b23da152c23081810b1a1a62a0fc5650ecd2d9e1f58b66a7bf47c414153b1899e4a4a3c0c7a50f014e0e26793b08fd70e943f5915084ff180413f485d897a12dc06b428390ba4e74141831f063247264bf835f12d121768e4885d273a0c644b351c9850621749ce831f27d521769ce91c92706217418f939a90bb472442e89f0a7074e748e4831912d94726141939d0cc6056c2a9854b085614cc47687cf0f524f7c8e4537986ca25f29aac02f04054c164a58363128d41f6301827ea0a70acc076907897074fcc4b84b2b83ea07f40184a9d870e05d419e4a2b953a0d8c545428390ba279c141939d0cc62174595815b0aa647b42a5855b08564e0c5934283a8ba50e49ce831f0cae198c42e828320a627c2141c85d168221745c685a702b6154c8f6854b0ab610ac5c18b6907e20a0c5154b83a71e2e3c9ef828c8bb70fc43d59304851b180ca0f907d0bad0a1e9bc8b8284ff19a413f86b50fba4d543da879f0c4a09f4a0a4283851a176c141828684ff09fc3da87950f52384c1419414a68f4d1ca0a546786c6267aa32c4870859517642e89c8a6fb19a49be53cd8d263fbc709538f8bee3fd294cd2990f650a1e143938ea5c30b640d68e1296b74f345ad51e981364b82826c52d23d1410e3ac879a90bb2174826945d02b6154c3b384d10ab615bc2b8854b070e0d64193924f208649c41c4524fa49e111aa31c1d707091a9e30186a728c34314709545f8a424d729e8c55927a1517618c931127920cf2a2dd41520fa1ab2a2ccb5d072e2b1aa2bc2410d2d42560289126851312b43ef427f8b4e189413f8289212a505247fc66911fd51563019414a8a7088c1275175a2ea50529fbd3f706b60d9c49654158b4e175a9f0c39507362bd242ec15b0aa62174826876709a215bc2a58387088e0c64193924f80365052826d3e10cc64e7242ec55302b62174940876709a215c42ad8eb906b210e41c393fb01364134927818090bb056c42e9452a7c3154c0ad91ed0a964f8467d48ffa03e23faa29c15b1d7247b421a93e10ae551460f5892aa89f186431451e9895e47a2a26c0f703094c7e25788e9263d512e1ad897aa89308342df537da6fa1f8aa23c1e7204951161ad8bb8a88719a49aa5441a66216e2a1fc4ab08a550f60bf8181009604c2a1dc0c30ae550e60ad93108e8b1adc3a2543781a61312a1ac36d151150ce1b28974a863509c2bf542f89a61992a16c12120b150ae29389bca3d714b48f59038a82b04c4a0a54298aba4c72a13c78f0f7950961f48e14a8470b5c31254218c0e1892a0fc6030d021a9aa0ec499088d506e1f49038a4af4f9c92b9066a8331f543d285bea7e3075c9f854178ed21dd2a0ac17f030603c40525129803244a29e2c6471c294db69e28b65072e2b32598cb3106c64db2598ca7506da2cc2a09c32507092f6e2968bda984714cc6115411a81e2e0c2968b74a81f14cc2988b6ca81b14c45dd540b86d20dac1af8a86a8130da41b58930a80f277c29689c8a80b0d9c4a14bada7e62eb29f0c0c527c133ee24c8572991f133c70a4c75a7f60e12630cc610a5a33ea630cc610a62323a630cc610a5631d2a01c083070d323e2918c8ea80305141a853ff8b5218042eb4a7994f20e5c5324fa1810602141c44edb817603140e48dbe82af4fec0188157070d15e62bc8fa10afa3b6a2bcc5790aee3b5a9feced91f3e15ec7d353fb864a0c9c01853f9810602040c153f792ea0d7449853f5839206029f9d3f3075a4efc1ad8986a7e74efc4d653efa7de25f29f8c2c304e54fbe1ad89a2a79b0e549e653ed87aa111a7a5c6031e954fae1af897ca7d3125426453e78c0e188a9f2d37906be0da45d353e3893e103a9f0c0d120994f7e12c8388a7bb07bc1cd9020a7b707bc8104e6b9e1a13c473553d9880223629ebc2b520f14f560a1851ca7a719d41cf9062a7a317dc8ad53cf87362bda9e6c39b15e54f2e1d290dea79305d41e253c7873628629e2c39507362bf29bcd37918654f0e02580f301412d7e5af839715912d6e562839716b54f061ce839b14214efe1b4835f12e94ef67f78692a77719841c248f98cce23e29dcc5c505fa09429dbc60b19054ed617982aaa7074e0c83e93aea5270fb44838a1fa5261e6a37fc6ff140e0e5c50f53b3872a0e741cd8a0ca7630fb470a53af8c1619f435353ad87e248227f9c32d1fe5442613983848f071e0c88453ab89e236b29bbc2592391)) (q (ReplayFast.packedGroup 6 0x57aa97c1a70291370603e807b1b811c460e8827d0e2154b66cf8d990e1e3672a95c0f9079144560c59115210541e603e82af04fa41e2a79c34929e554a607d8074aa4f17d4a3653fd92ce15744b245798af24ff2a92c1db0592086a036c10d00da050aa5bc115296d548e0228130aa4303dc0e451718292051c05f9170aa3f080489387e7862e014419e400d801a00443f3551d891a12042bf551ba1ba093aa8cc5f90549545e21e8eb8aa2b04340a35513859a08829a6c567269a1512938d27123a5544602a8206a3fb17c48fe538ba7160cea8e8c4cf0a4a4744270550f8cd2418c32290c2aa1b079c8cd550b8aa6456aa84c6630cba145a633cc6712b1541e2f9915aaa0b181c439922aaa0712ac1f5916b8c4618642d94371868a53948b58370aa03197419d54ff87da14c4a7ed3bd0b7106b630381ad245553ee91383452921397e72f85bca0a711fc0cd9052a9e3082c1a954ed8f4a1fcaa73c4450a8952468a890c524554c867ee8250a2b303b423f90789fc7169c3cc87ad29ce16d27e3d3210ba93d3602a8de29d4306740af4e0ba0d2087a13ac0850592035a0f1c27504e2078c2f348318332456240bc0fb0b16524229ec7710ea900de40b80370d2214f240bc817106100de06780cb0ae620c4a7d8037102f53c442640379056018403280630a5253b440b8fc71e9a3a847058fe3006d53ee00f8013026153e61b18810a9ef157441854f58856179a7f1c5bb1fc553ce1a38f2ca9e353b41ac54ef882a3ee2737c06500c601847458e6f0b763a02a76c55d105553ae09184e6a5731a3495c47a786261e9aa74d2250b8139ae1f68e6a8d731ae434954e7a82a079c12c82a4a9bb17e417b863ca7670b441e151d7a3ae09ac9dd51d78bea475a994d05904094c9e9949326a44f19f491348d1856a2342462c34911894d1634494dca36b027c8da524f8aa6493a37fd3b30dfd226606f8898911f17cc4474f558a9e3d520acc55302b1470e3369344a0ab19a482a474f831a470a238c0590e9d11be23886a108dd53961a29302a9c7062c08354e18cd21ad2a6fc2f505ce035aa6ec5350d35536e0fc833aa9b30c7419e50d981fe4362a6bc39705ae0efaa6ac3930d69534e0fc9024a9a306ac2c0526192c60dac49a4093812649826f3c0830102379aa67c081010e11d2a66c083010e152aa65c8931b15532609f8519298f529c28b52eda9264bb29f2c0ef01493b3e7678f6d077a3b62995d3e5265552fe2a994be906b14cc41a54c58cc219641aa541d8aa650725b0c67516c1530e0de91c0a9830e8c4b954bfa88a152c8dc81a501ad2f16a068bc4a97b0bf45d881b9220149060609240a4a306140c0810f24a152ae0298130a83b4a04a0e8030a8f7134c1f2542f8d1a50baa04cf191b1608ac7a75405a812501282ec55d20b95026a55940928f5326e7568c9aa97750cc49854b182ea4c42780c1850302049c780428f84ba0a3a9fac38d15793d562b292209e03020c0184ef9a54619026f3c0bb018a4fd26f1c087296137666ec8f551bce0a147804dd99bb209f41458de29bb337641408ef8a2670e9489953f9892615ca0acc15927f124262688908a26b44d42a4430381aa0c0aa5cc2c304e150de05f9436a96f068c0a250ed81a243b28c7d2a3231d0c0e0618302a96b075c13b54b3834604540a154b187aa00c2a57c39b071e2b8aa56c0d504e1041e0838138a81b14cca0654aba812257aa54ccfb0a95529e24e902aa94b0c5c81654a386fa24ba816d02d06a13dee6ab8f77082a3deaa50d19f233a1902a0ec55309b20564a50941d0a9552862a994450a8e111c0ac9022a92b05542a34bb18c86525431e4b9f973e2ec22ebc79f0bad527e1e99498950b52245428a86985330a41d18c06a5db1a34976549d8bda1844138549b824e00c2a4cc31b063a00c2a49c3212925502e031940aa92f13f43324fd589a251127e9cfd51f521a947e95495892a1312a49c3230061524624984c4a91f18743204d0f9aaa13c4687548d9a3613c46bf548b82ee44d2a44c3a507522a5aa43c2cd04392ec65fe83a9176152162548582a907131431f4c1d983a182c60d4b8f971e26b226ac68d09aa0c8c33254818a5a149c5b54c23a8220da4611547f813e4a42a3ec52b12f52f6e2958964972f0e8c5cb4bc597b62f12619c52f1729308e6118c290a5a30ca611c53118453b3e1d983b51d9d50ae296942aa80b25c4a0289aca8f70db44955479935a51de4c38361128551d61b1836d125951ce5f783a917452e7e1d283a3173d51c60aa854aa8df35749fb892aa8d31a2ca34546d8aae456aa35c11102261992a34c32306a551760d08572a36b15648da54458aa61512a1ec1c902f923860e988e0a83f0e8c8a8540b80c20d429fcc4d90a8d15b62b681410a392cc6a058b30a7e717d48f3538f933e148c4d04b8f971e14944d0529f8c0640ea5c1c32717060a0c2ab851f037a168425e815b273a060432b809b08d24a7a5c1d3a517054cd699a89c497072e0c9c7865727394c16298894c97074fcc9828b82a7e72e0c19393f30a6227129f9c53120fa271a9efc52b0a6226f299bc025266d4efea228b6a98cf14c42958b02984314c42958c66971f14ac6104b83a8722e0c5c78326a73f148c4b24b8f8a3e2e3a99ac52313a13a3e4e4852313a92a7618c8a9c9a27) (q (ReplayFast.packedGroup 6 0x3664661827d21d60b7416d837b01da4a32738c37d02a1003e0cb80590696002c85a90cd21a2003c10a400b8012002c73855c98c3e18842648da8856f06346d0421183a20adc1158210ab8f10646d455c5998a11ec23e847f1b4e36946d68509080d570e0a18d92ab83365cac69254a53b4a746c955bf91aa366a057c4e9057e56fc6d79147015e3662adfc707204e0d2409d5243a48640aaadec05f01f2035aaddc419083636a42c58daa857301f415c90b4a4931744a9643d987b2492289cc063198a54ec0348d990066075401d803107b2368a40bd0191b46163491e8da501ee44e440b84111b51205e40b900f27a214faadac05d08f601fc0758411082e56dc6d18dab1b5a01dc6cf95b9031242d486895b48313061c0c581891b2636542808115028956d691e8da520663664ada95ada55256b2adac225048a56d2adbc07f1b5e10446d180771b3e56e4ac68d9701d611f402e818f0daa41fcadb55b9855a0abc1588d9d1b36076c122821cab6f10446d18daf009201cc8198225048a3664adacd9b29ca3682ad9c0c32b5f10449738da28ea30ef40d8471f818600bc8154071808e36c407b82cd048a01c2023c71f008e367a38fc24d25ed011e07b80471ff2425c38f8da8808f03dc9738da32b5e011c6cc82271b36091403a4227844e0f342dd875120fe4ab2ad8d2b51b3d56be27495af1b2603dc0cf8145002e3fe484b8da90e3e09346cf55af89d213bc2788dab1b5a163429b53ab81ee017c89580d71b2606849d5558d8832104467490191b451c7eac683a7883233a2170c5d3055e01f4922827d217e1c7c36783a705c156b62088da2a137426c6ca55ab830e063c0c58dad1b26124c2c585010ae556a6113822f1b5e366467495a7228e36a2ad3cdaf083240cc67453ed88b64fb2ad2c45b1b45568e0cd81931b5a150c6ca48c5918a364a885d10b1b25563615a8621044a03b4122824b1b3636642dd92ad082243446d1872120320b8c1de8d96879b16ec1e6848b080555d6286911b8d4a36b26c2d11b0a3935ce6c28d7308323eda6c2c411082a3612a03d4072a9314c4aba51339232247429789269cd30cec82c8e3980a204b236cc391062a1b6271bc5f905e656325a1d59d07220e5c5a14db99c5e38dc13e8e3897372e6c5d483a917e92e6e1d283a3173530ceaa483a507462e7227dc50309f61992285d13315a20ea456e45098a12142c83446158c2a08825cccdb907462e641d28c329b7351cc2978ba707522fca6dacdb5050a09f46dc4db59b6a0a0473446158c2a095aad0c5110cc9567e4a6890d02462512a4ac553292956761ca839b071e2b72acdc55908d94c269848989072a257292dc9bb12c20da44ce4e53a4b63912227d59b1ca6113c6d4559b88a2112c6d35599893e521c017840eab2f31746575595891a1d6aac9c049212d530617982f900e9500e1ea83f8a26b3bdc11b8d469e0353044ba4b9987460e945cc4eeb9c5a035a08dc11b02bd161634e85f10b0a351429b45858b0a456a760c419082235d2085cec11f463a74775810b1c0137362a883f2914f006401783f891030bf412b487d9102229c1c8887c913f12b42c1485f8102020c0be885f113e3732440c38f07362202753c14506a9007600e80810052009400a8027025a04c42a98f009c5b03240628087010644d270fc285050238b2707c5fb1fe91c561d1927c8baf0a3c12e85d70e291bce3798e0e9b97372c75381671c3d386696f86429b8f371c70c519181764642421c0870106196c421920b8a9e152a730c31f2805241606480c7010e021473048cd810a020c905489f913e241412e88ccab2317e48ad558f805a135c75c9531aa62151221ac4350ace1512ac6c1f90549562e812920500a2544aac4d27b25d617a2ac3c39f0d69427e30194609fdf3fbc2db4cdd934a0da44b44cc199ba427c03a8cc0a13f08dc84f558587da25a28b1c05522c60fe2457c459115e16e2ac1c1eb158556062988962aaff14c4930557d86d624e2abdc36b1275117e22f80f5091e131aabcc1bd0b3555de1359230aaeb14cc4df4107832e041aab9c97103de279aab8c9651236048c4de4383862609741c154618d020ea41c9927ca43f518490f551384d609bc10154498d0a512298ad513262a18f2ab7c19d221d55b617882aaaad70b447f1556983d6384aab3c4ff080d4bf675c92fd0a890a3e1c8828eaacb482480e4f119a66106c7885563809602a2ab0c31b0675557e9f58966aabb107c7bc52eda5da00c2aadc2370472513ea2785b8a6df0fa49b75559834a0e1aaabc0572aad3ca615d82b7055e3ca2aabc05900ba3452aaac1910312342a87bd53b046a43da9f2c6a1054d010e02193e4aaa7013490953bd920e14c49de504f9186133c82755518cd619b44b1554f821e044c2a3503b8c0e19f481d51a189764682aa6c08505964362aa5c915124e0d8c488554997ee0ea45d55547859609e2aa2c4910819550e2e2869c9d5f166407f859a9ba319ac35a4dc59b8a059c0b18dd09b8b37140b48eae9c3338646d255419c2e05947124e199c4e059470c553f9b46104c6d241e9aa7e2ce40f48ad8aa7f07b40f58abaaa7700e4a9d553d83c209c287bd0f705b554ee11a8068aa731bec0d855378202131aa9ac0bf01a6131a9f6c48f27d90e0618a8380aa670d7c4b75531834a) (ReplayFast.packedGroup 6 0x103c6d8849d2235420684082ad0056087487b8d9f23270acc6d0509b8056088a2f0cdad1b4e10642f050819b3641de15e8da08bc356dc67444fb8936178493741dfa0ee33140ee81df09f636ac01780192056030c2118ce9048a425a83bc02f08153fee0cb86c100b2069c15c8d9d0d7a00243ad82bd0566366c6cf90f724f5232601c888595523662384c05b03a601f40d38231068a42043ed8d9521a2232415c8dad032e364c08a90f30d8b108c6d541898c1236940018d97092603ec3628dab0312162c2648daf228e18e46cc8d9f0466000c6cb86391b3e03a43168db1056a122c8a38d990c3e03ec02e805f026e1c246cd82751b3a01f413e90768e1318e46cf862d1b620ad48a38d9901f62212362cdaf0c1236943848d9f00ee1b12384d1471b3203ec24986091b4a000c6cb80e92b721c247fd8225048a366c1de88851b6218b46d084c9031a53942ba95390e0d22160018d97077a073c07492ab0e0e434437d872105c657242ba8da1031a06c2384c6092a7d1b162098da28c13529c00d8ff907a6368c6d4923d083a36aa0c3d07f24fd02be0018d971b26062c0574137826e33a40c38da501a602fc80b81cd803640aa09bc1371b52061c6d280d321d5003e0078da0834f039c07586c48347075c14b8272830f04dc6d483a7026e36a405f95ae826f36bc3848ce90006365c0e68d9b198a061c6cf82b101d204da0c3c0d3017e03441268639060e13247f39534826f07346cd81371b5a0abc0c3807b001236540d18d931b4222141a58608826f04dc0d38d92826f06946ca8da1039a366c1a581370c131b840e68d9b0e1233a48a38608830f1c2467491471b3207346cd805b030e1b5483f81cd1b3636841a2930a902f205c6d04885839a366c0c391928e1336846d781cd1b36061c06980bf057a22146c981a3034e067c6ca8dad1b2e01ec07187091b3e18e41da909b0dea06c42ba84c8a13707346cd805b030e426a384c8851b26067c6cb80e30346365403d81a71b5a36bc0e68d9b030e034c05f822f076e4c0c0d88575099207346cd82bd00b6061c30f862d0e1236c4aca871ca60722146c9819f1b2e038c0d18d9500f6069c6d681cd1b360af402d81870dea426e157875a910b07346cd834b057a061c442909b1b2e038c46a4885839a366c371907f046207346cd834b1b5e061c0688eb126061f6c0728d991b3a367c14b8884a4f318c426442dd83c209e2157c489090a0b746d241cd839a0abc93c53ab81a602fc26442af855e441607480e50d8b365c0018ce8855f0abc1d98da0855f073415787210d82528c6618ce8855f1b140e693ab261a36647ee8d9d055e4412ab3c0471b59528e0e68daf048609046cf8d9901ca54ea362c1cd0d8a4c361208dae8d8b07346cc86c524f3367c87bc2431b5d43566d190011b49426e0cf819d21351b163628ce900720d0c9d5818701ca01a435e873d0582368284dd09b1b250b0607283b3056643dc1d5827b04fa0b02362ccc303990b066ce83790e3107360e695d319d1073693c82c1033e365c0718057034e36b40d18d951b424eac0c380bf01a201a435e86c30d8a1b0486a86fb0d66528c10d9525039a07546ce8d99261a0ae412f8d9f091a11fc13d83071b6218c46d454a38582067c6cb81a71b5a36849d58187028224dc1da855d036149e606880391b3245ee0ea821c8583364cae9918d1b264eac0c380d119d245ec07182c12baa04ec81386c300d200e46d792731b3145eeae88d971b4206746ca93ab03ba076ca518d9c858333a49d580e3058236c4ae881d503b636646ce803900d21b143598da1261a45ea160cce92ace0b0401c95cf1b310b069d5918d01c6061c1608069001249e2160c0572756061c07182c120e9575667493ab01a236ac2768dad034a06846ca8d971b5e038c939918d220600e46cc53aba7560894ae9c0bf00e94eae0688ce91b5e49cc9d555d181a20872a51c38b294545ee6d7917b1b3d559e245848d090e36946d695671b4d220e35e86db110546361a38da0a2f7034c05f80d10c5e463430b927b22f542a6854807d24f63672ae7cdaf01a249caae5d5cb1b3243dc13e8fdd1b39573688d8da0ab9706a46d090311b3e0f041db834712e90b061608da0ab6704946d1554da12e33a29d5c2371b314a7607e912aa2ef10646d250eb9ffe42fe20f8da2998709146d74817868e073c11482bd041e1c1c8689027216a0024841458f868e364a1bac58f0ae5011e3528db0800736bc0018da5008e3682001c0f70006366c12292430036425a001c0f7000636c48ce80718036405a001c0f72016366497b82251b4253943838731204e09346cf83b3068a0dd46c9800300e236aa1bac0f72016366497b82251b4253948688721049a367c1d988d11b5212440cf957522ed01c66d0819706ea14ac09d404780e2366c02392f68c134c2c6cc437bab1a36a216ed21b1b4d000e0cb82b307660b7467480e511aa08e46cd80030e821acc1d582db05c60de413d861f0e32367403e86af08f218246d882cd0c350b7607b8817202e36b400d86a5233a36c2076c01b27c5011e07b900b1b320894a7290d10e421c1c8138703217e09346cf83b3068a0af40e780471b6203b46ce808505960b74069819d033e4eac94e8d9485bb0b2c04280f700be55346d495b301ad03b602380f72016))))) (q (q (q (ReplayFast.packedGroup 6 0x47e0088d930332097c6d284f121020414882811f19d2000c6cb834f1b62428c015807d00fe36746d3815d06fb1794aa3434fa20a00446c9819904be36942789081032316ecad4800c82bb097c6d280111b2604141bc8da1069620c439f91c4823f441408f414f8bca057413c411f8022364c840811783322352006d1c7001a100a08acda1022e367c08f8d9b0022364c1a58114822f045c6d8811f1b3600446c981912102009409b82c7219e053cade88d519d1053e08b8db104be369424d84a1092a0d3a08ac115220a045c6d8811f1b3600446c9819100f6097c6d28059210200ac1be86cf0da6053c3ae8d9d06f209e42e885e51b4e0f44218437d84be36940088d93003e009409b847908fa035c6d480fb24aa33a43dd8d96822b045c6d8811f1b3600446c98191210204141658da11b3a0df408a8150822f047c6cd80111b26045c6cf91050755045e373825f1b4a047c6cd80111b26064408282c31b3a36841be834b022e1f2a373c25f1b4a047c6cd85bb0022364c37383490dc11b9e0088d93023e366c1d5c34904be369424583aa8dc3097c6d280111b26041400f8025026e03640d380d71b52124c2478dad0f86369a08fc02b023e0c8e8828d9f058a43dc10e411f829a0c8c0088d93023e0b241628d9d1b42367c1a386d2823f00440a6802b023d0c8e12f8da5002200ac2458db1059a047e111832309b2047a1d5c0111b26064403d9081020a1ac20a7c25f1b4a00446c9807b0322041484090cd09de36ac2788dad00b21b543a086cf0dca1d3c1d5814f1b2e0eb40b091368da7097c6d280111b2601ec0c88105210243342778dab09e236b402c86d50e821b3c372918306fa452c0b0874f075a44dc6cb425f84be04646d045e1892236a22c7c0110692364a288c2311b35143e0088d93004a04dc0808da1221a0d2c6cd44098692366a12fc409093a36b40088d9308f206642488da9034e041484084971b4e01fc358420f9b5a13fc36241938dc249fa08cc0110b1d045637587410e261b9c86881d30696097c10782d32295004608c80111b620b1c6cf82cd1b3608b46d082cb1b3a462408c80111b6204546ca8da1059636741be8193020a045e08b87028023144438181190022367c1628d9b1b420b0c6ce850f1b4a0d143e54511822a365408c80111b3e36841618d9d06fa064c08281178dca0542008c0110a1e3692008c105022a365408c80111b3636841648d9d06fa064c882807b2102045c6748057091602e43748150822f04546ca81190022366c6d082c91b3a0df408b838b0182005c8c58da10006365c1db910505a21c446cc823f07822a5a008c1190182005c00884fb844a08bcaa64011a20a13ec6d6848d0326016c08a8d9500f6420485a874d0daa41fc09b850f1b4a16ec95587e100220d0c20184e90291143e08c80d5081113ee016850f0902122c6d484fb1b49143e8828da1032604546ca807b0232035401691651b4a16ec97c4193822a36540c98da089f714347fb434f8bc236a208cc1191b41065620d8daa82330d3c6cd805b022a365403d81172102041401581930da6433c39186e9023211e424f84a109361b5c6d28dad1b4e1d0c0ca83d106fa40d42184119804a007c09b80d70e461ba436990cf022a36540c9834f1b36046408b8105005a00ac27d85111b4e143c4638e711b39144601686d30a22446c6d290cf022a365403d908103260d3c6cd805b022e0464012801f026e035c27d86d70e860f4430e85d10861144636990cf022a365403d908103260d3c6cd805b005a045c08c8025003e04dc06b84fb0dae1d0c39186e9020a00ac6628dad11c2369c0ca837d1b3a231c2f185d10cca10c41e88da50a224f8a470cd950a1e111c2a885468a1f016c2e885e511c2367227dccc50a1e36b424484851b4a369c9f184fb2b41143e09b8cc52236369423e8da90a1e120c6d3450f8c3612fc2608f330cca143c2b9511b8a1a4f8a391c6d3219e04546ca8193069e366c02d807b210200b405c911b1b5a1c8c23e847b1b4a369c28684068e4700b436981151b2a064c03d9081069e366c02d90cf0172009400f813708f2035c88d8dad0e4636a492a911f01f6365c6cf8ce9076e08bc171861f0c35446e244919d1b49433e00f8025026e03640d380d7092a36a2369c01f004a04dc6d886d301b2069ca5180d6a06b17444638d9c8da736c408a8d9503260d3c6cd805b00f6420481a86d5216a41fc3a690cf09d255d46d285bb0806004436950cfa2360d3c6cd805b022a365403d9081032640d436a907f005a45b46d285bb068a4be498595a9046236646cf909ba01a33a281ac117022a123424584871b5a36946d39035080d231e1c38278869f368400f8025026e0d3c06c81a701ae36a424a84932acd0d3e015821d24de369402e81151b2a426c6d08193022e0464662834f0cca0d0c03d9081118e36c48678da908fa1b543a09303076a5396ac68d96a607064c840802b22960eac6ce83790bc6551a867c1151b2a426c1a18da124de3694015821d118e36c409f801f004a04dc86c84951b2e035c1da81010782433a463c22500ba064c03d9081003e0094015813709161b543a086b3260636a4a5180d724aa04046cb8d9f118e0ed48e2827b22960de41388d9ca94736a4249911aa607330c1d3526fa136368409f802d27c6) (ReplayFast.packedGroup 6 0x544104cda50313000c1d34151858a064c2f0413da0d20872001c0031b5d02be0a8815e8007000c6cb813d1b2601640c580af1b52069c0c48225049a09141258d9f1b363664adc83bd06924c2c38390d120fe409c37d8721210609f41718009094e1b520c4c1891b6208246d2919d003601ca104c0af2b5a36a20c4c1891b3e0ae46d280af1b5208546cd95a904110ae60578da9090206246cf95b9034e000c6cb813d1b26062c02c83bd0c1236b42bd827d0dfa1bd4359875b11a201f4004822d1b3a44546cd83432a49062607c8074815f56c40238db1027a364c0018d97031236b424691471b32062c02c9105057202bc12288171b3502be0238db1027a03ec84b801b1fee490c05742b9ab7244140238db1027a364c0018d97031236b4246818b1b4a3fe42788019009211c46d183cd1b3609148548343043d04f609e8da9008e36c40c495cc84fb44143a8413d8006365c15b813d2b61097e0058137028904f609e95b90006365c12f8da5077a365c0d384a3001604dc0a285050a1a36b42cf847f106620bc845425f8006365cada8da7001610446d1805f0092378c23e805d034e04dc66283bd082e36ac81992a9028a3664112850709fa41e40f08d9c827b000c6cb800b0af615f409e42099b4a000c6cb82151b36569c2dd8d99255a43443908208842b330cad64209877a23420e7c19b1b41064e6d7824303be08720c3d23d0d89057611b888482a30de48e2414f9552366401c80fd1b2e04046d4805701b2030415b82371b5e01a412186c1043a49ecae28d9d0572368209ecdab21e636b209dcd93032e442a08cc41b08424352057c0af1b3502c690d85e6808f011c6d780b1092a18b4060861a8163367c3168495016236ac08c861a823f125430d4119a20a0ab416582cd1b4236746cd8345076608b43ed90d10e420b6c13e8d99228e33a4210841b1b4645546d240b18c5a125426484c71b3e441409b858b0b2e36b46cb82af031e0ef40588d9b00b608b408c811f059636846ce8345210e0ae208fc61710a2035a08cc05f00c204564628ce88163367c882813700c60b3466482750482185c1129248815b131c2aa84c8808f36bc24a862d200d00463528da0801f33a405880b5016e00440238137001e0b1c88f40478016009c00a8029010e369c24192a71b49004603195be801f365c6748d9f001e11e409b80111b36368405680472396186a023c3431b2e0edc674800f016a11e409b8cc50ae6011c274868d09a2492c6ca813b0dba1b8c37287410d6605448a583791b3a54f413d8239215902b66d083b719d202c405b95ca808f11e409b8cc50ae6150c6d384831b4a13fc2848223043a186c6d59399280d004605880b5016e2352007c2cd1b361eec6d0400b84be369408a8d950016122424181191b59002e08a8d950022364c8408105003e009409b800b1b5a047c00780ad1b62053c25080d7008e36a492a91311b2e4b746cf4047801e002c6d680ad1b62053c023811f0022364c840810502ba365c0c590a2815b002c6d6800f022a365412f8da5002e007c0568d9f226236a409e8225083244b4674415d84be56346d2413d801e002c6d6801f022a36540568d9f226236a412f8da502ba366c2dd8047023e00446c99081001a062ca7240ad84be36940ae8d9b0b76002c6d6800f008e047c0088d932102007c01295a9001a062c1048d96801f047c0ae8d9b04be36940088d93210202b40c9800f1b6102b606a811f02ba366c12f8da50022364c08280ad034e44146d48d9f0a1e0b1c161813d1b62367437185bb030d064e08f815d1b3600446c99081020a0b2c6d08d9d032e0d2c88c400f8b76003a08fc15d1b36002c6d6825f1b4a047c0d39105008e36a46cf80d50a1e0b1c1618db11b3a16ec93f8fd10325047e12f8da50022364c2778dab09d2002c6d6801f004a047c0c58d97039e0826814837a839f0354444411f8022364c0ae8d9b069200446c99081020a082408f8db1029e1ac208fc20902ba366c0058dad022a365412f8da50022364c02c9081003e16ec08f90b50fc24344ad482151b3e073c8988d991b52106484d411f801636b408a811f1b2908260058dad022a365408f82091b3e03040ae8d9b0022364c02c9081002e42d486883231b620b2c6ce84fb0fb50c8e12f8da5210216ecad48212841305746cd825f1b4a00446c9805921020b1c1618db11b3a16ec03e820924fd05760058dad02ba0b246ce82cd1b6201f484082c51b3e44140088d9300b236840cb86d70e86064e08a8d9504be36942a187d31b4d05760ae8ce90056330c10e415d84be369420c800b1b5a011c08a8d9504be36940088d9300b24204082802d003e009401581371b5240a42498d9701ae062c07d8ce90a86369c03f83d10d9e1b343ae803b007210b46d18d9908921c5a08fc07f0233150c6d34047803e009409b80d9034e035c2498da88017002c6cd802b0646368412f8da5020a00446c981191062429c0058d9b033213c402c9081219a0ae46ce82c9029e011a005c58f023e367c12f8da502ba36c42dd81930022364c0cc84f121020414370800b2199064e12f8da50022364c08282c31b3a36841a581931061057608f8d9f058e05740a7c1151b2a00ac03e807f1b3a053c6d3415d823e367c16390cf0022364c0cc825f1b4a13c484081052145)) (q (ReplayFast.packedGroup 6 0xc674847f030d002e0068d93000e000c23e848b091236a492a80099b62003c6d64001800e030c0018ce90002367c080803b1b510006005800319d2000411a822f015e36640ea8d9a8003001c06c800319d200346c98da1032e00047588d9a8003002c0018ce9000200e46cc81d5000e0304986821a800300346c98da1032e000c6748057000e036483a800b1b4200346c9807d000200246ce80111b32075c0578883008d02be00380c1000633a4112822f0436366a023c00701b2000c0348ce8802336840018ce9001200346c98197000e03641a38116801736840088d9b022a02bc6d1800b00fa36740ed807f1b4e001c05e8f4d1b3200241a1800d1b26065c06c800319d2011c6cf8117a1064214a9d40af800e000c67480af1b3e040420f8da8815f045403d8d9500120d0c0068d93032e001c0018ce9001604dc08b92551b2e0edc84190e90dc605843a080ae822f000c20f8ce8822b00346c98197000633a41a180470d5e367a023c0070006053c674403b883e368c20c8fff1b490046006820b06a10036003800d020236a412f800319d2108c6d5850522ed003612f800d1b4a14146d5800319d2108c08c8da8801b000c6748d9f0022366c12f84e9001a36b42808194801b0ac40018ce9045e001c244800d031e5702006c00701b2000c67482db001900466cf825f000e036405d800319d2002c09b81430d1a0d3411c80110d7a44e2008c0111b4a367c6d7873d026e002c0a18da1000e03049398d99000633a41a1800705820adcae04011826e002c0a1834d04be1a3400380c3198a46948154007801604dc0038da5002200ec24e8dad0332364c02381448077011c01d8da9000e36940018ce9083e56ca023c011007636a40038da5000633a40238d930332083a023c03b1b52001c6d2800319d214143624011807636a40018ce9217e001c6d283d3000e36948158da1022e00446cd82b1220a000c6748057000e369424b8da7093a36b4935871d007636a424f8db10c42235a01dc0071b4a04ec08b80111b360ac488281151b4e01fc0018ce900ae011c0038da5045e40046d1803b20e904ee6d08491026e065c0cd818d1b2636b46cb850d06e9045600380b5a4363692023c1170022366c1589105000633a4117804702763682023c0071b4a002c09b81450a1a0abc6d64007801604dc00380b50229001e0058137000e0d0cae1800700221022003c0111b3606246d48047000633a408b822f0562084c38086bd0e161d4c0a89105083636ac005813700d2001cad584031b2e13a40a28d93033236b4249888882a3002c09b8115822a45f40a840478b76011a0a8c191090612246d381511b5906460c48da9022e00446cd82b1220a0644023c0471b6105460c48da90926000c67484152b7656942624115822e00446cd8003022900460018ce902a236a48bb81511b52004406a82b8830f061c6d641519b5e00441648d9d00fa36841668db1055a045c0018ce9198a05446d29117233e486c1ef8da7090e174c0c9824121a60d0ca17834d1b26065c35741939b3a44140018ce91b3208d41d9870e82a300441648d9d00fa36841668db1055a045c882800319d2015c245819302a2369c9f683d508b617441fb95a300aa1b546cc8713248905460088da1059236741668db1022e441416885d302a2089412083b32a59054600882c91b3a0b346d885d30326122c6d080d5022e4414168800319d2015c0a881a71b3254b417083b70c3e0d3a0d3c1d500aa4ca4869419380060dec6744151800608e4674401180c6045c0018ce9026e05446d490ab1b4e064c6d282390021064e0a88da900c604dc24880d70052467a008c1511b52018c08b8137085600446d6849304ea035c6ce80471b62174c0c98493000633a4add84c88327011c6d78d9d220a187c31991a90bd636641208876802305446d48047002236c20a8cdaf0412045c0018ce9001604dc0c38dad08fe05446d881df056a088c2118343039e36ac90d8da700fe1abc13e4151826e127c10a41179b3e05441318da9022e366c1628192822f000c674823104c636a46cf815100ca000c6748137022e36640d38d9d064608446d3808701ae0b1c6d88da109021c22108c1171b32069c6ce82631b52000c674847b04210c8e1318da9000633a423c82118e1236820d3c2631b52367c6d7800319d221fc85f411784c636a46cf815100ca045c0018ce9026e069c35e870104224ab46ce8db1093e444a0d3c00319d2069c87d42639b3e04dc6d7815109220e9c6cd8daf0c72054424880471b6204dc03291131b3a0aec056888d0892045c0e983cd1b4211742328da71b46121c2e983cf085e1d7c3b090d10e2649fc1d4826282a336bc6d28151064618e426380ad000633a41e6846506f50f3666286a28757131c0569012874f090c1628cc886f710546d1434f9b2e000c674841b0992165c6d54323841236a2171d51f206105466d2800319d2571c06a80cf019204dc023911f2b9a36c208bc00319d205446cd81171b4a0b6e2dd8db1008e571a08bcdaf022e36a431c84912a8a132475b85c6822f000c67481511b36069c15c849d093e36b46d882bf083e368c1e9840b084636ac28281171b250ae600190eb19d109f69578d92842b019406b8029205505466d7824302a21b446d441519b5e090c09b82c51992) (ReplayFast.packedGroup 6 0x5a40b18dbc851f1c6c1474aa7871e2b82552d00d22420f2254fcfbb1f9210447e74a95a9d6048c3a7423f847e436a547c2d305b22cb203fc6690cd631f203ec07d00f201fc6f044efa85e4bb2276c4ef09e213b47ca44ef9f2e13bc7d34a8d951a2a3c6158365153d2a3e1b1836115592a365468bd106da2e92522c3b5077a39f226cc4d909ae00c2502c39907262e448928a9693f714bc51b408d811a27ec519836514c127ee1b0836d148902364fb8a0506c627ea01ec03d01191f4e7458e811cf61f4c741448188fa120423d8fbe95172ae453982d71545294e2d081a10b3108ae3cc87570f4a16dc213822b0b81293e5278395073a294a527cb5507322882525c393071e28ba523c4c10c7d2836a468d8e9417555468e818b1a11238e2c584c291c309ac89d48dd83f20d0246bcca51951234638c8352919314944e345d9810a1762463cc4707da314a462c5a503da16da44cc18f03323992446c05900b639da444d0970182086a442c3491d11220e1c78a0a90ff134428b48778cb619642a386a10bd120e61af896290672c845969491164d1aee35d8f5090632494091896e905f25e44c3852512f504260cf83c521d9023608481670119046e08d80cb0aa21c5ca4c48178202132240aca8f152a14bc54547e78aaa12ec321847301e61f6a3f0c4eb09da3a023edc47325d211b229ec523207214f421247cb8b4a23c23e1c9670a5a258a3ddc899215e42e23dcd30713351b7e36f83a3075228ca3d9c0db1c211ebe4e48927024625c23a6c74d13491e364d5894106ce25ba3a9c4bb0c851b3e36788388e6b46bc2b28752829b053439a47798486352c15146dd8dba276a3adc9dd135606ac492475389a248848db85148ea314c45b9474f8ef20cda3a6c93b06ce25a2280c501236e48823a2ccdd13cd1d0e7aa856526851d0684c838f073a293a39fc533166d1c8e525872314491cf6a98854a8e47292c1c98b488a1f19f428746d188e21b4226fc52309bd1c861ae84088e3b19fc9d447178872563a387c54f26991446080851084c71554131470b8bf63a6a384c27b168510d62a784348e0f17dc8d0470385ee5462380c0791b811bf62f8949c8deb0e743d746eb873a476a374c01711b915b6346856c8dcf4f7c74746e5a8ea51da037c01b005a01bc0a146e38aaa1682370c65b2625053e0a78d730836105c2098d70829f053c3708421083a35e2370cfaf084635ba0a7c14f1f611b769a489a88daf0fc429795648dab410c7ed46d38b4a517c99892968d9b1b342c146d19c1e0a0a367d22329a11b3690a878c8d8b15741d490c88d6719dc83146b18c0e1232357c66b23c9175e2eb91de8d5b155c828465187661ee2327c5572af107ce0f986c88c1f1694a2446098cd2169480f88f08bc3133ca1245d7a66216ca2c7c39f0fc515ee2d285bc8aef14c49b7414f829e3f022b9cfdd0709013e1f983f9009e393a189c5b51c0a0c4a2b4c5691976182c65e45698c06181c65c4511892a49e2287c5a910291436a5f844301ae14262b894948a0f0e7c0458feb052913f621e92fd09b204b4029804b111d13eea7688d8892f17b42f382cb0c35123694c8622816f181c05b448ba856438c4df4041808236d46db448581fa0722241c519021a144a0f2c26f03c90c4e189838f066d04ee18f813b256111fe5a0833a8807181c20144718be63fd2233c577263910c63cb88d8885b0e8c86f440986c2257a201c6250f663f8435641af831606ba1e8c18b21dd0f3e2d286830c9d0f361e68a0d071a282a1e6c3970722291a1bdc065293d0d3e335921085170d3c1bd8aa6808302246da8e67051639e201ac035007e010469743a7803200ac096438381824e821bfc18b11c50dee1f48aa486eb014c8b9434f87da2a921a6c9211386048c4b540f181e2029a191c04f22e505fe0c0804b02fd0b8612e93fe85b73f3c7dd841f1b150b26089933a858315ac2cf84910a350ae62fa915a8147012c05142b7972e2e92143d32b050d0abe2f885f506110a4e89a8231045234e213ec569292909d62f98d7c84c71944809425f805e09c413b82cb25e9084e233915e842300ac00b8202841f17d413582a8841312b431141fb8bee3f920efc5f903f64ed20e7c6110c1d069e3f3919a83370c5c19d91ff03fe04fc01841978cce4a220cac5fb0555064e18b919b20b20f0c1a9805124ed064616b94d70e8a18920c4c4ab2519061e1b5896e82e7196c331835482bb10042e14151833645620a7cd73083e35ea09dc66f0d164b2482b93a706aa0f0c9759497296d04de12183c2823355bc1e14117998e05ca08ac5f90bf6131a05bc5a522d502d6080900e81670c4c1ce81ef070609741498167066d00ee18f803a815f097418a83a907220dfa023c391169100ee8f6924f2ab233ea008c5f504d617b2007c43d232900362f985fb0505002e2fd947e801318042d485d6800f3c041d283a91311000e309861b093617b2000c00d1b26463400080091b3d00066d08007020236a40078d9b001600346c9800319d2000405b80b301b2232403486bd1ff63f0a007d0770001002e0018ce90a2200040018ce91b420acc0ae8d9e8013464c000c007000200240079254801300040018011000e040c0048da7001602d2004c00d1b26000c2438485001100460008007020236a4007c00b1b4a))) (q (q (ReplayFast.packedGroup 6 0x46ba6d7c5f71fad36b612e91749b570974a2a42958c060a526d4c5551e6d369e01c837e83c3078413b41178356022c08b4da18cd24a1a6cfc2fb05d2035a6cec7930f3e50526cdc2e505e2035a6ccc19f0291365e06180d3038134060a98d009b2b02242f74d9384a645fc1284d7ba03243748e041b59af606d406b80f5238136261d3833e8bb303cc05340138026176255cc0131571136600984d889df004c277450d802614326bfc0132725066e009819a8593004c1644d7b80263c6a0e7c013039d35be00990aa87b3004c1ec4d3780263d32682c0131dd531d60098c749a03004ca6f4ce9802643625bec01324e12cae009941c82af004c0ab4a1f8026378a43ac01329312176009885c90c7004ca49484d80262caa423c01327f520f60099112906f004c932482b802642720dac013036920960099048903f004c72b40d78026035a018c013006120462ab92ef243a0c9a404d4b706a92016809847117051ffe29b90568f834c3c05380f30c7d0c4e0f78312823b04742a447878026034ca9a8f1a8dc308e469e46d78bf6456a332c3f10dae19143238a1f0b6514ae9d6901c88ab19bc0fd43f78ce207ea1e7c5592a0d0a3e1478e1286b319ec97d42a18bf6027c15442958d6e55ac312428f851e1e72086c1f905de0d0412b87250791033e13593bb00210336027903c8197004c26c94e7006102f633280898026450a032c01316f9018e94b933126b90186a5988f280bf509c10440378aa24502011c01308aa47b413484d88043004c094949a803f04340a24013802603340108037003e0d048f89180803f00dc2958eb7006e0334295801f0026008c02f858b026220244158d892aa2209468084cf1bbe0ccc198832d28da42f4a6182d101120a844028295106e20f438d83ce80bf008c2ad852b00420334031905710562094267805f27724af202fc52b1012415c40883110cda1a6441e8673108e4c743f787c10b4a20da011c0370046004c00f80cd00be193c09588251bbe019441592c10a46393202fc52b0d160084031805f0d2a094c95e40238a560084031805f003e004c34b86990262008c404882b104a362403080bd0ffe366468283331a6d02f601080cd00ca018c02f824f05de4b0441b880503de3c52030c80900420334032806300c2017c05e824f05de20dc40281ef1cd502f601b852b0cde018c03092bd0dc2153c2a288630b39008e0098037003e04c40668023037a165c6ef83f91a0100862958021006e3adc41540378a560d642ad8d89006e0194344806109a2147201bc52b0cde019402f85370f0e053a010c84d0a5600dc43a83f7006e032c29580cd19d21a6433780cf017a004c010820307561ffc1e280cd0a5619bc00f8013037a164c09691f71b2a17ec6b788470956207a674c52b019a1f4634b858f84920f0a065c037019a007c009865d067a47c4096403789d21f44032801f002600dc0988ce91bbe032c2c78d7b258239326bdc5971b35163e29580650b1e1a549608e5099d314ac066801328da155c0de90bd24a24b1c91b40cb8a56362434c8013003e04c433780cf017a00846ef8d01019635fc6bd83ab040d30ae20a8f3a909b14aca7b83588fef16a48fc47d18a3e14ac90788250a4620aa2c7c0cd0a561a6432e869d20ae163c83992bc8b1f0334295833d079209246cb86a119d114ae295853f1b42033c0668d9305fa205c032805f1b3914ae29591f1019914ae426858f0a564ae4408867b0fa2079c41b94ff10491f462c7801f00264afa2c7cd9f109914ae031806106a221343fb852b18561f446d080cd1b260bbc40286670b1d032e06580bd0b2e070a6c9cd930ffd36962f98da38aaa47da295c52b105536861e180cc9b3f367c031806106a220426cfc35f101136766c4814e9b373624680c06500be34047258e45082a340a6b7cd6f00c6017c79182311aad364e426806300c20d446c94c2b98561a4a6cbc0cd002600846cb91f69b3308dc1188ef49b2f0f2414f82029b2b004c351829f2355364e1b288109b1f17dc8fb4d7f802600841024d79825a0cfa6b7c06300be08e46b7486b82f247621fbc06500c6008c009866f1d6e35e40fd83f7106e207c1f592c110d63ce26bec25d268d175e1f685a50bad35ee88080cc9af3033405e806305fa17142304d738c1645d20bec0a502f922fe2b288f289db13b47434195813e0652438c7750b4a4a1240dc66b26bd0336031806106a2033440d94f91099218e83286a2819b502c40d88bf102203342e28870819b033440880cf0c36211c40d83a5107a018c30388631cdd35c62d284010b66489446c4ce9803e004ca36812c998f53cc74048bf8d2e1a2441e88bf19d2204245fc065198e3e6420088be9adf08b46a04d4b9aa646146ac4d09845a34aa67dc5f923ed33a6031806119930d1c1a28e76998f018c0308885910a3cd2662c6010c45330e13a865f23dd32ee2768e8498a719a49924c47a7822b1c1cf8a2681671e4c3ce90cb0e361cac0594a17942e0e745654c2b8cf219ec45f48af87d622ba450c8a11b0e53bc7e24bd180aa46aa5aac5691f592d0e78e82311a992cde2f385ed059654f2556c3eb29f922864508ec11afd2a561ce8a948457169411546f39f5a3e742e98f5c82cf2ab4379416382c6059c0b28e2882c700040b18dd49573020c87e4aad9b96) (ReplayFast.packedGroup 6 0xc641938ba915b20e5c3234d739ae62d3c53c88bb844a09ec33a88ed0faa1f3435b8fe11176534c4b9838d20c522ee45d88bd196e2eba6b9ca79169e3d2c7fd8abf169e3d2c7fd8a79064e2ea456c83971ae53fee33892ee9e9729e47a58283157f2afc6b94f4b94f22d3ca698979013a25fc4be866512ed35ce3598980996f180c3d1906d1e96414c3114a79996e29e2655ccb125a232aa624cc7f0f963122418c831138d33162578cc4996f35cc65b83630cf6428a6b9cfd1196e19ec19383631ff6252c4c4800704ba35ca56fc38d072e2b7a577caef07222fb265bc3631fa22d3c0fc90a90cf6199c34987cf196e4094a6a8988a1532d3ca3381f90cf6536c812831b05ca14ac4ce50a796124b5460150a3a102418a84ec4af18a13f8e0fc863f8bf20bcc15242138bf22ef49bd8fe3176617fc109863ea13705d42a35099858a088a0bec149247e545405f819f02f9422e33891e6a0930e641cb8a088f0f03443c342a5854a0aac7ee951a996f1a44aa54b23996e0b5c591485b923e4d444d246ffa0921bfa3d3c66d0f4d008e42d80228ccb14bc33248058ab22012171c2f705c53f6e1c88fda8e2f154438b407f8cce01fa27ec55109f939a618b8e68a10f199c878450d89a21432171c24905c5420e2a892fc9f43090cac447e78fce27b21b8c22906e131d67d08c748fef1a0c3fb4ae980a64602526d51529b2051a50aca15073e0e445264a1595d20e4c50a4befa60a0e5c578c531133d2b865708af107222fba570c397071a2b82840c915073e252a519ca33073e2b425fcd08115f20e445fc5081872e0e34574507f872e0e644865079931a14944c75077a0ee26241c98914a0ef0e641c6891294af295c4c740978bf6025cab642a99f3235ac20a8f8e84f3012c0228779049d02762fd81f911ba536c18d82e523020274155827905510b96150819504f30b9413c4a1da35e4d6c50e50759f6e3de43108fbca0e70fb41f589aea0d30fb45d940af815e2f0a832c46b238141467b391531e9d29e61b189a893f3180c40c4647a0c6191c33d89f894d3199c3f187910d6a1f3c34986450cf629a44bc929712ed29a633d897e93f30cec19e81e70242543c3578bbc93eb27d44fc839f14d129ae53c839b072a29aa73cc38f12912a9e5538ac307222d1a553c39b154d2d7e73c93cf16bd2d5e9bf8ac3072e2d5a824c2830e1140661cb8b8e907b20f41c24f1593560e544b74e87a7c251625a8c2831e2a2b2e5a8839115952fd67438bf5071e2d72602c2831459055605f8154815f321458680af180928762b28fc2940f281c4c2430d853a0c32503c3651281232646489d28a53406450383911439077e29481df177514a629785291771410e5ec852f17852dde2928b76a06b0e745214e7d970214bc5b9490392fe0e944d241df8a4a2f1a04cc09903bd23be48188ee97ef185412a4af797ee0e5c1c68ae695d70f0c1e281b310492b965728e7c942328445758a5a94bb2bdc509839714b92bde1cc839f15ed2dfe5bf8b70a0672f542978bbe9af300bc016801b040635e2814c13506792fce1c88bf2a04f2d2c0fe81f5159d3f0e28484d102b24f525c8c663063a144a5a5c33b068204a443a4ac79f862d2c1c88ac6959f21d4010833c957f2afc1cb838d159d2afe5c8839115a11c26ace870927ea2afa5d2c3691749407e18c9025239e0e1280ec33b067a38e61088e38952f0d941b18a969b130c6c6c45019873e0e4c55e500187e253aa7ffce3703f20bcc9904ffb86c6269a758ceb105493cde1f4834e96c73c7479b4afb95f60e5c1ca8aca95f72bec1cd8b629feb54cc4c24f4d92620d8c4964bfb925a0d7c4954af595ea30d412e8bf495d70e7c57a4a2d945a0e341cb8aea945b2bec1c88bfa942f285c7a6839f14593fae1cf839914d51d3e1ce874e9fcb153c39e4fdb873e0e6c50e49f587260e444fa4fd186c62692572c38d072e2b9262bc3e918ad30962988c24982b222c60a4fc3871e0e6c5724fc18a6227027dfc1bd05053ebe06183089f4f0b1c12a4f97a8d604b27a8c09708e53d36195839b142d3cde5648391073e2d341418a289e3b0e6c1c7839d15ce0a0c5094f1b8a62271a78ac39b071e285c1418aea9e03491c9f44ef5a682258a775d27b290e17a2760c68d29913ac69ab82a69d372aa41e144bf897e12e406b48b7916e2732508c39707322842747c91f136a022c4a947e7938614944e747839cae17dc25d87830fcd3a1e1c68395169539f657a839117e939e61ca8b5e97ef2bdc1c88bf69ccb0e748d944d5862e39a482384d495bb0da44b543cd879a39941c9839f15b939de017801b0405237ea5b8350827b05cc09e41558366154c0aa88de8a13134428441e383c617aa532ca6507360e3c5344a7783660f12532ca7707222992738c0bf287539beabd896895c70e5c5714e6b8bee1f9a733c31f10120e1a191c46d064611ca732c3990799395e2fb93949ca3008482c4e4fa27e4402431c86306a5225e2b28896916f14944e045678ace151421a88b7087e110c9b14e2987320e745ae413f827e21323a7c4cf02461d3c2704e118a021472702c3991ba12f16a08835f1789378e0df8de185f60f226efc319067607f46e5c387240a3706087812c9b7b180c10447538bee1d4a43fc56510fd36de2fb8e9a9b6b12ec3714db18856)) (q (ReplayFast.packedGroup 6 0x39d4798410d9e3e105479040918122043499a858f07ea293433c853b1a4212d233cc697260219746f190a10675163e086858f07eb04341fa8aa5021911e664383e918bd043604884790cf24cd40868ddf142a1ae44e88b8d13e11ae633c80910d2e197435c833a8d871b0c36d467988f219e48128f4b0122285499a89d1138a4e0c4f1467983ce024433c46b983ce19e64f7904913d108d66c58f19281208d48388f8088f3024499a84791b461a744f889d1138a24fc267867906ca1ae4a1689829b47173c6c8c4791b07172c34e44798a7611e419d865d0d0d11e629d84790b9635e634b8d4f8cba407223cc1ff0a7614dc2e586970cba098c19e83f3025a00b423c472da6aa0fe2092d0310785024633880910d2214ec37381250e5a29346908d3f86760d0432e8661008a3e5a690c225075a0cac11f824b03ea07e46ef827719e11cb685f812581221cb4092868f1ba60fcc1fc8ddf0e2d1a3e348822f8dce14ec7dd8d8b2996107caa28fce824b1a3c39680910d2214ec11783f31b4615542328124845f1cb404886910dce14ec1178d1f9b163eeca65841f1f9e3fdc016801b257d08be347822f140f01541f983f91b524d52117c68f01221a44373853b0e5a362c3388fbb140e0c6468f86b32996107c7a78fcf1fee12446bc8da907560a2c080822f1f01347e82c81a71b824ac2503c0910d2214ec373872d1f761a3c6c58a072996107c7e78ff7005e006c1018da920e6347c9654a0783ce069c503468f81221a44373853b0e5a362c3478ae91f76532c690841f240e3f3c7fb8d33805a006c0964d25a3020d02690cd8b1f76532c20f8fcf09861c5c7fb468f81221a443388d210632349402a83f922e600b409690590d1d349604886910a761b9c3968fbb1b160cf4028812d005a532c20f8ff71f9d348604886910e5a1b9c29d8d2500aa3482692c1e7140d34866c58fbb2996107c7e784c31e0240547e94a078122281c734802d07f239a4016872d01221a44373853b0816532a503c6910dce19d450393cd1a3f25fc4e0909f1399343606080d10385342e1a48ea28e5b33cc048436f86de454c3968d0d229e347a679c6910b8d33c67518f4f06924142505d13f250502460488a0a949b293418b845894171b9c50547b39b161ecc7014ceb852e4fc2615c491102d282e85489c887eb0d0402287252a56425a048c091217e282c34e86970cba0cec19e8051260204b4016840b219a38141fa88a0968734941188b431ea6174c7a34a0b8122172a3b6c239046e08c477847319a6234cc2088d2e8db71b6c6a0470188323bca36dcd3d082234fa364c2310d871b0c20f84191e711b0e6158f408c0b354c2088d548b1f092c25ac341008a4602048cd911bc6024434e86970cba0cec19e81fd214204b401683f908f3102c86688a08123360c6c890cd012106c686886f9036102466c88de31baa1f641d68225065643440484291852211e420894f31a2911e668983471ac102461d68d911baa0e9c6f1858f034e01441e1824305d2293400d840b2aae005402580331e96377c13b8e010aea089419583c50c2606dc2c9858d235a035c8fb8e5d08f217f4224809106ef0ddc39886c300d21ecc0738df9082a37ca048c7010eda1b24148809119e233cc1b88cf485230a446908d410e0a359a12dc41f082a3a52048c0e1012242d425a825b0c0a353a0d8ca0b06ee1cb436d8d0b19d603740d8458f8b1e4602868c72f06ed38066e983f9005a04b46eac58f0681374e02980550681364629b93011b07163c23f4ced8f66380420f8df699d733ac679916919d934966c18d4d0ba6364268ecdd50832374a685cd0b1a4a45a468e5061895e4182449c893258904962cc87b1093a0492867c603091943362cb83c4a17f435c86d8340a173130c0a750af8b1e172a856d0311b1241c2855c66107c942a64ea93b113cd37466e889f8a13f133c3359293123e427c4c950a398020974583508f87da1eac4834b0f84ba2c3a836c817265a0f22830d4310c512ffe5828c6d1afa2ffa80ac49d0e2e103a22cc33b067a014480a416b82d61162824d50513c539cea488c7e991739cc2968523191539ce7398c70a0530fb4a2091de9947014c8d3802d02592ba65748340969f1f747f0932317ae328c5a78c0e8b6719ac3e4879907da16cc3248e149ff71eac7a24f4b85de2374a6981f904f246026ffc4ab1bfd38162e586970cba098c80e4dff87d2100429e42a1832a0a8416182dc8897112c2288dfe9ae70ecc3124bf38c06182c5f34ba98a4a418a519d04914652d3e1d4915095e7020405d80c706160a9a15ac5b304131924272416f895a082444f816f0c52547415a818f211d2b8e8d8902895370d9454d4ad995c214bc56c838d15c52b665f98af28427084c56c853112f12b661b18af104252afe1ca83971289191e2a78cfa8427084c323947512e9191e109864694f314fc28949258cba14fc5c848bb938e381449246e580ea437486b944c8c8f1a4437286468d6754948e9464786ca24c2109ca79130629e410986470d65084e53c821311762d3a359c6670d662afc82490608d6728cc3598baa84272d3c53c864704262afc3e787950cce1ad41cc8a37120e28f255fd0671301084e2fc81f905e60aac3388bab1752419c3e787d50f2a3ffc48382128c8f29e46b98b4f157e) (q (ReplayFast.packedGroup 6 0x1a842b88e109a7f042426183c31a7e0ba46a181fd049214fc5c6421b8a7e460400d94a72056086c28b4d438b8e350a691cd4d1a8e348c3828d6a9a870cec129831b0445350619d8293063641c2318ccff0c6134fe0848d158a7e501c68a4d358176031498d4109812204243448d351a7b0c5c22c83549a6b04240488689270a0f0c17b901d0652198c18e86c91a6a006c73b92be9a6b0bb417b8825205634d2084c3c305fa0bdc0848317203904261e183010212034c94d410987860bf417b82ed06020ca406b810901220f1429f88372a1240721bdcdd306f534d608483c5106e1472318ce77205512d631884b49a3f4514a6c81428d731ae468f842108463dda68fcd57083a354a35cc6b91ab1346e29f88529a2f16842cd8101230e124c2634d158b9e2a92689c9e507da271a681c2c5254133fe06a80c3060d317e7cf841f1f152e363d8915d10a5224e44994ca8e672e343998415083e3e4a5c6cf891ac210647c247b38f66346a552c4c31549282e6e38cef082a37140008a0b02ca385a552c3f305b529ce2f8864294db3a6472284151c95293620f84191ee9285667f8d02889f113c7298e429417389420a8e2693eb1a04867485385b6214c210841d1b0d214e6ba84231f7119062f88e188437034c8444179a27e086a048c09102f2282c1a0409182f20244094872521ae378480b4179812247c429b864108fe1a740bc90ae8c83214c6e980910c8227d41fc83d30f6211947eb49f587e6214a4dcc0950991214e04891f10dce190416d81790dce1904a65849120d919062e381798c8205e46c783f28c8305e4048836f8ab20fca0bcc179012247c429b417986de388c0bc88532a8a220417e92630c81220673b840a90a70dbc34e86e7299505e60bc836f0d3a1b9c8fb85f723360cec18d94cb2a8a3eec44086e705160a4c42990710c81214eacc940886df05e442991f682f302442ab85370122155c2ac86a102f252f40bc8e23137202442ab848b0d4239dc1b74179a51605e419e865d0d3217320bcc9b9012205e41e491d90c7239dc205814e93730244350867124660d023d9ce9d083e3a42399cd630822359a36dd5350db51b2681783c48cf706c44ee84ab136517b60db83c886ef101c931840d295a17ba12dc3491a26096c1bb4329919a0ca21bbcd171a290dbe1b78c5f0c750dbe7fb94ca8597551422e83e485231b0c11686c91aaa3dec2088d52836312a425789b8812319c40488d3f14160242076c3f307f20f542f992f5005a16ac2f682cb04e204b49024091878603b4526822501220eb419582fd05de0ba40d8919b1b122ba419d90250682198418e94b92302006c019804b0cf6088c12985c70d2211fc29b90cd078a3a84361837705220dba33dc40727c617ba0d8c0ed149a08941d6832b218208f412481b10a761b9c7518f4f0f660d2439941b181da09240fe80910d2e1a74980865d1b4a0cf41f9812d005a102c0d886798b2e22820d8c0ed04924c0434b865d067a07f4096810f01223694016840b07e615d4348823d2182293411283ad065606c433d867890b30fcc50f91948db7131c24a8d6f0192365233dc4151dd23afc42c8dfc8a23130c28892f48c6318c46a084211e7518c6211841d1a7903b685f80ec846b3d0c79e84111e9103b611a80ed27161b9c29d8ae91a3d03b61e180ed05ee08d433d863124c635e429d87b08cf703b417b80910be219ea11ac3c313ea1b6c6c480ed012217c48ec83c90676409431794b904691b6e1e186db13eb03b404885f105ee285455285cc8db703b404885f123b20f24317867b9c72481419e8f27046b19842f440ed9b4603b46c4919b1b221b9c29d823515d23eec49a83ed127503b6076809106324814028812d021e544c1c54003800617a22c7d069176903b62e580ed0dce14ec0f38d8b0b1e08e41188f8115523d3a2c7c943125e242c49d83932a1d0f1e165827085c7247c4938911123219eca7f40f18bd217ac043808881db024434e86970cba0cf402883c50a6e04b42c982b90421024604882e301da03c4880821b8e4a0d02078d0bf01db024494582e3204a0f0c04882e3233636245c6938b078e163c07682770dce14ec838821b1a1a1d4c0788dd9046a27d4539939714d9163e381954729b90f1e171902501220b8c5c6938b0dce14ec1e340ed85c62e349c5809106021b9c29d94090b1e1ec459e87b1080e3eec14585f708de18ec07680a08b1f19c48c3858f0db50f1e6c491d904ee466c1e383ad065629341498cf0971b0b8c69a847f0dce353c52683c308fe466c8568b8c9a6b0f14048885314290f1e83883c680a7014c7cb44639a6a3c5c20c8f1285c702441718e4f21b50b8e048928b05c60f146a78dd508c637cc350901d0636080c00d8d430f6137ce23182e31a9e3754048863b203a0c6c101801b18bf4f8c3d844638122118c31b83c288c70f141718d4f1baa1a7433891f718be4014a1b84630dce1b6a6eac0910a761a5c32e928b2039353e71180909a87103c835902e9a430fcc0a74c5fa00a441a171c3c3078a024417e82f70c6a0b8c5268351142a2a943738b8d87ea261c48893d3128d2a966a78698942b14ec29b859322b51b6eaa294ca8d7355747bf46799dca3af46fb88591ae912d625a8d428b1f118c1f944b59e7a107c7a443f587ea0d241a28e8487eb) (ReplayFast.packedGroup 6 0x41fc84046b193ce3f444bf46798be21bf42f346319d9e0fd44ba456b81a202fc184421ba9660e1a088c0030ce20d0419d90250222198c32e866123022ba4022856b0be22cdc9c2853f280e086c20380071f1617be6b484151f29086e9c2821b14f115ae57483412302011400d8003204a0cec18d856b018613f4261902b0b9f001c399456b89fa130c003854d01aa40ac399454d8612514a28ccecb1dbe188476b45119c2648ac65c44e993aa277c4e489e713da1b4c4dd44998cc20b7443a443b997a510c65a44338e2e1544716803087ff11147f241b787860f1417481b701ad0dee33e86b08653241427743018b5603c4811861a85bb10ec8ca42db8b5617ba151d4a90a8d069e22191b8832710cc1f24125a142405c0228340801b0a8c15585f505b9000e0068003201a05e41e44091a34a1462006c00306821c941e4800323460d02001c00323e2000c00690590122064c4358cfa81230034048868d062e069c338819323c245cc09280bb01920eac2a681a38b964b22092c00d034e0c5c048868d000619c40c9917323c204248d285cb259204920c9c1930019049629f85c71125003600191f10019041671185ca801b00347118091020a00346a291bb0b9504265a581f703fe2b3a082c00d2376000c3388e0f1a29028e08483ed177631c46378685243d00361e180030122041400682fd0602049419e81290e5a028c6a2853f0ce2346c44991610ab2461a092c0030652003408282fd1cee2bac069865d0cc6084404881430146351429f94c714f1028e00680030c6a01362a991f6801b0ca408280030122013419e8129001a1cb436487d10a9900360018091075a0cac112902705d209246a29031280e14fc55280a31e4e068c006843b0a224bd4acd91550f61028e7a78cf11ece52cc76187051f51013608284990652028c364833917a20c6c101804d08de198418c812507fe39dc79381e705a2024468a920f0a3e46742f783c503520b6c1bd87550eb21e543de85b913ae3d9409c4499820a0ce419480a30d922f4490d812488072f4c6068c9f252a2c5209ccb1f02722f821bdc67b08490b6e83982db06f612bc366437b98ae31ea16dcc6d07d23142092c5cb1141028e18e865d0122092434b80a2820b0ca400180910ce20d0419d8b4b024e198c32e8105024a1014575421587d60fb457f41cd98f20fa462a412594f21a5c31a9232820b000c19d865d0682049c194809101461a5c2e5800301220ca45a582e905f604142028a770429042665083ed18e50416001833b0cba0244194902516960d0409380a305f60ba4907851f063652e4330866302420b4433883c5035206cc8a280d72466147424c84a10ab617bc1f283e7020a41840848125181a32741d48402824b19a40928b19169e0e446074125994a423c5ff410997762f4c8478bd6820b17f40828109024a04e482a83910b024b8c60c413998f63054658412597c22fac8478bc282132ca4586908f2035041665088d718222c6c6be8ca88147197433194070a7e29e4615837b0b8e0b6a029d1451b09000e1e1809100061a3418b919b08b22aa41ab40038786000c029809105fa0bdc1e281b7203a46c47aa40538006024475b8053014636a40fc81250b9e04141e48d5d036e347c1f9828b1e7e24b474841058122000c75b8053014607e42e781ff1b520a7c1e291f70ce240142c98b8c81470f0c19480a3020a0cf432e866300a6000c04883c5036e347c3188d84820b0244001833d1bc60ba4029831d109a197433183c5036e035c68f84051b09028e0518cff000602441e280fd036e2df48d68f548147014c194824905d2000c6f1822500a243048188091075a0f148a281b701ae15ac096802d020a043c1fc93111cba3c9c05186790a35028e27487bf1a461ecc09c908519d9014e1e18003067619741e2866301220d048a29025235a07346d482f5014619c40848d030cc23adc2e78d411f2e014c14580331bee3af47488d751f1e3cfc1a280db220507361e18341067619c4084865d0cc633fc330800301220f148a28d85039a3e5a084c3c305d2000c0488eb71a85000e0018db7012204243448697241e000c3e3855122de172c6ef850111e60f1468688370785042608480911a7b1a3469e4d4d89de24962d5865f011214fc760419381221a340c9410987863534084800305fa0bdc194921b124a0d0419e90c106f6355423749259a9a0bdc17e800302124f0c49280511a9e355673b919e9a9f486c396846e924b24940844d4d878604240018c2b1a9e35341a0833d21820c741bd846f07b621342a64d4d80060424615921b124a43040288d4c9a9f005404080871a9b4534237492581220cec331865d043515362e78d1a82130f0c048892502124a2c17b854d06724072492c925067934fe33a94fc8d9333fc40b454d8122249419d41098212171c19d833d00a204b429f9407005a3f246c583f925990426492809080070244001919b062e1a3422c8e9b06ad000e08480911a7e1a2434b85cb1a7e000c2a683412302006c364902a800734fc08480031a9924b61a4892c9a9b02443e8c6890d0d000e0018d3f0a9b024434487d0800734fc04886890d2e04242e583412302006c00a833b0cc2198c6c49025241e0f0c17482fb05de09c434486c901ae000c22385710a3a52cc2a640038006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15cc12a400d8006003405d80c503820072006c003008a19c404e801729b607e446e8fe30cc6197418e918115d211fc699804b001a001c01986e72a12529c28940338f623e2c6b484150d623e548398ff70bf615540c8400d88fe4604025867129660854844919701a2167c00684a305a2001c83b870500fe00cc90b89f28067485c78d4017813a005c19e865d0d32005c19e834103fa21d4019871707e500ce001801706820cf40fe8875061e07d404e80450ce200cc0fd800700ca1b9c7c590730d61019636984828067000c019800700ca1b9c7c58fa90d6209041f683f512f1019632e887e80670c74001814301a215aa00bcd330006027402291a7002e3adc34e954308fe21dc4268241049200cc0328595038e553a032c4a30d3219cc75b8631000e4e3c2a78064815341cc81040658b36156c35587ef0fe622ec35b848d1fbe181c4aa40339a66102c8d3814e802f000c699809d008a19c413c80171b2e165410a91ad038e03fc35180651fee224c31984c708ba152200bc2791a66027402280170a9e00ca032d19f0a3500ce6da86711a2e457ca508892802f09e40018d33013a011443b80170aaa161c160811a802f000c04e8877000e09e469983a7008a15d433880a9097a0b8c00b8033009607f40328663061e0bc437381910be6120a178c2251db23a146b4837f1bda23cc0af42e3897a460409680a103ce043c1718ded1eaa1b9a0c8d0030a2a11d2054c003013a21dc13c8d33074e04841e680450ce202a400b81fd00ca064424984c71a2e0bc20c8d5090dce0642054c2792a6a2b8c00180a885831b9c160902b0a3509e60018d33013a053c13c8d97205509e604e814f1a660114a53859e813b027446e81f92302006c57494db0cc63f8c001804504f23adc2058da90b9e162c2c8953515c6151a13cc003008a36a428f811ba0ee046c53489e6823741dc53485b313910276022809d02360cf42c685930cc60c747508546842b067c68f411b813a08546518003008a365c75b840d0b2e173a029d02b00a5027600183cd008a19c413c8341067a079c0fa81fd0cba0c740188433270a001c1ff809d0aaa046c1f3915b204211ac6e1891e813b3adc330866307fe15548ad82cb01390ffe33183ff08d910ce13c833d063a0d040fa81fd0062011429d84330a3915ae2b585c717ed147619e865d0cc615948d783db0a3910cea598f5484f3328c338804508661554001809d0b161a8c22e87172106553c13c46fd8006001a219c215008a3adc0018433270a171432e833b03fa04b4016840b0db3001c1544433808a19c4219846d8bfa4daa219c3a7008a000c2a7809d0b1654d4aa780cb15c6006c2a382798cc6019210acca30006048428f821504f2084c4f889c9211e279a13cc0450aaa000c33885f325be173c90d846c842b147c0018121079a064653489c91e6e26ea054d1810152079c2e38165800e3b746f78ebb02ca0b8a05acf9f1ad210647ca40b19ad63e6420d8fa8813b173c91e859c808b000c0e28045119a007600e80810106001c6e187fa808b011446e81f92302536c18c8fe3016202742618003038a1efc13c82d1000e41dc33d8ed719c6485c3ad40459bbe02c402280b5067a0c3c00181912a86120a0c8c65d0006064205ac00304260854aa18007016908560018213038a19c400380b50c2611fc0fe812d208e51ac344848b1db23eac36e86030eb502d6a0389591336261c4f88ce50db101160228341067a07f418e81f50866044400183f301521bf2022c53f016a01143969180816b02c405a81fd0ce214fc09685370d12411c7cb40b58006044429f8877074e09dc29b868906762ba48c086630036012c10a87c70fa202d4178900e8f8f000c3e342158222130c003867b1e0e37ac7ac8f891d1e0a1410a48f381a2153243bc3a700061164844833910d7034405f854c906f03ec09244838426001c4ac899b13ce27c43348eac835716943de41918d32001c10989f112b2249c4f989df135a180c0d5819085e3093c0c9c0c1044503b62618c2b0326205a058c00301da536c0fc88dd0bea198c32e866106321b347f1918115d2006c02582ab05e202c424188370b9e13f426148378816529ca844483aa2a422489184828f63317c6b440b1800614dc3d880b10f8e403c3e8d19f0a391f1e237921b0b9d02c626185cf233a02c23dfc4c3000e19ec7d147b18a6e000c28290892756173a366c671024a437407c80c10019044629b853f0d124e12076c11103fa03b424c833d025a044c08795168d371a242414499863221d412f849881db1b3407681b18b8a4c02076c6cd022207f40fa84c303621ec43df88750062102c19e810f070e07f40fa80ed03ea053c092824b0182030c738869b04e2186c43b47bf805a04b45a0833c8f631b3490781b182221b340fe81f50ce214dc34487b110ea00c419e810f28d6168c1c3800303ce0f3426181c50f7a216c4eb8b9b03623b5a3dec66921851ece815919d243603540f147b1800607f4016812d240a02a40fa80ed0df91cb612593008dfb130c003867b1f1237ac8398e8e8d9b04440fe81f500061b3437e887500620cf408794070a7e02a40e28387000e1c166f6954a8dfb00b42d5812d240a111433c46d3805a16ac096833d240a197433c83db17211b36a03853f0986171c33d8fce8d93) (ReplayFast.packedGroup 6 0x23c14281f286ff321c5878c06803b0034226804d005e01ac97a82e504be000c160801d04c32b9409c84030f921ad435b87ef095e188c0f8c603186a32ac5ef40a3980231e491a8b06803b0074006817d00d6013497a802f05ca171c226825f0892000c1e580a31f223d5c7c3861d015e174c15d8487085e1d7c3b086c10e2607c464585b283e319c411284050d1246940f8824904960ce47b48d611c7e03948bc41f1844a3c0c0e8924504c23da40f8824d102e35847c480e700d1028e00e83dd001a05f405180eda4765112051c44d003a01ac026800d080a4bd401782e500060fb41f780af01da079c0518e1306fd03b61ee83df02fa058400180ed1ffa437423740ed805a00bc112886b086635b40a180ed265a3a2c76f83ff07a102be6409318803b000c006802f009a01ac97a82e5089a097c016847f0a260cec0f382490482127c28580af0272100c257801d0ad727d44f1450b9f223e147ab8f871ed23cac2e985bb164630ea24fc1470a6e122c2b540afa8f6168c2da80a38f2a1ed43c990cb07da028c057837f198a161a23fc43900991136001800d00d6013497a8b9b005e0b9417183ed05b50b960fc82e485b72e6c3348c330a163d143cc81cd0cd21f2413f8bf8839b30143e4404d809a0f4c226800d02fa0f74017806b05b61bf424f82771f1e3eb437981cd07da4c6216dc04d07be1134006817d005e01ac2f382db0bea09c4a5c8fdd01821182226c00d009a0f740be85c7089a07e423f923d28891136006806b009a05f42f2844c8c3b28b45fc860115ed17961ef801b005a00a401785e70b8e1a842fa8377241e48f40654587977e0dfc8538c2687c303045fb404d87e60f8428994db0099144e33190aa889b19c4226449fa9b607e432e86cd04f111362fe92c287c30f84001804d29b607e432e86cd09860f542e7404d889a17f4026800c889b16ac22284d707e60f92225c3410d36122a037c67511da418c3e78ae515c24eb42c3406b80060034035817d00de15646f3902707a617946d7861280df01ac8ce800d00d605f424f802f07be20fc037844b089a4e142e2865d067a4a8c30e87d91f4d113601795471c6e000c1098b9f005e551c1e9801b093e042c7c38f57254618748b080a5058e3e246f48f69089a0a04580444b9fc619e2037c06b005e20fc006806f0c260f7c00d817d093e000c33885dd0c36401c24b840d01a21a842fa8689014a04940e491a50c62093a037c5c7005e20fc00d806f03f2364a037c5c700d600bc41f801b093e130c29f94070a26010c037844a82fb021c1ed902680d700340358daf02f9019660b8be31642019463e44db8f920d3c70a879909b517962f98559299e46d42f1d02708db16ac16ec25f05b905f6006806b0ab219c48a0861280d701ac0d883f300d6177409284c302fa0034236814e8bbb0304061861a88db184c338853702f20cec19e81f503fa049c180890508da409a180c6130112178c2ee80c7060105e6331866107ca2414813406b80d607e431f806b29b6197433181f90a7e1b341f990b880d7003429f806b02f21792320c5ab0cf117961f98893106e11e20bcc6710c5a501c1f9814f0c6604941a0833b018202fc06181270cc61974a9e814302f101ae03585e48c630ce40c245e58a7e130c1f984788ad70fd400e406b801a14fc0be84c31a42092c0928341067602ec060806b248e049c33186610636409c138885907c913162a98de686fb0df41668fa686fb186c7d78bf6854b2e6c5cf82e307da34fa0bec17d001a021c813802f06fa38dc0fc849b0c26401c2fa82a482fb0034043902707aa006c017849b0bca15ac0be8537098918ae5708bf90bb6161a160c6690581161e56f8aee8ad719c4799800d010e409c2c3833b07aa18c429f856b0c6618ac9614633829e092c23c463187aa11b22c3c00d010e409c00d865d0b0e2e440be802f0bca0f5424d84c5891605e60bc84c3098a18b407d88928bcb179413b41798006053c23c90dd02f20934122824b1d9e0fd46ec8ad08b0f00340439027022215ae2228612856f0adc1d48b9717e105967d181651f3114765f98be4890714c43e4879909060d8c612922b184d144e5c6953704a912361cc8a1888f32a7c23c8fb9082e3eca241cbb3177a1f2c5df4479883a104c7e2446d8d122dd212dc25b0d85112e1f98a9f1f9e3eec7a7921b0896342c2c741ad85ae06b222ecd6b1f4610647cc44339ada3e4420f8fa487ff3b7c1de8f72878f171c5aa410b813a042c63e437f9ce6321218ecc17196a30e4a0f8cae861f19a43f1944320421e441f68c4885e32e7c29882e3a8e60e8c1d28b94858319ac66f90a318f109e612b909904a5085622284d707c906467c581911eb5071e915925d1971064623c809d0216428a08dc5f3232a0f1c2f3410b87d20fb462c409d87d60fb46264065911632ca025cc0b19362c4a022c39f072e2982019c5a513d90036001800d024a43740bc80bf00d600cc692824b00961a740324033801a04940358d2503f2003409280bf000601ac0258ae31a4a08fc12581e701f6030c86e80f902f201143388033013a3adc34b840d0cba0cf469991a70236001c00e8cc7021605962088f8e8237190477c409d809601965718d2503ce0592025c3191b9500ce3748142803b26144c0949112fd00366ef800c802f)) (q (ReplayFast.packedGroup 6 0x132ca11417984124a5a0bac541070d049613e80d6820735ac7c7841f1f4503c606a822281db39fc68884151d0101960e6806481d712ec0e594030fb5036693195450c75029690d87b3005e1902051c34f06fd027652981c10b4102562d6801680fb025403e85ee807345cc01c83f2812b3e146b0841b1f1501f621084131ac501be76983bd1ed501ae03583a9074a2fb2035cb9307462e82034cc1704ba2c8201cc3f90cb20b7200ed35308e9005e0448301010a03c2006c671001a00742ab8039243a01a487f901f0aae19c490e8319204a0fdc17580c1153a086c001821307e6049400b85c522be09044c385a10b3a14ec27f825a80d30074338803903f6007400685570ce200e490e806f03f201aca5a81fd000601f42e29543270a029432d865d0cb20fcc19e800700d2210c81383e5012a163484d409587e6155c0c085430b3a22ac154407d84262e7c03e408f990e2b8493a8c8280d70074338803903f6000c00e8eb700de00342ab8671007248741098b9f03f252d40fe81f502c20fcc0858f5700d60cf494085090e8628745958f55235e1594844850302ea10fc7c68e7f1f0a3b446bf819900b212248488f6880df000c006801d0aae19c401c921d04260cec331865d25de07ec9c281e1173e01bc03ec3f30a761b9c0c8406f801a007419d806b8cba198c04e403980720c649ce800c80a7233404a90268073003400e8039204e005406480bb00a6000c109902b024a213ca3683f9000e01ac08a873280d7031c05d80270a9a079c037403980a60074006867100d63adc26b936b00d200e446e833d0bfa197421c8699288a144c2c690648073003400e806b1d6e135c034867126d600b413e814b003600bc029800302c2001c01c81930d3a1a5c0fc94b50cb217f40518439288a163422e823f048e06c2020c9e30c06279201cc00300a601ac00e8eb7001a135c034827d005e00e4a6d81f905ca19741f986cd008101a60be80ec808300a4289843f1b36093c3bc845f0b9d00e6001805300d6007475b867126d60034003802d09ae09f40a583cb003600bc30982130aea0584195822504ee17f42248439086a482c206817702ea01f401c824d048a3fe4125812501b201a402080eb035e023c76240eb8df21bdc397875d28ca1d8c1b9408f8a323b2c76492531da901a67458fa51ebe3b7c02c84811e52062c8ab40419d0639ec73180410ba6291457c40399d6e10342fe80290c2615d40b0822500720cec1248241059e217408180d68073112430986610672028c01c8f071e0a1064696403983e200e46a48d651a4e359c67a82bb0ba603ac36540398072038c06d8dce807300e403486bd0d7e1d2436387d3011e369c68e40a388ca0b2a035c0530c26000c1098b9f078d014e001800d02f20cec0f3800700a601bc8134053801a05e400e8053067651b42f983f31d6e07d4a6d85ab06ee0852029c00300a6171c0514053801a05e419e8127067607f40fa801d0aae01ac81390230106020448281810cbe1964029406f90922104a48883a80d705e419d800303ce536c2e3806b03a24bd41f98f8f021601fc0378bef0905074617882a482f307cc0068661120a409c00d831b03a207e40bc40a5861a029402183e083a307cc0068661120a409c00d831b003a0744a93817989320ddc1f9844502f107460e8800c84bf181c4f641f3801a1974331809d003907463308905204e006c18d85c7032709e46c98193024901ae001806a839b0e441cb8bfc836322347ce8edd1f463d747448f71031611ec8484139935a0e344cd40a38dce14ec0038fa8813b155ca6691af0aca409c1ed8fc2803b003400e88cd204e0c64a6d8283012b056c2a984d7088a152a035c5dd024a0df200ec00d00060074262902680cb2bb41c68afc803b025400e8fff000600740d8806b012a02741098b9f01460f9c03f806503a23eb2051c02f04ee000c10981b1173e01940f981cd04bd02767ff80e0812b00740358003001a19c42e280a31fc60384109809d0ab217dc09c83e707aa0f4c03f806522be11cc04a92e703e2074660e825f03a22c9c65c888b17d104e600e809d0bee00342ac802f1fc6000c03580e104ee084c05185c50ce201940f9825f07da457cacd83db1f0a1ccc09c85bb048a3caa12fd3b7190d07ce7c88f5f07da0dfa04ec01d1fc6000c03580e1014617141f9809c83e33e6c7d284191ad90276109807f00ca02747c8813903a33d14305879917f21f2209ccaf711fe32e2070c01b005a00bc97a85f10c8203c4220827129720304a4140a3800617145cf8c3317360bc4171804da5ae419a00ec02f00d6000c006804d25ea084c172825f003a028c1f383d307ae0b6c16083c71f5a187435a87ef01c204e2051c06b009a003400e844d014504e60f881388147000c01792f505ca097c16081d115ca04e420180a30d6a12bc29687b50fde1f7c0f88f5f0c4e0ef457a41d1a5ea3eb405781cd87da3e3a01fc5a50b7a48942da401d809a0034017806b25ea0b9412f8003089a0b04130806b009a4bd4006802f05ca00742e383d707a60f9c2268003007e038630e80af204216cc0f3851f089500fe1f392f5005e0b94001825f1ebe00fc0f385b90f2a1ed43cc824b1ada0f4c7cd82c10832188c0e6403f8892058419582251e1607447eb846b08ca37c47d280e1007e) (ReplayFast.packedGroup 6 0x2862b48009011e0e8c419949104ba32e2047caed01461864a114009982e32bc5908cb305ae0022025c04b1a7a0032034c1132335012e0758003001a478401c805301be074c09081f103fa01a4630804a80d317dc2aa80a080970f3403f87e30ee601a404789ad07461abc40d864d0095045e11e82410ea503ae001800d23c20f3418b803901be184c2b480eb0d1a234410a81f103ce1f8c3ee87911fc2144418e40eb83e2079c01c80df0ad2184c001800d23c20f342e38ce70ad204fc3f1879101462d8438a40df80a613f40e940a3983648ac60b4069980e302c9148c1280a70034034831929b6045c90281270322045c0298069801a0c5c8cd80eb01be00348f0919b296a07d40f3905902420c5c01c80030ce201a2047cc29011d01a6032810b07e601a410d853f280e028c7b1406987e61b9c085853b1ec60dfc03487ab038d037e08b80390ce205f4006831720b2466c34680df0252049c0fa82410652022434b884e82fb045c0e5800d23c241648cd8129024e07d40be8089204e0784222864083c30fcc261853706ee18ca0e5c1170072000c3388557243a00348f0831720b2466c09081e701d601940e540eb8d1603ac34b41ad8956427208bcddf022d04d612f89f2822f00340f0800d049606b400691e10496074cab181210072134400183cd045e17c408b80a51eaa15b409a403f880200fa125c039000600348f083cd0dce14ec1f9810b03a60484699840b1f620d3c6358401190508be01c800d000654340e542158cd60dfc67041e183c2466a0fcc68b062e0d4ca2b81f0839701fc35a87c90fde1e6418e81cb2456565a0f0c68b062e1164a2b835683971f943e487770f3216dc32485a509ca320a034c0691965064e64c8c830a42329a08bc1c5022d062e6e295410001045e4d689591376249c08b89de827f310c61c818b187d010e1cc838d14a100e601c91e1001900e601c800d062e010c9028387021e0642075c24106a5010e09f80430bee3f5c07580430072064c00641ad8ce213520c9c3170ce241641d381ac81e74a3c19140eb827e010c01c86910006078463084bb0aaa072a050c0a101d60bfc0c940a1814203cc0c940438072003418b80030ce207c40f381f5042a4164090804303f2086c56c41f98006003401c81f103ce4164090804303f23f02021c0430c562b9210dc90907c646ba10ac1f103ce00e434880030dce19d447c81b115c9072e348851f171e319c3f39079184222dc2cc83a30c1609742ad945a83631a4c3e787710f2a4f349158c9718b64d7463f4043a0c6191433b87bd13c100e609f804300720fdc46681f103fa07d400683170d2219c46a68691027e010c01c83f703e2003433a853918c21a4c3e781b10006014c0e286c91dde538442d41b1862e0904070411381be090411e8753036207f40fa9059022604b2018c17d006100e602181f103fa04fc00683170ce200e40e59059036213f20e5c4bb2079038646f83868087010c00681cb01be000c0704043801a072c06f80530085038634886e70cea1b2483140df862e1fb2021c13f03e207d40fe82150396174430f8691044a086c373853b01c2095423080430182037a070c691027e00340f881cb03ea07f410a81d30a7617c405286710496096c8f3812702fa213411780e084b70c5c123c45906a108be316814e84370924123822e81bf09c406f41cb83e208fc120800d03fa07d409f85f1062e1a44338821b119a481412d83290112043c1c587390395096e1f9822e843719c40f881fd001a0c5c0fa821b0652090411e813f0be21a440898e690112479c05d8bb0822741643388317065216ac2f8802502263864492421b827e07c40fa81fd042a08fc120868e83a7416400640df9e9e380c7b38f8101be074c14082de842b40dc1fd8d370c81072e11e82410c7900c604482dd006105f60628905028a531209fc1cb001a000c09f817d0d1a4e440068003039605f434683170676079c7e08215145a082457b4215801a0c5c09f833b03ce07e2104d4f1244d07e6a2187bd0b4a27a20d6c7170b5e24220bec17d288e06b209fc1cb0a3e003418b80030ce204fc4669025240a079c0fa81fd035a0ca416485ab1d8202220d6c691116e2e3c63388c9035a1f9a09fc1cb001a0c5c001867102fa1a340f881e703ea07f419485a30b5604fc813884110760d4c3de820b244e28b209fc671000600340e5817d062e07c40fa81fd065216ac2d1865f00060f340f3800d039605f4346851f03f21ef42ad883b027e145a0fcc66703f21ad44d387ef263a26aa0fcc6670d6a1fbc0fc8cf9132907e633386b50fde33e498e89988227044c760417d8d2241e45c78c6711921f9ca0f860702f9064618b902503ea064480f8219205907ce2d293730b6907c68cd800c8397003418b81cb273a0786001800d062e0cec0f381e0802f0c5c19d81f520b204a409381b10be6214400b82dd1ca107860f08ae520c619dc4f041e183c2191433b8af70f79078634990630f9e1e54572922b15ed072e00181e1204a079c0e5867714ba23e20f0c003079a23e20e8c5a50b7d0736250849683971a4c3e7879520c628449158a5c8363000c2ac8de70bc506be18a86810cd21a7c86488650e76156c26693870701064e9518a46808b011457e80450919064606891088317310413f8afc82fb))) (q (q (ReplayFast.packedGroup 6 0x195432985451d7209d40d28611039e12fc7a8435984b6286c51183591449033e21e80ce845f08bc1e543e3a06a2cfa1ecc43d0b9a39aa192c32500120f6400183ee87b31a441928009011e079c1ec8213011a42ec1f18a0507ef0c648ea43ef87de0d8c54d43efa86a2e821f1c691011a28cc1b28fea87b3000c19241138226474a059c0b31c250c961ec832506710f661928960872744a4a884325864a023c0f38393073a42ea1c9c675011e079c1f5958129f90c96487835f122107967148395144d046619281e4811f0f640478cdd011e04641c983e32336293a1f1c11923360f8a1f2c3bb0b050f8e04783930aee29521c9c3d907250f864ce836d126509f61f6827c8727023c348839324b50f6e5bb8b6c87270e4c1ecd19b02310e4e047860905010dce2ff85e68233023c08c8116832f065c1af8ba4832f2d641b18b348233023c053c691014700245d6408f823a023c051919b1cdd023e08e81970146466c04780a706d62582053ca7b073a27f2047c1190146466c0cb811d014e023c1b581f507b20dcc918957704b225b41ed818686e7028c05381970232023c8cd836b03ea0f643a084ad07c20e4c1b98b4c87c3065c051919b011e0dac053811903ea0f643a084ad14520dce33a93e70c0e0dca1efca2307262d1a1ecc36b23361c8c5c092312aee09644b694550c061ea407987b504661892047c0a32336065c08e80a707b219941ef839d011d0f7e8cd8a7c87b7515499c8dbc8233028c8cd8197014e388c12d92b102320f121ecca81073a28021b9c3d10f6d065e08e80a706e6028c8cd8e2304f60eb4843819687a71fbc3da846727cd0f462d287910f2e4ccc91541978cce1ad43da87ef032e0dac4b34197956220043fe81971279028e08e80a306290f2e597839314350f1e16e82f0870307bc3de437f8012259a0cbc60727ce454498e9053032d0d5e0f7950e823b029c08e835726ca4d2c47c4357823a029c3488357073a44cc48b936f12310d5e34880a7280e23e208ec00912d200240538357281e00248dd811c86af00241ab42e5a81a23e211ec6670d261f3c11e93ad05c90aee33a8ba882f307bc0458dd6814f0aec8cd80a71cde199c1bf836b1266242c1ce87e50fc61ddc3c8926107e2048c0bc437f8576466c0538e6f24c215dc4b040a7a376029a1bed31d09d623621bbc5a527b1047608e81fc814f0aec8cd812f06ee3aa474780011bc6029a1bbc2bb233607d41b9c2bb23360d5c83988f927b64c121abd58111f1092e8d7921b04950aee15d832380060c5215dc009057646ec0fa42bb80120d5c1af897705760c8a1abd1bb00125604190411da6de047219cc35f12ed0ca63488bdb06be20ba191c83912f10c860fa88f8863b03ec263431ba5160c52165c8ed05961f3a18acff1208a2fea165c2cb11f1011ea5780468123169404841e58b5a0792186c009217d0c0600486b285ff19fc36242c196a2285a065c2c101950bc6487839312b90b9651094d516890b7e1f886f4841f2274107808104d5049645985570ace049216ec39d071e244a135c26b019e0e248eb849b1a010b3e3e582ce85b7181c44342cf8a6622b425483eb26f61574229874b08490b2e47281fc8583020c0438548857714c41f4827c854b0da44b34285910e50fc2ff94f485032b744d3427d8cce1ad43e793c50d2509de26787a684971a342a7824b0a02225a138c69118450986934896c81c30c7c918903f01c1097e0cf835084b714a47ed839d11050956190821c8497153c45f4241a4c214bcabe940e830f061c4a0421595960852023c047158908f651194d5168d08be1ce838f1461087e1ce839b141108565b98b8106b22cfa0fec1fd073a0e6c50741fd95860e7c511411d823a28820fcd417270107d60fa839d073624320fac945073e243a0f0c7cd1fc21f5435b839f073a21ec43c81e083e34e6c4b641e1996e25b208ec39f073a2b02008c43d04ea154400884970942034c08e41d3856e100461941cb887a09d424b85dd092a1f6a051c0030145071e515836d06ca2e8a0c8c93b06da26920bec081017650f203fc07f151504fea3c8117a8ea52ea03fca8f18862a3c03f41138012562a079cd9d1c2503ae4bf83651275037e413816f135d028e051836d2865028e0048f4c814314b42d940918d0a0834a748eaa811f280c50089ff0cca27f203fc2d515f901a60f587bc80bf169c2d48ab280a7002410f90d32ac1012e1f8932480874de449c403980be227a006c04314c20e4c5fe4009801a07e400440318aaa450200bca4d0c090026004800d23c2014c01c8671006211c400b40319bbe002200bcb8313cd002602980030ce2012c2ac8031001a0c5c82c919b0d1a04a409381f5001217dc00b8de71ca20b2429f84ef07b24a3c8d280f301224cbc23a84b90282522a00bc05323360c5c08b83528013000c01c8017001a466c0f391e100fe019409f87e308761e442888008802f012c00691e10062014c03480168063014c02585590072000c00691e120b2466c094812703ce07d4018808f0bee02846f390270ab2136421c8eb9288a51c40bb93f9252102862fb908a811f15a40478c43183e2cb465a8cbd16c20e8c6d6408f811e2bf461c8c3f17fa3104915825d24325152047c5690012023c05080a319722d841d19174814748ac3c98fe1283d) (ReplayFast.packedGroup 6 0xc0c3d549009a0c840c393a511da1f3c02681cb11ca2b0a0e5c8ed0f9e23e41c888e5168d061e02693a5030e39e447c41b183de05363349370804305340048021062e013480e4021829a0c5c0048671009a0cec82c81e71cee0144010912703b206c4484804d0d222e3c47687cf0f2a252c4988eab134d06c61b689350fda24dc29281f31279066e8938352829b0134334819b12963bd40a6895f073607bc3f187bd2042412c32584dd066d0536026814c8337013455f8ef50a6209f20c3c39b06ad053647c91e316ad027621887b6811313cc4b6404d809a0224063919b0012031418b802522f640b2044c089009a36a40268003009a466c0fb81e720b2014418b80090ce20f8433a809d09de168c2da87990faa23b4578836d0aee24d204ec6910dce2ab2044c04d000602242fd85f502990226026919b20b201440048671011202140128081010e0854579809d2576461c239409d811201348cd80090cea079c1f08835155902260268089013a3f5c0a6409d8112013433a919b03ee079c82c809d1a66066c0e2869118c214e49e686dd1ddd053602686752336079c00483e12a920782044c04d233607dc82c8051029a049c5678fd7009a0c5c338919b20b20144044942f03ce00240d8414d809a19d48cd905900a2048418b8dc123ea077c3488c610396418a026c04d042647c410f9261009a388c0c381f104c214c40a641f1843e013433a820b05ea4984097809d042655dc0f885550dde335466081e729fd07c6930853103e106fe1e281bf00e9084e0268e2304160b441778187042619dc12086930faa1adca10421fa376013210ac08501020a9a109c93d06d625aa105c3c3009b0a0477a853100990816134941283e319d411e82dd11f107869e6852b1389077e18b833b03ee4164699819a83631a4463088ed0f9a3f843e787950cea0f8429581b124560fdc6328c6f184e10b4601409d8d2202742e641cf804e005410241cba45a474452b409d839633cc71182f30bf2002434882810b4a19dc0e7855509760ffc2ff81df012e0aac0ca809d21ba147c1278693041650620efc009050219dc2d281e71dea14c41f68fef0d25073e004869124b615dc77a41cba376002413881cb1dea23a447a4151857a05420e6c7a10fde0df20e5c2a5134506be02483f8832f0fe48d391e882df027c2ac922f035e0602066c43d0be603320acc1cd0bcd029e00180a68197154c0ac80ca819f027c2f9933d0ab2065c92840a7802247c418a928b019e0eb40538ff52abe00440b088ed0f9e1f543eb87950eca1d5c35b878f02de0b3c4b0416f86be0ce4409880f02dd033e00891f1062a4a2c00883c5062a156499b8ff50396029c47687d50d6e033c1e141b38be6035421b81c703c5033e2f981b305a2367c3129041019d072e7fa80a7029a07c20e3c5f3086e1254acd41b78a1245bc6cf41af821e52aa0cbc1b9036617ec04f82ef267a225413380d7086e46d40058ce925ea4b3a0abc26b11c1045e2fb9040819f10dc1b940ab84de055a053c6911789004600880a7022d02366f18435036d00460088322809f08b4913401180220de434880092516013c067808d06be5044004896d044a0eb433a88ed279a1f3c3ea87cd0f521adc7f091cd032e41f43d19455196e02ac3884197801225b433a93bd16e50236004808d20861cfc0cb81cf073a27ec51d41978cea087c1ec8ad325f62b5a046c0090cea0c9433488ed011a418c3ea85fb07c60a544b6839d1481033e027928b001246ec067835f12da065c3a889f90c061ea447d8db10651065e0a68a1711f105369d987a2819f0c948dd804f2516033c28f947d09a246bc2b28f55087252cc28a40cf801208941d688f907c623b410f81e11435013e192801125160024027814d06be503c06782ca829b0c9400880cf001219a404681df20861cfc268821f23de1ad42ad87ef263a40ca046c0090cea23b483187cf043e286cac38aba809f15442f9936b07de194c0e540118022084c33a83250d22013c004808d038e28148318525151a48342688b99218e47ba027c011042619d4192869111de4cfc97d8287241a0aec0cb401186460c94027814d035e0d7c00880090d225044004867505e2418a008c00900220bc47fa89631ba225b20e7c3250bf619d433488f90f92410c14a83cc835f0c940d78009045e0b920d7c009045e073a0a6c009009e06bc18d814d06be25b4334821506b2180c83e946115790536192843d009e0d7c12d85510cd223e434f86b50e7639f40a683d316fd05361ed8b49029a43e21ecc67520fa0f365eb92fb17810c6e004825b05c906be004832506360d7c1e6851f035e2f6a1e6c25b11f10c6e004825b064a073e47c851f28fa06be38b85510e69013e192831b009e06bc3858b30835f0c6c3488213064a002402781cf050e4cfc4779374809f0c6c1928551079a013c00483d906ca0d8c54b9489035e2a821ecc31b009e0024348832504260f641e6866911f21f243cc840306da2052027c31b079a084c19287170d22013c14386750d224bec99f404f887a17dc25d804f0e0d0c6e1928db7063510167cc85bb1e69100e5d58ad11d562a1a1ffc4bb269e395a0e7ce21039d09be1378c7487f710ac9bb43ef8bf6155435183cb8cae4752008c5550bf61a8c3298010839f17ec2a8843d006e)) (q (ReplayFast.packedGroup 6 0x4e640188083256202ec06280250cd204ac0e1885f008e0b4442286032511011e69a80228063008c00493990192031c04380850c3617ac3509337018a02ec94d402380420024018804725164e64993936d01520b74abb89f1063e026407280230c164ebc3f787a9282a09640ad838a8047156c011404780620024010804701124db405482dd063e55dc4f880a905ba27cc0728601011e0cbc0708b6481530e341c78b648113011c018868b01123adc73380a0811300c4023800901123c52047c60b247203ca044c031008e023c05080a9011103861d783b901c10226004808912be0ebc1dc896b01c341bc93340a980620c7c3458395065e08244d3408f811e55dc023803101430024984409ba456181ca4892270f261e5415e8fe10f6a4c7431186250abe4562047c04700620024133808e808f00c40048021008e026c8dd80a08137008401880470136002475b811723e246ec12d409b8012026c05082ef2aee42f414040a1a5b247c49e38a2e8137002482b91f10276096c37885930571011e8dd80310142026c01880a10d1600249c88b630582011c303931f154d0286004802125b209f405093a5145d0286010839b274a286204dc031001204ec12d83cf0986002412d905725920eb401081370786090c124824d154e0fcc1a883ed0a0a07843618733065e0dc2018c1a10142026c8f880a1237602a40108669006209d4067d3910d1a0382018c0a9004200243d78009025e02a404d80210b8e335401881868153026c05091f1014246ec04d80a1075a00240108669015220c41a694e10c0e19f43f187a124fa1e440db40a9a0ae147c75b8009015216cc33487e30f2e069c0d8827e8153415c28f85b31d6e19bc0048669019e0b4401880a90fc61ad43cb87b504fe07bc5b9942116e1033e09d8009025e3adc33485ed01be02a43f1879704fe033c38c819684ff2c3458483771605037e3378030819f0fcc0f381ef16ce36e204dc0a12516026c8dd80a08137033c04d80210cd20a0c06f82758fba1e7c4f8899b13e636ac4ac41b7a45606dc0e840dfa0ae147c04d80090cd2037c3f187910b66069c1999443245631fa0d3c96d16e62dc413f8ac281bf002406f40cf819e068694580a0819f026c0508021019e002482b91bb034220c4acf834d04fe43920d0c51f01bf037c2d986690d6a1ed40d0896d16da2dcc6628b70834319a435a87b5029a16c40f7827516162c246628b0481bf19a41a788ff264a31fa04dc09b014206842a981a680b7147c26183f3075a0f0c121824d06a21414a7087890f6a16cc361805b137e037c4e341b786660dc20d9ca6d1429068601081a100121ebca0389c907da0d3a067c0090f5e04bca03853f019d068605092c9013606cc1e1814104860d420b9c141034205cc900409b80421ffc27480a1036e002404d426f887a15448f785490cb6198c40441b78ffe318429c8009025e00843d78cd3006e13a209bca77259204dc0cb41b387860f148178d9e832f51a4a00411b8cde4b0c8dd83c3036e17f208bd1bb01c1033e2e38e588137033c9d2846d01360fe494581b2813711b42f9843d0032026c08d888f2522197c08b8197202247ba120c5a50625069e28481a71b3e0f0a117c1ef007d07ce3da87ef03e5069611781a5048209bc2aa907311fd0696334822f04821ad43ee826f0f6a1fbc3cf85a711fe180ca11862303e617541f381a512aa128c215913c84df274413089e88483274c4e389ef05e227aa117c669133e26a44d0895f0b4e19fc12040a1856a4e641838eb7014209bc4df822f138d02864ec80a113850c1e15a868b060e1a6428f85b2860f0ad49cc89c3137a271c130899e85eb149c82f42f18d06241c91293a2856b008400482b513910b963f8879727450b763dc8bfc859f0fac36a87ca85970fac47f40b383de02ca15dc7930f2a3f843da81f2856b19a415a8b8b07da4c9215ac3ed054b19a481087e306661e443b982b4852b12aca27428794920f7a140ca4b16a60e74528405787da015a13ec27d159a0e445a9427d87360e3c576422f895e08ba13ac381161909c60f7950484df0fb4629426b81ce183446a426787da2d5a130c3770f4a1e5c3f987b703e506ce44781b3137240f2120c4cf1fe6206a11ec67d0c0e1f24328927c845f19a410fc60725190866296867d0802157482741f38c0e07ca10ad0c51e89063e334834f0666136a072cc3f072a2e2a02bc4af209a23a498f852d0eaa1e243da951d0852160c314805701ca0eec0c793d6842712a48f5420b8a5a133c2ae905a83e735cc8a841f1895e157481d41e19e1a3c3c20c8730834b0fac4634013a3de09d400795171ce206940094187830e317433487c90f32061c91581e107d62c020c3c669030e4c9459341e183de16c44788b68839717cc8f7843d02b1061e33493dd264a2e2a047cb5b15f62d7c026c4af016d0086348804d0042009c0428015004a020405d80c70396080c403919b280a21a409881871166023c4148e21000238ac1838e1e83970084004880d009a0084004880701064ac443e81f111f10086010800303c2072cabf41f18cd21f243cc81ef27ba053491584dd1385072e0f080210396147c9ef854f23e21a342b28f5509a221fc2cd8eaf0e1e46dc8958219116907860e58021009a23e48f881f483b307bca2841cb8042) (q (ReplayFast.packedGroup 6 0x540118021233641640f3805102424bfc91880650101021e3098086809f013c61f40b3a0b20052043c5691f0502160018014810319a43de87e30c9216943b98c8303261382025c5f5088a056406540338cd21f72018c55302b60e2c1fd90f8802b0054002802112e100560118005280a00547118023000a00844a181ed12b20e6c014c0330f7900961cd81b0802b0014010801513e60014010804f13d9005600280230042250a002c005018a0094345802300520c5c00a8eb71d4d00560128015004e466c1019059025a000c0628081010a379c9f28aa9294900a60028023018e031401280291d6e051407940298096008c00281cf0176005484b80c5010200940418131005207240be813d02ce08dc6774029800a00540258023039e02ec84b80c9018e021c0148085004e4b2409d83f9006236cc43e821d2056011c31a862f0c7217ac0708087002a00a41fc808108de0c3a025c0050046200a002c68b0046012c75b80e50096153c0189591000a012c34586990166065c1f680310a3e3adc2ba866f034220b43c9879b0f3a1ddc3a3871b019a04f440887090ef60fb4073896512d6257c4ae84cf1e4a0b4c1d1889109c6158c1df941b11b5039e1b389a7134226242d2867d04ed03361f6882d0f361ddc0f594eb031d02ce345804b0d2e00c4002854f0d323adc337813b21fe02cc0db80230a9e43fc28f81fb006a41cc2dc879b20521ddc4b289b12002246a059c54f004608040c381a7129a258c4e1898d123226f40598117007e27142ff85f1019a1f041f989af20e605e2002c0230d16012c75b86990a3e0d0c49a893d07da16947a287930f361dec3c28759126e133c20086831fb23c9421384f50b8215ec0738199000906de8f386352179033638b826f0b1603320d3d0bd0c6a1a8a072c31701ca416400f81f72335065e4b18367133d063e8148964830f07b4ac1414187e20a92050d33123bd001615f8004811307b4814404b8112012c3ff80310bf2542c0ef404f8cfa181c1e887b70c4a08cc0274057872a08f2025c0a100ae1a2c0448699004605040c385f9031e25ac4b1851f12be17e433786690d4615444b084a9275a012c3c483e4831f1a2c34c851f06ce267c4d383ed118a1e6c3bb84e72a164b4a0c3c02312561a2c34c851f004624d41f685b306620cbc3d585b8814302247118057811209ec01180a102821e3402b81870f860d9c0cb418783c20d9c0e1899e80af1e340a08931030e063c02b8a7c831f0e542d989348143022482b851f027602844b381a7137e0fb40c740a18046415c28f813b036e02844b790570a3e07860e1896283b338543248da0814307b405089c713320fb41c79020814302841c7898d03870fb447484af0eaa556c21441b7927209ec0db8a7d1506015e43380570b6506de49a892f071e16ca0d9c7b523f6160a0d3c38f1321028633480a103520f241688f60834b19a426d4173a3be08ac3ba4137857648aa072c31701ca04dc19f821106a645ec1aa80d10289039618b80a4811302240118317203a0c5c34580a5a3364164094819a81130294044868b00461a6428f8173034206943348367072e03944b141a58342257c4cf839b0b6506864a583671289065e296899e82e705045358173030f14b449a41738cd2039449a41419272268c1b38966827b24541b3890e814b079c8cd80a4826f0e9c00fc35506a6574400f401d803a130a095d3d107e5045e33e867f18c903961f684da814319a4991408980064b2433780e5006202241e4808f8c6a4b0a044d2c90062039404780230402415c28f92f70ffe045c09593d10112028417680f281430fcc83980a08113147c0958023040214141e18639011104ae0f5822903da2b244b68ac30a1e23943d041178046115c532811727a20c3a08bc11727a20a2c47f411792da07bc53840f38d1619bc09e835081cb0f0c011809907890296011803481331a2c686902f253a0d5412a8350811f4b2409d80310be2029404c83cf078618e495a808e81c308a4361408f804608040474099806217c4964813b0ffe0264176862f1f42078c0548443104902a60a08350813302641e440a19df608e469740998ffe00c42f8813b014a0f0c0b9910e80b7097c0cb4047808e016a047c03501130fcc83981e080b71db46848d28808f08cc11482371a7500d60ec892903da2512018d2c90b96008e0108023109e008c0148025002a009c00493990d1600c473080350d324a9c28f8047014222cc4738829211e0a1a01ac02300620024730887d23763b6c47740318046005401a9399006200240138029004a4a9c3458699008e147c75b81a4808f005401483f9004a04c405d80c7202e021401388510db6011c4149527100e2034839820703de078201ac0312732008c0128009002a031405d81c91b7e04ac0648087010200a426483f9105211bc227882280634e6433780230192031c06280bb0052009400a8083001208941a192b120ae40ac80b851f006222cc75b812b19ae0fe44148047006a0eac0d94035818e032430b80810002005401483f9004e020c103803500b6022484780ae8113341c06d8e1d1c1a440c683405b9202226c465824112d9011e05d8015202e031c012808510a21b6c0d94031a376008c9cc90572592031401881610786090c0cb885500b500c601180150012) (ReplayFast.packedGroup 6 0x3c32f858523dd05660f793b3051d03ae00280ea827700144bd893702760d8400189a0824f116c1f940e381c6455a05ac9cd139e26c44de89d307da12ac05b40b3816a049c05940f3801203ca05dc0bb197505162a78598827f00148e4413d92de0d6c4d5413b926e0d744b240618aa20184936413983ba0e1209bcfdd0bf23ac2098ccc91109049e211841b1f25047608d87931e89046e30386811fc21e148a8834503a1045e2318f110846105c698410992b61024495410581ee564a079c005027d039e0c28181021e548a072ca73291d038679582311ac1033e0028bac819b214c8cf88928197075c103800925fd031e10a931c8147028ca3c40c592b209744cd40bd817a252c16c82d312ad02f616a82d3135502ee3f084ec8167358c20b8d66815317e48a4807505f20aaa052c00921ae154c8a4944d00e9023e4e3852313a501c6206840b018601c2032c5530545008eab989588043153c2a2400b9062181c1a640058016001441d400b80461a34005831706a6002c01180210012019493d808f0bf233ec0ef919b02f62aa4153408f8016002484a808e80430084011868d0016002400286870089025e4a0892905ae24c2011c00b0042008a047d19b0015019682c800a804700240028023008b06444f3402380121a2c07240218006002a00fc607099e100434188c3209e14f43ba876f0ac612cc3ab87a51fc21dec213815d22a24c5c27a40158b523f1a005c00b000a1d34005801f000a005408292c8803b062c6e3841102c63acc0b18dc91c35005673789e68017008c002800b27321d12005c06500163adc011801c8017008c0058014803b00143a2401580ca130c00289e513ae26d40d6801d002a270429689e1008a156c3b38bf500ad007600289d7038a216c0478cd9051214b44e0400b804600143a2801f00ca19bc2fd868d000a008404f8559003a4a94996847700160f5404b84d1087a4b3c1504097863e0dd4901401d8ab2027c2fd816f24a2215c04b801c8043275c4e0852d002a216c010808f9c52079452d406580ca001466e808f1c46007a032c065011d02062ae8080811f00144f289cd138227840478dff1369023e0118005003e023c3a280998cde3f9a047c00513ae27344f289e12852270426f87f480ff1574014c4af0089008e8dd801f8046001466e8005004639bc00f91f100fe008c08e938d000a04bc754802880ff007c8f8801f00fe4834067824a80ff0014623802313823aa445b807e8063506c1f481f88047007c00280231d6e279a011c031004600144f3801f23e200144e0813b158e415c28f8ea900ff206c4e6404fa476101c20583dd0a8900c6027807f000a00549cc800513ca3a1c35a803116ba07cc5c240878c0e0622027c01f009e3adc03f404f809e01969cc807e80b742dc2ec938d04ad013e00f8005009e47c4623404f800a013c4f3801f000a415c28f91f1002a3aa44f287c90d6e016c40d834f07d2313a02dcc7705b63112027c01f23e2001400a801f1d52279c00290570276037c28f895313ca1f243d287ad009e206c6488c0905c2324a027cc6318ee1fdc63c401f803e019400f804f00b502162a8843d0e79013e945804f000a2792040c67f05ca4eba00fc01f00ff00144f3404f809e00144eb4065800a39ba02dc00519b9015e257821e809f12bc00f8005009e2e1c29992571709013e00f91c3000a013c29989e6809f12bc027839b210e087c657404f963a495c590404b8a5a157426f820b256e1fd43be877f0962129438e90df0ee21e2c30692290b02048c84640458afe488c98e403b8a5a3cba011c0050e99007e002801f004627944b480318cda269402b89e0804700149cc874c803f007c01192c90cde023c1e14023803e4e64011401f803e068a011c3c501320f0a00fc01f00460f0a014ce8f0001008e964824301520ba417d83c5221e143408d40218fbe12bc4f2401fa5920f0c121805b07890056335866d16dd003650f8472800b0084002884f001a005418b8671003e00a48cd9059025200c401181f70435008e3468015062e008c0cd4031802a00a48cd81e720b204a4093800d0aae008c00f80030d1a0c5c00286710042487405e89f30b92134c16480310212075418290d71ab900a60118015003e0c5c0ef901c803f003400280150ce2008c0108085003e466c82c81e7024200a402292ef03f625644f889bb13924df480c85da8053008c00a801f01ca19648cd81e720b204a40068557010a00143388021243a27cc0188029021207dc02540298aae19c490e85c90252449c1828028803f021400680b3003e00140108015004600ec8cd81e70c8e01164f98569006227c4970804e8077001401080150ce2008c022803b2336079c0288e7721ae449c97f81fb017627c42e68d5d0606463c2238b428077172403f8305010d007e0598015062e008c06285f5233607dc00f86591dd6091a018caa3026e2ada014c30d1ab9003600a8065233607dc0ff9059001a0b2434681e7010a0c5c00286710042077c09380bd13e2384c3c9879f006204e4a21400d802a01948cd81f703ce41640428317000a008c010801f0cb6003401d81390051003600a90590242466c18b81ff03ce37041c38021000a00340404065802a021418b802300ca1a3405280c5802a0c5c011901c817706ac55b4065800a))))) (q (q (q (ReplayFast.packedGroup 6 0x15ec29e842704d61702010c3ed12fd007e0088083003e249c9a2869d0d2e246c28f89190cb619cc49084010042247c17883ed1246413c2ad91ee8043020c00f8011124e24849a2891b1232245ca0d87750f321f2c48f401f803e00849a28031136e26c44d785d7136900c601085550dae008434e851f268a020c01881f500b60c44043845512ae271c4e9874f03de2792043c0210062020c0fa805b0d2e19cc34e851f268a022c04389c3069a206a045c9bd0b662732043c087129a181c11789c0810f100409184cf0192138202dc69d0a3e061c4b1403180421a5c32e869d0a3e4d1404180050656002400181090d92037c3c1805b000e021c18681030061021e28f95292a8a00c202dd205070e043c09640318c263eb415480af07ce323a010c0cf0006033c0aa91bb002225c41888023002225c41ce866d01061ebc8cc401f803e004406784490106000c4f383eb0f5e04bc1f98e48803f008422483f3003e17e49a280d90062190ca6088a08063388c34e8083000a16442608cfb01e60bcc09b8460803f1a5c32d869d0a3e4d14224801f0b22238c00284492a6a052401884c7091e1512018c4a3000a030407d810117ee18546ae893d128233241bd401f889202d41f9801f13d6344c200854f009e3eca00fc449095600c44e089e107d2007a018d0731f710086008802112b24d144a7894d12aa506c3ba87990f96254a010c4490022020c068805b0042033c01889f3010e279c17e808b08920fac0718de3202e42840248dd681c7002412b83931bed021e0048011004500c6068800900220084011808b002212ac45789e68043020c22480d100b60024045839f2aa204bc000834d0062258c1ad8333133e021c010403181060024097808b00021a7428f9345073e048c2f0896480431a5c339865b0d3a147c9a280d10012008494589c68043038c4b2896b07d200c4200842b209e156c01040e386220fa454a40d1873e004407180e701a21ddc49a866b0fc9039e0f3835d01ce4d1434e86970212147ca8085e112c5039e00880cf000625c2071c08b0892038c041866b126a039c09485d9199904a6665938d19b5039e11c8ccd237a32fa071c08b073e112400880830a0e1f94168877701a208e411680e301ce46f49c68d3881cf376c11f8cf681c735748a48ddc81a3250c9a28937283624d2008c691019e000c0418005002204fa064c76f1fc21dd43d286070d520d142e140838aea05848f880cf268a03240b5869d0b2e162c2068083055a001406881490182039c85080e2821304ec004896481c7555c002812902a60d841ad8109001204ec49e880101c5054eaab881312f6038c4c04129aaae268440e80e3134d0426aab896512d6202c071c401141a3f3477488990ac2038a079c0050211039e8f880cf000a1a5c32e833b021247c406786970cba0cec064869d02d6165c2ab80f301ce095a079d1f1019e1a5c32e9345000a020c06881490182032420686590d3a05ac2c582c305d6401c16284c704a649343ec8165026203cc28e86bb0d4a1012079c005000e3eb206bc35b1301020e00280c923e2033c9a2869d02d61a5c206865d0cb6162c2cb855723ba05bc04180d7017e040407d81b517ee060c30a8129067635740798a85288a500c15440d7800a155c06491f1019e05ac34e85970d2e47740b78083268a103432e858b01ae054c0bb8185115605e43c384650db105e606780050c6e04ac5fb86151aba2a141544177a1ba05dc234833d098e18dc0c1416f830205fc07a816e82ab001418a925912e103268f880c90926123c2ab80cf0d2e196c2a240f382aa0e12064c0c301aa155c00280f30d2e47c432e80c9070a456c7ee8179202e01d400c846105320abc1394179800a03cc34b91f101aa197406483851fba155c8ad80c302f20abc9798ceb04a505e60bc80f323e2035406493450306481445094b1247623da0bcc00501e61a5c8f880d50cba03241c28fdd0aae456c061817908c2060c19d8dd302ab0a6c97f40c981e647c400293450186035406481550c2a2fdc6ae8a8508ba040e59e810282ab4d1403887d91af605520c1c0050c2a2fdca3740c981e619bc2ab86a301e603548f880d30cde155c064859d25e20024002934502f205542058071005e09e414f87e882ab47c4002815482f3030c06a812b07fa0c22064c0f323e21a7400285570b1a1274064800901ce05e2064c0d30186035406492f3103e0c2a079d1f1019f03cc06740e7a1ba039a0b5c6970cba4e748f8816b268a10340028179800e11720b5c55721ba05ac39290d70012039a0b5c6970cba05946bd816a82cb155c0b286e482d74374a619345000a10340aa4165a1ba155c00291c10306067407b913f0ae620f41284155800e059209ec13d130902461f484a902d65212032c15b02aa019201ac2650711003e2fb8035019e42cc01a80cf000a256c390892b270a1a244b295430a3e1714337895f12ce4ff49e586cf0fde243c39b86d11c1e25744a283a125aa0964007896c806b00144ad85f712d625a41e182d105da0bdc17e8221128a00d4100892b1d560244106879d02f21c3431c87010475061e2d9896882fb0eb406740eb801203aa0bdca430c0e28fa084d3f7021105e698a8ef682df11a408a921282cf03a488e412d825e04b4028902482c705a484994e2801f) (ReplayFast.packedGroup 6 0x1a6432e8121067a19cc907831102460d740b09543123e002c04585a51cbd013601b91f1241e05cc091891a806f018c34c865d02420cf432c920f20ae19bc075817b12ce013453f817f16f20fb45bc9481041a03642ff860b12da00dc2f885e907e63f7479e417f81d605ec34c865d02420cf44b38d83009b483caa18b7b009a2de20bdc0eb241e05ecaa189cb139a274c026c3ed009905ee0bf806281d703ac0b9806302fe550c4ee8d13043105ce34c865d0242040e19e800e81d7175c0f889d680c7483c82b810302e606140c38189024628e4521806303e228ea031c10320ae061c0b981890246290c9078a3902f6061434c865d02420cf4075867300c628d4131822f1411062682b8978830f47c40818185241e415c4bd818712f9061682b898082e7415c34c865d02420cf459990570d32197419e8b3b241e2cd42eb8b3882071a6432e8121067a19cc34e920f20ae17140818b35167629d459c840102e62cca081d057020606249e881848313415c0818bbd177e483c5dc8bb3059e26fc8f88185830a28da081c69d0b8a1a6432e8121067a19cc9079057031225ec091869d0b8a1a643399057020628fc5db91f1026e25f2081c123020628f45da91f1026e2f4a081c5230802133c33685a502060fb4544822b065a1f120c4c12327a227dc51f8a3901d610040b9c52307da05ca0c3d05703e226120c2c6990cba048419e800f20ae048c4bc40eb9672048c51e40cf819e03ac0184183928206064c28361135505e622887ba82df0064039416b828e354c1188f1e828f08b4370410d8bf217149b040ed8a4e417200bceb7002e1ae4aa291bf1a95005e75b8009002e05ac0768efb1dfe105477e9117008e0582076c00901da00148698f2304620582076ceb70b1600140018009065604240b082311cee08447fb8147021a0c0400380ed1ed613c47b7416b802e3adc0048d571a56162c6ad80051cee08447fb81471a1e04ea00bceb70012005c931816b1a56357c73b916d1ab61a946a8416b8012107c4408efa81bf0d6c0104015932a037c4c58015133217dc87a816681e716941c040df932a03cc28f80df132212a44c988d30f960b3c215879b131e05bc4ca8fd5030a18244c9401581e6147c06f89910c0e2634257866b002a262c01c805706f606a41d883c51311005606f899102d615744c784af09a2156c303855123de15144cb842b002905ae079851f01be00a44c840f39326059c06f899101e61574907898e81e72634079899901be41344c840f382ce1a740b38183001e17140b0905702d5037e079898901be05e498440f381be059c33780f30a3e14d44c68003131e133c00783c70736155c4a486ef132e4a4c4c940f38006059c82b89730d02037c337800f078e0e6c2ab86ad0c9e252437784a30ab6265c94f80f3133105e6004818102c1037e06f8997131a4acc4c940df82f2037c0b341799316264c1f581870306003c0bc81670f924f744a480f30bea02f44cc41879316265c165899283070024001818302c106161e3800320ed060e4c48181800a0d844b9417f86ba05820bcc669132505de709956902c200240f7800e82df1e3c2ad88ac82cf266c002816712e505ae1ae897282cf0d7c1b28165801e00240b040a187d60a5204cc09901423adc4a740a1929a02841f68f4512a903ce07980110b8a0584002835d128d03ce33785750656004c2e280f30107476487f85930105058649e893b126a0fb40b08c52819f0014067416182c2000c498838d125e0e64a1c890a82c3003c1ce839b071e242c494892f010e24ec33788051266059449f81610bf2542a0b0c1611275059633785f5258505864a085a7214a540a0a9c003001d05160c68166827f0f5c1fc413787d2084a096c00527dd033e34880ce814700140514129800a4fda087cd6b04623cd2054d0db0151039e8698fdd0e0502f635b87690f3223c41f585a30509025e05e809681c712ac1f588a281a30cdc0028311130d033e05380ce81231a440aa400f92c60244068800f12ca258c9cf896907da038c3cd87771185038e00780e712d2258c3378555120e45044b6400f81a2258c4b480e3001e25bc98f904d0bfe180c2ad8cc312d9003e0078963012325844b4896b01222594081d1df26621f2a073c96312ca259c4b59585043102464b489630cd21f2c3cd87990ed61e3c07389670f864d9c3e48091115a10ac487855b1fa9039e0188eb712e1018e1f885a51e8a018c3ca81cc81c73adc4b340318d2200c206cc60f244a3d12068c971006300c4067408b869a1004ab84087819e000c0aa40838b2a16240a2405b83d229d453381ef1521010e002898680270044009800513be010c9f5837e8027008400880050d2e197400983a913220e141c38fdd296604c2009c011000a016c9f7802106ba24e44ec80830d2e1a244e586730026276c04389dd1c46254411789d6810f4544a7687f68027008402d8011000a4fbc34b868913b2196432d835d12724a2c4ee91510fe61adc16d80131365020e2ff86070c1627748fe89da80b7016c008896680b70084008800912720d8400189a28063001405391c8804300144bf80112602007e00280cf014e261a008c0050022007c4c393450d3a1a5c4bd851f12f219cc4c08401099e008482790390ac61dd43b787570f4a1dec27a897f0b4a)) (q (ReplayFast.packedGroup 6 0x20639380d080d3017c00789590736012c4f889e703ce01a403dc0d10e521e640bb406980be25644f38063135a012c4f8800f0f5e0484a61806900f3056400a406997060c9caa9851f0d59012e4f38063135a017c007884f009626ec034839b073a0e3c4ac892702ce027c0ab406980d200cc4f9805f001e19b43f1879129c21fbc3da87a100c6212c4f6813522a2169433e9369043e16fc98e802502a21892025c05f001e012c2fa895900d227cc336807901c6249a03cc07700be003c02585f512b20e6c01189c907e2501c0d2407780c647c44d6404b806601a44f98063135a017c007884b00ee0e6c1ce838f12b2249c0b38005041e261c0f389ed244e0834025809b13bd01de03489f300be003c33680bd0f9101a603189ad2516017c0aa406380be05f2016c39f0059017e00180a280af256400a80c507223fb2019c00500be015c019836906da2294004886c80bf00cc1b1805680b717cc21b81c70bcd015e02b8003000a00cc05388c106be22c202bc033000a015c45e88a906ca00244374057806600141af88bc806700cc0028813103a01361ad836102c9012e1e593f2806700cc001866f009a012c96187f8809b05b48ad8551001e209c000851f00f601e409186eb0dda1dcc27383e91041012e001816c8067000c0258861006605b40ad855323e500ce47e80031172233c19a838f219600ca025c04b000622e2025c8eb00f601e40b84039a1c200e201fc607010100de1028282805b16940344025873603ca005cd992a5e166a000c003001e00b4012920f011e00b401280370656002c00091f1025e0132000c02d004a1a7401f80370656002c34c865b241e0004025804d9a26391a000c2251ce248ec8078633029e093412290dd0fb238f411a80011c8e395471882b102f1012e09785532792151a01fd057004a00b44a0835d1309009690780250916009402b803f03da1a742e280370656002c8f88063009a04bc1008e2f084233f2012c057007e07b434e85c506560094005920f20ae012c8f88063025e0804718404b86ba04ec409880f12fa012c4bc403f807e1a7202bc05b0d3900de34e8057006e016e82b85c512fe0d7449d4057806e00b44f24037805a00dc82b89851c460f0c82b920f0d3a00dc2e28077167a0cac100805b0c72045a01bc69d06ba00dc01fc5c502c100de1ae8311004a16941f3802d0016250401b85b70f3a1cac19b91bb073600b44ab4037804a16941f3832f1b4100b6012802d07ce00dc08e920f139a00b401f8dcd0ab61a6432d855d13ae16640938544807f00fc90789cc807f009498e87f10f2e1dfc01b86070d3219cc0ae840100be236201bc02d07ce009401b803f018e02dc2ad84a30b3215541f9403fa0ae25fa01bc02d07ce009490790570c0e00dc4398f44806f2f240f88bd2805b00dc82b800b005a00940f8803f00ad020635a881880af2f4c8f88a3d177a0e74291881a807f0094303802d0c3e1a64339869d20ae35c411785cb07da46ec5694037805a187c012869d241e415c2e58bc9237609c456a402d8c3e19b4012869d241e00b401b860703e200fc98f8057073646ec5884037a2ce1a72016c02500161a64339920f005a26fc01b8c8900e353ec1978064806f1004064803680cb046c01940378a464e22016c32b20ae1a74012835d005a002c90791f1006d017e1a4864909f100de30f832b025e05848b88071048a00dc20089cd016a53ec0f78098806f38cc1a48e08805b187c012920f20ae00dc303802c806f002c907905724c617740a7811f092a0b1c16684c9078201f48f88347068a04bc6cc8e06805b00b401b8fcb1f7a10546c64037806e3ed420d8d76806f104c2108d80805b102caa2840d006e00b406984b502960d247498ea5083a3a7a01bc40b081a00bc0784025a41e002c0a9803700be550c012806523762c92032d20f02a600dc02f954300160094040866d00ca12bc07689ce80cb46ec0324081a3762c5a012c39b004a06c464e4025873619b40128c91195a157417a405f82a6002c82b805f004a2f741ae8ab280bf00dc0a9866d241e415c0408aaf15562a4c02f838f05fd017e0408699006e2abc537920f1556388c4a0855d20ae2a4c32e8a9923aa2ad402f92390519020601b815300161a64339865d241e415c0408bcb17ba2f5456d855d03da020c5ce91d517ca1a9c7118be681070e3c0a6408186ba054a032c03702a61a6432d920f073a0e6c1c78f1d14262b9c1e7806480c719bc041404d8d3a17140df4037938647c40a9800b0d3201348f88921073a00dc0d889b704c62552026c153241e324453184cf0a46399201bc39d0281002e34c865d02420cf4007866d006e002c03186990cba048419e866f069a47c402686d1079e383c78e89d905fe2652026c00b136e002c34c865d02420cf41a691f1006e270c09b89d8806f483c4e7800b8d3a002c2e2804c8017483c00580370d321974090833d01021a7203bc077020a0f22040cb6b007f31a42e58c63237609c4581400b8242002c34c865d0205002e0269543006e1a6432c865b001600fc4df81f10102072c642403f80160134aa18037137e07c462582cf18f5002e199804d2a86048434c91f1006e197419e86731232002c01f8e5a809b0584090869900c6197419e835d001d00de0b9804d099e00dc8f8866b00c6) (ReplayFast.packedGroup 6 0x461840338092229c4444029815600da009c001133e0fb4014833103b1000e000801f004a0074007866d00de171408695430006004c019894b0a3e26841cd905c80df0004012800f000a017c027806f06b601b64c0800500da25e2037c001004a017c007804f134e267c036c3ed016d013e0008005009d01365f98bcc808301041f680ae807f00044cf803f06b62dcc5b88b6f08024b442d284fa807f00044cf8bc3177e09845de40319d6e007a00ac001003e267c00280251d6e4efa008c00512f20004026899e800700c400f4001803e00fc00e8011000204444f2801f003a00040088111007e271c00f8025002a00740008011022200fc41880030a3e0fb427387750f3234648dd8956807f007c00e8011002a000c000851f007e01b41f6806f03b20e7448e406d80e601b44f04073803a004425789d680db005448f80030cda0e7410f403f803a0054012803f237607f201fc01d002226fc25780030cda087c4e1402187da0082014c3ed1ff5005600f83c5037a000400a80290a6d00d633e867f139d00a60dc81bd00523efc2a9815b006a00fa014c55302b600fc1368388802b00141e281bd035201b40018015071e01cc0368985130200a44bf407380060e3c34083a900e627644ee807113ad01ce00f80030cda000428f87df24fa12bc33d83cf216101be00f84af0002147c1f692090f1206ca036d28b003901ae481897f0ad62792016cc89178e00b4646401b8036104c76740698d32007a032c007016100fe26885470ae215bc6824011803e47c40049551002201948dd81f5007e497c00289c7138653ec4bc40658012003caa8801123760cbc032803f93ca00fc4f04065800a07bc4a3895700ca2552008c5c50021019ea0980ab04d217f2031c1db0271018606e816280bf001409e405785763d1202acfab1f163c247b68f31044e3e52029c2b703a60b8c96d8b9a80a3171400f401781d2005a01cc5550071013e4bf835b134900361f98055225e15542fd800c80973da41de8ed0808f1b8c1f9402380462012022c02308e1010e01186d0807b008c8f3403980461a8a019c0df001d00c634493850039000e0018164805b19a43f540298cd200fa012c0090039008e338866f0062008a010c8711185007e0678022803b000c0b0401b80de0ecc1da8ecc802f063415981450df600cc05c4003800a000c029802c8007000c00e82250b95000e00b8003069208a400d8225000a007c1498e6d00da0d04007401f802e000c1a2822d021e40347b84003802e006c002802100ce44d46ae8131004a3b1c8a28e35000609ec14e8ddd01b600f4a598eb4800700840338225226a0804001801e804b06a41e2801f8042019c89a8d5d044a0074182801b021e007c00740218036003c0108d47044a0014012806d240a001c79a40258262005a010c0030059007e14b800523a6001a00ec02d0006005c1b089a5134e00b44cf83ed003a26a4089802d0ce2005c1b089a5134e08340028053133e0fb400e89a9243a001c795912f07e60dbc6e9813f0109007630580d880370dac0124017805215d400b801f00c6003a00bc225010e006c00b8225003a00144bf800312ea24441cc9025240a014418c80611b82407495991f51305007600d8017204a4814028802928da012c8e9401b80523adc1128005229201d497b9191255201cc86b90db25ca54a405f801b014a015c00e8910802f000c002802900c200e400b8da907e6017c00380e0802f00e400b804700060cac0148eb7021200141128303081a001c4c084010085005e0148eb70072089403080210ce2079c50380690a9e013c022801680d3000c00280690302079c01c8225005201845038da900be03840a38b9b014201aa034c6470051017e1f4858e808b011431a936a808b00a4002816b05220fb41f484bb1769005e0018225060a025c00b40439ac608c47964039800a014a016c22500bd00a60228043003e1a44012866f007208940028021030600a4030806912fe26041f6821902121a242688e0b005a542c2a986e5025618d40b5402d930225fc488802d07321c2c3048976805b25fc4c08911005a251a034c00512e9011600f86910089010e00f8691004a054a00fc225008601a4112801e80d3000c0484061800a25e202fc091008b0094007401f803e011201cc61f044a172c0104029800a25f2012c05f005201a41ae832b044a00144c0897f12f20fb4012894705ee039c054816b22c6011a014c063000a0d744c280690002008434a851f044a260401481f10c0e156c09d8061007225da034c2250251018e1ae800512fa0d740028eb712f625e4044897e80bf0d740214057867e2d2c8d8404b8536032a011c08300be008c02f800f00d2012c4f88063135a19b49d9805680d3012c4ac805f001e0e6c034866d05061ebc040406980ee01a402f854f00f227cc03d802321fe1ebc09783f30216334203dc9e700be003c03b892700d226ec02589f105be272203cc0691376012c4f8860313ce169ca81406980d2018c4d6804b13e2017c007807b011625644f38b8300f1022e0ca85fb1fd2024c173812480f715540348063135a017c007884f0116279c03d8fe9202604bc66781ed011a250a03dc04b13e2279c045805f001e249c1ce8959004601ea045c05f0f5d01a6034808380c626b402f91bb02a9))) (q (q (ReplayFast.packedGroup 5 0x5a013c02b0136052a00bc017001203ec01e8009005e06ba00bc043001200bc00b8027083a105c0d78ee0804f0024021802f1dce10440d78ee2802f002407c80ef0056010c07d805b005e00640198027061a04cc04c8029002e10440d7804a802f3a5c6fd8e4d1efa01640b483b7002e022c25380908053107420b857d005100ce2a785a080530634186802b0032017400789bf004e04cc031806500c239041228032804f00bc0138019005101964df818d00c6018471d8e33076e0d2c0244061831a018409181071bca439c0a240639d1a36ec70491290892236a02ec5230a4e26fa02dc00901f6030c01781af013640ac029c0530079012e7db8e471f623de47718df500ba11f40b48016807b4d6401e8f9308263e2201ec41d082e3e1200dc05f001e12bc050400980360024028801c801300bc00c80270012211ca3180090036172c01e8063049d00f6061802f2056040401e401b805e229c06640098012030c017902b000a0192004c005003a0144061802f205600ac453814f001200ec00d84c28013030c017902b029e03d405f807d0012010c015801902be04cc50580aa808700bc06180430136103a021c0ff01ee00f6453814e8077229c01780190aae01a40498097007a010c029807d007616840dd90168077006403480970086229c0178557007a024c029807d009600ac00f803b0639012e0619016808701a432e939c807b467c035403b8036027c25e802f233e128c01d800180460114000403b8126027c453801900a6405c03e401b805e467c00d88a7099203ec04f804300fa00b6034809300a5006e248849301a6030c01780270032229c00d84c3013e050c80b851b00fa014c033803c8037124c2478491005e009c00c84a3096e006c04b821710c5006e069814301aa229c8da801900b60a0c06180850012146c0168053035202ec046801b009500b628d9551114e46d402d8283016e014c3f280bb0f1e02344e7802d0b06322c01d94810a5a510c0f78b0280b717cc04a805a80d7529c2cc4001800201aa032c00100c9014e0008052818b0004920405f8002017a05ec001120502e60008484816f000437f40b58002365a058c001201102ae00086de815300041c1401faa86007a003c001000d029e0009520814b000495240a380024e3a050c0010259027e82b801e8137483c00f40998d3a007a04bc68b003d024e344801e8123000452c408f800230ba046c0011341022e0008a5e8113000461b4087800230b2042c0010611020e00081c8810300040e0407b8002071203cc001134901de00089a680eb000461e4073800225d2037c001175d01260008ba6806f) (ReplayFast.packedGroup 4 0x25ec4c0898500fe25f2004c0c500f6020c05c80a70086053c0028223225e366412780171a6e177a003c001081a027c034865d001600240dd939d00a64b9c00380b28017294c0ce8555070e0fcc0294009881a000404f80030152088c0128081105603f407b824f029e0034a88400181fe007c83d932d013e00a400080a9157201a432e80ad0016128c012800907163f7405e801107ea01b402f401181460e94008852312f50006251801f00010026014801f01fe02b4996809f001641ec80884a3081a02ec4e7800900460dec64a40098132007c80880ff015a4cb404f800b081a02ec83d802900560064034865d004a02a40588ab907163f740049111114e54441274009939e007c03e9147001100ae309811f008a02a2014c01f265a027c07f80ad0016404420680168033007c99680ff20f6045401c4017804a003c00380bb28960232004c05500123e6c2098f9080130094303805e8007229c0048019029e11e484b900b048a000c08c802d0079000e0a7847900060914028824d061a184c00b802920ea3ef47d88f3d0b762f9c03a835b171100a630984171eea3ed431080af0a4614b446b8031009a0234013c35b16f5005e3098411083a01047e54009802e030c00480f9018203ec072805102dd005e002800901f6000c05f80270e3e)) (q (ReplayFast.packedGroup 3 0x5c00883b500de02241a283470b4a17043c084f6802f3b9c91d8eec802300f491d85788017003c005835b17aa12bc5f3400b80ea12bc0474009804a007c2518001008e006a003c011001500060028001014a009400f8031000e002401f800101a6035405a814900be003c01d804f04460fb41fa898100ae01ca00ac4af137e2f1c0108bd2800f002c00383ed00290046293800f001a0044024808f00e2021a008c39506b62f4c6298bd4801b2f641ad8036801702344e7800300ae001a004c523007d001e0468bc906b62de2001c08d004e2f3a000c09b003e10340008007018a51742458009033e0014001822307ea) (q (ReplayFast.packedGroup 2 0x234001800100ee01e420085a50c0e027431140078002000c012800f072a19b410f80d68007009400f805e8003026c00284a30002007c01280090006167c2d08069247619740ba80528007002c001800f001a004420e8006802300440438071009100461ad80148007002c01a84a3095e000c20085270aba) (ReplayFast.packedGroup 1 0xa0094000800f009e147c001835b002601da001c07312fe25e41ca85b280030074002809b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29909 : (runProg 6 (evenMask 217) (s29909,get4 s29909 0) p29909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h52 h54 h63 h64 h76 h94 h95 h100 h106 h109 h114 h115 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s29909 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3979 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z912 u114 114),Z4914,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u36 Z1773 36),(R (R Z5545 u106 106) u114 114),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2826,(R Z7029 u52 52),Z2826,Z2826⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4200,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,Z5081,Z1079,Z1079⟩,⟨(R u7 Z1987 7),(R (R Z5780 u106 106) u115 115),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7258 u95 95),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4696 u115 115),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1228,Z5266,Z1228,Z1228⟩,⟨Z2222,Z6741,Z2222,Z2222⟩,⟨Z3498,Z7518,Z3498,Z3498⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4808 u12 12) u76 76) u115 115),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1470 u61 61),Z5400,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6868,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3721,(R Z7728 u52 52),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4007 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z968 u115 115),Z4941,(R Z968 u115 115),(R Z968 u115 115)⟩,⟨(R u36 Z1833 36),(R Z5608 u106 106),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2888,Z7070,Z2888,Z2888⟩⟩,⟨⟨Z294,Z4247,Z294,Z294⟩,⟨Z1118,(R Z5122 u115 115),Z1118,Z1118⟩,⟨(R u71 Z2023 71),(R Z5840 u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3207 126),Z7287,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z440,(R (R (R Z4746 u12 12) u76 76) u115 115),Z440,Z440⟩,⟨(R u121 Z1276 121),(R Z5301 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2243,Z6774,Z2243,Z2243⟩,⟨Z3547,Z7581,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4829 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1554,Z5432,Z1554,Z1554⟩,⟨(R Z2506 u128 128),(R Z6892 u95 95),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3786,(R Z7788 u95 95),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4032 u12 12) u76 76) u115 115),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1000,Z4962,Z1000,Z1000⟩,⟨Z1909,Z5648,Z1909,Z1909⟩,⟨(R Z2929 u128 128),Z7145,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4347 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),Z5197,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2076,(R Z6022 u52 52),Z2076,Z2076⟩,⟨Z3353,(R Z7390 u52 52),Z3353,Z3353⟩⟩,⟨⟨Z538,(R (R Z4765 u12 12) u76 76),Z538,Z538⟩,⟨(R (R Z1340 u92 92) u94 94),Z5325,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u109 Z2325 109),Z6813,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3611,Z7613,Z3611,Z3611⟩⟩,⟨⟨(R Z805 u76 76),(R (R (R (R Z4862 u12 12) u76 76) u106 106) u114 114),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R (R Z1653 u92 92) u94 94) u95 95),(R Z5469 u106 106),(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R (R Z1653 u92 92) u94 94) u95 95)⟩,⟨(R Z2637 u52 52),Z6920,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3835,Z7823,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4115,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,Z4989,Z1046,Z1046⟩,⟨Z1960,(R Z5754 u106 106),Z1960,Z1960⟩,⟨(R u121 Z2962 121),Z7190,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4564 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1206,(R Z5225 u106 106),Z1206,Z1206⟩,⟨(R Z2159 u46 46),Z6489,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3427,Z7461,Z3427,Z3427⟩⟩,⟨⟨Z652,(R (R Z4788 u12 12) u76 76),Z652,Z652⟩,⟨(R u28 Z1399 28),Z5348,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u63 Z2418 63),(R Z6848 u95 95),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3668,Z7662,Z3668,Z3668⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z4889 u12 12) u76 76) u114 114) u115 115),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1703 65),(R Z5496 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2757,Z6976,Z2757,Z2757⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3986 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z916 u114 114),Z4922,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z5553 u114 114),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u63 Z2833 63),Z7046,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z247,(R Z4215 u106 106),Z247,Z247⟩,⟨Z1087,Z5091,Z1087,Z1087⟩,⟨(R u7 Z1995 7),(R Z5796 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3047 121),(R (R Z7263 u52 52) u95 95),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4724,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1232,(R (R Z5272 u106 106) u115 115),Z1232,Z1232⟩,⟨Z2226,Z6748,Z2226,Z2226⟩,⟨Z3505,(R Z7535 u95 95),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4813 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z5409 u115 115),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨Z2484,Z6878,Z2484,Z2484⟩,⟨Z3759,(R Z7771 u95 95),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4012 u12 12) u76 76) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u28 Z972 28),(R Z4947 u115 115),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z5615 u106 106),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7077,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z298,Z4263,Z298,Z298⟩,⟨(R Z1127 u94 94),(R (R Z5151 u106 106) u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u36 Z2041 36),Z5847,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7294,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z483,(R (R Z4751 u12 12) u76 76),Z483,Z483⟩,⟨Z1282,Z5307,Z1282,Z1282⟩,⟨Z2248,Z6793,Z2248,Z2248⟩,⟨Z3568,Z7587,Z3568,Z3568⟩⟩,⟨⟨Z758,(R (R Z4834 u12 12) u76 76),Z758,Z758⟩,⟨(R u63 Z1566 63),(R Z5437 u114 114),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u57 Z2518 57),Z6896,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3803,(R (R Z7792 u52 52) u95 95),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4040 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1009,(R Z4969 u106 106),Z1009,Z1009⟩,⟨Z1924,(R Z5713 u106 106),Z1924,Z1924⟩,⟨(R u57 Z2945 57),(R Z7150 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4407,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),(R Z5203 u115 115),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2081 u100 100),Z6053,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3375,(R Z7425 u95 95),Z3375,Z3375⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4770 u12 12) u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u28 Z1349 28),Z5333,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z6820 u95 95),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3620,Z7623,Z3620,Z3620⟩⟩,⟨⟨(R Z809 u76 76),(R (R (R Z4866 u12 12) u76 76) u106 106),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5475 u114 114),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2714 u114 114) u115 115),Z6927,(R (R Z2714 u114 114) u115 115),(R (R Z2714 u114 114) u115 115)⟩,⟨Z3841,(R Z7828 u52 52),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4128,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1054,Z5059,Z1054,Z1054⟩,⟨Z1966,(R Z5758 u106 106),Z1966,Z1966⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7204,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4576 u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1213,Z5231,Z1213,Z1213⟩,⟨Z2189,Z6713,Z2189,Z2189⟩,⟨Z3446,(R Z7472 u52 52),Z3446,Z3446⟩⟩,⟨⟨Z663,(R (R (R Z4793 u12 12) u76 76) u114 114),Z663,Z663⟩,⟨(R u28 Z1407 28),Z5371,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u109 Z2431 109),(R Z6852 u95 95),(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3675,(R Z7697 u95 95),Z3675,Z3675⟩⟩,⟨⟨Z875,(R (R (R Z4894 u12 12) u76 76) u115 115),Z875,Z875⟩,⟨(R u36 Z1723 36),(R Z5501 u115 115),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2767 u125 125),(R Z7001 u95 95),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3990 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z940,(R Z4931 u114 114),Z940,Z940⟩,⟨(R u36 Z1819 36),Z5569,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2855,Z7055,Z2855,Z2855⟩⟩,⟨⟨Z270,Z4228,Z270,Z270⟩,⟨(R Z1100 u54 54),(R Z5096 u114 114),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u71 Z2010 71),(R (R Z5802 u114 114) u115 115),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3071,(R Z7270 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4736 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),(R Z5279 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2235,(R Z6755 u95 95),Z2235,Z2235⟩,⟨Z3519,Z7547,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4819 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 Z1509 62),Z5418,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2491,(R Z6883 u52 52),Z2491,Z2491⟩,⟨Z3763,(R Z7775 u95 95),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4022 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u28 Z978 28),Z4952,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1897 u45 45),Z5635,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2914,Z7091,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z306 7),(R Z4291 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),Z5175,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u36 Z2048 36),(R Z5857 u114 114),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3322,Z7300,Z3322,Z3322⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R (R Z4755 u12 12) u76 76),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R u28 Z1300 28),Z5314,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u36 Z2256 36),Z6799,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3585,(R Z7601 u95 95),Z3585,Z3585⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4850 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1609,Z5441,Z1609,Z1609⟩,⟨Z2570,Z6900,Z2570,Z2570⟩,⟨Z3823,Z7799,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4055,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1018 u92 92),Z4977,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1937,(R Z5732 u114 114),Z1937,Z1937⟩,⟨(R u121 Z2949 121),(R Z7156 u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4447 u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,Z5209,Z1182,Z1182⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6138,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z3385,(R Z7453 u95 95),Z3385,Z3385⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z4777 u12 12) u76 76),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R Z1388 u92 92) u95 95),Z5337,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z6830 u95 95),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3649,(R Z7630 u52 52),Z3649,Z3649⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4872 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1672 1),Z5479,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2719,Z6938,Z2719,Z2719⟩,⟨Z3860,Z7847,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4154,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1070,Z5069,Z1070,Z1070⟩,⟨Z1973,(R Z5770 u106 106),Z1973,Z1973⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7219,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4652 u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1220,(R Z5237 u106 106),Z1220,Z1220⟩,⟨Z2207,Z6717,Z2207,Z2207⟩,⟨Z3456,Z7490,Z3456,Z3456⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4797 u12 12) u76 76),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u28 Z1416 28),(R (R Z5377 u106 106) u115 115),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u109 Z2440 109),Z6858,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3708,(R (R Z7703 u52 52) u95 95),Z3708,Z3708⟩⟩,⟨⟨Z883,(R (R Z4899 u12 12) u76 76),Z883,Z883⟩,⟨Z1729,Z5512,Z1729,Z1729⟩,⟨(R u126 Z2800 126),(R Z7008 u95 95),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3996 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z948,Z4935,Z948,Z948⟩,⟨(R u36 Z1825 36),(R Z5578 u115 115),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2875 u127 127),Z7061,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z290,Z4239,Z290,Z290⟩,⟨Z1106,(R Z5110 u115 115),Z1106,Z1106⟩,⟨(R u71 Z2018 71),(R Z5809 u115 115),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3120 u92 92) u128 128),Z7275,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4741 u12 12) u76 76) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),Z5294,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2239,Z6761,Z2239,Z2239⟩,⟨Z3533,(R Z7562 u52 52),Z3533,Z3533⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4823 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u62 Z1516 62),Z5424,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2501 u128 128),Z6887,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3780,(R (R Z7780 u52 52) u95 95),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4027 u12 12) u76 76) u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z987 28),Z4957,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u109 Z1902 109),(R Z5641 u114 114),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2923,Z7120,Z2923,Z2923⟩⟩,⟨⟨(R u7 Z317 7),Z4307,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),Z5190,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2059,(R Z5864 u115 115),Z2059,Z2059⟩,⟨Z3337,(R Z7367 u95 95),Z3337,Z3337⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4761 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1322,(R Z5321 u114 114),Z1322,Z1322⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6804 u52 52),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3594,Z7605,Z3594,Z3594⟩⟩,⟨⟨Z798,(R (R Z4856 u12 12) u76 76),Z798,Z798⟩,⟨(R u28 Z1617 28),(R Z5464 u106 106),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6906,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3829,(R Z7810 u52 52),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4084 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,Z4984,Z1023,Z1023⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5741 u114 114),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2955 121),(R Z7168 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z334,(R Z4531 u114 114),Z334,Z334⟩,⟨Z1200,(R Z5216 u114 114),Z1200,Z1200⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6329,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3415,(R Z7457 u95 95),Z3415,Z3415⟩⟩,⟨⟨(R u109 Z632 109),(R (R Z4782 u12 12) u76 76),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R Z1392 u92 92) u95 95),Z5343,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u126 Z2394 126),Z6835,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3658,(R Z7655 u95 95),Z3658,Z3658⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4884 u12 12) u76 76) u115 115),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1695 65),Z5491,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6955,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4189,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1075,Z5075,Z1075,Z1075⟩,⟨Z1977,(R (R Z5775 u106 106) u114 114),Z1977,Z1977⟩,⟨(R u57 Z3021 57),Z7227,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4679 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1224,Z5243,Z1224,Z1224⟩,⟨Z2215,Z6732,Z2215,Z2215⟩,⟨Z3471,Z7508,Z3471,Z3471⟩⟩,⟨⟨Z691,(R (R (R Z4803 u12 12) u76 76) u106 106),Z691,Z691⟩,⟨Z1447,(R Z5384 u114 114),Z1447,Z1447⟩,⟨Z2461,Z6864,Z2461,Z2461⟩,⟨Z3715,Z7708,Z3715,Z3715⟩⟩,⟨⟨Z901,Z4907,Z901,Z901⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),Z5517,(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨(R u126 Z2813 126),Z7017,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z3975 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3980 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z913 u114 114),(R Z4915 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1791,(R (R Z5546 u106 106) u115 115),Z1791,Z1791⟩,⟨(R u63 Z2827 63),(R Z7032 u52 52),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4203,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1081,Z5085,Z1081,Z1081⟩,⟨(R u7 Z1990 7),(R (R Z5781 u106 106) u115 115),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),(R Z7259 u95 95),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z386,Z4711,Z386,Z386⟩,⟨Z1229,(R Z5268 u106 106),Z1229,Z1229⟩,⟨Z2223,Z6743,Z2223,Z2223⟩,⟨Z3500,(R Z7531 u95 95),Z3500,Z3500⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4809 u12 12) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1472 u61 61),Z5401,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6872 u52 52),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3722,(R Z7732 u52 52),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4008 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z969 u115 115),(R Z4942 u106 106),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u36 Z1836 36),(R Z5610 u106 106),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7073 u95 95),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z295,Z4248,Z295,Z295⟩,⟨(R Z1123 u94 94),Z5125,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2030,(R Z5843 u115 115),Z2030,Z2030⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7288 u52 52),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z459,(R (R Z4747 u12 12) u76 76),Z459,Z459⟩,⟨(R u121 Z1277 121),(R Z5303 u115 115),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u36 Z2244 36),(R Z6777 u52 52),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3548,Z7583,Z3548,Z3548⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4831 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u63 Z1557 63),(R Z5433 u106 106),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2507,Z6893,Z2507,Z2507⟩,⟨Z3787,(R (R Z7789 u52 52) u95 95),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4035 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1003,Z4963,Z1003,Z1003⟩,⟨(R u109 Z1911 109),Z5650,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R Z2930 u128 128),Z7146,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4350 u115 115),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),(R Z5198 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2077 u100 100),Z6029,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3355,(R Z7393 u52 52),Z3355,Z3355⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4766 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1341,Z5327,Z1341,Z1341⟩,⟨(R u109 Z2336 109),Z6814,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3613,Z7614,Z3613,Z3613⟩⟩,⟨⟨(R Z806 u76 76),(R (R (R (R Z4863 u12 12) u76 76) u106 106) u115 115),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R Z5470 u106 106),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R Z2638 u52 52),(R Z6923 u95 95),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3837,Z7824,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4116,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1049,(R (R Z5042 u114 114) u115 115),Z1049,Z1049⟩,⟨Z1961,(R (R Z5755 u106 106) u114 114),Z1961,Z1961⟩,⟨(R u121 Z2963 121),(R Z7193 u95 95),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4567 u106 106) u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1207,Z5228,Z1207,Z1207⟩,⟨Z2160,(R Z6581 u95 95),Z2160,Z2160⟩,⟨Z3428,Z7464,Z3428,Z3428⟩⟩,⟨⟨Z653,(R (R (R Z4789 u12 12) u76 76) u106 106),Z653,Z653⟩,⟨(R u28 Z1401 28),Z5349,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u63 Z2420 63),(R Z6849 u95 95),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3670,Z7663,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4890 u12 12) u76 76) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1704 65),(R Z5497 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2758,Z6978,Z2758,Z2758⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3987 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,Z4923,Z917,Z917⟩,⟨(R (R Z1815 u100 100) u115 115),Z5557,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u63 Z2836 63),Z7050,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z267,(R Z4216 u106 106),Z267,Z267⟩,⟨Z1088,(R Z5092 u106 106),Z1088,Z1088⟩,⟨(R u7 Z1996 7),Z5798,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3048 121),(R Z7264 u95 95),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4733 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1233,(R Z5273 u106 106),Z1233,Z1233⟩,⟨Z2232,Z6749,Z2232,Z2232⟩,⟨Z3506,(R Z7538 u95 95),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4815 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5410 u115 115),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2485,(R Z6879 u52 52),Z2485,Z2485⟩,⟨Z3760,(R Z7772 u95 95),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4014 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z973,Z4948,Z973,Z973⟩,⟨Z1871,Z5623,Z1871,Z1871⟩,⟨Z2907,Z7083,Z2907,Z2907⟩⟩,⟨⟨(R u7 Z303 7),Z4271,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1128 u94 94),(R Z5160 u115 115),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u36 Z2042 36),(R (R Z5853 u114 114) u115 115),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7295,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4752 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1288,Z5308,Z1288,Z1288⟩,⟨(R u36 Z2250 36),Z6795,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3570,(R Z7597 u95 95),Z3570,Z3570⟩⟩,⟨⟨Z774,(R (R Z4835 u12 12) u76 76),Z774,Z774⟩,⟨Z1574,(R Z5438 u115 115),Z1574,Z1574⟩,⟨(R u121 Z2550 121),Z6897,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3805,(R Z7793 u95 95),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4041 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1012,Z4972,Z1012,Z1012⟩,⟨Z1925,(R Z5714 u106 106),Z1925,Z1925⟩,⟨(R u57 Z2946 57),Z7153,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4408,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),Z5205,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2082 u100 100),Z6057,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3378,(R Z7435 u95 95),Z3378,Z3378⟩⟩,⟨⟨Z545,(R (R Z4771 u12 12) u76 76),Z545,Z545⟩,⟨Z1358,(R Z5334 u114 114),Z1358,Z1358⟩,⟨(R (R u109 Z2346 109) u125 125),Z6824,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3644,Z7624,Z3644,Z3644⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4869 u12 12) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1659,(R Z5476 u115 115),Z1659,Z1659⟩,⟨(R (R (R Z2715 u100 100) u114 114) u115 115),Z6932,(R (R (R Z2715 u100 100) u114 114) u115 115),(R (R (R Z2715 u100 100) u114 114) u115 115)⟩,⟨Z3854,Z7829,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z179,Z4130,Z179,Z179⟩,⟨Z1058,Z5060,Z1058,Z1058⟩,⟨Z1969,(R Z5759 u106 106),Z1969,Z1969⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7207,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4583 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1215,Z5232,Z1215,Z1215⟩,⟨Z2194,Z6714,Z2194,Z2194⟩,⟨Z3447,(R Z7481 u52 52),Z3447,Z3447⟩⟩,⟨⟨Z666,(R (R (R Z4794 u12 12) u76 76) u115 115),Z666,Z666⟩,⟨(R u28 Z1409 28),(R Z5373 u106 106),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2432,(R (R Z6854 u52 52) u95 95),Z2432,Z2432⟩,⟨Z3677,(R Z7698 u95 95),Z3677,Z3677⟩⟩,⟨⟨Z877,(R (R (R Z4895 u12 12) u76 76) u115 115),Z877,Z877⟩,⟨(R u36 Z1724 36),Z5503,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2769 u125 125),(R Z7004 u95 95),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3991 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z942,(R Z4932 u115 115),Z942,Z942⟩,⟨(R u36 Z1820 36),Z5570,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R Z2872 u115 115) u127 127),Z7056,(R (R Z2872 u115 115) u127 127),(R (R Z2872 u115 115) u127 127)⟩⟩,⟨⟨Z287,(R Z4231 u114 114),Z287,Z287⟩,⟨(R Z1101 u54 54),(R Z5097 u115 115),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u71 Z2012 71),(R Z5803 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7271,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4737 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),Z5283,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2236,Z6756,Z2236,Z2236⟩,⟨Z3524,Z7548,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4820 u12 12) u76 76) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 Z1510 62),Z5420,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2493,Z6884,Z2493,Z2493⟩,⟨Z3775,(R Z7777 u95 95),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4023 u12 12) u76 76),Z35,Z35⟩,⟨(R u28 Z981 28),Z4953,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1898,Z5636,Z1898,Z1898⟩,⟨Z2916,Z7100,Z2916,Z2916⟩⟩,⟨⟨(R u7 Z314 7),(R Z4292 u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1137 7),(R (R Z5178 u114 114) u115 115),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u36 Z2049 36),(R Z5858 u114 114),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3326,Z7302,Z3326,Z3326⟩⟩,⟨⟨(R Z491 u106 106),(R (R Z4757 u12 12) u76 76),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u28 Z1302 28),(R Z5317 u106 106),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u36 Z2259 36),Z6801,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3586,(R Z7602 u95 95),Z3586,Z3586⟩⟩,⟨⟨Z787,(R (R Z4852 u12 12) u76 76),Z787,Z787⟩,⟨(R u28 Z1611 28),(R Z5454 u106 106),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6901,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3826,(R Z7801 u52 52),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4056,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1020 u92 92),Z4980,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5738 u114 114) u115 115),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2951 121),Z7158,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4455,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1193,(R Z5212 u106 106),Z1193,Z1193⟩,⟨(R u121 Z2123 121),Z6154,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3386,(R Z7454 u95 95),Z3386,Z3386⟩⟩,⟨⟨Z628,(R (R (R Z4778 u12 12) u76 76) u114 114),Z628,Z628⟩,⟨(R (R Z1389 u92 92) u95 95),Z5338,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6831,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3651,(R Z7632 u52 52),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4873 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),(R Z5488 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2735,Z6939,Z2735,Z2735⟩,⟨Z3861,(R Z7849 u52 52),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4168 u114 114),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1072,Z5071,Z1072,Z1072⟩,⟨Z1974,(R Z5771 u106 106),Z1974,Z1974⟩,⟨Z3018,Z7221,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z363 71),(R Z4656 u115 115),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1221,Z5240,Z1221,Z1221⟩,⟨Z2210,Z6718,Z2210,Z2210⟩,⟨Z3458,Z7496,Z3458,Z3458⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4799 u12 12) u76 76),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u28 (R Z1418 u12 12) 28),(R Z5379 u106 106),(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨(R Z2452 u127 127),Z6859,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3710,(R Z7704 u95 95),Z3710,Z3710⟩⟩,⟨⟨Z885,(R (R Z4901 u12 12) u76 76),Z885,Z885⟩,⟨(R (R (R Z1759 u100 100) u106 106) u114 114),Z5514,(R (R (R Z1759 u100 100) u106 106) u114 114),(R (R (R Z1759 u100 100) u106 106) u114 114)⟩,⟨(R u126 Z2806 126),Z7011,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3998 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z964,Z4937,Z964,Z964⟩,⟨(R u36 Z1827 36),(R Z5579 u115 115),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2876 u115 115) u127 127),Z7063,(R (R Z2876 u115 115) u127 127),(R (R Z2876 u115 115) u127 127)⟩⟩,⟨⟨Z291,Z4240,Z291,Z291⟩,⟨Z1109,Z5116,Z1109,Z1109⟩,⟨(R u71 Z2019 71),Z5812,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3121 u92 92),Z7284,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4742 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),Z5295,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2240,(R Z6762 u52 52),Z2240,Z2240⟩,⟨Z3534,(R Z7569 u95 95),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4824 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u62 Z1518 62),(R Z5425 u114 114),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2503 u128 128),Z6888,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3782,(R Z7781 u95 95),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4028 u12 12) u76 76) u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z993 u52 52),Z4959,(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z1903,(R Z5643 u115 115),Z1903,Z1903⟩,⟨(R Z2925 u128 128),Z7121,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u71 Z318 71),Z4317,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),Z5193,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2070,(R Z5866 u115 115),Z2070,Z2070⟩,⟨Z3341,(R (R Z7368 u52 52) u95 95),Z3341,Z3341⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4762 u12 12) u76 76) u114 114),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5322 u115 115),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z6807,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3596,Z7607,Z3596,Z3596⟩⟩,⟨⟨Z799,(R (R Z4857 u12 12) u76 76),Z799,Z799⟩,⟨(R u28 Z1618 28),(R Z5466 u106 106),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨Z2632,Z6910,Z2632,Z2632⟩,⟨Z3830,(R Z7813 u52 52),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4096,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1027,(R Z4985 u114 114),Z1027,Z1027⟩,⟨Z1951,(R Z5743 u115 115),Z1951,Z1951⟩,⟨(R u121 Z2956 121),Z7173,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4539,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1203,(R Z5217 u115 115),Z1203,Z1203⟩,⟨Z2145,Z6357,Z2145,Z2145⟩,⟨Z3422,(R Z7458 u95 95),Z3422,Z3422⟩⟩,⟨⟨(R u109 Z635 109),(R (R Z4784 u12 12) u76 76),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u28 Z1395 28),Z5345,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2401,Z6836,Z2401,Z2401⟩,⟨Z3661,(R Z7656 u95 95),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4885 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),Z5492,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6957 u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4191,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,Z5077,Z1076,Z1076⟩,⟨(R u7 Z1981 7),(R (R Z5776 u106 106) u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),(R Z7229 u95 95),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4683 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1225,Z5244,Z1225,Z1225⟩,⟨Z2217,Z6733,Z2217,Z2217⟩,⟨Z3472,Z7514,Z3472,Z3472⟩⟩,⟨⟨Z696,(R (R Z4804 u12 12) u76 76),Z696,Z696⟩,⟨Z1449,Z5387,Z1449,Z1449⟩,⟨Z2463,Z6865,Z2463,Z2463⟩,⟨Z3716,Z7713,Z3716,Z3716⟩⟩,⟨⟨Z902,Z4908,Z902,Z902⟩,⟨(R (R Z1763 u106 106) u114 114),Z5518,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u126 Z2818 126),Z7018,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z3976 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3982 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z914 u114 114),Z4919,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1802,(R Z5548 u106 106),Z1802,Z1802⟩,⟨Z2829,Z7037,Z2829,Z2829⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4211,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,Z5088,Z1082,Z1082⟩,⟨(R u7 Z1992 7),(R Z5783 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),(R Z7261 u95 95),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z387,Z4712,Z387,Z387⟩,⟨Z1230,(R Z5270 u106 106),Z1230,Z1230⟩,⟨Z2224,Z6745,Z2224,Z2224⟩,⟨Z3501,(R Z7532 u95 95),Z3501,Z3501⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4810 u12 12) u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z5403 u114 114) u115 115),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨Z2481,Z6874,Z2481,Z2481⟩,⟨Z3756,(R Z7769 u95 95),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4010 u12 12) u76 76) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z970,Z4945,Z970,Z970⟩,⟨(R (R u36 Z1839 36) u52 52),(R (R Z5611 u106 106) u114 114),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7074,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z296,Z4255,Z296,Z296⟩,⟨(R Z1124 u94 94),(R Z5138 u106 106),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u36 Z2035 36),(R Z5844 u115 115),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u63 Z3231 63),Z7289,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4748 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1279 121),(R Z5304 u115 115),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2245,Z6780,Z2245,Z2245⟩,⟨Z3550,Z7585,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4832 u12 12) u76 76) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u63 Z1560 63),Z5434,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u57 Z2509 57),Z6894,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3789,(R Z7790 u95 95),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4036 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1006,Z4964,Z1006,Z1006⟩,⟨(R u109 Z1914 109),(R (R Z5711 u106 106) u114 114),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u57 Z2939 57),Z7147,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4371,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),Z5201,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2078 u100 100),Z6030,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3357,(R Z7402 u95 95),Z3357,Z3357⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4768 u12 12) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u28 Z1346 28),Z5329,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R u109 Z2342 109) u125 125),Z6815,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3617,Z7615,Z3617,Z3617⟩⟩,⟨⟨(R Z807 u76 76),(R (R (R Z4864 u12 12) u76 76) u106 106),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R Z5471 u106 106),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,⟨Z2710,Z6924,Z2710,Z2710⟩,⟨Z3839,(R Z7825 u52 52),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4124,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1051,Z5057,Z1051,Z1051⟩,⟨Z1962,(R (R Z5756 u106 106) u115 115),Z1962,Z1962⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7200 u52 52),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4568 u106 106) u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1209,(R Z5229 u114 114),Z1209,Z1209⟩,⟨(R Z2161 u46 46),(R Z6585 u95 95),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3443,(R Z7466 u52 52),Z3443,Z3443⟩⟩,⟨⟨Z654,(R (R Z4790 u12 12) u76 76),Z654,Z654⟩,⟨(R u28 Z1403 28),Z5350,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u109 Z2428 109),(R Z6850 u95 95),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3672,Z7668,Z3672,Z3672⟩⟩,⟨⟨Z859,(R (R (R Z4891 u12 12) u76 76) u114 114),Z859,Z859⟩,⟨Z1706,(R Z5499 u115 115),Z1706,Z1706⟩,⟨Z2761,Z6985,Z2761,Z2761⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3988 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z926,Z4924,Z926,Z926⟩,⟨(R (R Z1816 u100 100) u115 115),(R Z5566 u114 114),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R u63 Z2843 63),Z7052,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z268,Z4219,Z268,Z268⟩,⟨Z1093,Z5093,Z1093,Z1093⟩,⟨(R u7 Z1997 7),Z5799,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3060 121),Z7265,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4734 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1234,(R Z5274 u106 106),Z1234,Z1234⟩,⟨Z2233,Z6752,Z2233,Z2233⟩,⟨Z3515,Z7539,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4816 u12 12) u76 76) u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 Z1504 62),Z5413,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2487,Z6880,Z2487,Z2487⟩,⟨Z3761,(R Z7773 u95 95),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4016 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z975 28),Z4949,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1893 u45 45),(R Z5632 u114 114),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2910,Z7084,Z2910,Z2910⟩⟩,⟨⟨(R u7 Z304 7),Z4272,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,Z5163,Z1129,Z1129⟩,⟨Z2044,(R (R Z5854 u114 114) u115 115),Z2044,Z2044⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7298 u95 95),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z4753 u12 12) u76 76),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u28 Z1291 28),Z5310,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u36 Z2253 36),(R Z6797 u95 95),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3581,(R Z7598 u95 95),Z3581,Z3581⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4836 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1606,Z5439,Z1606,Z1606⟩,⟨(R u121 Z2551 121),Z6898,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3806,(R (R Z7796 u52 52) u95 95),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4042 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1015,Z4975,Z1015,Z1015⟩,⟨Z1928,(R Z5715 u106 106),Z1928,Z1928⟩,⟨(R u57 Z2947 57),Z7154,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4412,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),Z5206,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,(R Z6093 u52 52),Z2083,Z2083⟩,⟨Z3382,Z7437,Z3382,Z3382⟩⟩,⟨⟨Z599,(R (R (R Z4774 u12 12) u76 76) u106 106),Z599,Z599⟩,⟨Z1381,(R Z5335 u115 115),Z1381,Z1381⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z6827 u52 52),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3645,Z7627,Z3645,Z3645⟩⟩,⟨⟨Z811,(R (R (R Z4870 u12 12) u76 76) u114 114),Z811,Z811⟩,⟨(R u1 Z1663 1),Z5477,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2716 u100 100) u114 114) u115 115),Z6934,(R (R (R Z2716 u100 100) u114 114) u115 115),(R (R (R Z2716 u100 100) u114 114) u115 115)⟩,⟨Z3858,(R Z7830 u52 52),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4131,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1064,(R Z5063 u106 106),Z1064,Z1064⟩,⟨Z1971,(R (R Z5768 u106 106) u114 114),Z1971,Z1971⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7213 u52 52),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4584 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1217,Z5233,Z1217,Z1217⟩,⟨Z2196,Z6715,Z2196,Z2196⟩,⟨Z3454,Z7483,Z3454,Z3454⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z4795 u12 12) u76 76),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u28 Z1412 28),(R Z5375 u106 106),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2434,(R Z6855 u95 95),Z2434,Z2434⟩,⟨Z3691,(R Z7701 u95 95),Z3691,Z3691⟩⟩,⟨⟨Z879,(R (R (R Z4896 u12 12) u76 76) u115 115),Z879,Z879⟩,⟨(R u36 Z1726 36),Z5510,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2770 u125 125),(R Z7005 u95 95),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3992 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z943,Z4933,Z943,Z943⟩,⟨(R u36 Z1822 36),(R Z5574 u114 114),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2873 u115 115) u127 127),(R Z7059 u95 95),(R (R Z2873 u115 115) u127 127),(R (R Z2873 u115 115) u127 127)⟩⟩,⟨⟨Z288,(R Z4232 u114 114),Z288,Z288⟩,⟨(R Z1102 u54 54),Z5100,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u71 Z2013 71),(R Z5804 u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3105,Z7273,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4738 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),(R Z5292 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2237,Z6757,Z2237,Z2237⟩,⟨Z3527,Z7549,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4821 u12 12) u76 76) u115 115),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 Z1513 62),(R Z5421 u106 106),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2495,Z6885,Z2495,Z2495⟩,⟨Z3776,(R Z7778 u95 95),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4024 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z982,Z4955,Z982,Z982⟩,⟨(R u109 Z1899 109),(R Z5639 u114 114),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2917,(R Z7105 u52 52),Z2917,Z2917⟩⟩,⟨⟨(R u7 Z315 7),Z4299,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),(R Z5183 u115 115),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2054,(R Z5860 u114 114),Z2054,Z2054⟩,⟨Z3331,(R Z7330 u52 52),Z3331,Z3331⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R (R (R Z4758 u12 12) u76 76) u106 106),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨Z1305,Z5318,Z1305,Z1305⟩,⟨Z2274,Z6802,Z2274,Z2274⟩,⟨Z3589,(R (R Z7603 u52 52) u95 95),Z3589,Z3589⟩⟩,⟨⟨Z788,(R (R (R Z4853 u12 12) u76 76) u114 114),Z788,Z788⟩,⟨(R u28 Z1612 28),(R Z5458 u114 114),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6903,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3827,Z7802,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4080,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1021 u92 92),(R Z4981 u106 106),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5739 u114 114),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2952 121),Z7163,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4516 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1195,Z5213,Z1195,Z1195⟩,⟨(R u121 Z2125 121),(R Z6162 u52 52),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3388,(R Z7455 u95 95),Z3388,Z3388⟩⟩,⟨⟨(R u109 Z629 109),(R (R (R Z4779 u12 12) u76 76) u115 115),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R Z1390 u92 92) u95 95),Z5341,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u126 Z2388 126),Z6832,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3653,Z7639,Z3653,Z3653⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4874 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),(R Z5489 u115 115),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6941,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3862,(R Z7851 u52 52),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4170 u115 115),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1073,Z5073,Z1073,Z1073⟩,⟨Z1975,(R Z5772 u106 106),Z1975,Z1975⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7223,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z364 71),Z4659,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1222,(R Z5241 u114 114),Z1222,Z1222⟩,⟨Z2213,(R Z6722 u95 95),Z2213,Z2213⟩,⟨Z3469,Z7498,Z3469,Z3469⟩⟩,⟨⟨Z679,(R (R Z4800 u12 12) u76 76),Z679,Z679⟩,⟨(R u28 (R Z1419 u12 12) 28),(R Z5380 u106 106),(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨Z2454,(R Z6861 u52 52),Z2454,Z2454⟩,⟨Z3712,Z7705,Z3712,Z3712⟩⟩,⟨⟨Z892,Z4904,Z892,Z892⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5515 u114 114),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u126 Z2807 126),Z7012,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3999 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z966 u115 115),Z4938,(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u36 Z1829 36),Z5582,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R Z2877 u115 115) u127 127),Z7067,(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩⟩,⟨⟨Z292,Z4243,Z292,Z292⟩,⟨Z1114,(R Z5117 u106 106),Z1114,Z1114⟩,⟨(R u71 Z2021 71),(R (R Z5838 u114 114) u115 115),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3123 u92 92) u128 128),(R Z7285 u52 52),(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4744 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),(R (R Z5298 u114 114) u115 115),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2241,Z6764,Z2241,Z2241⟩,⟨Z3545,(R Z7576 u52 52),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4827 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u62 Z1519 62),(R Z5426 u115 115),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2504 u128 128),Z6889,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3783,(R (R Z7785 u52 52) u95 95),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4030 u12 12) u76 76) u115 115),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z997,(R Z4960 u114 114),Z997,Z997⟩,⟨(R u109 Z1905 109),(R Z5644 u115 115),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2926 u128 128),Z7124,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u71 Z319 71),Z4319,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),Z5194,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2071,Z5869,Z2071,Z2071⟩,⟨Z3351,(R Z7375 u52 52),Z3351,Z3351⟩⟩,⟨⟨Z519,(R (R (R Z4763 u12 12) u76 76) u115 115),Z519,Z519⟩,⟨(R (R Z1337 u92 92) u94 94),Z5323,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6810,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3606,Z7608,Z3606,Z3606⟩⟩,⟨⟨Z800,(R (R (R Z4859 u12 12) u76 76) u106 106),Z800,Z800⟩,⟨(R u28 Z1623 28),(R (R Z5467 u106 106) u114 114),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R Z2634 u52 52),Z6918,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3831,Z7814,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4107,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,(R Z4986 u115 115),Z1032,Z1032⟩,⟨Z1953,(R Z5745 u115 115),Z1953,Z1953⟩,⟨(R u121 Z2957 121),(R Z7179 u95 95),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4540,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1204,Z5222,Z1204,Z1204⟩,⟨Z2151,(R Z6394 u52 52),Z2151,Z2151⟩,⟨Z3424,(R (R Z7459 u52 52) u95 95),Z3424,Z3424⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4785 u12 12) u76 76),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u28 Z1396 28),(R Z5346 u114 114),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u63 Z2407 63),(R Z6837 u52 52),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3663,(R (R Z7658 u52 52) u95 95),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4886 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),(R (R Z5494 u114 114) u115 115),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2746,(R Z6969 u52 52),Z2746,Z2746⟩,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4192,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R Z5078 u106 106),Z1077,Z1077⟩,⟨(R u7 Z1984 7),(R (R Z5777 u106 106) u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7239 u95 95),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4687 u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1226,Z5245,Z1226,Z1226⟩,⟨Z2219,Z6734,Z2219,Z2219⟩,⟨Z3473,Z7515,Z3473,Z3473⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4806 u12 12) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1461,Z5388,Z1461,Z1461⟩,⟨Z2472,Z6866,Z2472,Z2472⟩,⟨Z3718,Z7714,Z3718,Z3718⟩⟩,⟨⟨Z904,Z4910,Z904,Z904⟩,⟨(R (R (R Z1764 u100 100) u106 106) u114 114),Z5519,(R (R (R Z1764 u100 100) u106 106) u114 114),(R (R (R Z1764 u100 100) u106 106) u114 114)⟩,⟨(R Z2821 u114 114),(R Z7020 u52 52),(R Z2821 u114 114),(R Z2821 u114 114)⟩,(R (R Z3977 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3984 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z915 u114 114),Z4921,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1813 u100 100),(R Z5549 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2830 63),Z7040,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4212,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1084,Z5089,Z1084,Z1084⟩,⟨(R u7 Z1993 7),(R Z5784 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3034 57),(R Z7262 u95 95),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4716,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1231,(R (R Z5271 u106 106) u114 114),Z1231,Z1231⟩,⟨Z2225,Z6747,Z2225,Z2225⟩,⟨Z3503,(R Z7534 u95 95),Z3503,Z3503⟩⟩,⟨⟨Z705,(R (R Z4811 u12 12) u76 76),Z705,Z705⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z5406 u114 114),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨Z2482,(R Z6876 u52 52),Z2482,Z2482⟩,⟨Z3758,(R Z7770 u95 95),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4011 u12 12) u76 76) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z971,(R Z4946 u114 114),Z971,Z971⟩,⟨(R (R u36 Z1842 36) u52 52),(R (R Z5612 u106 106) u115 115),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7075,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z297,Z4260,Z297,Z297⟩,⟨(R Z1126 u94 94),(R Z5142 u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2038,(R Z5845 u115 115),Z2038,Z2038⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7293,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z472,(R (R Z4749 u12 12) u76 76),Z472,Z472⟩,⟨(R u121 Z1280 121),(R Z5305 u115 115),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u36 Z2247 36),(R Z6784 u95 95),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3566,(R Z7586 u52 52),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4833 u12 12) u76 76) u115 115),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u63 Z1563 63),Z5436,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u57 Z2512 57),Z6895,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3801,(R Z7791 u95 95),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4038 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1008,Z4966,Z1008,Z1008⟩,⟨Z1920,(R (R Z5712 u106 106) u115 115),Z1920,Z1920⟩,⟨(R u57 Z2940 57),Z7148,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4383 u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),(R Z5202 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2079 u100 100),Z6041,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3373,(R Z7421 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4769 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u28 Z1347 28),(R Z5330 u106 106),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z6816 u52 52),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3619,(R Z7621 u52 52),Z3619,Z3619⟩⟩,⟨⟨Z808,(R (R (R Z4865 u12 12) u76 76) u106 106),Z808,Z808⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z5474,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u115 115),Z6925,(R (R (R Z2713 u100 100) u114 114) u115 115),(R (R (R Z2713 u100 100) u114 114) u115 115)⟩,⟨Z3840,Z7827,Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z141,Z4127,Z141,Z141⟩,⟨Z1053,Z5058,Z1053,Z1053⟩,⟨Z1965,(R Z5757 u106 106),Z1965,Z1965⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7203,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4575 u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1210,(R Z5230 u115 115),Z1210,Z1210⟩,⟨(R Z2162 u46 46),(R Z6709 u52 52),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3445,Z7470,Z3445,Z3445⟩⟩,⟨⟨Z657,(R (R Z4792 u12 12) u76 76),Z657,Z657⟩,⟨(R u28 Z1405 28),(R Z5363 u106 106),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u109 Z2429 109),(R Z6851 u95 95),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3674,(R Z7683 u52 52),Z3674,Z3674⟩⟩,⟨⟨Z864,(R (R (R Z4892 u12 12) u76 76) u114 114),Z864,Z864⟩,⟨Z1712,(R Z5500 u115 115),Z1712,Z1712⟩,⟨(R Z2766 u125 125),Z6988,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3989 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z938,(R Z4927 u106 106),Z938,Z938⟩,⟨(R Z1817 u115 115),Z5568,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z2854,Z7054,Z2854,Z2854⟩⟩,⟨⟨Z269,Z4227,Z269,Z269⟩,⟨(R Z1098 u54 54),Z5095,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u71 Z2007 71),Z5800,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3069 u115 115) u127 127),Z7267,(R (R Z3069 u115 115) u127 127),(R (R Z3069 u115 115) u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4735 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,(R Z5275 u106 106),Z1235,Z1235⟩,⟨Z2234,Z6753,Z2234,Z2234⟩,⟨Z3517,Z7541,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4817 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 Z1507 62),Z5415,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2489,(R Z6881 u52 52),Z2489,Z2489⟩,⟨Z3762,(R (R Z7774 u52 52) u95 95),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4021 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z976,Z4950,Z976,Z976⟩,⟨Z1894,(R Z5633 u115 115),Z1894,Z1894⟩,⟨Z2911,Z7087,Z2911,Z2911⟩⟩,⟨⟨(R u7 Z305 7),Z4288,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R Z5173 u115 115),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u36 Z2047 36),(R (R Z5855 u114 114) u115 115),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3318,Z7299,Z3318,Z3318⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R (R Z4754 u12 12) u76 76),(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨(R u28 Z1299 28),Z5313,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2254,Z6798,Z2254,Z2254⟩,⟨Z3583,(R Z7599 u95 95),Z3583,Z3583⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4849 u12 12) u76 76) u106 106),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u28 Z1607 28),Z5440,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R (R Z2556 u114 114) u115 115),(R Z6899 u52 52),(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,⟨Z3808,Z7798,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4044 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1017 u92 92),Z4976,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1931,(R Z5719 u114 114),Z1931,Z1931⟩,⟨(R (R u57 Z2948 57) u61 61),Z7155,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),Z4415,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1177 u95 95),Z5208,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u57 Z2086 57),Z6114,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3384,Z7440,Z3384,Z3384⟩⟩,⟨⟨Z620,(R (R Z4775 u12 12) u76 76),Z620,Z620⟩,⟨Z1387,Z5336,Z1387,Z1387⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6828,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3647,(R Z7628 u52 52),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4871 u12 12) u76 76) u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1666 1),Z5478,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2718 u100 100) u114 114),(R Z6937 u95 95),(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z3859,(R Z7844 u52 52),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4139,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1067,(R Z5068 u115 115),Z1067,Z1067⟩,⟨Z1972,(R (R Z5769 u106 106) u115 115),Z1972,Z1972⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7218 u95 95),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4651 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1219,Z5236,Z1219,Z1219⟩,⟨Z2198,Z6716,Z2198,Z2198⟩,⟨Z3455,(R Z7484 u52 52),Z3455,Z3455⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4796 u12 12) u76 76),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u28 (R Z1415 u12 12) 28),(R (R Z5376 u106 106) u114 114),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R u109 Z2438 109),Z6856,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3707,(R Z7702 u95 95),Z3707,Z3707⟩⟩,⟨⟨Z882,(R (R Z4898 u12 12) u76 76),Z882,Z882⟩,⟨(R u36 Z1728 36),(R Z5511 u106 106),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R Z2771 u125 125),(R (R Z7007 u52 52) u95 95),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3994 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z945,Z4934,Z945,Z945⟩,⟨(R u36 Z1823 36),(R Z5575 u114 114),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R Z2874 u115 115),Z7060,(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨Z289,(R Z4236 u115 115),Z289,Z289⟩,⟨Z1103,Z5102,Z1103,Z1103⟩,⟨(R u71 Z2016 71),(R Z5807 u115 115),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3119 u92 92) u128 128),Z7274,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4740 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1265 121),(R Z5293 u115 115),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2238,Z6759,Z2238,Z2238⟩,⟨Z3531,Z7557,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4822 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u62 Z1515 62),Z5422,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2498,Z6886,Z2498,Z2498⟩,⟨Z3778,(R Z7779 u95 95),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4026 u12 12) u76 76) u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z984 28),(R Z4956 u106 106),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1900,(R Z5640 u114 114),Z1900,Z1900⟩,⟨Z2920,Z7110,Z2920,Z2920⟩⟩,⟨⟨(R u7 Z316 7),Z4303,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),(R Z5185 u115 115),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2058,(R Z5863 u115 115),Z2058,Z2058⟩,⟨Z3335,(R Z7366 u95 95),Z3335,Z3335⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4759 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1313,Z5320,Z1313,Z1313⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),Z6803,(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨Z3591,(R Z7604 u95 95),Z3591,Z3591⟩⟩,⟨⟨Z794,(R (R (R Z4854 u12 12) u76 76) u115 115),Z794,Z794⟩,⟨Z1614,(R Z5459 u115 115),Z1614,Z1614⟩,⟨(R Z2585 u54 54),Z6905,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3828,Z7808,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4083 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1022 u92 92),Z4982,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5740 u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2953 121),Z7167,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4528,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1197,Z5215,Z1197,Z1197⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6245,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3390,(R Z7456 u95 95),Z3390,Z3390⟩⟩,⟨⟨Z631,(R (R Z4781 u12 12) u76 76),Z631,Z631⟩,⟨(R Z1391 u92 92),(R Z5342 u106 106),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u126 Z2390 126),Z6834,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3656,(R Z7652 u95 95),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4883 u12 12) u76 76) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),Z5490,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6951,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3863,(R Z7852 u52 52),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4176,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1074,Z5074,Z1074,Z1074⟩,⟨Z1976,(R (R (R Z5774 u106 106) u114 114) u115 115),Z1976,Z1976⟩,⟨(R u57 Z3020 57),(R Z7225 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4660,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1223,(R Z5242 u115 115),Z1223,Z1223⟩,⟨Z2214,(R Z6729 u52 52),Z2214,Z2214⟩,⟨Z3470,(R Z7499 u52 52),Z3470,Z3470⟩⟩,⟨⟨Z683,(R (R Z4802 u12 12) u76 76),Z683,Z683⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5383,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2459,Z6862,Z2459,Z2459⟩,⟨Z3713,Z7707,Z3713,Z3713⟩⟩,⟨⟨Z895,Z4906,Z895,Z895⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5516 u115 115),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u126 Z2812 126),(R Z7014 u52 52),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z3974 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4006 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z967 u115 115),Z4939,(R Z967 u115 115),(R Z967 u115 115)⟩,⟨(R u36 Z1831 36),Z5584,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2878,Z7068,Z2878,Z2878⟩⟩,⟨⟨Z293,Z4244,Z293,Z293⟩,⟨Z1115,Z5118,Z1115,Z1115⟩,⟨(R u71 Z2022 71),(R Z5839 u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z7286,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z436,(R (R (R Z4745 u12 12) u76 76) u114 114),Z436,Z436⟩,⟨(R u121 Z1274 121),(R Z5300 u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2242,Z6767,Z2242,Z2242⟩,⟨Z3546,Z7580,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4828 u12 12) u76 76) u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u62 Z1520 62),Z5429,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2505 u128 128),Z6890,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3784,(R Z7787 u95 95),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4031 u12 12) u76 76) u115 115),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z999,(R Z4961 u115 115),Z999,Z999⟩,⟨(R u109 Z1908 109),(R Z5645 u115 115),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R Z2928 u128 128),(R Z7137 u95 95),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z4334,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),Z5195,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2072,(R Z6021 u52 52),Z2072,Z2072⟩,⟨Z3352,(R Z7381 u52 52),Z3352,Z3352⟩⟩,⟨⟨Z535,(R (R Z4764 u12 12) u76 76),Z535,Z535⟩,⟨(R Z1339 u94 94),Z5324,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),Z6811,(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨Z3609,(R Z7610 u52 52),Z3609,Z3609⟩⟩,⟨⟨Z804,(R (R (R Z4861 u12 12) u76 76) u106 106),Z804,Z804⟩,⟨(R Z1630 u64 64),(R (R Z5468 u106 106) u115 115),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R Z2635 u52 52),Z6919,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3833,Z7822,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4112,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,Z4988,Z1044,Z1044⟩,⟨Z1954,Z5748,Z1954,Z1954⟩,⟨(R u121 Z2961 121),Z7185,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4548,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1205,Z5224,Z1205,Z1205⟩,⟨(R Z2157 u46 46),(R Z6457 u95 95),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3425,(R Z7460 u95 95),Z3425,Z3425⟩⟩,⟨⟨Z646,(R (R Z4786 u12 12) u76 76),Z646,Z646⟩,⟨(R u28 Z1398 28),(R Z5347 u115 115),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u63 Z2411 63),Z6838,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3665,(R Z7659 u95 95),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4887 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1701 65),(R Z5495 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2755,Z6974,Z2755,Z2755⟩,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4199,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1078,Z5079,Z1078,Z1078⟩,⟨(R u7 Z1986 7),(R (R Z5779 u106 106) u115 115),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7257 u95 95),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4688 u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1227,(R Z5258 u106 106),Z1227,Z1227⟩,⟨Z2220,Z6740,Z2220,Z2220⟩,⟨Z3491,Z7517,Z3491,Z3491⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R Z4807 u12 12) u76 76) u114 114),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1469 u61 61),(R Z5398 u115 115),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6867 u52 52),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3719,Z7723,Z3719,Z3719⟩⟩,⟨⟨Z907,(R Z4911 u106 106),Z907,Z907⟩,⟨Z1765,(R Z5544 u106 106),Z1765,Z1765⟩,⟨Z2825,Z7023,Z2825,Z2825⟩,(R (R Z3978 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29909 ok29909)
