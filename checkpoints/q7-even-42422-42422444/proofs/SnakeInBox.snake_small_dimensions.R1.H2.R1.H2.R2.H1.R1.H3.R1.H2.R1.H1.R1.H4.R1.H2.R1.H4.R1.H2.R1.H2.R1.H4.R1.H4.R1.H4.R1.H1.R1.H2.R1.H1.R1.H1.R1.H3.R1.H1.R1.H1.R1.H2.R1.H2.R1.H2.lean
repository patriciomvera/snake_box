import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s23011 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7084324429206577840156) (lf 155653) (lf 155653)) (node (lf 1369129474381414416) (lf 8265006136212335362102) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 12765696389844702937114) (lf 1130507971483648042) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3547567)) (node (node (lf 3288473613) (lf 117659824472116) (lf 3288473613) (lf 3288473613)) (node (lf 94905178124558541550665754) (lf 7896161332227578953792) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 128108608413863) (lf 8781397851398063046664) (lf 128108608413863) (lf 128108608413863)) (lf 3506557)) (node (node (lf 10268868744) (lf 16643981402) (lf 10268868744) (lf 10268868744)) (node (lf 15436669122) (lf 1117015860944044122) (lf 15436669122) (lf 15436669122)) (node (lf 16175145137) (lf 891820483057057824) (lf 16175145137) (lf 16175145137)) (lf 918839882200645643)) (node (node (lf 3422904355) (lf 1116987273641803820) (lf 3422904355) (lf 3422904355)) (node (lf 12544308434414017740820) (lf 1130534357749841932) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 69826975227999) (lf 774702707247513624))) (node (node (node (lf 872488965) (lf 8264961085922410414108) (lf 872488965) (lf 872488965)) (node (lf 12148170899) (lf 1008906378532306998) (lf 12148170899) (lf 12148170899)) (node (lf 69825364451415) (lf 1044931878828441648) (lf 69825364451415) (lf 69825364451415)) (lf 3424599)) (node (node (lf 29139004497941) (lf 12214681654) (lf 29139004497941) (lf 29139004497941)) (node (lf 69823350956087) (lf 9150593972437638709312) (lf 69823350956087) (lf 69823350956087)) (node (lf 61030211084387) (lf 7010429357724455305228) (lf 61030211084387) (lf 61030211084387)) (lf 864776894657298443)) (node (node (lf 10470252690) (lf 16644030584) (lf 10470252690) (lf 10470252690)) (node (lf 58829979623499) (lf 126452293779558) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056419) (lf 8781695110963702595632) (lf 2056419) (lf 2056419)) (lf 116556688949259)) (node (node (lf 810742502000967812) (lf 98964502691892) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 103367511432038939215151174) (lf 138000118136854) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260681) (lf 7822284261949826400280))) (node (node (node (lf 319495) (lf 8265006121918684200988) (lf 319495) (lf 319495)) (node (lf 4228309031) (lf 1008911876090232890) (lf 4228309031) (lf 4228309031)) (node (lf 193520556769312) (lf 1130525565414785092) (lf 193520556769312) (lf 193520556769312)) (lf 3457383)) (node (node (lf 117110136348821) (lf 12885639232) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953567408) (lf 1035940072937799756) (lf 12953567408) (lf 12953567408)) (node (lf 7315742797) (lf 8191327223218675843084) (lf 7315742797) (lf 7315742797)) (lf 15435874315)) (node (node (lf 121506572230797) (lf 8855256905078282829868) (lf 121506572230797) (lf 121506572230797)) (node (lf 12249124496039062568972) (lf 138003608412254) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523800663) (lf 8781650087062056714310) (lf 8523800663) (lf 8523800663)) (lf 7526974227183351070744)) (node (node (lf 1417261) (lf 8265096207105371308084) (lf 1417261) (lf 1417261)) (node (lf 8120901719) (lf 1130512368456482842) (lf 8120901719) (lf 8120901719)) (lf 3375389) (lf 963853889181499416))) (node (node (node (lf 81000833945388945089052676) (lf 105564659515436) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4362526745) (lf 126450951569466) (lf 4362526745) (lf 4362526745)) (node (lf 15906414757) (lf 666607513118081032) (lf 15906414757) (lf 15906414757)) (lf 3359091)) (node (node (lf 13745439023113) (lf 123159530176596) (lf 13745439023113) (lf 13745439023113)) (node (lf 8338874188302428700867) (lf 1080981565830021206) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69826438324303) (lf 972868784883023894) (lf 69826438324303) (lf 69826438324303)) (lf 1080962874132037643)) (node (node (lf 53328528793629) (lf 7822338316140471222316) (lf 53328528793629) (lf 53328528793629)) (node (lf 1835212) (lf 1130534357481406472) (lf 1835212) (lf 1835212)) (lf 16712122600) (lf 10201284632)) (node (node (lf 1062944631225090188) (lf 98964503085108) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 136903762043033) (lf 1130496975964553252) (lf 136903762043033) (lf 136903762043033)) (lf 3457325) (lf 100066027552796)))) (node (node (node (node (lf 286739) (lf 8855211860285916020764) (lf 286739) (lf 286739)) (node (lf 12953460909) (lf 864791192469504054) (lf 12953460909) (lf 12953460909)) (node (lf 15101305037) (lf 1130522265135022122) (lf 15101305037) (lf 15101305037)) (lf 3375437)) (node (node (lf 1204243) (lf 12080463924) (lf 1204243) (lf 1204243)) (node (lf 4094124085) (lf 9150539929242110165056) (lf 4094124085) (lf 4094124085)) (node (lf 9076843046387410583718) (lf 7969849198544423469064) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408255)) (node (node (lf 14496768136) (lf 131956428636256) (lf 14496768136) (lf 14496768136)) (node (lf 7047012421) (lf 126452293746778) (lf 7047012421) (lf 7047012421)) (node (lf 1007735) (lf 7969849213937586257956) (lf 1007735) (lf 1007735)) (lf 1008911876090232843)) (node (node (lf 12013838499) (lf 7084369478396991160372) (lf 12013838499) (lf 12013838499)) (node (lf 117112149942421) (lf 1130494775867523092) (lf 117112149942421) (lf 117112149942421)) (lf 14093884496544902529118) (lf 8264952076524132401176))) (node (node (node (lf 9463472261) (lf 819740902544556060) (lf 9463472261) (lf 9463472261)) (node (lf 3557187605) (lf 100064014581814) (lf 3557187605) (lf 3557187605)) (node (lf 69825364418591) (lf 891817187676307518) (lf 69825364418591) (lf 69825364418591)) (lf 3440987)) (node (node (lf 86321931657363) (lf 12885426234) (lf 86321931657363) (lf 86321931657363)) (node (lf 11732696719070832541726) (lf 105561572851776) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 59930564976683) (lf 7010456379322219577356) (lf 59930564976683) (lf 59930564976683)) (lf 1008892084880637963)) (node (node (lf 1286173) (lf 7822230229749414133804) (lf 1286173) (lf 1286173)) (node (lf 99740291179273090748661770) (lf 1117024657037197418) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1859763) (lf 8781532989073698357310) (lf 1859763) (lf 1859763)) (lf 117656200593419)) (node (node (lf 1324114369164140550) (lf 864790090541957172) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 135804250415303) (lf 138001460477974) (lf 135804250415303) (lf 135804250415303)) (lf 3162383) (lf 9150449835259330035736))) (node (node (node (lf 10201669764) (lf 9150503880653881835548) (lf 10201669764) (lf 10201669764)) (node (lf 34638307680295) (lf 105561572507706) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101305049) (lf 1130522267014070342) (lf 15101305049) (lf 15101305049)) (lf 3457387)) (node (node (lf 7822230220957885309074) (lf 131954281152576) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1597507) (lf 1080976069211586636) (lf 1597507) (lf 1597507)) (node (lf 7315497005) (lf 7305604288900155785236) (lf 7315497005) (lf 7315497005)) (lf 16643981323)) (node (node (lf 990878240020267148) (lf 954857684640153644) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 112713566560397) (lf 1130488177992351752) (lf 112713566560397) (lf 112713566560397)) (lf 7986667575) (lf 8486204919017992585240)) (node (node (lf 26941055082509) (lf 963869282344288308) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526963769429) (lf 1130531060154433562) (lf 66526963769429) (lf 66526963769429)) (lf 3522845) (lf 963853891597418520))) (node (node (node (lf 112711552966797) (lf 11543461932) (lf 112711552966797) (lf 112711552966797)) (node (lf 8120705077) (lf 8456585274) (lf 8120705077) (lf 8120705077)) (node (lf 129757540286628) (lf 855758700152012808) (lf 129757540286628) (lf 129757540286628)) (lf 3408249)) (node (node (lf 48930482233367) (lf 136353669906516) (lf 48930482233367) (lf 48930482233367)) (node (lf 13758931139) (lf 8855446079352376918102) (lf 13758931139) (lf 13758931139)) (node (lf 16175194343) (lf 891797393312579610) (lf 16175194343) (lf 16175194343)) (lf 864791188308672523)) (node (node (lf 53330676293661) (lf 918828890439909420) (lf 53330676293661) (lf 53330676293661)) (node (lf 5839167571) (lf 137998104789004) (lf 5839167571) (lf 5839167571)) (lf 2056315) (lf 131951596797976)) (node (node (lf 1564849) (lf 954863182198292534) (lf 1564849) (lf 1564849)) (node (lf 136904298930329) (lf 1130496976098770982) (lf 136904298930329) (lf 136904298930329)) (lf 3522869) (lf 116558702215196)))) (node (node (node (node (lf 1204357) (lf 7084360458003596869660) (lf 1204357) (lf 1204357)) (node (lf 131954281685164) (lf 9150503894947532996662) (lf 131954281685164) (lf 131954281685164)) (node (lf 14832738461) (lf 855780694075883568) (lf 14832738461) (lf 14832738461)) (lf 3490125)) (node (node (lf 3422773267) (lf 12214288438) (lf 3422773267) (lf 3422773267)) (node (lf 4362575917) (lf 8486466149786613104704) (lf 4362575917) (lf 4362575917)) (node (lf 7584161895) (lf 7969876220142187741192) (lf 7584161895) (lf 7584161895)) (lf 3539327)) (node (node (lf 50031738724379) (lf 131956831289446) (lf 50031738724379) (lf 50031738724379)) (node (lf 7047012361) (lf 131949851967578) (lf 7047012361) (lf 7047012361)) (node (lf 1007699) (lf 8560145025396877279270) (lf 1007699) (lf 1007699)) (lf 112156226453515)) (node (node (lf 10773132750418740527108) (lf 819754094268170292) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 121510330671253) (lf 1130512368053829652) (lf 121510330671253) (lf 121510330671253)) (lf 3195139) (lf 7896026202248525037592))) (node (node (node (lf 10000375941) (lf 85767947239452) (lf 10000375941) (lf 10000375941)) (node (lf 12148162724) (lf 1080963973644107830) (lf 12148162724) (lf 12148162724)) (node (lf 15034212566) (lf 1130522266477199422) (lf 15034212566) (lf 15034212566)) (lf 3277151)) (node (node (lf 117110136283283) (lf 15435874362) (lf 117110136283283) (lf 117110136283283)) (node (lf 35738356260913) (lf 8855392030659290234956) (lf 35738356260913) (lf 35738356260913)) (node (lf 58830516477995) (lf 8781343810401557757964) (lf 58830516477995) (lf 58830516477995)) (lf 11543085067)) (node (node (lf 15944730714125) (lf 810742498040643628) (lf 15944730714125) (lf 15944730714125)) (node (lf 13691871426) (lf 137998105485324) (lf 13691871426) (lf 13691871426)) (node (lf 958549) (lf 7969903271426765963326) (lf 958549) (lf 958549)) (lf 8456454155)) (node (node (lf 126456052375714) (lf 8855301945472603127860) (lf 126456052375714) (lf 126456052375714)) (node (lf 1108007568553951430) (lf 138003608223766) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3293455) (lf 8265060162915189489688))) (node (node (node (lf 221195) (lf 1116978477548650524) (lf 221195) (lf 221195)) (node (lf 1107989974220161190) (lf 1035944469373550650) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1892579) (lf 1130522267282505802) (lf 1892579) (lf 1892579)) (lf 3285391)) (node (node (lf 47832447000599) (lf 13690945612) (lf 47832447000599) (lf 47832447000599)) (node (lf 6644392003) (lf 1035944469373599828) (lf 6644392003) (lf 6644392003)) (node (lf 1941709) (lf 855768595756695574) (lf 1941709) (lf 1941709)) (lf 864785690750451723)) (node (node (lf 4228128799) (lf 94566456180780) (lf 4228128799) (lf 4228128799)) (node (lf 5302214727) (lf 1130496974085505032) (lf 5302214727) (lf 5302214727)) (lf 16577781975) (lf 94568200896536)) (node (node (lf 97318390292645) (lf 963869284760207412) (lf 97318390292645) (lf 97318390292645)) (node (lf 8120967257) (lf 138000520839200) (lf 8120967257) (lf 8120967257)) (lf 3309861) (lf 9150593950447406153752))) (node (node (node (lf 112161730035853) (lf 131952938975276) (lf 112161730035853) (lf 112161730035853)) (node (lf 1405189058061565976) (lf 7822338327135587500096) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 61029942616103) (lf 1044909887320145928) (lf 61029942616103) (lf 61029942616103)) (lf 3506553)) (node (node (lf 18143619751945) (lf 126458199326806) (lf 18143619751945) (lf 18143619751945)) (node (lf 13758931077) (lf 1035945570495938646) (lf 13758931077) (lf 13758931077)) (node (lf 1657386792662171752) (lf 855775192826560544) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 105557411708939)) (node (node (lf 87046201075363972919820304) (lf 963864884297777196) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14295916739) (lf 792710508083281932) (lf 14295916739) (lf 14295916739)) (lf 1007675) (lf 7822194189957278826520)) (node (node (lf 1958059) (lf 100062672142390) (lf 1958059) (lf 1958059)) (node (lf 1117015867454570648) (lf 1130507971215212582) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3391803) (lf 126454307012636)))) (node (node (node (node (lf 1597587) (lf 810733703289798684) (lf 1597587) (lf 1597587)) (node (lf 3959873587) (lf 9150539923744552026166) (lf 3959873587) (lf 3959873587)) (node (lf 53332690034767) (lf 1130514568956166192) (lf 53332690034767) (lf 53332690034767)) (lf 3473749)) (node (node (lf 14161191059) (lf 117659958689846) (lf 14161191059) (lf 14161191059)) (node (lf 4094009373) (lf 105560230543424) (lf 4094009373) (lf 4094009373)) (node (lf 16712016103) (lf 8560181037701221892104) (lf 16712016103) (lf 16712016103)) (lf 83571339624459)) (node (node (lf 85232590831888008332066826) (lf 16643981418) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7047159817) (lf 9150666047623862812768) (lf 7047159817) (lf 7047159817)) (node (lf 2056439) (lf 8191327239711350259754) (lf 2056439) (lf 2056439)) (lf 112158642372619)) (node (node (lf 99517413499013) (lf 819754096684089396) (lf 99517413499013) (lf 99517413499013)) (node (lf 990909030104334484) (lf 137999044263958) (lf 990909030104334484) (lf 990909030104334484)) (lf 3482023) (lf 819738703521300504))) (node (node (node (lf 13221666949) (lf 85770363158556) (lf 13221666949) (lf 13221666949)) (node (lf 1499191) (lf 1116992771602710582) (lf 1499191) (lf 1499191)) (node (lf 1843297) (lf 1130534361105285182) (lf 1843297) (lf 1843297)) (lf 3440993)) (node (node (lf 99516071190661) (lf 1032250) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362575921) (lf 1035940071327088716) (lf 4362575921) (lf 4362575921)) (node (lf 109412288167125515646877738) (lf 7453340366678639755276) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 13690830859)) (node (node (lf 10478020867438799962132) (lf 819749694074175532) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1679437) (lf 137999716098084) (lf 1679437) (lf 1679437)) (node (lf 8121147495) (lf 8560181070686570725444) (lf 8121147495) (lf 8121147495)) (lf 136347495776267)) (node (node (lf 10994736873683535806474) (lf 8855355988668131672116) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 66526426882133) (lf 1130496975293464602) (lf 66526426882133) (lf 66526426882133)) (lf 3277079) (lf 918817895323631640))) (node (node (node (lf 24740152582149) (lf 1116978477951549468) (lf 24740152582149) (lf 24740152582149)) (node (lf 1107989974220161190) (lf 126450683035706) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15504007331) (lf 1130531064315183192) (lf 15504007331) (lf 15504007331)) (lf 3408241)) (node (node (lf 84023517546408279848181766) (lf 136353133035596) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 15235326147) (lf 116556689129556) (lf 15235326147) (lf 15235326147)) (node (lf 62129856929895) (lf 118753161642006) (lf 62129856929895) (lf 62129856929895)) (lf 864790088797028363)) (node (node (lf 6375596059) (lf 864785693569187884) (lf 6375596059) (lf 6375596059)) (node (lf 7449731143) (lf 1130514566271811592) (lf 7449731143) (lf 7449731143)) (lf 2039929) (lf 105563317338136)) (node (node (lf 130303739076749) (lf 98964502954036) (lf 130303739076749) (lf 130303739076749)) (node (lf 136903762043093) (lf 138003205521440) (lf 136903762043093) (lf 136903762043093)) (lf 3195179) (lf 83571340296216))) (node (node (node (lf 647199) (lf 12080070708) (lf 647199) (lf 647199)) (node (lf 34638576115739) (lf 918839884214009920) (lf 34638576115739) (lf 34638576115739)) (node (lf 65428391780391) (lf 972852292208558088) (lf 65428391780391) (lf 65428391780391)) (lf 3391869)) (node (node (lf 2214797321) (lf 14362329174) (lf 2214797321) (lf 2214797321)) (node (lf 6912925767) (lf 1117010363788755030) (lf 6912925767) (lf 6912925767)) (node (lf 16175194349) (lf 891817184522125344) (lf 16175194349) (lf 16175194349)) (lf 6040272907)) (node (node (lf 2885984291) (lf 94566456442924) (lf 2885984291) (lf 2885984291)) (node (lf 963886882651390098) (lf 909804098395127820) (lf 963886882651390098) (lf 963886882651390098)) (lf 2056429) (lf 8486276976612030644248)) (node (node (lf 1071961176731369638) (lf 7527136373262611120182) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 52232909840411) (lf 1130522264866586662) (lf 52232909840411) (lf 52232909840411)) (lf 3244351) (lf 10470015004))))) (node (node (node (node (node (lf 286725) (lf 7822194192156302082076) (lf 286725) (lf 286725)) (node (lf 1369155862660481040) (lf 8486367065097252634678) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 12765696388194831515674) (lf 1130511270018580522) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3227975)) (node (node (lf 2214731785) (lf 12080332852) (lf 2214731785) (lf 2214731785)) (node (lf 94905178124558541550600218) (lf 8265096213702441074752) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076870068535266394310) (lf 7305703361494888349704) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539325)) (node (node (lf 118757524668552) (lf 1032282) (lf 118757524668552) (lf 118757524668552)) (node (lf 126458200121538) (lf 123153758814298) (lf 126458200121538) (lf 126458200121538)) (node (lf 1085498367919587504) (lf 999907975236206624) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 954868679756480523)) (node (node (lf 6644129827) (lf 94566456573996) (lf 6644129827) (lf 6644129827)) (node (lf 12544308436063486509076) (lf 137998641578004) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 69826975227967) (lf 7527082313574408159256))) (node (node (node (lf 1409359877) (lf 819740901202378780) (lf 1409359877) (lf 1409359877)) (node (lf 12282388643) (lf 1035927976699183158) (lf 12282388643) (lf 12282388643)) (node (lf 69825364451407) (lf 1130531061630828592) (lf 69825364451407) (lf 69825364451407)) (lf 3490135)) (node (node (lf 46731190542357) (lf 131953610063926) (lf 46731190542357) (lf 46731190542357)) (node (lf 69823216705591) (lf 1035933475868033088) (lf 69823216705591) (lf 69823216705591)) (node (lf 61030211084363) (lf 7305577262904345001996) (lf 61030211084363) (lf 61030211084363)) (lf 954848888546885643)) (node (node (lf 1278107) (lf 810742494819418156) (lf 1278107) (lf 1278107)) (node (lf 58829979639883) (lf 9150666050922397696102) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056403) (lf 7305793463174249873470) (lf 2056403) (lf 2056403)) (lf 1008923970718318603)) (node (node (lf 56628540137507) (lf 7527136372163099492404) (lf 56628540137507) (lf 56628540137507)) (node (lf 103367511405016791359471638) (lf 138000520839190) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3293449) (lf 7896071238244798824472))) (node (node (node (lf 581639) (lf 864776897476165660) (lf 581639) (lf 581639)) (node (lf 4228309015) (lf 105560230330426) (lf 4228309015) (lf 4228309015)) (node (lf 123710025212121) (lf 1130531062973005892) (lf 123710025212121) (lf 123710025212121)) (lf 3359083)) (node (node (lf 117110136283269) (lf 123158187999296) (lf 117110136283269) (lf 117110136283269)) (node (lf 1581246) (lf 1080976068272013388) (lf 1581246) (lf 1581246)) (node (lf 7315742765) (lf 81366008119316) (lf 7315742765) (lf 7315742765)) (lf 868359)) (node (node (lf 121506572181645) (lf 9150404810258172526636) (lf 121506572181645) (lf 121506572181645)) (node (lf 1495254455082844172) (lf 138004682154094) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 8523800631) (lf 8781695123058330501190) (lf 8523800631) (lf 8523800631)) (lf 7822122132363240767512)) (node (node (lf 26941055131685) (lf 8486457135990288580660) (lf 26941055131685) (lf 26941055131685)) (node (lf 5973401625) (lf 1130514567479771162) (lf 5973401625) (lf 5973401625)) (lf 3391773) (lf 8265105198911463276568))) (node (node (node (lf 81000834017446539126980612) (lf 112161729380396) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8120705079) (lf 126452293746746) (lf 8120705079) (lf 8120705079)) (node (lf 129757943185604) (lf 666607513789169672) (lf 129757943185604) (lf 129757943185604)) (lf 3506547)) (node (node (lf 1677910037) (lf 126458065109076) (lf 1677910037) (lf 1677910037)) (node (lf 1613893) (lf 1117010363385856086) (lf 1613893) (lf 1613893)) (node (lf 69826438291535) (lf 972881979022753814) (lf 69826438291535) (lf 69826438291535)) (lf 98964502642699)) (node (node (lf 35736342732825) (lf 918828889097732140) (lf 35736342732825) (lf 35736342732825)) (node (lf 1966284) (lf 1130484879725854732) (lf 1966284) (lf 1966284)) (lf 16712122584) (lf 123155503644696)) (node (node (lf 1062946280693858444) (lf 1080962875072053300) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 136904298930389) (lf 1130507971080994852) (lf 136904298930389) (lf 136904298930389)) (lf 3178801) (lf 10469457948)))) (node (node (node (node (lf 548883) (lf 9150359765465805717532) (lf 548883) (lf 548883)) (node (lf 16174686381) (lf 918834385582129206) (lf 16174686381) (lf 16174686381)) (node (lf 15101304989) (lf 1130525563669954602) (lf 15101304989) (lf 15101304989)) (lf 3391821)) (node (node (lf 1543675923) (lf 131953475846196) (lf 1543675923) (lf 1543675923)) (node (lf 4094124077) (lf 954868682575216704) (lf 4094124077) (lf 4094124077)) (node (lf 9076870068535266164902) (lf 8560145008904202862600) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3441023)) (node (node (lf 118757524668552) (lf 136354475212896) (lf 118757524668552) (lf 118757524668552)) (node (lf 4765294601) (lf 136347495776346) (lf 4765294601) (lf 4765294601)) (node (lf 974947) (lf 8191327236412815376420) (lf 974947) (lf 974947)) (lf 105560230330379)) (node (node (lf 15235063971) (lf 7527091336166825705524) (lf 15235063971) (lf 15235063971)) (node (lf 121510599237829) (lf 1130496974890811412) (lf 121510599237829) (lf 121510599237829)) (lf 14093884496544902529086) (lf 810731504266543128))) (node (node (node (lf 10000343173) (lf 864776894657544220) (lf 10000343173) (lf 10000343173)) (node (lf 3557072917) (lf 9150593966940080570422) (lf 3557072917) (lf 3557072917)) (node (lf 105784551419033653416149022) (lf 1130512370872401982) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3473755)) (node (node (lf 99516071190675) (lf 14227767354) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953575607) (lf 9150666030031676768320) (lf 12953575607) (lf 12953575607)) (node (lf 61030076801099) (lf 7305604284502109274124) (lf 61030076801099) (lf 61030076801099)) (lf 85769020735499)) (node (node (lf 18143888236565) (lf 7896017206044386557996) (lf 18143888236565) (lf 18143888236565)) (node (lf 99740291233317385855918090) (lf 131949851967594) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1728691) (lf 7969885257028256448574) (lf 1728691) (lf 1728691)) (lf 123151745499147)) (node (node (lf 10847144912192639614982) (lf 8265006135112823734324) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 9076798002144061571270) (lf 138001997414422) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3211535) (lf 864774699795087384))) (node (node (node (lf 1122436) (lf 8486457122796149047324) (lf 1122436) (lf 1122436)) (node (lf 34638307581975) (lf 112157300195386) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709958095064) (lf 1130525565549002822) (lf 123709958095064) (lf 123709958095064)) (lf 3506539)) (node (node (lf 7822230218758660702340) (lf 136352327729216) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 5033730115) (lf 1117004866230616140) (lf 5033730115) (lf 5033730115)) (node (lf 1974509) (lf 855765297221861396) (lf 1974509) (lf 1974509)) (lf 1032199)) (node (node (lf 120956816359564) (lf 94564040261676) (lf 120956816359564) (lf 120956816359564)) (node (lf 14832738501) (lf 137997836353544) (lf 14832738501) (lf 14832738501)) (lf 16712130791) (lf 8855139800492854706200)) (node (node (lf 59926672416805) (lf 8265105214304626065460) (lf 59926672416805) (lf 59926672416805)) (node (lf 8120901717) (lf 1130534358689366042) (lf 8120901717) (lf 8120901717)) (lf 3178785) (lf 1008889885857890328))) (node (node (node (lf 94568470126724) (lf 123156845821996) (lf 94568470126724) (lf 94568470126724)) (node (lf 8120606745) (lf 1117024657037197370) (lf 8120606745) (lf 8120606745)) (node (lf 129757942939812) (lf 891787497707847688) (lf 129757942939812) (lf 129757942939812)) (lf 3424633)) (node (node (lf 1677910025) (lf 14228111444) (lf 1677910025) (lf 1677910025)) (node (lf 14295802051) (lf 9150593984532266614870) (lf 14295802051) (lf 14295802051)) (node (lf 16108085478) (lf 7453340374375221149722) (lf 16108085478) (lf 16108085478)) (lf 100061598367755)) (node (node (lf 53330676293657) (lf 954857686116761644) (lf 53330676293657) (lf 53330676293657)) (node (lf 6107603027) (lf 1130493675819008012) (lf 6107603027) (lf 6107603027)) (lf 1040507) (lf 136349643374616)) (node (node (lf 1958065) (lf 100061598400566) (lf 1958065) (lf 1958065)) (node (lf 1117015867454570708) (lf 1130500274633703462) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3178809) (lf 117658213859356)))) (node (node (node (node (lf 1335429) (lf 7822230220953321111580) (lf 1335429) (lf 1335429)) (node (lf 1466419) (lf 918834387998048310) (lf 1466419) (lf 1466419)) (node (lf 1008927826794610844) (lf 1130507971886301232) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3375445)) (node (node (lf 5570256915) (lf 105565330604086) (lf 5570256915) (lf 5570256915)) (node (lf 4362575901) (lf 963875880487796800) (lf 4362575901) (lf 4362575901)) (node (lf 8121032807) (lf 8560172030501967134728) (lf 8121032807) (lf 8121032807)) (lf 10200743947)) (node (node (lf 50031738740763) (lf 136354877866086) (lf 50031738740763) (lf 50031738740763)) (node (lf 7047159877) (lf 136347898544218) (lf 7047159877) (lf 7047159877)) (node (lf 811091) (lf 8191246172719034187814) (lf 811091) (lf 811091)) (lf 1008918473160097803)) (node (node (lf 99517413499043) (lf 8264961099116549947444) (lf 99517413499043) (lf 99517413499043)) (node (lf 990910679573217476) (lf 1130514567077117972) (lf 990910679573217476) (lf 990910679573217476)) (lf 3252619) (lf 819738701105381400))) (node (node (node (lf 11074117765) (lf 85769020981276) (lf 11074117765) (lf 11074117765)) (node (lf 12148162708) (lf 100064014712886) (lf 12148162708) (lf 12148162708)) (node (lf 1835231) (lf 1130525565012131902) (lf 1835231) (lf 1835231)) (lf 3318163)) (node (node (lf 86321931657349) (lf 868410) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362592305) (lf 8855401037858544992332) (lf 4362592305) (lf 4362592305)) (node (lf 109412288176133265261609034) (lf 855760899175350284) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 12214255627)) (node (node (lf 33537051025421) (lf 8855247897879028072492) (lf 33537051025421) (lf 33537051025421)) (node (lf 1671371) (lf 16845283350) (lf 1671371) (lf 1671371)) (node (lf 958517) (lf 8781623061066245931070) (lf 958517) (lf 958517)) (lf 123152416636939)) (node (node (lf 1400875) (lf 9150449850652492824628) (lf 1400875) (lf 1400875)) (node (lf 1777753) (lf 138004682096662) (lf 1777753) (lf 1777753)) (lf 3326223) (lf 8486421091800106762264))) (node (node (node (lf 352267) (lf 9150593952646429409308) (lf 352267) (lf 352267)) (node (lf 135252682399922) (lf 1117009263874179130) (lf 135252682399922) (lf 135252682399922)) (node (lf 1859779) (lf 1130525565817438282) (lf 1859779) (lf 1859779)) (lf 3309935)) (node (node (lf 84022336846697872777953286) (lf 126457528238156) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 13356277955) (lf 8486511196778003169364) (lf 13356277955) (lf 13356277955)) (node (lf 1941677) (lf 91262015504406) (lf 1941677) (lf 1941677)) (lf 918828887084204043)) (node (node (lf 6375612447) (lf 7527136367765052981292) (lf 6375612447) (lf 6375612447)) (node (lf 6375989323) (lf 1130500272620437512) (lf 6375989323) (lf 6375989323)) (lf 16577781943) (lf 98966247473176)) (node (node (lf 97318390292621) (lf 1035926877187555380) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510288921) (lf 138001460477984) (lf 6510288921) (lf 6510288921)) (lf 3227943) (lf 1008889887871205400))) (node (node (node (lf 918828892453707908) (lf 136350985551916) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1405189058732671000) (lf 7896125303430559924288) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 57731273252903) (lf 855758700152094728) (lf 57731273252903) (lf 57731273252903)) (lf 3187075)) (node (node (lf 2214797333) (lf 14362165334) (lf 2214797333) (lf 2214797333)) (node (lf 14295801989) (lf 117656200757334) (lf 14295801989) (lf 14295801989)) (node (lf 13577312605488510992432) (lf 855780690384781344) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 112155286781963)) (node (node (lf 87046201075363972919787536) (lf 8855401020266358947884) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14295916691) (lf 1130500272888872972) (lf 14295916691) (lf 14295916691)) (lf 1007725) (lf 7895981166252251250712)) (node (node (lf 1564839) (lf 1080963973643714614) (lf 1564839) (lf 1564839)) (node (lf 1117015867454554264) (lf 1130511269750145062) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3473723) (lf 10469851164)))) (node (node (node (node (lf 1597603) (lf 819740897981153308) (lf 1597603) (lf 1597603)) (node (lf 3959840787) (lf 954863185017077814) (lf 3959840787) (lf 3959840787)) (node (lf 69825498701915) (lf 1130522265537675312) (lf 69825498701915) (lf 69825498701915)) (lf 3490133)) (node (node (lf 14161240211) (lf 12214550582) (lf 14161240211) (lf 14161240211)) (node (lf 1564735) (lf 1080969471202115648) (lf 1564735) (lf 1564735)) (node (lf 136905372803303) (lf 8781541966586139164680) (lf 136905372803303) (lf 136905372803303)) (lf 10469212171)) (node (node (lf 85232590957989897477251082) (lf 1032298) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1477237858288320580) (lf 1080987064327864416) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 2023651) (lf 8560289142783976652842) (lf 2023651) (lf 2023651)) (lf 116554273030155)) (node (node (lf 12148121765) (lf 864790088797077556) (lf 12148121765) (lf 12148121765)) (node (lf 990910679573102740) (lf 16844587030) (lf 990910679573102740) (lf 990910679573102740)) (lf 3514795) (lf 954846689523875864))) (node (node (node (lf 13221798021) (lf 7527136358968959959068) (lf 13221798021) (lf 13221798021)) (node (lf 4228309043) (lf 918839882200645690) (lf 4228309043) (lf 4228309043)) (node (lf 193520556818520) (lf 1130512371275055172) (lf 193520556818520) (lf 193520556818520)) (lf 3473761)) (node (node (lf 117108257235077) (lf 112163071557696) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362477601) (lf 112158642487372) (lf 4362477601) (lf 4362477601)) (node (lf 109412288176132714901618730) (lf 7969849200743446724620) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 14227767307)) (node (node (lf 10478020867438799962124) (lf 7084369473998944649260) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 59928551710789) (lf 138000118751274) (lf 59928551710789) (lf 59928551710789)) (node (lf 8121147479) (lf 8560262135479863541828) (lf 8121147479) (lf 8121147479)) (lf 8456585227)) (node (node (lf 10994736881380184383498) (lf 9150503893848021368884) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 48934106603545) (lf 1130500273828397082) (lf 48934106603545) (lf 48934106603545)) (lf 3293463) (lf 7896161310237346398232))) (node (node (node (lf 42333143965709) (lf 98967589650476) (lf 42333143965709) (lf 42333143965709)) (node (lf 4362526773) (lf 7114276922) (lf 4362526773) (lf 4362526773)) (node (lf 15235326117) (lf 1130534362850115672) (lf 15235326117) (lf 15235326117)) (lf 3457393)) (node (node (lf 84023517546408279781031942) (lf 13691240524) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 13624729795) (lf 1080980467258097748) (lf 13624729795) (lf 13624729795)) (node (lf 69826572574827) (lf 122052099178518) (lf 69826572574827) (lf 69826572574827)) (lf 918833285130780683)) (node (node (lf 4228112407) (lf 8855301941074556616748) (lf 4228112407) (lf 4228112407)) (node (lf 7449862223) (lf 1130522262853320712) (lf 7449862223) (lf 7449862223)) (lf 8121147497) (lf 112160387203096)) (node (node (lf 792728653582860428) (lf 9150593965840568942644) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311441764505) (lf 138003608223776) (lf 119311441764505) (lf 119311441764505)) (lf 3244331) (lf 1116976278928293912))) (node (node (node (lf 9961593097067841011718) (lf 105565196386356) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 34638576050203) (lf 8855355995265201438784) (lf 34638576050203) (lf 34638576050203)) (node (lf 61029808136231) (lf 999873890375434248) (lf 61029808136231) (lf 61029808136231)) (lf 3416479)) (node (node (lf 48930482233353) (lf 15435874394) (lf 48930482233353) (lf 48930482233353)) (node (lf 98531217821735768159698950) (lf 1035951066443415642) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194345) (lf 972881979022753824) (lf 16175194345) (lf 16175194345)) (lf 7114014731)) (node (node (lf 2886000675) (lf 9150593961442522431532) (lf 2886000675) (lf 2886000675)) (node (lf 1744981) (lf 909804098797781004) (lf 1744981) (lf 1744981)) (lf 2056413) (lf 774702705905336344)) (node (node (lf 1450033) (lf 7822284278442500816950) (lf 1450033) (lf 1450033)) (node (lf 50033349713947) (lf 1130525563401519142) (lf 50033349713947) (lf 50033349713947)) (lf 3277119) (lf 6641602571436743295004))))) (node (node (node (node (node (lf 286727) (lf 7895981168451274506268) (lf 286727) (lf 286727)) (node (lf 11216124835161333661712) (lf 864791191127326774) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 104576584825607806998102042) (lf 1130512369530224682) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3408201)) (node (node (lf 3288473609) (lf 123157382692916) (lf 3288473609) (lf 3288473609)) (node (lf 94905178115550791936065562) (lf 8486457142587358347328) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9076870068535266394278) (lf 7231979435594699227144) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359103)) (node (node (lf 14496768148) (lf 126458870415456) (lf 14496768148) (lf 14496768148)) (node (lf 15436792007) (lf 126450951569498) (lf 15436792007) (lf 15436792007)) (node (lf 958563) (lf 1044943972181000224) (lf 958563) (lf 958563)) (lf 963875879145439243)) (node (node (lf 11208532131) (lf 9150666019036560490540) (lf 11208532131) (lf 11208532131)) (node (lf 119311307530437) (lf 1130488178797658132) (lf 119311307530437) (lf 119311307530437)) (lf 69826975096895) (lf 7822230218754297856024))) (node (node (node (lf 2483101701) (lf 8855256896282189807644) (lf 2483101701) (lf 2483101701)) (node (lf 12282388627) (lf 100062672404534) (lf 12282388627) (lf 12282388627)) (node (lf 69825364451359) (lf 1130534360165761072) (lf 69825364451359) (lf 69825364451359)) (lf 3359067)) (node (node (lf 46732801155093) (lf 136351656640566) (lf 46732801155093) (lf 46732801155093)) (node (lf 11732417495893935570974) (lf 1080969471202246720) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 61030211084331) (lf 909804095509020684) (lf 61030211084331) (lf 61030211084331)) (lf 963856087935844363)) (node (node (lf 10470252690) (lf 7084360466799689891884) (lf 10470252690) (lf 10470252690)) (node (lf 58829979607107) (lf 1080990362862747750) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056371) (lf 7969876249829001691198) (lf 2056371) (lf 2056371)) (lf 1035945568885194763)) (node (node (lf 1324087979878400006) (lf 7822284277342989189172) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 119311441748167) (lf 104461456883734) (lf 119311441748167) (lf 119311441748167)) (lf 3178765) (lf 864774697379168280))) (node (node (node (lf 1122313) (lf 9150449837458353291292) (lf 1122313) (lf 1122313)) (node (lf 3691307031) (lf 1080969471201902650) (lf 3691307031) (lf 3691307031)) (node (lf 15101321437) (lf 1130534361507938372) (lf 15101321437) (lf 15101321437)) (lf 3391851)) (node (node (lf 6641530511650192507012) (lf 126456722931776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953567408) (lf 1117004865827848268) (lf 12953567408) (lf 12953567408)) (node (lf 7584194637) (lf 855765297221779476) (lf 7584194637) (lf 7584194637)) (lf 16107044875)) (node (node (lf 120956816408724) (lf 819749698637578284) (lf 120956816408724) (lf 120956816408724)) (node (lf 13758980293) (lf 1130484879457419272) (lf 13758980293) (lf 13758980293)) (node (lf 7986798679) (lf 8560289160376162697290) (lf 7986798679) (lf 7986798679)) (lf 7895909108658213191704)) (node (node (lf 33538393350187) (lf 8855392017465150701620) (lf 33538393350187) (lf 33538393350187)) (node (lf 66526426882073) (lf 1130522264061280282) (lf 66526426882073) (lf 66526426882073)) (lf 3473693) (lf 8486466127796380549144))) (node (node (node (lf 81000834017453136398098442) (lf 116559775957036) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8120623129) (lf 131948912394298) (lf 8120623129) (lf 8120623129)) (node (lf 129757943185572) (lf 7969660047360073564168) (lf 129757943185572) (lf 129757943185572)) (lf 3252619)) (node (node (lf 18143619768329) (lf 14227947604) (lf 18143619768329) (lf 18143619768329)) (node (lf 5704884293) (lf 117656200626262) (lf 5704884293) (lf 5704884293)) (node (lf 13503584177088541573198) (lf 999907975236206614) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 100059450884103)) (node (node (lf 53328528777241) (lf 8855355984270085161004) (lf 53328528777241) (lf 53328528777241)) (node (lf 1966304) (lf 137998104707084) (lf 1966304) (lf 1966304)) (lf 136905708339416) (lf 126454038577176)) (node (node (lf 1450155) (lf 1116991672091082804) (lf 1450155) (lf 1450155)) (node (lf 123709622493337) (lf 1130525563267301412) (lf 123709622493337) (lf 123709622493337)) (lf 3211569) (lf 105563585773596)))) (node (node (node (node (lf 548899) (lf 6715425576528734748700) (lf 548899) (lf 548899)) (node (lf 16174817457) (lf 8265060179407863906358) (lf 16174817457) (lf 16174817457)) (node (lf 14832804045) (lf 1130531061228175402) (lf 14832804045) (lf 14832804045)) (lf 3440973)) (node (node (lf 1812111379) (lf 136351522422836) (lf 1812111379) (lf 1812111379)) (node (lf 4094124061) (lf 963875879414054976) (lf 4094124061) (lf 4094124061)) (node (lf 9076870067985174806694) (lf 8781505937789120135176) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473791)) (node (node (lf 1269787) (lf 15033417824) (lf 1269787) (lf 1269787)) (node (lf 7047159879) (lf 8456585306) (lf 7047159879) (lf 7047159879)) (node (lf 974931) (lf 7305766428382346068006) (lf 974931) (lf 974931)) (lf 1080969471201902603)) (node (node (lf 8338730055520019054755) (lf 7822239241346715402292) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121510599237781) (lf 1130500273425743892) (lf 121510599237781) (lf 121510599237781)) (lf 14093884496544902398014) (lf 7527091320773662916632))) (node (node (node (lf 11074084997) (lf 918820090991296540) (lf 11074084997) (lf 11074084997)) (node (lf 93091568025196665124454420) (lf 1035927976967716918) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 105785658228184424664121374) (lf 909831586185822270) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3490139)) (node (node (lf 117108257235091) (lf 737338) (lf 117108257235091) (lf 117108257235091)) (node (lf 12886466742) (lf 1116998269160849472) (lf 12886466742) (lf 12886466742)) (node (lf 61030076801067) (lf 7453178237092054122508) (lf 61030076801067) (lf 61030076801067)) (lf 1080949679992307723)) (node (node (lf 18143888236557) (lf 810742496966901804) (lf 18143888236557) (lf 18143888236557)) (node (lf 99740291233317385788735498) (lf 136347898544234) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1126035161941164210) (lf 8560181067388035842110) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 7114276875)) (node (node (lf 127005875298467) (lf 8486367063997741006900) (lf 127005875298467) (lf 127005875298467)) (node (lf 1108007568621101266) (lf 138002265882646) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3244303) (lf 7822338305145354944536))) (node (node (node (lf 1245321) (lf 9150539909450900865052) (lf 1245321) (lf 1245321)) (node (lf 65425170161703) (lf 1117004865827602490) (lf 65425170161703) (lf 65425170161703)) (node (lf 1859683) (lf 1130531063107223622) (lf 1859683) (lf 1859683)) (lf 3539307)) (node (node (lf 7822230220957683957892) (lf 12885934144) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 5033746499) (lf 8265105231896812109908) (lf 5033746499) (lf 5033746499)) (node (lf 16175177933) (lf 891794094777696276) (lf 16175177933) (lf 16175177933)) (lf 1032203)) (node (node (lf 2214846491) (lf 94565114003500) (lf 2214846491) (lf 2214846491)) (node (lf 13758931085) (lf 1130493675550572552) (lf 13758931085) (lf 13758931085)) (lf 16712130775) (lf 9150287705672744402968)) (node (node (lf 90673421238059478307651596) (lf 8486466143189543338036) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973385241) (lf 137999849668640) (lf 5973385241) (lf 5973385241)) (lf 3244321) (lf 83571340165144))) (node (node (node (lf 112160656171140) (lf 126455380754476) (lf 112160656171140) (lf 112160656171140)) (node (lf 8120705049) (lf 131949851967546) (lf 8120705049) (lf 8120705049)) (node (lf 1892455) (lf 972852292208476168) (lf 1892455) (lf 1892455)) (lf 3449251)) (node (node (lf 48929945346057) (lf 14362034262) (lf 48929945346057) (lf 48929945346057)) (node (lf 14295867589) (lf 1008923972731666518) (lf 14295867589) (lf 14295867589)) (node (lf 1974385) (lf 7969849208440028119066) (lf 1974385) (lf 1974385)) (lf 100064014286859)) (node (node (lf 87045020344130017658339344) (lf 8855392013067104190508) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 6107619411) (lf 1130494775330652172) (lf 6107619411) (lf 6107619411)) (lf 1007723) (lf 10201579544)) (node (node (lf 1400999) (lf 1008906378532044854) (lf 1400999) (lf 1400999)) (node (lf 1008925627905638552) (lf 855775196517744678) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3277113) (lf 10469720092)))) (node (node (node (node (lf 1597573) (lf 8855247889082935050268) (lf 1597573) (lf 1597573)) (node (lf 3691421747) (lf 954863182601158710) (lf 3691421747) (lf 3691421747)) (node (lf 1826911) (lf 1130511270421233712) (lf 1826911) (lf 1826911)) (lf 3391829)) (node (node (lf 10403094675) (lf 112162400469046) (lf 10403094675) (lf 10403094675)) (node (lf 4094074925) (lf 9150548936441364922432) (lf 4094074925) (lf 4094074925)) (node (lf 8121098345) (lf 7969885227341442498568) (lf 8121098345) (lf 8121098345)) (lf 83569997447179)) (node (node (lf 50031738707987) (lf 15436071014) (lf 50031738707987) (lf 50031738707987)) (node (lf 5973254153) (lf 1035951068054077536) (lf 5973254153) (lf 5973254153)) (node (lf 679987) (lf 7453340383171314171946) (lf 679987) (lf 679987)) (lf 112157300195339)) (node (node (lf 11611185315) (lf 8855256909476329340980) (lf 11611185315) (lf 11611185315)) (node (lf 990910679573217428) (lf 1130525562193559572) (lf 990910679573217428) (lf 990910679573217428)) (lf 3260675) (lf 8486322012608304431128))) (node (node (node (lf 13221601413) (lf 1080949679992553500) (lf 13221601413) (lf 13221601413)) (node (lf 99517749035156) (lf 9150666024534118629430) (lf 99517749035156) (lf 99517749035156)) (node (lf 15034212566) (lf 1044939575007182910) (lf 15034212566) (lf 15034212566)) (lf 3375457)) (node (node (lf 99516339658901) (lf 16107044922) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362592289) (lf 9150548943038434689100) (lf 4362592289) (lf 4362592289)) (node (lf 109412288176133265261609002) (lf 891789696731185164) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 475147)) (node (node (lf 18143888187405) (lf 9150395803058917769260) (lf 18143888187405) (lf 18143888187405)) (node (lf 13691871426) (lf 137999045009434) (lf 13691871426) (lf 13691871426)) (node (lf 2023543) (lf 8781695118660283990078) (lf 2023543) (lf 2023543)) (lf 1080987063388209163)) (node (node (lf 58827831877675) (lf 864790092957876276) (lf 58827831877675) (lf 58827831877675)) (node (lf 53332287348821) (lf 137999044313114) (lf 53332287348821) (lf 53332287348821)) (lf 3162391) (lf 918817893981454360))) (node (node (node (lf 614411) (lf 1035913683316555804) (lf 614411) (lf 614411)) (node (lf 135252212596902) (lf 1117010363385823290) (lf 135252212596902) (lf 135252212596902)) (node (lf 1859747) (lf 1130531063375659082) (lf 1859747) (lf 1859747)) (lf 3342703)) (node (node (lf 84023517438318590189256710) (lf 13691076684) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 13624713411) (lf 9150593983432754987092) (lf 13624713411) (lf 13624713411)) (node (lf 15906480301) (lf 104457765650454) (lf 15906480301) (lf 15906480301)) (lf 94564040146955)) (node (node (lf 2080595991) (lf 7822284272944942678060) (lf 2080595991) (lf 2080595991)) (node (lf 7449731147) (lf 1130507969201946632) (lf 7449731147) (lf 7449731147)) (lf 16577650871) (lf 100065759117336)) (node (node (lf 95119232770189) (lf 98963160776756) (lf 95119232770189) (lf 95119232770189)) (node (lf 8120901657) (lf 138001997414432) (lf 8120901657) (lf 8120901657)) (lf 3260711) (lf 1035911485635477528))) (node (node (node (lf 253963) (lf 11543756844) (lf 253963) (lf 253963)) (node (lf 34638710399003) (lf 918839883140268096) (lf 34638710399003) (lf 34638710399003)) (node (lf 61029808365607) (lf 882780298318970888) (lf 61029808365607) (lf 61029808365607)) (lf 3219847)) (node (node (lf 1677893641) (lf 131955757547606) (lf 1677893641) (lf 1677893641)) (node (lf 954875284410613892) (lf 9150666042126304673878) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1657386792662171696) (lf 972874282441244704) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 116553870163979)) (node (node (lf 1335331) (lf 9150548925446248644652) (lf 1335331) (lf 1335331)) (node (lf 14430134467) (lf 1130507969470382092) (lf 14430134467) (lf 14430134467)) (lf 892989) (lf 774702704831594520)) (node (node (lf 1958055) (lf 1116992771199549494) (lf 1958055) (lf 1958055)) (node (lf 52232909905995) (lf 1130512369261789222) (lf 52232909905995) (lf 52232909905995)) (lf 3506491) (lf 131951865233436)))) (node (node (node (node (lf 106663500726404) (lf 7084369465202851627036) (lf 106663500726404) (lf 106663500726404)) (node (lf 12282405043) (lf 9150548930943806783542) (lf 12282405043) (lf 12282405043)) (node (lf 53332690034719) (lf 1130525564072607792) (lf 53332690034719) (lf 53332690034719)) (lf 3539285)) (node (node (lf 945853788618653843) (lf 123157516910646) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 35738356244535) (lf 1116998268757950528) (lf 35738356244535) (lf 35738356244535)) (node (lf 16712081641) (lf 8560262102494514708488) (lf 16712081641) (lf 16712081641)) (lf 819740897712504843)) (node (node (lf 85232590957989897410068490) (lf 136355548954736) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1663051) (lf 1117015861346893920) (lf 1663051) (lf 1663051)) (node (lf 2023635) (lf 7453340386469849055280) (lf 2023635) (lf 2023635)) (lf 116555346771979)) (node (node (lf 11611185285) (lf 1080962874132086836) (lf 11611185285) (lf 11611185285)) (node (lf 1761367) (lf 137999715434518) (lf 1761367) (lf 1761367)) (lf 3383707) (lf 1008889885857628184))) (node (node (node (lf 73735) (lf 7822284264148849655836) (lf 73735) (lf 73735)) (node (lf 3691405351) (lf 954868679756480570) (lf 3691405351) (lf 3691405351)) (node (lf 1585320401457315872) (lf 1130514570298343492) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3490145)) (node (node (lf 117110136316053) (lf 116561118134336) (lf 117110136316053) (lf 117110136316053)) (node (lf 11806208975238779502624) (lf 9150593979034708475980) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1941613) (lf 8191264172823892541452) (lf 1941613) (lf 1941613)) (lf 737291)) (node (node (lf 10478020865789331144716) (lf 7527091331768779194412) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1495254455082893380) (lf 138001460928574) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 8121147447) (lf 8560262136579375169606) (lf 8121147447) (lf 8121147447)) (lf 131949851967499)) (node (node (lf 10994736881380117200906) (lf 918833288486420532) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6510288983) (lf 1130507970409906202) (lf 6510288983) (lf 6510288983)) (lf 3195163) (lf 954846691000483864))) (node (node (node (lf 42334217805837) (lf 100067101294636) (lf 42334217805837) (lf 42334217805837)) (node (lf 3691421721) (lf 8456454202) (lf 3691421721) (lf 3691421721)) (node (lf 15906709669) (lf 1130531064717836382) (lf 15906709669) (lf 15906709669)) (lf 3482023)) (node (node (lf 1253401) (lf 117661971955796) (lf 1253401) (lf 1253401)) (node (lf 14161600707) (lf 1035945568885227606) (lf 14161600707) (lf 14161600707)) (node (lf 69826572574823) (lf 127550328406038) (lf 69826572574823) (lf 69826572574823)) (lf 98962086723595)) (node (node (lf 6375596055) (lf 9150449846254446313516) (lf 6375596055) (lf 6375596055)) (node (lf 16175079629) (lf 1130525561388253192) (lf 16175079629) (lf 16175079629)) (lf 8121032793) (lf 116558433779736)) (node (node (lf 1062946280693907620) (lf 9150620987438333214772) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 136904298930391) (lf 138004682096672) (lf 136904298930391) (lf 136904298930391)) (lf 3260715) (lf 94568469331996))) (node (node (node (lf 1140957193) (lf 112162266251316) (lf 1140957193) (lf 1140957193)) (node (lf 32439015923739) (lf 9150503900445091135552) (lf 32439015923739) (lf 32439015923739)) (node (lf 108203214782563847118798918) (lf 1044909887320227848) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3441021)) (node (node (lf 5972959257) (lf 868442) (lf 5972959257) (lf 5972959257)) (node (lf 127008023044291) (lf 123152416637018) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175194289) (lf 999903577189629984) (lf 16175194289) (lf 16175194289)) (lf 131948912001035)) (node (node (lf 3422871587) (lf 1035922480751755308) (lf 3422871587) (lf 3422871587)) (node (lf 12544308436063486623812) (lf 1130514566540247052) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 1941725) (lf 8855211858086892765208)) (node (node (lf 62126769446957) (lf 7896071254737473241142) (lf 62126769446957) (lf 62126769446957)) (node (lf 12765696389844703002698) (lf 1130534359494672422) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3350935) (lf 6715389547731715719196))))) (node (node (node (node (node (lf 155659) (lf 774704904928591900) (lf 155659) (lf 155659)) (node (lf 1369155863667154960) (lf 9150449851752004452406) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 15101305045) (lf 1130514568553513002) (lf 15101305045) (lf 15101305045)) (lf 3195211)) (node (node (lf 3288604689) (lf 126455917625396) (lf 3288604689) (lf 3288604689)) (node (lf 4362575931) (lf 8855392024062220468288) (lf 4362575931) (lf 4362575931)) (node (lf 8781695141208057757862) (lf 7305766411889671651336) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3383707)) (node (node (lf 118757524668552) (lf 15033253984) (lf 118757524668552) (lf 118757524668552)) (node (lf 5973270597) (lf 1080990361923141722) (lf 5973270597) (lf 5973270597)) (node (lf 958547) (lf 999917870841004064) (lf 958547) (lf 958547)) (lf 105559156588555)) (node (node (lf 11476967587) (lf 1116987274044571692) (lf 11476967587) (lf 11476967587)) (node (lf 119311307530389) (lf 137998641659924) (lf 119311307530389) (lf 119311307530389)) (lf 69826438225983) (lf 7896017195049270280216))) (node (node (node (lf 4630585349) (lf 9150404801462079504412) (lf 4630585349) (lf 4630585349)) (node (lf 1482805) (lf 1080963973643976758) (lf 1482805) (lf 1482805)) (node (lf 69825364418639) (lf 1130511271360757822) (lf 69825364418639) (lf 69825364418639)) (lf 3391835)) (node (node (lf 46732801187861) (lf 12214845494) (lf 46732801187861) (lf 46732801187861)) (node (lf 11732696719620923932702) (lf 1116998268758081600) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 59930565173291) (lf 6272586616372495335436) (lf 59930565173291) (lf 59930565173291)) (lf 85767946993675)) (node (node (lf 1269906) (lf 7527082324569524437036) (lf 1269906) (lf 1269906)) (node (lf 99739700883462732043010058) (lf 1117019159881777254) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859795) (lf 8560172060188781084734) (lf 1859795) (lf 1859795)) (lf 117654858416139)) (node (node (lf 1324114368157466630) (lf 7896071253637961613364) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 122610110881991) (lf 104461859536918) (lf 122610110881991) (lf 122610110881991)) (lf 3195149) (lf 8855301930079440338968))) (node (node (node (lf 9739988966106397196292) (lf 864776898818342940) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7986405399) (lf 1116998268757737530) (lf 7986405399) (lf 7986405399)) (node (lf 15101321433) (lf 1130514570432561222) (lf 15101321433) (lf 15101321433)) (lf 3441003)) (node (node (lf 7822122132367603810436) (lf 12885770304) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1581232) (lf 112158642618444) (lf 1581232) (lf 1581232)) (node (lf 7584194605) (lf 7010456383720266088468) (lf 7584194605) (lf 7584194605)) (lf 16643981319)) (node (node (lf 120956816408716) (lf 864785690750566444) (lf 120956816408716) (lf 120956816408716)) (node (lf 13758980237) (lf 137997836271624) (lf 13758980237) (lf 13758980237)) (lf 7986798647) (lf 702645110793535512)) (node (node (lf 26941055131661) (lf 9150539922645040398388) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510288981) (lf 1130525562596212762) (lf 6510288981) (lf 6510288981)) (lf 3490077) (lf 9150548914451132366872))) (node (node (node (lf 112710479093893) (lf 117659287601196) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362510361) (lf 136347495776314) (lf 4362510361) (lf 4362510361)) (node (lf 127558517031076) (lf 74768938352648) (lf 127558517031076) (lf 127558517031076)) (lf 3375481)) (node (node (lf 2214797335) (lf 131955623329876) (lf 2214797335) (lf 2214797335)) (node (lf 117111747289283) (lf 8486511197877514797142) (lf 117111747289283) (lf 117111747289283)) (node (lf 13503584177088541540430) (lf 855768595756744730) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 100059450884107)) (node (node (lf 53328528777233) (lf 9150503889449974857772) (lf 53328528777233) (lf 53328528777233)) (node (lf 1728595) (lf 1130488178260787212) (lf 1728595) (lf 1728595)) (lf 16712007896) (lf 10201415704)) (node (node (lf 1450151) (lf 864791188308705334) (lf 1450151) (lf 1450151)) (node (lf 136903762026649) (lf 1130534359360454692) (lf 136903762026649) (lf 136903762026649)) (lf 3309873) (lf 112160655638556)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810733698726395932) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 132504104607917) (lf 8855355989767643299894) (lf 132504104607917) (lf 132504104607917)) (node (lf 14832803997) (lf 1130534359763107882) (lf 14832803997) (lf 14832803997)) (lf 3457357)) (node (node (lf 1812127763) (lf 12080627764) (lf 1812127763) (lf 1812127763)) (node (lf 4362575925) (lf 8265105220901695832128) (lf 4362575925) (lf 4362575925)) (node (lf 1908841) (lf 7305793433487435923464) (lf 1908841) (lf 1908841)) (lf 3506559)) (node (node (lf 50029725442067) (lf 15435907174) (lf 50029725442067) (lf 50029725442067)) (node (lf 5973270537) (lf 1117024657037197402) (lf 5973270537) (lf 5973270537)) (node (lf 974899) (lf 7969849215037097885734) (lf 974899) (lf 974899)) (lf 105561572507659)) (node (node (lf 1351717) (lf 7896026217641687826484) (lf 1351717) (lf 1351717)) (node (lf 119311307415701) (lf 1130507970007253012) (lf 119311307415701) (lf 119311307415701)) (lf 3187075) (lf 7822239225953552613400))) (node (node (node (lf 13221568645) (lf 954848888547131420) (lf 13221568645) (lf 13221568645)) (node (lf 99517816152213) (lf 1035927978309894198) (lf 99517816152213) (lf 99517816152213)) (node (lf 105785658223678075989245982) (lf 1130514569895690302) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3539291)) (node (node (lf 99516339626131) (lf 15033172026) (lf 99516339626131) (lf 99516339626131)) (node (lf 1581121) (lf 954875278302806092) (lf 1581121) (lf 1581121)) (node (lf 61030076604459) (lf 8191048000041778364428) (lf 61030076604459) (lf 61030076604459)) (lf 85770362912779)) (node (node (lf 33537319477275) (lf 8486313016404165951532) (lf 33537319477275) (lf 33537319477275)) (node (lf 13691871426) (lf 1117024657439916144) (lf 13691871426) (lf 13691871426)) (node (lf 991349) (lf 8781541996272953114686) (lf 991349) (lf 991349)) (lf 131948912263179)) (node (node (lf 15503646887) (lf 864790091615698996) (lf 15503646887) (lf 15503646887)) (node (lf 1108004270019068102) (lf 138003205521430) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3260687) (lf 7896125281440327368728))) (node (node (node (lf 106507) (lf 9150548916650155622428) (lf 106507) (lf 106507)) (node (lf 104465887019174) (lf 112158642372666) (lf 104465887019174) (lf 104465887019174)) (node (lf 7181492323) (lf 1130534361642156102) (lf 7181492323) (lf 7181492323)) (lf 3211631)) (node (node (lf 7822230220957885309060) (lf 117661435084876) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 5570650179) (lf 9150548947436481200212) (lf 5570650179) (lf 5570650179)) (node (lf 16175177901) (lf 84664543035414) (lf 16175177901) (lf 16175177901)) (lf 94561892663307)) (node (node (lf 2214846487) (lf 1116987273641410604) (lf 2214846487) (lf 2214846487)) (node (lf 8707854107422429315212) (lf 1130494775062216712) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16712130743) (lf 702645113209454616)) (node (node (lf 90673421238059478307602444) (lf 9150548929844295155764) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 66526426865689) (lf 138000118136864) (lf 66526426865689) (lf 66526426865689)) (lf 3277089) (lf 1008889886529028120))) (node (node (node (lf 112161729912964) (lf 11543593004) (lf 112161729912964) (lf 112161729912964)) (node (lf 1405158271735988248) (lf 136347898544186) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 61029942616135) (lf 999873890375352328) (lf 61029942616135) (lf 61029942616135)) (lf 3473785)) (node (node (lf 5972893719) (lf 123159664394326) (lf 5972893719) (lf 5972893719)) (node (lf 117111747289221) (lf 9150621006130030886998) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129856946225) (lf 8191327230915257237530) (lf 62129856946225) (lf 62129856946225)) (lf 105557411708935)) (node (node (lf 87046200935750735069642768) (lf 954857687458938924) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14430150867) (lf 1130496974353940492) (lf 14430150867) (lf 14430150867)) (lf 1007707) (lf 7527046284777389129752)) (node (node (lf 1564843) (lf 1035927976698921014) (lf 1564843) (lf 1564843)) (node (lf 1117012018962530456) (lf 855775196920397862) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3359035) (lf 123155772080156)))) (node (node (node (node (lf 1335443) (lf 9150395794262824747036) (lf 1335443) (lf 1335443)) (node (lf 3959857203) (lf 8265096208204882935862) (lf 3959857203) (lf 3959857203)) (node (lf 53332690034775) (lf 1130512369932877872) (lf 53332690034775) (lf 53332690034775)) (lf 3424597)) (node (node (lf 12013707411) (lf 116560447045686) (lf 12013707411) (lf 12013707411)) (node (lf 4094074909) (lf 1008911876090445888) (lf 4094074909) (lf 4094074909)) (node (lf 16175145191) (lf 8191246156226359771144) (lf 16175145191) (lf 16175145191)) (lf 1080947480969019403)) (node (node (lf 85231410240267290920763402) (lf 16107044970) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 7046995977) (lf 123153758896224) (lf 7046995977) (lf 7046995977)) (node (lf 111830139851395718072385586) (lf 7969849217236121141290) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1080976068271767563)) (node (node (lf 12148056227) (lf 9150404814656219037748) (lf 12148056227) (lf 12148056227)) (node (lf 972894631594852500) (lf 1130534358286712852) (lf 972894631594852500) (lf 972894631594852500)) (lf 3318163) (lf 9150404799263056248856))) (node (node (node (lf 11074183301) (lf 1116978477548388380) (lf 11074183301) (lf 11074183301)) (node (lf 12148048020) (lf 1080963974583681078) (lf 12148048020) (lf 12148048020)) (node (lf 1827030) (lf 1130531062570352702) (lf 1827030) (lf 1827030)) (lf 3408225)) (node (node (lf 117108525703317) (lf 16643981370) (lf 117108525703317) (lf 117108525703317)) (node (lf 35738356162593) (lf 963882478899740748) (lf 35738356162593) (lf 35738356162593)) (node (lf 109412288176133265261412394) (lf 7453250294686092181516) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 12885426187)) (node (node (lf 33537319477261) (lf 810742499382820908) (lf 33537319477261) (lf 33537319477261)) (node (lf 1663170) (lf 16845283360) (lf 1663170) (lf 1663170)) (node (lf 8523817079) (lf 7969885260326791331908) (lf 8523817079) (lf 8523817079)) (lf 123153758814219)) (node (node (lf 10994520700901422022666) (lf 918833287144243252) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 5973401685) (lf 1130494776270176282) (lf 5973401685) (lf 5973401685)) (lf 3227927) (lf 9150503878454858579992))) (node (node (node (lf 1155085) (lf 1116978477548781596) (lf 1155085) (lf 1155085)) (node (lf 135252682399910) (lf 117656200593466) (lf 135252682399910) (lf 135252682399910)) (node (lf 15504007363) (lf 1130534361910591562) (lf 15504007363) (lf 15504007363)) (lf 3375473)) (node (node (lf 84023517546404981246148614) (lf 131955086458956) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 14161584323) (lf 1035944470984310868) (lf 14161584323) (lf 14161584323)) (node (lf 1957999) (lf 108856349032470) (lf 1957999) (lf 1957999)) (lf 94566456066059)) (node (node (lf 4228112411) (lf 8265006130714777223212) (lf 4228112411) (lf 4228112411)) (node (lf 6375989319) (lf 1130512367248523272) (lf 6375989319) (lf 6375989319)) (lf 1117028512710705334) (lf 10201022488)) (node (node (lf 97318390243469) (lf 1080962874132348980) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709622509781) (lf 138002265882656) (lf 123709622509781) (lf 123709622509781)) (lf 3309863) (lf 1080947480969691160))) (node (node (node (lf 647179) (lf 100067638165556) (lf 647179) (lf 647179)) (node (lf 33539064422427) (lf 8486421113790339317824) (lf 33539064422427) (lf 33539064422427)) (node (lf 56631493189671) (lf 891787497707929608) (lf 56631493189671) (lf 56631493189671)) (lf 3375485)) (node (node (lf 5972893717) (lf 136353804124246) (lf 5972893717) (lf 5972893717)) (node (lf 1630279) (lf 1080981566769725526) (lf 1630279) (lf 1630279)) (node (lf 1657386792527921200) (lf 882809985133166624) (lf 1657386792527921200) (lf 1657386792527921200)) (lf 117653516009483)) (node (node (lf 2617548835) (lf 1035922479141044268) (lf 2617548835) (lf 2617548835)) (node (lf 14430134419) (lf 1130512367516958732) (lf 14430134419) (lf 14430134419)) (lf 1711434936395595836) (lf 8264916047727113371672)) (node (node (lf 1958079) (lf 100064014319670) (lf 1958079) (lf 1958079)) (node (lf 52232909905947) (lf 1130514568285077542) (lf 52232909905947) (lf 52232909905947)) (lf 3522875) (lf 136349911810076)))) (node (node (node (node (lf 1089541) (lf 7822239228152575868956) (lf 1089541) (lf 1089541)) (node (lf 12148170915) (lf 963870384271835190) (lf 12148170915) (lf 12148170915)) (node (lf 69825498701911) (lf 1044931878425788464) (lf 69825498701911) (lf 69825498701911)) (lf 3359063)) (node (node (lf 1220629) (lf 126456051843126) (lf 1220629) (lf 1220629)) (node (lf 69823350956091) (lf 105561572720704) (lf 69823350956091) (lf 69823350956091)) (node (lf 136355549880550) (lf 8560289124092278980616) (lf 136355549880550) (lf 136355549880550)) (lf 864776894657298439)) (node (node (lf 10470252690) (lf 16107159664) (lf 10470252690) (lf 10470252690)) (node (lf 50033081294923) (lf 1117019159479009382) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023603) (lf 7969849220534656024624) (lf 2023603) (lf 2023603)) (lf 1080980466318344203)) (node (node (lf 12148056197) (lf 1116991671687921716) (lf 12148056197) (lf 12148056197)) (node (lf 52232641372183) (lf 137999849668630) (lf 52232641372183) (lf 52232641372183)) (lf 3178761) (lf 7527136356769936703512))) (node (node (node (lf 188423) (lf 864776896402423836) (lf 188423) (lf 188423)) (node (lf 3691405335) (lf 105559156588602) (lf 3691405335) (lf 3691405335)) (node (lf 1585320401457315872) (lf 1130522266879852612) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3514795)) (node (node (lf 99516339626117) (lf 117660629778496) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953567408) (lf 1008918475173527628) (lf 12953567408) (lf 12953567408)) (node (lf 7584194667) (lf 8781559983183671934988) (lf 7584194667) (lf 7584194667)) (lf 15033171979)) (node (node (lf 86322065875085) (lf 8264961094718503436332) (lf 86322065875085) (lf 86322065875085)) (node (lf 1495254455082893324) (lf 138002266234954) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 8523800679) (lf 8560289158177139441734) (lf 8523800679) (lf 8523800679)) (lf 85772107743256)) (node (node (lf 11544125602) (lf 7896161325630509187124) (lf 11544125602) (lf 11544125602)) (node (lf 66526963769431) (lf 1130511268944838682) (lf 66526963769431) (lf 66526963769431)) (lf 3244315) (lf 9150539907251877609496))) (node (node (node (lf 80999653353768227677749252) (lf 11543199788) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8120623157) (lf 123153758814266) (lf 8120623157) (lf 8120623157)) (node (lf 15637979301) (lf 1130534363252768862) (lf 15637979301) (lf 15637979301)) (lf 3506545)) (node (node (lf 18143619768341) (lf 14227816532) (lf 18143619768341) (lf 18143619768341)) (node (lf 15235342531) (lf 117654858448982) (lf 15235342531) (lf 15235342531)) (node (lf 69826438324327) (lf 855775192826560534) (lf 69826438324327) (lf 69826438324327)) (lf 98963160465419)) (node (node (lf 6375858207) (lf 864785694911365164) (lf 6375858207) (lf 6375858207)) (node (lf 16107962572) (lf 1130531058946473992) (lf 16107962572) (lf 16107962572)) (lf 13872496543863466164312) (lf 117657945423896)) (node (node (lf 1062946280693907596) (lf 1116991671688314932) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709622509721) (lf 1130494776941264932) (lf 123709622509721) (lf 123709622509721)) (lf 3391789) (lf 98966515908636))) (node (node (node (lf 2214731789) (lf 116560312827956) (lf 2214731789) (lf 2214731789)) (node (lf 94905178124558541550665770) (lf 918839885556187200) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 131407277777095) (lf 7305658325498614562824) (lf 131407277777095) (lf 131407277777095)) (lf 3473789)) (node (node (lf 5972893705) (lf 16107044954) (lf 5972893705) (lf 5972893705)) (node (lf 14362927298) (lf 1080987063388209242) (lf 14362927298) (lf 14362927298)) (node (lf 16175177961) (lf 1071961172301299744) (lf 16175177961) (lf 16175177961)) (lf 8456192011)) (node (node (lf 6644097059) (lf 1080958476085968940) (lf 6644097059) (lf 6644097059)) (node (lf 12544308436063486623764) (lf 1130525561656688652) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 16779149532) (lf 9150359763266782461976)) (node (node (lf 62125695672337) (lf 864791190053584950) (lf 62125695672337) (lf 62125695672337)) (node (lf 12765696389844703002650) (lf 1130500274902138922) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3375425) (lf 774704901707366428))))))
set_option maxRecDepth 524288 in
private def p23011 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16ec0004dbf86b636fa2cbc59703513986514829f13d5397e5eb8d7717a93976609824b174507460c381d09cb707945f44e0d9c1a01ea72cc03303aa061c0d04e5797fe09ec60941d183a206fa5c3c0fb170d395601b81850341394e1b6841707fd394602981b6975f2ebc03d4e4f824e02540a54e4d83c607940f04e35970a04022f8c67b0be137ce01e8083029e05b40698df30b9903c609380951c6a2e0c0788b9a9c9712642b04e498056012a723c5250a3209426eec1d71c2936d62bb86690cf619e26ccc0110052052c0924bd99bba05c25d7c6510b5d03ee5d78b9b01f62d1a5d7c0ed01d22d2a5c3cbaf17b203945ad46c385360b0a2cdc59b0c351a4634486278cf6189a335c66d0cd5086e459891b04360a6c14f8e46843722cc292856904362ed45c2812717362e1c00886911c9208cc34488890cf60a2410b85f105011a463b3804901c22d2a10dc6c30ece086c45985250ad23924344867b0be21a4404f82331b322222361c21b01e61a465cc8b851705185633d861484371a4410d82af1b6a0ab210dc14f1166149407387671c921a2433d85f104360a3414487f3111209be05a8232843722cc48d86c30ad238dc140821b042e09ba724c8fd123615ec72489191b52105420d8421120e23cc1ef844a9c93246c28c85690ac60f841f488f30b1a241a348cbd30d22391e16188c69b330a2410b82808d2322cc48d85250a3215a414386911c6e094c450469192362ea447e85250a3215a42fb86010d22039c12987671142365c1318421123236644794e43855e17fc7218a689c8b290c2ffc5ff053a0a8c55445ff94660a7c50245ef8bfe17ba721c2a113e117960de85db0bb2199433a85d30bca371c70182a108da390610384ed09d516362a0841f0b1938fe6178355187138f60df8e3b802e049a71cc095027e049271bc21905460a0271ac0e501c22e1a33bc6770aed1a1634386851b5138ce5dc84af178535c66b88b48884b044c2128bc69c4f00ac0244de186ae0d4c7134b85812a049a5b1cde1170a2d8c0958b66970b04d40968b849bc32e1c5da813116d12dae03d8de10bb107260e48b6b16dd38c601680489bd3111c1d748b186b20d545bb8dd916f9164e6038d771809163e020807b0b5a164c2e985a90b1e178c0bd8e031b8e37a4236823911620ab448d82af09ba081a717c33316ee0ce401080609c5b01046e381a908f630125f0c0e101a507260e481c717c138760208e1c9c5712bc5fb4e2986aa0d64713cbf71aee2fd2712c03f00f6179c06d4e23873a0e7c21b8bfa9c431a1c2f74b779aee0ccc1a38b769c3f021c0428b4a96d7070c5b54e1d8046011a70dcbf708f6311a2d3c5a700c5370e6e182029acb145c2bb8d650cc138662c68e178aee3594342459d8b3a1a146c6467d8cfa15da70ac03300d5384e33a85d88b2f165c2e94e1189b62c22707c14d025a01ec0308e0d8b5219cc2d24e0b805201aa704ca6309b629820a4c57b005200ac0a44e0786aa0d646234e058b2616b403d4e0382f6069a700c0dd009137ae292851904aa37aa6ffc35506b237f660c8d77182d37ee6bb8c4a9bf32f046bb8bc29bef245c0da88b48003011c00080d29beb00b40254205840a01ea2d3c5a70cea17926f9c6650b6d179e2db85978cca16b2102c5b1040a165c2f34df1895e23f26f7c05100a62ee2497c4df125d09be13780d30bd637b633985b49b83011c03d8dc10b3d22c60da88b909be22c26f5c2c7055937a6020807b1b8a16b41578593055a174c6f3c239034937960aa80d29bc715e40f781de9bc319d42d54ddf8b9605ba6eec07b1b82172a6edcdb51bad3766014804a9baf0ab40f482c69bab16e432885d49ba7034c02385b50ce6167a6e8c339064d373e1a383329b9b07cc12a4dcb8d12191633d86449b93175c03d85970b61371e0bd81a49b8b08046e1c07b0bc6370633985a89b7f0d5c1a98dbd989e35dc62b465b89e616662cc865a9b7714dc2c58d5b9ab6157a6dcc015003606826dbc02f009536d60f985250a3209526d9c3d1092a35fa6d8c40d072536be1ec85628b37166c3384dad82ca10f26d5c5390926157a09cc111027136a629b8d8c9b4f12f42bf4da5816a36826d1c54505f20e826d0c21d0465367e2a785629b3b364c21e418b831600722ffc59d0bfd366e2a68d9987c2158a6cbc5430b19365621d8d938c2a19ec31b4d91816e05126c7c36f07b6103c05b83949b1b15ac2c646178cda185a312c6250d0e170224dc49b1b17152c2b04d898c5a18fc2fa4d878d0e18926c2c3a11b07184c30fc6870c3d36062b5858909e21a1434386569aff157c6bec43b0cd619b431c4d7b8a620edc1b4837c9af3004400c82f49aef0b6c19b418b8312062c2964d7581320de26b9c54b0ac908be00c82d705b20334117852c888b11142bf4d7196b20fe45ae432f85aa0cba6b7c2d306010cbe1a2832e9adb067c0cb801c9ad710442bf4d698ade0c842608d6787fa15dc3128d658d0e19da6b1c5770bc2197433f4d6189aa357e204857e9abb15bc19084029ab7199c090c6870d09026e04d81209ab30dc41b9801c9aab35546abc4c3122d35564388d538336222a6a8c4c703fa13da6a7c57104320a74143827e9a9b15bc20b836d07f9352e6a48263113a0efc44c4d49917e0efc4614d4784c6228a2afc52f0abd) (q (ReplayFast.packedGroup 6 0x4340f48c1d1236163c21288b280cb017c0308c5f06aa014401e815700f616ac33a85bd0bb2181c03281ed181612bc13d8e8d037a002408b406580be018462f835500a2055c01e807b0b5619d42ec8bfb00ca302c257827b02f606f2032c06117f6017c62f835500a2055c01e807b0b5e19442fd83fb168215a40f28c1d00ca13b42778363067204540e582a9054e29a4126824905620fde2558d6483970d5403d85ab0cea181c26d84dd06520034168411589de01440ab807b0b5a19942e9827904ea04540bf847908ea359208ac2a309ba06a2032c07b0b5a19942e985a90ce6178c5a08569040e370c15881c1037e05d40c382d1034a2f9423c84750492072c6b2406180be0454030806507ee17e403e81f31d0517e6030805f022a01941fb8dbf02b2014401e807b0b5219cc2d285f91bb6304c0d18e828bf3079c03243f782b2014413d81e707ee0cdc16a801b03ce06cc6bb8dbf007a15e403d85f90b5e16c42c386510c6617ec32982a9054e373c0ef895114be139c52b81fd182d297e11c846d0361295e27381fd061630522fccdbf007a01ec2d486730b4a309475381a3838e3a440d1406580c2045402f8a5f00ca01f474181e907ed019602f811500c2297c167833705aa35dc6df815900a2295c0f480650bf2298e23d830b17e5295e52b8e9694bf0cdc16a8d7704f631042f24065859e30ac5fa858f182d0186030811500ca07bc19b8e931d2d295e1858c2690ab136c26e8e0902222152167cddb1871019608a833705aa0b3a030c115066e0b5403081ed1d163a52030c115066e006c03081e5037e01941fbcdcf18a901960e0805f0a3204546bb8521091a0cdc16a833307ee36fc0ac85230bca161c6e7806514d2298c26c8a6d06ba297c20b83b114ad0196028803d00f616a433985a506660ce42b4811104f209d40328e2f16da2cc45b9847b02fd17966228c4e80c3017c607806100fa39a20d1c02100c501862c3805f1b7e01440ac803d00f616a433985a50a3204546bb8521091a3a545f4847b14c6044473480211d22018208ac3f900be36fc0ac805118ae045460381a3185e07cc0f48c430bc9068e1fc8115180e017c62b8dbf02b2014401e827b0b0e068c0f38c19010a01ec2d786510bf60acc15341a380be0fe462b8587022a301c13d8bf704820a6c292851904a227da08ac05f07f2315c6df815900a200f40f781ed03ca30bc5fb8c190b0e021403d85af0ca217ec08a82410551045602f8dbf00a2056401e83f903ca3064042807b0b5619d42c881ed17ee315c0f78c2f0b0e2cfc1fb8569022a09e413a817f08da386c6b78c3d004e0c14180839d0592003c0d18e251d3d05fe03d85b10c66194c2d686650ba60b440d484e702fe09342778d649887020c5eb4c418b0e22e22f2cbf70b1e30621a2c24117ed017e1a2805f084735dc733405f868a017c028803d18a607ac0fa81f703e230745fd8c33181602140bd81570846312c62083230bca29a2620c03d05a211b42758d6f09f6310418b8c5c88470d44168846d08e613ac27d8c5c868b01440ac83f903d607d40fb81f10846300474b8c2f18260ccc1a28085062217e461b85db88da13ec275442383e207d40f583f902b2017c02885db1aee0ccc6e78345059e315421184fb188630ec18b8c4c98870c441858c42884700f4275846d0bf22fd42118c168bf300f41ab8e050bf13156042807d16e517e601e85d30616380c5f942cf87f20b3a2edc1f103ea07ac01e8c0718322fdc042842309d213ec62a8311188e35bc18b8c3c884705ec275846d034e0b442e984230cca29b42ed85f9036e07f41534e0d96fa077c089c1c71d01017e02f81f71d5a30ca02fc1110226014401e8e0f03d607dc0f88e83180239ec609807d0042071c706805e9d5b09ec0f88c0a9c1f09ec70781f11d293aae23682d09c1f09ec1ab83f900a200f40f88c07179e39a4199808300420ce47074ea998be0e7c5d94ea79b9e2e02741cc3316ea0fe47414e6998162dbc1fc8e689d4b2ecc61c808f04f6047274ccbd51d32381a751cba9175a3a86744832c9ccb161c73245b38b6601ea746c27b0ad212bc1fc83fb1d1229a40dd81bd06522d042c182991d193a7e5d883f917593a765d9835517593a6e2c98355181d3a660968b769d2f30ac6198d7707f230ba74ac59307f2302a749c30b05aa309a748c33906653a3e07080d481cb00f407280d49d1b060c0c084c91ac938ce10d8e3317950cb6257832c9d170c2c6014e8984f6002c006811d064a06f2743cd7718a537ce0728df29c0f381c627835118ad3a162d4807a9d07373c6174e81856e09ec4a34e7f9bde2ee473ec17b05a137e61a983571bf1308e611847f182d39ee1a98357185e39e66bb8c2a988b0c2c6224dfb9bf6314a73bc2b7153d39d61858bbe8b030c141b2850109090b3e601830b0b2509f623d8e0284ef12bc52d81b9161a0cac196827704fa16041674dc9895e296a168cdc9034d0b3e26482cf05a2359272fc35506b2397a739c29f11213986730829d05422972738c9ff153e0a8c51f42a584f60a92737c0e50106374a0e8cc0f03a22f9a736c053009e0154735cb6f1cd3373c6034e67866e312c16a830b188139962578c529c7300840118b6d1c722e22731c2b7040d374e01e80010c66175c0d280090006374a000c03d0b46) (ReplayFast.packedGroup 6 0x130c23b8d648593161c07682f9161106f66258c4f0b0e297413d81e5180903b62c3842e80cb055c02f805100160b3408e827b0229017e032805f010602145e981e917a1017e02f81f300be0b240328c2b1aee07d471f80ec80bf017c0de8dea906b172c0b945e7811e03920dec1e900bf017c26b82c900ca30ac0768d771c7d017e03282cf00be07dc167405f80be019421b8433059210e41ce8051008a2fc461582fb17a635dc0f880fb029a30bc5d48c0101da0c8c047817b01ca16d42dc86730ca2172c2ee816f022206f2076c2c900be10dc1ce806500a200f461583a7175230c4047815501da109603d85e701a90bee2238c3085930bdc02f8433086e060628c85231bd105f6219817d05920b3419b818082fb0d6421b839d086600f417d830f08f62cfa087c911122e137c48f40658a4a146414d810f0106021403e8bd102f209ec03281e716ee2f5c5e681eb04b22e6c5ee824b095e27c2032c10f010601f45b4808517a205e413d81e71b9e0bdc290851903d612345eb8bdd179a12bc032417983ca2f3a087c57902fa06cc13d8179063a35dc0878425106a079c60b8b7703ea297c02b81c71b7a13840ef8950906b017c6bb8433036604342bd8579106a07ac60b8b7700ae071c0ef8bd5028e04b43ff4835866635dc18e810d0af6148428c8dbd091a2ddc02b835d1d32051c41a88551071109602f8179063f0cdc16a81bb0865043e02f817908660cdc16a8333067235dc0be815700a200f403d85a90b5a19cc33285a50b6e06ec61d8027021e05fc0f38c1716ee071c031410f82f2017c19b82d51aee10cc164817d00a2055c01e807b0b5219cc0dd8c3b004e16ac33a85910b4a05ec007810f1c5d06ee187830b088e30fa0bcc15700be00f40bc843708660e7421c81f90376311c1d38bad18a2023c07680d50b6a19cc2e5831f17ae05cc15b81e718310c7e5d6842517ed06ee02f817d02f207e42198439086e09ec0ab8051008a0d5418f83231496298c0fa8e070bf20e9c2da85b906ba19cc3288bdd170e29942e585dd03ce05cc0dd81fd1849298e14d85250a32298c0f58bb317fa092c12c89f094c70a6c292851904b2390c1628a4294bf0a6c60b8bd5058a169e15b8a4283f310cc1a8818082f305f40ab805f00a200f403d85ab0b5a19d433285bd0bb2181c2db81f90b4e05e46238bad086e023c1ce83a701aa03b462845a783f201440ab803d00f616b433285b700be10dc1ce85f903ea05fc2d38061175917e621b839d007a313c5d983a7011e03540768c5a8b4f017c2198437073a05f40288157007a01ec2d686650ba616dc2d586750bb209ec14d817f02f606f41908061176607ac19484eb06ba0b145278a3b0542371a194c03d1d5501860ab805100c107e60be805102ae00f403d85ab0cea181c2ec85bd00be07e40bc818388660606187844718a105e613d815700a215a41fd8e89095e0ca40de81bb14d20ce4264800902f2060c0c081c10b06045c094829900ba35945988b390b1f00cc03944ef9c3639f20fcc1f900be07d427741f98b1e05f40288157007a01ec2d686650ba607e45fb82411b8d07e60be805102ae00f403d85ad0cca180c2d586750bb216f40d9829b00be3a2421b843303f20e7417d8311061e11b4275844709f631622c7c05f086607ac158c447061e316a0bec15700be01440be8d7706660cdc19c801b05aa0ac40e581f1037e07940e0858f182e30ec0138b770b4e2f922c7cd7706b21792158c437073a0cdc16a82c91aee00f40e581ed03e2079403d85ad0cca180c2f282b117e62fd2158c03d14c60bea0e5c31d0396164a0bec15700be0aa42fc817d06b20d5474d81ed1d3a38a41258e6f17ad05f60ab805f00a200f403d85ad0cca16dc0be81ed056230145d08437011e0e741d380d501da3022158c1ed039710cc18781ca82fb17e40288157007a01ec2d686650b6e017c53081e514be05fc0be858f175905f602f815700a200f403d85ad0cca16dc0bf83fb02f905fe01e8bf5173e10dc047839d074e03540768bf882fb00f403d85ad0cca174c2db85a90ce6178c14d85250a3215a421b839d17e60e9c12c80d9187a06fc0e0820104060ac472184d909b60b440d4817d04962ccc0bf4c3d8b5a19942e9803d003605d40d38c3988da0c0206cc03d1cba306c5d180ed01b12fce2d686650ba616a433985e3007a305c5f281c1037e05d40d2824b17552f9610082b717a9297e0288157007a01ec2d686650ba60bdc52f8bf71c3606a41258bac94bf014452f8433061e2cfe2238bf894bf0b3401e807b0b5a19943018a5e94db05d41684a6180a2055c5f4858f1741297e23d8a5785f60e7421b45f980be0aa414d85250a32303c62b81ed17fa17e419182591766390c047824b17ba27c40888df28bf3303c0f68bfd02ae01445d9858f886e023c125839d1c4913be1878c5b08f3111c21941d18b5a19942e98c0f03da2ff401e81d102ee06941258bb2855307d421b8157049a0aa41d381f117d230245d0847581da10961258dd285530a9c0f88c04854f0d4408a424d886e0e740ab805103e22fa40308ba08397111c604411583e2301a030c08f0496389202fc0610846018402f808317b5019623d8a6080bf017c0308c5f18a60d540328c3303de302c257811503e62fea08ac05f00c2317c0f78c0b00a2))) (q (ReplayFast.packedGroup 6 0x1941678159185e373c0d18b7480cb05f4076811500a200f406c806503da01ec2d686650c0616ac33a86070bb216f402f827b14b6297408e811b001600240468129036e07040e381c302fe0ac426f8a57037505fe5cb8b8117ce00dc035417d81da0454028803d01b2024403281ed00f616a433985e300be303c60082c105662a6454f84db040d03b60fa8065822a036402f8051007a019403d85a90b5616b433986750cca178c2de85d90c0e174c0be80ed02fe30ac5f882cf1aee30bc701832d08da0b2c0e8cd6f184d05fe02f811500a209ec52d811d001206dc0e38b7702fe38ac5fe417f822a014402f827b14ba00f4701842d1d4903b60be811500a200f403d85af0ca218c42d586750c0e036402f80ed18562fc46008d77185e05fc6b78c2705960c9c18a8339060a30c41b0839d074e10e42158c3282ff01ec2d586750c0e11b41688175001a06fc19381c10672370c276836281db05f408a8051007a019403d85b10c66194c2d786510c6216b433285b700be07445fe8bf502fe03b45fd41d182fa0454028803d00ca01ec2d486730bc60364048805f03a20804236827d17e610b458684d91b860704180801b037d10b626f84dd0b2e296a13ecc4f0b0a0c120e8c17d00ca0364048805f181e29840e88587058a39dc5e7420180f616a433985e301260b4411c81751cc206fc0e0820082fb0454028803d00ca01ec2d686650ba616ac33a85d90b7a036417b817d085a09ec5f8827d059d10b628c8521091a017c0288a5b14ba047408d8a590012023409484df036e2e5c2f281c1038e00e4211c06b170105f628c80650a420bdc246811501b2017c028803d02fa2fc460082cf08f62c141688b0902ea136c164c1bf0382370a0bec05f00ca146429082f7091a0454028803d00f616bc32886310b5a1994301842317fa05f41648bfa8847017c03285190a420bdc246811500a200f403d85ad0cca174c2d486730bc6036423b842309da370c10381c11cc2179c0df44238a32148417b848d00be10b402f82f700a200f403d85ab0cea181c2f2832f18ae0b34211447785ee303c716847b14b20a8c584442d88f616045834065822a01440328477085a30ac5f8817b065213ac6b784fb184e0c5c61b442d80a200f403d85ab0cea17642de80d900be09ec52e811d0236002409481b70382071c0e1842d0bf300f403d85ad0cca174c2d486730bc6371c19482a11c8111de23b847983e2300223bc11500ca036402f8051007a149428c807b0b5219cc2f181f10b262fa423b84ed040e0944730447780a200f403d85ab0cea181c02f84eb06520d8c0068dd0822b055c0a68bd280cb019406c805f00a200f403d85ab0cea16f42ec811517e209ec08e811b001204a40db81c1038e070c216cb6d1c2a2f7a08ac5ad0cca174c2d486730bc600f46e38e03047211b423984eb09da13ec1038e61186d019602f8051007a07c4600815700f616ac188830b0cea303460185bd0c0e13ec1978065022a108e193833906c503666ed809100be014401e8c1302ae17e4612807b0b5616b42d785b10cea199432886330b7a176430385b70c62194c2118c171bfa03640f68ea117fd03666098c2502ae017c5f580d9183a03b60768587073a10b421c836509da139c236830488470244609815700a200f42fc807b0b5a199430185ab0cea181c02f847703da2ffc211830f037611e460d4477984a05f423b45f98122304c0ab8051007a01ec2d586750b7a0244609815700be01440f88e57023a023c5d145e782ea379a2cbc29f040d16161ce80611765036621b839d074e03622c0ce11160911de17b85190a4212346098beb184a30742c3847b161110be60e839f1745108e60982b1184902460f38090856309ec2c38a5c84ef12ac2518d6483a3312c6058c5f1aee09ec6e48c528377017c0288c5f1816108c6298159859a0cb207dcb0d15fa107c56f409183d20242049c59700f5024602f809101f607ac71f80931cf103ee0488051007a03ec6198bd3029a10dc1ce807b0b5a19945d485b70bcd03ee0488b3d17e2017c028803d0ad205640f582cf00f616ac33a85d90c0e024c6158d77185e0794600817b04ed024e1678bf10a42146417b847b091a2c1452c8b0909b607945838c01041606d44bb409180be149428c81570122024c21b843303d610e40dd81bd1aee0e9c12c8e9d1cc203ec714824b1452138451240fb808a17e462d85b501f62f743398834837b10cc703832f088e30ec18a8c48837710cc17b8e07065e06ea049c1eb1b7e317c1ac83551d0e06f2048c15700a200f404881eb00f616b433286030b6e024c0be817f0122055c028803d00be01ec2d486730b9610cc21c8437073a0114292851900c2111c12c8b9b170e39840b9409388660ac42fc409180be07ac0488bfb17fa161c52e827b1cb502460ab8051007a07ac03d85af0ca218c402f809105ee35dc0e8809304f6296c7328a5c8127024c0ab81eb00be148428c858701da10b41ce84390b0107460ab8051007a01ec2d586750c0e17642de805f03a236f413d817b1d120c9c08d81b70672017409481c100e22e02048c05f0a42146424681bd012211ec52c8b0904f6161c049c1e5181502462d586750bb216f40ab805f00a215a462f8b4303a209ec0bd8a5b14ba046c08e81b714b2161404980910532) (q (ReplayFast.packedGroup 6 0x371426c8e6105a206a4190800302ee092c0318b9d03aa2d92072c03d17462e340728bea8127049c04a8089003206040de405f80122f2c0bc8bbb17862edc02a835503760214004821b007a01ec2d686650ba62e641258093034a13640ba82c88017000406b80090436002c0f681cb023a05e417b8e0700be060c09380890012086c01e8055023201ec2d686650b6e10dc1ce80f101a9017e0bc8127012a022417b8e070012086c01e811b00aa01ec2d686650b6e046402f84af1d523a3c5cb405f807a2e2c02f8c0a823304645d9411b807a301c5d68b9318a6014c070839f084901e660c8bff095e3092005c1f90a320bdc291800b086e37a4219400b8002035c00581cb024e022404a82f71c0e00f40bf807b0b5a19942db81d10002035c005817f024e0224292851904b2072c17b8e0700f2046c71e81c102bd05fe291851905ee0ec4290848d00aa315c5d68c531c360e7c392415f85ee1464290848d007a068c6e28dc308f6382414e80928237306472e8ba3085e015471240798016072c17b8e07007a057c03c817f00a613ba005c2f71c0e00245e58bc3176e06ec23d805500122eec042803d0482024a000c1f503f2035c0dc800b0396049c04a81f1011200f40008437073a07145f48b9f17122fdc02980e101aa16e432885af023601ea0e2c0d70372002c0e58127012a00640e28301040107160008437073a035c0dc800b0396049c04a81f1011200f423681c51c06014c0bd85d7065218cc2dd811b175a092612580da8237149428c825901ae002410d83230235000606b81b90016072c093809503e200f40008be91c722e7c5c48bfb00a603846f08dc08003035c0dc800b0396049c04a81f100320714100830104fa05ec029803d08da0ca470183530bae2ec45ca8633049603840004201975608045c841c5971608045d0400b80122eec5e18bc1176e02140058437074e2e645e2815b08e9002e00481f1177205ec10d84a9096201545dd8085166a00f42b4800b178e37e4168807b065217e42d684eb0cca13b42e98dc31b8e07140da8547049229741fa8d64837307d40dc81f901ae072c093809503e2057c153cbf704fb2eb45c98201849603846e941f982b605445cd41cb810602145e8415f859a0d4402a8127012a022401e807b0b5216ac2d686730cea19942cf85910b6e174c0af81cb03a32e7c5c48e231d1d072e0938095011200f40bd800f00462e0c1258dc682bf049c04a8b8b1742057c5f441b980122f0c0fa81b8837705445da41b981ae00245dd81b908660c3c2238bc4837300245db81f1177205ec1a88055010a00f4005831105a2176c5e4415f81c2387206bc009043607ac06b8bbd059e049c00c815f095e05f619b8c2e82bf035c0f28c0081af079c004815f01ae35dc19b8bc10032049a06bc15f03d6002410d803d0a4a14640be812704b20064044809503ca06e421b839d037a072c2578bf7188e2eb45c9817b049603840dd80d68397301c5d0815b030106f601e8bb3181e2ff4627815b049605ec0ac81bb8b7219442ea8c39035506e60f28127012a0224004821b007a002c0bf81810b2637ec5fb8bad172605ec2c3824b01c227dc06981b50b722514328820b0baa28dc26c81aa8303049c04a80890012086c01e805506aa12bc5f48b8b1742038412580d30b7219442d7807b01062f3a0bfc00b024e0254044803d181e317c0ac80531b7e16e432885af02fe01ea0afc15f086e10cc17b818082bf00240af833700320b540938e7482bf14640f5852105ee1234004821b0a4a148c703817d04b20ec40f2807900a6068c2578e1b18a62eb42c3815e8347049c044800b17663aa45fe824b1c4a05fe0418bdc82fb07940bcc0091c65057e1cf8af080f3146429082f7091a302c048807882b300f45d98b9701ca2ff208ec15b17662eb408cc4af174103961258be08123303c23d8be880f3303c5f48ba10b0e092c517405f873e3a3a005c15b02be2ec2004cddb0122017c004807d00f2002c5ba82cf1b9e37c4617400b80be002c048c009010a020c5e88009010605e203cc1eb0012021402f8c13023607d4723400b84f622b2004cddb0012024402f800b00f20034072827b14b6297427082c517ba0adc51f40e5801201e46df8e3f059e30cc6bb8359037901e60fa800b001201e401e80450232047473d8bf1186630ac21b8bd3074e0e745d48b87011e03942da85b90ce619442cf85d5008e380c013846d03a1047602f809101d9046e16080d882330464005800906a20d5c08d8c33063e30ba08dc00906ae0d44048805f04f6046c18f81f8823706cc2bc8c531b9e077c5bf81c7129504660fa80911826017c076c5250a320b1412c80d99cc239c2005c0090122017c2928519001636fc006808d06b20d5474d81ed1bf606f41628e5f1aee096461782b71ce102362928519059e303c0f682c517ba019615b82511ce100366ff8c24801700240f88c010016164c18e83530552302a005c357054e072c60540099bb6036402f8051007a045403d85ab0cea16f42ec860701da05f40328009059e30ac6bb8c2f095e0cb4195800b001a0ce408c81b9025207040e3807116e9002608a805104f6047408d8009011a023c09481b70382071c0e18b771d4605fa032c17d01da0454028803d01b201ec2d586750c0e16a433985a500be) (ReplayFast.packedGroup 6 0x246098041185e01445e9814d010e003c71f807b0b5219cc2e585e3003e0aec10384ed06ca10e417d80fd02e5007e5e9814d00a2304c0438bf1008238fc03d85a90ce6178c16782c5185e00045aa8c3307f237d45f1817705760b4410384d91531003e6098bd3010e05341628bf100820aec0118c33001e05ec23c400f8082003c276801e804701441a983f91b8a28fc54c81b508f1007e043814d00022d54219843708720bec1ce8ba9011e03a406a85b50ce6172c2f1816f040604a409681c11c162dd2007c14d008213ac1b2846d05f610dc0d3839d1752175c04780e90c6616ec06a400d80120b14011815700a200040068b5917ee306462b8bd700820adc043800f18a6007c02b843300c2173c32885af116201ea00fcc1917ae021c028857b16fa051c0968847108610cc270843917b1003e0008b5917ae315c0ab80511b7e161c03d8a9f149216a40888673108e172c0a48e0102d9003600482c50046003400f805900fe0acc5ee8b37179a149428c856904b22e6c06c8e4504960fec25584a313ce003c504407f82ae014400082b7010e01fc5fe8b4f1c5210cc03085cf0ca216bc03d803f173d01fe04382b702ae0144020807f06aa01ec2d486730b96020403084328103021c1aa8001086e0e74046407f8082021c15b815700022d842198437073a01842e686650b6e2ecc047824880c310e40148e0102e501662bd8147086610dc21c839d00b22f345ee8e5f16d202040308b9a80b3055c02882b7010e01fc5b6812d0d3e016203fc15700a2010402c812d17020d54044401f80120b14011801f1bb200045b08b4b1ae22d7415b8587153d007e162857b028e01fc00f8bda80ff15a415b807f003e2d045bf8003825a20fc41588470006210a03fcc5f17020fe4096883e801b00045a98beb17a2003400f8c1d1bb22dcc03f8437073a01845d1407980022d845a88b4b095e09ec2d3402383e20024292851900463064603827b04a20b041a282b313cd018e2488d8080bf301c60c85791c19008e004815700a200041628023169e2fa45f58bcd04f60adc04386ef148628fc19183f900f62fec2d484330ce610e42e5817102e604ac09680dd17122db40188048804700241628041004610cc21b8439073a017c031827b00f237640008b4b1c3e0adc5218a3f064602360308b4680f300240208023058a10dc219843900be018c13d844717a2306c07682b514860c8451d834d06ba30542758313060e308a031c43308720b145ff8bcf056e021c076806314860c8c126406382ae01442928519022205c42e786510b5e01ec19182590bfd017e1ce804102ae01442bd857903be051c02f827b02f601e4031808d16d2071c040894d036e0c8c5b5408d84f6018c15b80871d02290c0e38323011301845b2407984f62f445b9812d056a20aa02fc15700a22ffc5b78bcf025a020415b805982e2210c41f85cf06462eba011c04100120b140ab805100b2017c13d807901da0fe45ed82b7010e290c191807b0b5e19442fd802280f3007c60e405f80ae39a407640598af615e40ef814700b209ec02f806307f22f6c0898b7e80c728fc4a582b7038e2da202fcbd116e6307409683f9106101665ff8b6f179e302c09682b707f220fa011c2410549007e1fc80ec80130794004400f84f209d42c18d648013002408a81bb177900266f785250a3209640f58e330012003c6178bf1059e2ea4257824500022d544f88a250222208c0a4804a801f149428c825904f6003c5fb8bad18ae01040bd808f049627dc4f8858709be314c0d584370bae0e7431985bb01b5003e292851904b2003c1208022801f09ec37289eb13e20c8c1fc8119095e0c940478bfd18be05ec21b839d00c2036c2dc85b70ca219942ca85dd0b7e003c0db8117003e01640e081290845008e1218b9e801307ac71985250a3209640008b511802301c5f48ba1181e092c1aa800905ee008c21b839d00c22f3c03f8dd916dd008e6058e950b0e28a2004cc0f1676148428c8569180a123404889ef144628bc516800384f209d41fd858304ed00066ed800900022ef4093801902fa0024000821b00062fc40f68c01095e07d4167400380022ea4001814f17a5000e06b800100122ea45de8127012a2e3c07081cb1c3a167c33985b50b520154044803d00f603541a9839d086e30ca000c0030001002e0938019066d000e6bb8009066e006416a8127177e0c2c5e040018012086c000800303da0474000800303da05e409380950112006406b81cb0012086c03c800b007a01140118dbd188e2eb45c98c0701c2014c02f807b1b7e13846298437058a397c1d382b702061eaa02fc03d0b5a19942db805e8047000400181ed02f2049c04a80890032035c0e58009043601e4005803d008a015408c802300f6381c1a9835506462e5c62f80e1086e0e9c1628bdd02060adc3d240238012086c0f68119007a16b433285b7004612bc6028b8b01c2017e06a839d05fd008e2d486730b3e00f45cb802300c5000e0fc80d70002017c093809503960a9c00080d70016017c292851904b2002410d80930366000c006835506460232001ce3d00aa049c04a8089039600f403d85a90b5a19cc332859f0b6e056407280031c722e7c5c4806381c2011a001c055007a01ec2d686650ba616a433985e30b4a0704004821b0406)))) (q (q (ReplayFast.packedGroup 6 0xbcc01b84688c23051c5c2832a8c1f05cc315460b8c4a04ea303c5390abd180e2aa852c8bf312fc20d85f90a2614341268dcb040117e620d84bf0a1617e2300c5370abd17fe14c85fe89ff1194231803b09fd17fe264805d0bfb044c0b78342875715541d545fb844202c411a45f9883608b22fbc4d500d2077a0f0c4d3033607822ebc3e70ac5028e05185d68bdb151c2278d648bd314c42f3c219054606422f2c5b10879178e1ee84e08bc304840dd45df8a5208c22eec40707ae11da2edc321045917661b582028baf0da41dd82028347068c30e45d5893a15922e9c1130b3213c212cc3f904b1171e70b81ba832315c414581908b87171c2e18ccb026232ca2e3c5c719cd17466d381188b9f106c0e845cd99da33ec0968cba8b37166c10143fd87fa19f22e4c4e50379171e66381351951170e095812d194116fe01a806e884b0dbc1c98d6f075d0ade2b584c309be045434485bc8323130c0da82b6811f023c212417782ee06422dec53f0375031e00c85ad1ab2031a2dcc5990cdd16de30b86468b6b1a440e845b18302045a212c03f084916be01d801c8b5b115c2d5c5530a59142e0bf868f0c5605cc26d824d0a16080225bc411096d16a64d0829512a1169e1f485668aef102c2bb45a5905e0a4c51e4243848633822cfc369076a080a2c6c3690b19165e1b483b5083e36741014595883e037c2c9c43d0b230604347458d876a037c10186170d15162e28f82328b13101c2bf4585880e0e4a08fc54f0701033e04a811e8193033c00880c88b07066c118458185c606f20e4c287039115de269857e8ad30b1c0f482c28a2f044c2cc84f6869300d41a484ff85aa0bd227dc49d0acd13be294846889cb05ec08b44e18a9a158a125c421049512ee1b48615037909de25f827683930a7c0e444b9833608d225bc069029512d60cd823689670bb41cc44b18aaa0ec2255c36f072d12a623285210afd128e089817304e911e6293846508c600ec16b82f488ef0dbc1ca447585da11a2217c55504a509de26d8276885b057c304442b8c2a108e20f84058c6e10ea201c4550039100620d824887ff0dac31483fd8c2e080a1fdc4c5067d0ca622a832887f3057c33b43f5899615fa0e6c1fd03990e9e053813c8707083c1634381893a15821bfcdb50abd0df60b7862a86b3085c0e5435580aa013c19f435380a2013c149816902750d461b581d4868b01541aa81a6867300440d0432d806a01b2195c40b02950ca6229801c864f103c2bf42df85be0b74296432585520bd2191c36f07250c7e28d856085f7087411842d988220182168c07d0042011a167c40d0afd0b3601d82f4856f0adc0fc42cb85a60bfa164c40d07290b1627f857e856f388433b4149834e377a074c14909c9010612280411baa03a2158c34d00dd0aa616c82d70a5907660ec857e854f385c10042a5822e0a160c0843a84af0dac17281bc849f093c28f8256850715ac70c422f807208ba011c14f00450a062b88e3684ff15ac6dd427d8ad6365a023c03d008d09e62b684ba84ef15b425b42758ada12e212cc56d096909362b684b2849715bc20242498ade1002116c56f07f9036e01f80da843714cc11642078a620e0a102c5310701080e298837e840315ac2c441f98ae209fa0eac56f080507462b783fe839715c414241c98ae20a0a0e2c571050106f6298837c837715ac2c541b98cda188208ac67b022906de33d860a835719ec2ef41a98cf6170a0d3c6731d09069630085f6834718042f441838c0217220c0c63f0c7905fe31f862c82fb18fc311417b8c7e186a0bcc63f0c2105d631f85c682e7197432441718cba19020b7c65d0c1d03b634380ec82bf1a1c32141598bfa19520a4c6330ca5047631985d0823719442f641198d0615da08bc6810aed045633c8576822719fc2bb40f18cc6145a076c6610a2d01060208dc681d3023c01f8de481cb103c6c840e18ade394a06fc56b0b1903662a68dae801b0c7400640d785b60bfa000c00116c103560008b5c81a700045ad409380022d62048c00116ad02360008b52811700045a8408980022d32040c001169501fe0008b4480f700045a4407980022d52032c00116bd0186268857e80bf19742f0405989aa077200fc2451ba500360f480028013107c4b840038012003400f8002801b149428c8253058200045aa8b53168e0acc00640238116037c06940098006002400fc04b005615ec6cc4009821a086c0008b5903d62d8425781e516a1000e00481ed000607d4719400d8486224a001c00903da00042bc800d00062d546178c13180207d416784af009600ac0168029029207740e48b63100d000e00682c5001207b4000800316b22f5c6ec805e8007002400682c5003e0164001827b0046012a001c2c503da2ffc6078bcf056e37645e78b3b0af615a40a3800316dd01660fa8008804715ec2bc802b005205240178b63069e20c441983211059007e0f6800116a607d403c400d83ce00260068bb700822f0c02a8009177a2eec10d82c5176a054415b8087003e38cc5e5835500f616a433985e31b8a398c0e084d914da06fa00fcbbd176e086c2928519003e0c8c032401f810e054402a802309da007a011c08702a2010415b8205004607c45dc402380022d240e38dd916cd007e02084eb03e211b473f400f805e0122006c00d17e2) (q (ReplayFast.packedGroup 6 0x224a077c0ef0e492e3e1348758971b1f441e387be97130da42e44acd959a0f1c1e88b88971712543b44acd959a0f2c5c54acd959a0f0456a4b8b876e2baa5c4c3bd159d2e1e1f383950a3a175a4eac9e108362752202c0e1082e10125c2c43b107209224eec495092227723c3c3d3077a1e1a4e4c9c913b2105c4e849c9883e106c4e44b8390f60a4442d4b81892a222a4dbc4c9136d2dfe1ea83c10f852dde3ac825d11252c2e2b7856d16152a662b7856d15312dae1908b6a96eb0cdc1a74b6f8cee361c6ae4b6d85da172a4c1c9830982130c4b44983930613245634b6b882e10146a6496584d61ee24b1c9630982130c25f896495870f4421d49859586130c25f89849303260426084c312cd26064c084c915892da624c8d7296cf12642b24b65898612fc4a04b63883e0efc142866096c3385c3304a8d883e2a325afc12104012806530825f04d228025aec1ad16b70bfc2444a4586da29125acc56b0ade2c324bfc3d112fd2ce62b78b3895872ca4263898092ff1254370496392c62b0c264897e92c71314263896296af06e43144b558a720dfa5a9c41b05052d46135877a969f079c2814b4d852a202a5a5c28f052a25725a4c55308b214b2530ca6115412d1e018806a968b108420d8aea8da71b4c4da437f8a5e0dfa5a1c4cb08a2125c2314b418a6e14e45604b3f85420ada59ecd7d0c0124961b5881186d22b8a3fdc9250ff60a444084b3b851e0a5c14a8800889b1134231478b936a09b43c5420189be14fc1004b3986d6172259bc2e50b912cd614881169667107c100447d889e137c23e440388d6119417884029663060420f843a960f154c12a4b0587c215342b24afd8a9a17522e4c5310b9126b64d689b4925f24bc49b4ae7822605cc56fc44f09be0932536c4c30982249a492c29905262492532c05d022e0d060bc834094af00cc0364a29931a271c52b8a88931b28a44c64a6384d222f2530c25b1455297e134890a935b137c4d64a5d84d2231a52dc451092e1192272c4e5040d296620f85e494af096c50c4a4b84be228a522c4210459290e2a08421050528fe6c481ca94770a24522483f907e2a9a202c627080928de1478289148d28be13488cc945b09a413587a0945309a412f89fa8f4f09ac13487a6944b097c4ff47db955a099c3ed49ab8a860a840dd498d934a098c4c64993932626aa289c263132114166c483508947128c282850704ea183c0ea44a38cee128c6c38512944714642bf49f780360cda4f8c269155127be24a855e93d709a4542499384c6264a4cdc181088125de14b828f108925c640b8293136519e624c867892a312646c5494d8a7e1374100494b9192096c45148b184b6229a42ac3770a59211e2108ae69087096c450483f84d2246241ccd870c6920d66c3835086b30a241ac483384d61d9a418c2150bd911f617c847c84f3113c26f8278905f107c21e482d82f619c4300480f85e21cee0ce84688e7314bc29889c6894715b4251471782d216c2370c56b022a19a430046d58daa266c14688108dbf07c428146db85120a5c147882a8dab0a4c143880e8da7098c4cc46738ad615b44f0461188161842212c3db084904e614681388cdb19b433945f989b617e230ec26d0c39142e25f850a82ef00940bb424b86da092a1aac4c506a9008e01f802287f3014402a8bc31aee2f040298bb903da2edc0f88bcb0a4214641fc46c585121b12289c51303a91b16028805306b1029605284cb0d890fe623d848d0d81029636d805100aa1b7c052841507f2092439643f987f212f402a804f0da618aa34ac56b0ade1cc2052c6db0dbe0fe425e80a50e660d54304816f1b0e134c29984bd0daa0a5434a46d580a2015436b84010da91a56089856b0e75029636d857d08961b7c1fc84bd0dc21c741d98055009e0b9419f860d0c2e081c6bd80a50e4e0f7c34a46e18dbe0f8c1f2873904d61a5236fc3f9097a1b7c26984bd00aa013c02986d704ee192c0bc833e8dbf15b4299829500aa013c08986d382de0cfa1fcc533097a015402984d30996134438a87170da615b414a83f904ee1c6236dc6df09a21b6a36fc055009e12f419f860902be1b7c26586e100aa014c13b86e2904706140d84807806e03322d2c5a5050e0a3441e47a5852e0a6449a472581ea31b40718c648ddf101c1ca40f78a8a14ec2a08b2681df03d407780f718c11b9622c801c8d3f14dc6ad8200808f03e404180468127102c04946878822052a341c40d07311a061b581bc8b6316c42204449889215fa1bcc3790a5919fe231867b8a4e0e6233cc45108c516f626e82a10b7919d61868313191d19ce3398d37063234e2339c315062e34f2336c30b06220c3c69d44258aaa1092332cc99060e324a049c4cf0afd003600680928cc71144232448b8a4e146c1d74487893e114423441358916146c243402180423702095c12b19d204c465a412b826a04ac65544b386de103425946618a6e0802047c155011d19766c982068cab027c08046538996118a328c3691b451926048857e8c8f0da40de464381de319a320c0e718c118fe63380e318c503d607c80f501d6330a31ecd8d050b0a1434746338a9e1582318c4d3033618b627782308c4b134c235462388a21222310c3691b4610ec30f8634803f03ac00f45cb85aa0cc20b6c5cb02d91876133888c8c37) (ReplayFast.packedGroup 6 0x1f0e1f587bf145e297c54e861d11d220443e1829b049d1f0e5178a9d11d220fc3e1809f02151f0e2988203178e05ec59a469f836a291a1cfcc1b130d023e1cf808e8c0729bc14e8a38858b0874301407980361a1400a84cb03ae114c23481a108c62d0c6ec81bf058a2b345ca837500de01e41568da5043a15541a48b8d0f7a14b4136808b036a1d5a03ccb9500f209ec5548bf284f7098c03dc3cb112d01e65668dd91b4a08746d08555171a04fc296826d011601e403d827b0ead0b1600d801503423764037895f058a275415642c580360054247806f03422924162869f154e257234fc6010cce04843e1869f1b52303c4d74aa984de14946b542c5882237641624a49891e37645248aa917d201e46b54aa98c02098c333889f18062d7c4504a499bb227566d283f301a635aa4afcb59091e2754554895f155a292455184c305162d524eac41113aa0b166d283f301a60b125fdc26d0ed9275649089d384c6229a4e3c4c312351a1626580690d0a271c4f28335176d271e0eb863100d2075c5a18a5f145e274c4ea8269138e2a725ebc309192920465eb88108d0b01a4265868513ca0ccc5dbcddb00051a16265845303ae11a40cd846316861f6c24780690d0926b6300869f0cce26b40908a5d0402231254ec26917f6222426f88868d0b297c34289d3945e297c54e8a63118222ec3e18bb68d0b28bc4ea8bfb0c0209a4604866713a60a7c34249d591d220fc48083c511b1274e4ea841b09be274a3e1c7c31185309e2748502815f02bc6b64c199ada2db460c4c258aa6308e501852c97372fa45cd4aa7954e2a225fdcbfb18120a7c13f48b9914e22e414e88cc983b303c7398892954f281c52385e9154d2dfe1e88b7e9817302c45f4a6394c621fa0e1cd1f1a12070c68b4c1b965a06d45374c19815e08ca60bc55510a9305642d826910c1177e2ef8464981b1194294845308aa08d45f3c0af00392db610f82210039280e1118c1483af075c158c03505610d265f38b8c83af075c5b6834883af280c0eb845f00d2132c6068360982b089400e4c1398e20e7c64c4c0f85420a8c4544c0d93ca140c0fb8002940701a42e58a02981709a44404b9b948e0a8c5034ae3883e2b8a5c6cb9b171a0f4c56a4a038996280c10581dc981309a443c4b039bb20402536c5fb046a087c00e4a05957e0c845814a0380d2132c0f7800313ca0d824d7ca0509be280a4d6c9ad135d297e52f8884878b130453643bb878a0eea603c55506ee08942964c0586da10846d14c039136106c44e4c01938e09a45ca4bff97f62ff254eca9d15412ff624988c497f709a45cbc493110d1f6e5ca89c704d2271c47483c714bd1eae05a82368f171eac3c587da8f571eac556826b13691e2e134878a94332e5c50c4b9597262a241e38aa097270f2c5ca4a9d953a2e4a5fcc2b3056a33d23e5c76d04ce223a3e1c41b11811f063e087cb08421f0a5fbc7cd082e1f225fac41f083623b230ec8cb0c3a1daa3a9c61d0ea52fce46588a504c21daa5f8c26d17d7098c3aa4be985420a7c4fa4a2f924228bc4474a9d953a106c5504b77850e072a43bcb7710ee21ec1308752812f025c04c852c97b714dc5ed4be384d212544644b9991d20edc47b48b1911e22c446649c9939222125c9ca7d153a2edc5444b8f84d62e3a52fca5f118526a64d48421134d2e462628516952b14e457847bf879e2e4c44643cf97222e621ddc3bb15110f161e283b9078a0f3c3d143c595020f143d047a98f7e0f345f143bb952a0eec3d44be787960f543b847bd87960f543de47bb87960f543dd4be587822a02567c55109091efe56783c30f7d2f8e1db87c695df14dc29d8af693cb102c2bf49df8a7e2bba41fc83f13bd1f6e3ed89e497c3147c2b14bdf85a60c0a5eec55309092b662b5856d15b12f6e2a0854314392f661f4856297af0dac1b68ace96df15b45b746e58aa214b422b86e496932d2400e49cb8782272a5eac2e70731074628a81d097a72304131889a97a322f4131889694c3223c12f88a68da71b4c12f8269141129164f28aad04b628e2512c55504a9276e53089da8a2728941348512944b28944d446578a86152457642f785ee120a2f0c5e10cad16d62a0836d084216d46c6468786422912033c0670d0d20c62b685331061164e2c98d8c95c3106c20f8ae0979f2c440708af68013106c00447c18836107c3e04a8d88362a325bbcb7704ce096c3aa460f86a2183c1264bcd86420cf25e5c09f0766080a1d6c4330759032e0a281470062032a5e4c25b11852abe5578462978f261c2c68974966b15b42618b34978b0dd46b64bc396ae35325e0c3750a592efe05f819f046910ae1e3842b1af52ef604f8232977715842b3854d07d92ee620d8bb785ca0f1c6ca8680976b060432f44f383fa13ca5d9c2e51af52ec62b68114975f11442334a5b8996296a5d6c4cb08d52abe01d81a094db0dac19083c705ca06f419e89b782de18624b5c9b7099213044b549b7955e130c4b0493194da26dc4984bab89b613c25d4c01300360bd25d1c2e516812e8628685c88b5711442d54b598ada2d622e7c36b0b9d2e7e24988e2973b0ba42344b4b969626cc148893497370f345c64b9990ee098c43d4b97878e28aa5cac3d11505271e5ca89db078e271a5cac3d1079627025c9c8a504b6232a5c8c26904be))) (q (ReplayFast.packedGroup 6 0xdfa63cc32908cd31be2668d5e987f2db411a468385de1a0a59bcc3f05f529261ba8a48805b00dc01681069623131459b4afb803200540624af7882e2bda56ecadd083e2bea57fcaff15c22c42285c50b19b603ac63d450b81f2039c63740ff8642142c12440fd81fa03fa5cdc36f178911de1ed847694db0bac179839114d9299614c84c914c92a06269846894fb06d410c82a3051607e24d1c0a9096d1e0e0cc80c30469190e294851b04a10d1e1a3806f002a0cd22d7c1850b5d168e1df83c91501047608e85a28b5f0aa42d743a98f060ea4135826714f90ea64d1826d13750e961d483a50a5903fe07f8c7901d6336207fc0ff0c85180e5cd860299a32a2442280a713651ede501842e8f3f0a3c14a8289128d1e0e3db878304d21e7a666c03901993326081861c8e2f231413488868c830a4c38b416b82d61902663c2a30c7905ae663816b02ca1f92663c8c302c61fba320c7630eb205a439f463f8a6617fa07ac0f50c8218fa661c3e907c210c2659c4c116dd32ae0b48138994f0da41dc82029947132c2c44ca18ab2187264ec4d51ad5120e28f85290905326e02e8342989f11cc64d412b8256313a201c4d10805326626884628cf71034176867b08e932562b684c102291cee26982f30e75324e22a819508e9324614c811483a7074c705434d869a0cb25fbc02902151f063e08bf70fa52d3e0fa8b4e80e700c40394c8f843e08c2636c4d30336198a635c4d308c92f1620682ed0725010e5e2801c807f00f401f804318d5319e1b78555075d319620d866098c714ec20b8d7e98c30f941cd4029805201ba62fc03300dd31760eb82d50005316e2ee840707ae00e41c94c598c8e0da46c245db86da176a62bc4d108d531562078398894715b42514c538a620452628c3e30ac9313e6518ccd025a3322626c1d9056103f607380f901fa31b2625c017018931266db8108988f05446684c4584320712320c0f301ea1902621c05300a2329a620c4510932119261fc21d006e08ca61ec35b087527e626781dc931730f44fc8269131530f6131825f134530ee22b8a03144930e60d681a0986f2db400e80ab0465115e22b82fd091120b61b483b9105a080a619c21d12bd30be0608da084530da41144c2b8ad6171a60dc25f113d0d2601d8348983312fc26088d68c0b18543024b3b899a0b3a4bbc11101c1166e2cd855e92e325dc4b843dd8a9a0f723fdcb3b0ff5203e26a880e88eb134423a4b0189a62c0260bc54f17b1031e6278ddb1aee000a00dc01b018d17b62b685ec87bb0f742b24c0f8336078a604c03905e91bbe1f286ee97f30a3408a4be987ca112a30bc169087908a633e86170406172411482e3089a35925f2c41b04f92f5e3368c9117ae32725e3c301075d2f165018c169783114c175846294032fe468f82bb19f5264e5008992971f11ac232845305e909ee29b827a971b0dac1024b5f882a112a5aac5530911286603d8a18960311540ca846495c710442df4aaf968a2b8c58046038c062ab254ac3330005082e265820a8ea715545e040f781ee2a52105c20b03c518763a9861c9023107c152475390222e3c3a94aa98aa606b412a4aa7833e306254ec1a1030a2892524c2fd075d16b610e85ac93bf0f2c5f249d5806e06824d7c4cb13c921ee17289a290ab0bac1b883988f8713242618a788f7b154442a479d899216c23cdc29f038913fe198845309fd18462498914858b06d40fc4081843a0b1203cc0790c2202020c3c187037d06262948189155d1ce66fa81088673005c19c46859b0e1002040c079010216fe727814686930b5400e40cb971a0f4406541438e72223a065c3cb11c102be1458289126d0206208836080f301e406580810816050c019819b015d032e265840f018215fc291852507322efc11a82ed033601ba040c0791bb2032c0cb819b0066132c2df857f0a4a02040df826f01160fcc0698b8d06921ef40da80fd0f3a0f243cd45bf882201ba065c0790196050e265857f0a4a08c2065c143046d01e603c84cb0196103c2bf8dd9058e373c00640cb80f2132c065868508220e0c16385bf0a0211aa39cc26b0ed91a1626580cb00f215fc290846907060ac2065c0790066032c2088684819700cc03c80cb070602ba065c0790066032c342c38300dd032e03c84cb0afe00cc6ec80690342005c0c28e3b0d0a042406546858a4a0fac5128dd70585075e19b800280f3075c03c840f0d0a03041cc869f8a5608ca342c079081e075c5a184cb0d0a28bc3df87390732149c23480330d3d1ce620780b713ca148c1c983b310f51a7e1cc851d0a5635640c282548d0b28bc52f807903ae2d0c34f80b70d091a7e30e83d110f51a1603c840f03ae05142078dd9027e0e641cd836f02020fc2162c2c5182e2f1203cc07903ae132c34284690a422792342c0790d0a00cc057462d8a661ce213dc0f713bd02be1ae806e80f3075c6ec84cb00f21a7c1d98b950fb618b4057827b17e602d4083469f80f2075c265869f0c5a00cc60c40af815e368234fc7bf0d0a075c5a18dd909961f0c234846b0a52146c22a848f037e257c34f89ad83e6094a4afca2503e610ba43dc61d153a20465c7887a8f871efc03c868503ae2d0c6ec84cb0066068472c8a0308aa0614231848f144a1a7e5178a5f07d610c43e18a8d135a34644ae869f107d) (q (ReplayFast.packedGroup 6 0x6d4190836d022228fc0ea460b8c160752579c0bd1b410ac605b840f07ca052c1588af2828b02d40a24be1843a05625e5cd9f17963682162c28b05892f762b78d6697ab0b9c6d84bcf817e2f9a5e1c1ad17b916e64f784950b72196a5c2cc7101f233725b7c0eb01ce31f25b5c5090a22166a5abc36907f92d260cd84d30bbd2cce2688d5e96630a346294413882615fa594c4c30bd92c8e060869f18a92c7e25f84d909e12c5e1dc86469013202414b8932962702f42448236961b02f425a44899bea0402241c5290a3e12240fa848286770cec0a5467f89a20bb4206867e95e7103c1cd4389812e0e240c54aaf88aa06142324a8d945e2abc4e4826915192bb611589c895cb376c62e4ac9809e01546564ac1822216d2245c26310b9010e2aa83af0916148c2958042905714ec41547539ab20e62021c7530085023e028808e957f226445f826311ed2aee26c891a956f154c10e8252953b0a4c14688a894db1f843fb82630fc929a648e887303fa232a04cc099100d18161c48d7482b7201c666846882af153c2eb41559826327a0a6c14d02aa053c0ad8ce6829b18140a6815719a918166238cce8b6707bc128415d82a6057466e407d8b6601f218dc3b71af6181418d4a5d898a19da527cbc50a4e11d24e0c22501391e263c483d3079a27023c4c789078e1e12522c3d91735287e6c4840092cb25943344a058982093223bc36f08ee0f6c3e687ff05a60e4a4f0c34d03c5276e25f84c11371266e00c80150199264e180848a92f3280c4bc49839af233324bcc5551b9a1eda4b4c36f0b09259630a85d891b714c4299887e907f23243b48267111520e645d841d84d221f20d1c2070346107210dc1a304350e861b68421074109f6151827c905714f429b8a1e90032f6c2a48a388fff02b405d801c89e7131c27947d9876e2cc2002c40f00091f562a08b328fa710345ea47cd87b6319a22bc55108ad03de2ac80f68f53013c621435786de316a047c357011d1e6e11282548dc314bc37043a7852e0e9a226c2870f3503de29b80f6845b11343d4418b806e062a0b0c51b0a5214840b0413786d6045c59c817f026e08b231ecba118f5133e20f863c864f133c19347c9893a0c7c32947bb85c6194a369c6771c4231122e7c1110b9d19e626e84e48cb71314278418d835a06321fec53107f9193e05b810a85670acc32d42578796095a321c299098e19f21d1cd83074518ee2ac80788c53101c5f4460d85da2d0a2f8c2e31685178624c86328bb720fc52e88888b6716cc59184df165116ce26d84dd163d16b63698a4480fb2c9c59784d916590086027803d00fa0082277c29900ba358c0e744e789923242272c5e109e111361e087ba887f0ce4403441d842e0a2410d44199b9a094a1c0c2310a3e0e021accbe104610cfe1f18566867700a408042ff8546253a016cdb9005a280c54e42df8c8612120e8c1b506b1071634485f10c4e07440e2427584ea200414387fe84eb0a44145882a849b14c4272415985be0bfa09bc33b054904ce10e85ad169104be194819b150100c6018806c800b0014490812f081a0014099815909821fe45ac838d080e0ecc1f383d90f922bb40b2824d1b4204dc4e8424d8f92287c126825d13a1093611b8e3101e9056656583d9156d04ce206813311b504de29982970b6104ce1d984070ff204bc0998005026e240c0ac84171219058616f830282b30db42ed86290c4e06e431b8da31b5a2c5209bc3b3026e05641f38b13164e0c8420b836d1786368a0acc39d0f9a1f043ea836d0bb62d5c6d14133825e00141c584070afa0ecc09981370cf22dac5894137963a0f9c3e94133873a037433c83f0825f00143fc838b080e15f41d98b17161a2cb41f383d90fb22bcc0b2841706da10fc31c81b91b4619e459040058ff22d641c6840d080e14bc0028b17161a04cc3ec8165025e18dc0d48a6917f204e44c180a100b62782099cb0d080e2c5c1c583b307b62bcc29d841718c636cc2498b2b16862c82097c3b308810016002840d026615f4203838d0716281409787b904ca09ac09b8a12825f2aec1d983db156e04bc63141338642240a002c7f916b20e2c1c6840d080e15f41d9800515762afc09984bf13062b2402d8b43025e26f45a0855f0cd2189c6a68ab707b62592099c38b071a0ecc09941379b4226f2099c40d157614bc2be812f0266045c1bf817f0a1a07540888a4e8267103414b8299137a016c4b4412f891e124c2318451158100162978b5907160e341d984c1025e001409985b1022619f408b816502de19ac0bf87cd067e36ac1ed812d16122b945a1853b13de2f3a099c2970532276402d8978825f101c486405b833613ba002cb59071615f41d9812f091e11340978493092a1304297805b067e18240b7815f0c76044c126827508820a641468c3d00a605840b3800480b71304027805d00b604cc2d8811302c204b40b98b85049a106427381590d9616ca099c04f026e0a340998441170a18dc20e84190c8a093413a800589ce193c0ac8e130b660014728412f898214bc097833f0c1a14342af837f0ce204dc4cd460d898218342d8812d16dd183609b8133088220e46ae412f898214bc306860902de19ac6c3863b0226157c220812f0a1a3572277c57d14da13bc11a45ef9326276a15ec29d1a9e17bc15e4c7b8792) (ReplayFast.packedGroup 6 0xddc16640cb85da326204cc227052a2022045c7d709861df2040c56b0ada2caa007c2d3008500360068485001a026404080ef0196003c2bc82bf043a16ac1b883731ada10fa007c4510aa6123c3318bc108c6003c5ad81ad03be022c636861a81972bcc1f280cb09a61144203848f087e2d542308e550735032e2478bc1019507de6ac820e81df101c1b783d70bba0d5c2428bc50b0a11441758c250b96000c0778e27195903be247847703ee2f0a040c00d090a1e140778579091e31b422882fb01020fca077c5530f0a123c331821d08a2118c16e8c6d001a1564007808b0b5602041548d7507de03bc5c5408b830e022c24a8df710e10b762a98785043a123c17d8197033e18442bc85ab186e0b740eb4611892a123c228846305c61e1417d8da518da089c00688710fea23fc47382990ade0dac3088d550b911e1600682bf0909186e5c0826b1715184624a83cb11cd0afe247800d17020afc5f144ff89a6303a0eec1e703b912ee6ab8870890b12542498910887f11442a9848f08ca2ebc2bc82f305d62d7425d43f38aa6032c6dc8be103ad077e22882f30975075e0d78622819711442a981af16b502660068364802328b4242400d813200340ef835d0996101c008855900f201b4065848f1782075c5808d5907e6083e3ff86ee83af083c2bf8de303ad004600882f3026704cc63e41df81320d742ac80790996123c0068bc1080e032c308856b0f0a0b8c2318bad0266149c22a833901860e62099c48f1782118c29385210a36304a065c48f08a210fa006c0990196156403c848f06ba132c00685030266295c0f881de82672784235400d8132032c2ac8079091e0d741c184cb0266066c6fa84ff001a112430d89831991186e2478c628267123c2658c668197123c06584530ca60b8c30d80990ab201e40998a838c2215ac3c2c52f092621b43f885ff11a5032e30d848f18be032a30dc35d013104ce5a18a5b0076186c00c82d705aa36e45db81328c37114424785a386ba032a242c78504da2692220c50d0a72172456b412d998233bc0968d06887f154c27481af0909104e2d18a8f07722a0a166c555178d08be0b484408197132c32982cd08c90266065809907e608bc57980cb01322ffa117c09901960fcc2ac848f045e317c6248652845f01e4265848f07d6257c62f8225043a11940ad84888197026421f824f17fa032c265848f1782003c0778c5f0c36194c5018c9e8197123c2ac8079045e10fc5fe84cb001e156406580d308252ff621f855907e21554265848f07061064633821d031110fe2ac8079045e2ff421f4cad8aba034a21fc3830996123c21f8b1318be194c23281050312327e1c88c719446106221fc48f09960e0c21f821d08321464209443f887e11ac5c78983005e041a21fc43f02092ff624784cb07062ff42ac8c7107d531f6247846b08ca0bcc1944c719626132c63381890832146428d838b8ca60e2c2bf4c6798be11925fecc3312be14a463e4b37891e327a117cc71013208bc1f9c24f04da2ff2007ce31001e11aa127c4930ec908be638822f16fe0fcc265848f049e2cdc10e80490832034c28d857f0696194a127c3830996123c63382e905e2280c20c851b08ca068455782ab049d319e62b84630312319a64fc01d06520ba43294c7d831211921f9cc710ab2132c24783f305da118c2908b3a98e308bc2ac84cb13260fac62a4c678a361062215c42b11e1318e2318c5f8a36316e29484189887107c30b4c07806e042a4c9c48f17820bb433f846308aa1ffa2d7c3db173510be2298992845f08bc17482f112f10b7e5578a24845f123c2658463041b14a44af40998ab201e4265848f0aa62d0c52d84510076026416f822f07e22dfc1068bc116b606b46fa80d30975083604c8559099601e45a18a5b05be08bc5bf83f1041a00ec24784791af2012406981330c3908be01d84510aa6123c1178bc116b6280c0d6801d1ab21ffc04ec123013908be01d855305ea0fac5668df501a608bc08342df813215641068b4314b600ec03c82ed05d20fac5668a031bea034c21885ab085e0b7c0b58d06885f2d0c52d803b05d2154c247845101322d6c0d6801d0ab20bb456683eb1bea0e960698097020d02662ac83611686296c01d82ed05d2280c04c83f301960e9471880d2874b11442a98c42813301e45a18a5b08a200ec1748a03085e0bb46db8ddb0b5602041d2809902050e962288553091e301c1d285af0c450836265820c9887301c2d7825495cf0b9426485c8939b13041908ae692ef0a5c05383fc8bcb0a642f2494784d2273221ec2b50879189e4bb8627084509d613a8c43051a0a644a34c55820a311e724810889fb13f416347c18f820a54144885e841b123c1068c268f8321e4145885a8a5b00d40a543958a5a15ec1ca472582d21faa25dcd5918490bbe25d868885bf35d439287c08037005400d40c381860b7a173c40d05de0e541c982e70ffd0bbe20683711ab21ffc177839a96ab154c5ad8b5506e20b4c2c24c43852609d2609c18b073113be26484ee85bf02c400e42bf855606bc15f855303d207ac16f4593853e107c2c9421b86d2029c10d82028dcb0dd43724bf989b6196a0e2c28d05462f9420d811103892fa62038be892d30f5c4b44be987ae112a049c32b012631bc62f4be7865637640814a3f8432))))) (q (q (q (ReplayFast.packedGroup 6 0x156440187bf096b02d425a48038aea02043e94801813e02d412f89a50b3e269a3fec559017e1efa27ec4fd04651fc65b682308fcf121c23547d3918622f443088a9051631ea05fcb2305d602fa3e7c7e511522cc445e47c38ada14bc3f2862710c11ec61758b6c8f3f13044314785917a329c45f428f85260a3c406477d898613044a94777898229ea0c3ca97030e2902341c4d308ca14a434146db8982283a36ac4c3098224f234fc2930522200a341cbbf1819193e1498287103518f614982910ff9189e2618c908bf717ec0978a810a521e0a217c451085d18461f2864e8c0b14ec40043a18a820e82201c37708050b5e2688992808f0b5c3024025804a011a2dfc57b0b7d0dde22983768bd3014456442598ada09621e4c3c90c7917962aa8c3a807b00f46e045df8a5e25fa15ec287057902fe55380be8b97172c4aa828b1479172e14882871291172640e8299127516a64f3828d1039168e4aa82991079156e6968c8b0616349a295cd4b06fd140e05e869f0ddd13f629587d3043e030c3418b6c899b0dc4061449591160a2445a44938b961f8c14c885e85ef135c17b4485890a28ec4d84485850e0a3c4ce4461817a177222bc4db16c50fce36d86d4872b093c448434b95ba106c423420f841e0a5c14a87dc86771f9c26087f2841f083c3ef40af815e16a205fc231046e02fc5b6431396da2f3c119430d861a0a441438938861b279c145893a859f1e7c5c1426593a62332127c2631151083e14c828d1245072e26188d48103072c04084848397072c127863b041d093e2478b48841f083c24981cb0102003444f82651626093a107c20f092602045cf886d11a60b3c18682e509922ce447d430d90da0a643f8420f841e13340e58081091e099412785df033e065c59b8019186d083e2498081041d0b3e1898a82841f003444f41d185ca09320e5c081172e020400684931835061e10c81b50222072a09ac4d5059d026604c8291051e24ca04cc95b052a26c2040c135092a0034247808118da0d2a040c081026a125400688a304ca2e2a040c187162604d4247818708a2032c24a800d0102103c05b833a810302044b1852f013219dc71081d10a5e020433b8e2104be2224499899d14fa278a0e8ca311282265441289f303a204445134189861a321a09ac135001a123c63683cf070604d60c3800d091e132c5a18a5b17820bcc0c481350a06065c6ac820f07130e245f8826511250e265f58758826b061c0c48135080e123c2658bc114b62d0c0cb857f08c2030c28c85dd05b904d60c384cb1686123c1c484fd026906265a182e3091e061c22880cb0ab201e42978189072a0f541e887770f621f3c22b87ee872b0e540c38b4305e6123c2658bc114b60fcc0cb84e996da030c11943f387e6003453043f3891e061c22880cb1686132c1f9855b030e0e262478388872b06240c38b4305c6123c22880cb0ab201e4006852f072a15ac44e88a110ba1f84601875502ca130c2f2438996860bcc27485a283132d0c1718187091e1144065855900f200342978b1316b206241e887ef0712097c44245a394b6132c2288acf155e06821c4c93f0bfe28320c4c3890ab201e4247818708a2032c2d18b1303121f0412f8889134220644de89d1126e28fc4ec45a3830e2c4c247845101960fcc5a184cb0312156e09a84d70f8215ac297825f13922d821c4c18716262d0c171848f08a2032c2ac8079001a0e241cac52f142620a44a2845714650e260c3855900f200340c4889d0fc2226c44886271131062652d8b4309961144247855106de0f6c1c4818907290e2624784cb17820e246db80d288af15b42ff4187830e156c2478c6d08ad156e2ad8187092a239a2aecd471191156e0c38495001a21c44518917116a17a448f44a585c62eba241c68113ad026640480990532205222bc00d092a0d2e451825f1701061e006848f0696061c63683ce830f0d2c0c3800d17a1061e2ae8186873714440de418786962d0c171855900f2132c006848f0ab629b41cd818708ae2afc09a8369162e135c309812116b217240dd843e88af123c265846108a2115c2d1439b85320a4c4304187801a0d2c2ac8a5b0ab62d0c1718b59055a061c1cd83eb157e0da458b85c90c26048421f8c1d0376345c06f84a5120d10fe4e38874837730740dd439b96b2003452d8611168600ec171839b087e120c45086238986217230dc269126118461a58503801a0f3a09ac50303ce0b2c09a434b870600341a5852f11d6225c47288650bce22aa10dc29704350fce12f893086970f2c1f98a5b168600ec2ac84cb091e36dc23082dd069614646af82f505a613f409a434b87d6034c2bf834b05ea0b4c274813488c3079c61343f38706123c228855114b62d0c01d82e3001a0fcc21f846107360d7419282f518ba07cc22b44619b72168a21fcb5914b62d0c01d82e30ab201e421f839b08c2246c48388b30fe6071447e446188c2172c24184c310ea1f7443581c510d1172e146828b0fb9120e5de824c88c3217c3f188ad09860a6459c443f84be222442d888f0bd221e21f9c8a110ba2244261828b1672226a049c26f016a1eac29280928737123c24182fd16d900a6014814a86ef0ba464c41dd83da07721b9c9db11110b76228862305a62d6a15fc7e51152044446041df8f86218c260895881df) (q (ReplayFast.packedGroup 6 0x15261bf85390a7601ec13687c489fb080c4258ad1150a29446558ad2897313f44ae84fd0a9103ce2ae84b881cf156c0738c850622348a073c3170612321a071c0e301e6039c66240e39996038c66a457985e61ec22baccd5048a33c22aec28b0522291a25cc94f050e2572238cd351a5e0c44646446f88e211bc68642a78ad60a9a1a5c34b09711526149880a8a7b0fa41ac45138d3e168a27ec29905222112257cd311a2e12bc69940eb81d603e40738c6881d733540758c7287fb24941fe44e592ea25ec4a189870a92133a26ac53f0cf10d2e1a58b09082e2bc225cc34b16290aae15582c2878712e40cd83c289570afc48c431b97ae19b433a831a89471ef4372801c88fb127c23243d587aa1dac1e8876287ab0f541e9890a8653127403c42d586520b54274447588a216ac2bc846288c30e4c2be846882ef0f3c0bb841284cb2dfc132442b881a0d3a209c41318fe11bc6404177879e03e40758cd708e6334a08ec11d02ed104e2388c4e84872414471842b1229090612182450482338a121c2431a1d0cae6fa832a879f2dbc5c243c98fae131c3bd43c38a5231aa160c1e703e60b021dfc64712e50e5637088ea8657392411b4329807200ec11b431b8cda1992186c4db09c9099613283d3077a1f1a132c7d107862baa12bc25704c90afe46c832112010a3e248891284cb2ba458d842115fd095e5708af715fd093e172831a830f0be418d414b964a35444be4093812619ea05cc47d14ed024e176840d09a221545ba80330ea6324c035407b8a7214ec548406d8a760efc1bf405b81262284049805b071202041e7814b00da04bc1278b6500f501b60a5809300b60204186806d049e01ee1328187012601ea036c09300b60c340a583cf030e15b4297819b0c6208dc11882e304ae027c10986771c420afc1e5824c80b7156402d8079030e024c040806d06ba093c36a889707960992036c389079e156403c819b025e08dc05c806d0415052e1e7805b0712102c0a5418780b615b40498389010215643fe828f079e061c58684610daa20ac1bf83c1157d0c3625f86da857f27ec40f89e9142a286c088844c815b19ec23a80ad01760ca202dc05b01260e242ac83cf030e28641c4805b079e04bc04982bf0102188c132c6e104c9016e049855900b62864186805b012615b4040852f06561b5408b837f02f614341ca8a17141a0f240de43958126016c186856d06561b541ca88950793024c172889686570204049805b061a0cac2b6819b0c6208dc171809f0792285c5028a0c879318c4171856d01260e542608894872b024c04083c9112d0cae2b685590bde262c51484c105ca0f22186c09307120f3c15fc257096a0c3202dc0930712020402d82bf161a02fc36a832b07a22084506893f144227b41908111036a128a195c0930712020402d82bf161a1b5405e856d06fe0cac1ed84ab05d60bcc5b68232865714ec2ac8abe857f15642f7898b09820f442ac86e10b59016e04983890ab20a3c05b830d00b61efa147c24f161a0a3c4c482971039095e32785a8849f18f42e44187817a13f2049c263118e098c297809310c2093c10c819105460992049c38901260f3c097c19b030e02e4055812f05d21fc20c3c19b09aa08d40c385291739061e0cd8235187e14a4407409384c622ec040809304ae258c2b681870a5e044c2cc88cd17f215720c3c413030e0f3c1c4825704ea0f7c05a8bf70655024e1318389030e095c1e78093057e15b42ac852f11820994536886111760c844e68a650be2231215fc18707120f3c12b809304e9095e1318413030e0e24289853d04ae15b415f84c111750afe297811904ca06941ca82bf050114f61ef85748a27095c289856d0a7a02042ac8a2913160f2c3e7425784ae156454e8a6c84af104c1c4818707be095c2bac0b517cd095e289853d0102156403c82570b12157a12bc575010219a430a877d0b4a29fc5458257153d1df65438a7b04ae2a6a2d2c66f0b322eaa2c4c3cb1451144e0c3841312d2134c17583350b12000e1568002830f098c2d2877d101a144c13a83d11082255c2b6852f023206940c3480d84c6144c1c484131b1e2e4a2d2c2630b4a144c2ac8b95161a0e222d2c5130ab20f442f7451384c615b429e80810a261df42d2827506fd1f4e167837e8b4b144c3be84130ada14f41c480811b1e1f4a289c389079e2c34289853d010214bc2af85a50cd1144e1c484b50a252026538868114e9144e1c48413101215642f7898b078a144a404cd8f13191f3e260837e8827098c209422189a208c410fc5290442087c23482e905e200723e1c3cb078226fa281cc9305cd104e2818389079e277c209856d0a7a0204297855f0cd2169443084c30f9d140e28183ce8a572f040fb45038a56140c1c4452b882614f41c48081079e14ac6a4852f0abe19a43e185a58c2a066c3188231046e0b8c110821f013e02e400e820705d2169464a8a708a570f3c209856d0a7a0e2404080bd00b6202413a852a9013016c27e877c80b7016c0cd85fb097221541798b6c8c4f15b431344138712104c20583cf029702d4581814a90070ddc6b684028b73136c2dc480189a2121c62b47fd816e0f9408244138ada14f41c480810ab21ff420988c30abe19a430a8803100222f463d84c30f7e08dc0cd8860900714f43fe856d0712) (ReplayFast.packedGroup 6 0x165e45d875b04ce21f22b9c7611182099c44145378e7e1f7c13387e48a5b142443f45118b3a184a15ac58d056a165a242c4851189142645e82670eb913c6440875f04ce22fa273c53f0a8223c2267c7cb119912a620f85410d860a0a242c76504ce221a1e9c78707a6099c1de875e87a70f4c3ac44838ec6221413388c288fb0a1c14489b288f70edc5c4446788ce24d4145899e88cf0a54144894e88c32ed427842ef8ad62042159c2ef0fa9044e29f84dd02260acc2e3443d8ad613742e9434f9512118456a40df883e10f406f40d781ae0b2c1a744618c82213222cc06b085509ae42d826b0ea10b364328869059a1f72220c5a910ca029c3ee442590e221ac433853b1b65107613685c8878b0f2c2b943a990ea219c4358c430fb900a620380b7005218421abc357080e17940d684768737149464e437387b61ce21b8c5370a7623e2059c5d9194e23b2033c0b300cd0d0e696847b1a210cb645d826d0eb50b3605382b992ca1802158c7e504da1cfa077c01901dd063622c818c840f066c34141e3833617ea0efc39d0c0906f61b88bd4836f2a3452f4171898a0a9205cc83911b102062a084ce80f723cc41688e48023137432d400f8bde1dec0078a5b002220e42ac861d08a231ac54085a5010228bc29b807b0e760bac50185db06e6026460583c10c0219bc2cc8bf9090a06f204cc7cd0902289203dc77b001e00442f78559145e18742288a8105c6020453183cb0c0219a46db86150caa081a008c77b0bde156430e877b001e17bc2ac8a2f0bb620e452d8963010200441d98c54802314dc0de85b90131003e2ac80b9001e1094288800f0172363c3bd85ef010215642ed856d05620b3c0b8400f80221dec2f7832d0022003c3bd85ef0ab2193c3de86228023003c05c8559002201e426987e6802317bc3bd800f03be169404085590bb6119c2b6852912be01ec3e9400f8ef617bc008832d00221dec2d285ef0c9e003c31140118ef617bc2ac861d0ab21dec16680b9002201e42f7837309a60b8c040875308820ea4334839b036e18540fd82b903c6202402b83428753157c303860116822c245908b15078a2b5a1cdc6690cde18542cc84f708390b3605c801109a6156420580790752127c5c740118bde1dec0ef82e30b4a02042308011059e188c3a9837f0a720e6c4f589c280230044327800f06590046167875303be0b8c00882cd001f2ea41ef8109020a00bc0078c0888c318ec05c42cd80f60dfa008c011059a0e6a212c40f00f2134c24f84a8883b120c134877c875302cc29640b98ef617bc2ac80b90c390b362ac83a909ce13143d341bd86fe1b842b689f10ce505c62ac85db1816297c0de806c8297352413485a2817316940a5820d0ef617bc04083f316b20b3403d837f00f615642af866f0bb628bc0b884c1083a02e2166c3c11815077e30d81de8173130405c878a841b0f6c230420b880e109416641bd898220e20a5c5ef0ef6298c0a58c0b06d215642ed864f010214bc51786010cd218540de83f3192a10720a5c14b0bde1dec2d280810ab214bc1f98b5904160dcc08a8669041a188c23e832d87960042106c6e10c0e142456b420b84160834196437386e609a431e8777154918f626284bf14f114261cd8ba30c790e6e297839b0cd2157c2848ba0873718541cd478b95261304539447d89a61a7c23e432d865a2a020a5c14b0ef617bc3fd80810ab21d4c00883a90f160f2c29b837f126213042648b5080f714ec29c894700f51d4e3398269153106f60de820310f6029c172883a8c47156460043bf98b611a2081c9831b6e040a0a5c77b0bde02042ac87530c460efc3de8c0112c61fec29786e116b21ec41bf86590a72052c55143bf8c9e0efc07b89630ff618f62af866906fe18f41728ad88f7b1a7c23346238b4a1d4c2658c5f08d114463bd85ef19410efe32780f70abe19bc2cc86690c2a1fec3118511077e0dfa3d8c963041e04523cfc833111111861b787cd060210bc17584608f07127c633420984120b1a3bdc2ab0b4919e633c83df188d1d4e2f786e593061b6e6db81008dab14bc370811706fe05ec28681bd11d50636111818c875b0dbc1ed855507590b362ee836f07ae2bec16644418dc211041bf469f87be10ba33cc3df020919d603c849e820f260c083448389062712273c4e7126613244dc457387822372273c4c5098e249a19dc867119e139c3f541cb8676072c3cf886e839715cc27381ca8cdb0f9462a46659146097c445463d8a5e0454370856d158d168e1e889ca877f168c31e8647077d193e4ef82690f850efe1df8ab28c4706f42d186e10c4518f626382070c8e2014053892a87370e6c08a43bf8b4613241df462395162b6c6a8896e8be3130c47245ef85f61692233c46708d2132c24f45bb97f62332074c0e90b7517263ae8ca70ebd0f2657c884f14aa071450e408b811612fc1e442a989a20aa22d6c38917e516a64338ca710c916962b4805a8b47168c55884c912d9168e26384c512c10a363f7828d115d13a642f88b30c4e1f8a0d8c1b11046323a1dcc3b90ebd064e3c18231032613a22c4c97500ba2ad21dcc3b90eb9122e24588608ab7156c422828d148d15761f18d9e85530aa4234455b85260a1c41b437985d6030a154c2a906f113f6006854882eb14bc08b837f02ea05ec286853909f9))) (q (ReplayFast.packedGroup 6 0xb434f800f0086293c07784d102da11a403c81ca815300a42ac80a900f20aac01481a10ab228bc3fd8c1510721324605800d07821b820d0c1a101530aac014800d0151037e4608269110502a62ac8a2f0ad6302c1e08c1500f6131c29d87d280fb101c1f281f71ab20bac1c9403b80520aac650402980760aac03680290bc62c2c5a5861d10e601e41ef802d1b1e29a448e81091202041431688e9098e00ac1b5809f0152045c0bd820505c631e42478516805300ec155806d00fa305c03c8b4b10e628bc47b891d0ad6131c06f8029017218b4474811702f62eca06fc06d00fa305c155803b035223a4316887300f224742638a2f0ad629a447b8b4b01be11441db89011672145c171848f193106a620580b705da318206fc4d110e624742638a2f11ee15042b58a691696127c065862d11d20edc28b822913b901f6155806d0c3a133c2ce854f0ac615842ae811f0766123c24c852d107e121403e84f1084215ca03ec4dd129a1a2c34681b90b32194427988be80e70afc2ed403b85561fec03681a9182e21cc51787f70ad601cc01d83df005a296c1088a69123a037c021ca5b09a2200433182f10bca28940d68481008500ee039803b00e60aac03681a9182e28bc2b587f710e61fec1088a69123a01f406fc0b900ba131c0388b7109de145c2ff818f091e129203ec2ab00da06a460b8873123a131c53488f700e61144517856b0ff6134403e88011932063c6dc848f09ee19640d58c53039e23a402b8337085501f617182ed08f623a2039c06d055606a403e855507be037c62d80730996069a0e5cccd020901ce03682ab035201f42aa8c5b01be0f7c0168c170fee21cc1088a6902da02e4039805d021204145b9802b012e03320b6c4d10f0501f6155806d0352305c47b87f710e601f41ae80b9099219b447482e5176626dc64d407d945e09ec2b587f710e61fec1088a69123a131c0b680b900e201745b881150cb201f427a416d90e624742638a69042223dc3fd84d1093e032c31688e9076e08a44ee816c83531fec30e84cf0b3a153c2b0855d023e123c24c88db0bf620fa0d0c35d00d905f61eb896906de35bc1d5415187ae2e6a0a1c40708ed0046248801080e7382c03940af89be130c15340a1965a0e7c0d48b2680db17bc050806d0ef6297a03dc8c904d2222a036c0a107a2003403d806d02a2050c057816716b210fc1bf86d50a720b8c5a1891482a3028400683d10c0219a42b5806d0a5e17bc03c820f022a072c03d80a10ad600341e886010cd201b42f7807902fa06842b5852f0c0219a410781150cce04840ff81511112130c4978c651259054630086690a5e0b3427484c311fa05443f941ff8c0219a429781ff111224a4313881283ff17c4166417d8bde01e410780a10a5e04540b381fe80db028400683d100da247c30086690ad614bc3e084bb022901ee2f7820d07d605f403c803b01420f44006852f01ee157c334820f16b204543338121087e01ec0c7822b0c2a14bc22084e90986085c47288f304361fca03dc43101ee157c33381210cd2185403d822b91122724261892f0cc101ee2208bf50986342c115807a841b028400683d102fa00ec07b855f0cd217bc03c852f041e2d641bf81cb014205f42f7807916b200ec07b83d1001a083c1bf84cb05da024c0ff80ad017636e419b845883ff09ac261879e82fb01b4050800d07a22bbc2af86710302095c56140cb82fa115406540a1814217bc48541a9889e096201dc5531686125c52d82dd007630e2011cded0045069e077815b020906862658b4314b60bc42f2845f05be06820a8c0a707fe173a09cc3bd09920bba050c5ef0142223206fc3db005a0832050c06d0bde2c2c48e88731202248403c87f701421874465815102d2106c14a85330c2e1e7431b88d90c2a037c47480a70bb1037e17685af168623dc06f8912814301e43fb89211202106c11c82af0142037413985eb027205461e383bd034e23a209cc901161604e4474836b02a225da09cc92112022c2c09c81a791ee059e1b98a5b041904e614a86c70a6604e40a8c4c3123104e61b685410836296414182a717ba05440b3834481430f543b58dad02ca028431b81a9027222da0bec3770ffe19fa06fcc0502fa037a0b6cc21183e145a036c06d0bde297c3bd890a80db17bc03682cf075a305426385df145d054e26d85da80db13b425d83ad00da13b40a9842506bd054e5ac800d055e1f041e8852f0bbe145c08a85d30b620a941bf8143111e1b34365887511d607fc31b8c3d02a6143406e81a712ee05b2212c5af02861f042ef406d875a13b403684c710ea219c20f842480db0eb400683d116b21844447887511f20a54036461197ea2cf21d6c5ef111a21cc26382950a662c2c49083ad11d20f1c30d43ad90e60a5426385331242184447b8b0b075a14cc1ea861b854a106c4804611877a0bbc4904607923e24441e3841f0c41181620f859082c305845ef84628b2310ec2c8894c80c7137403140df8d1e06e431c80de8bf7131c21e84848a131e241e385088bdf047c1b244bb8976131c25f886e8bcb0ba41788a02870b153c179838505d6308a2dcc90b1196248447482b511ed164e0b5890b11962484273826511ee164c45b45a989d601f469045a5864232f2039c0730215168e3d28b4c8b3b1d4442d826710c1) (q (ReplayFast.packedGroup 6 0x51c033806d182e134c03c807d00fe121a03ec5bf014d00d62b48001003a305c014804300f201ec0ff849f006a124406680df05c6061a021c07d008600a4000801d09a6031c06a8497003a000403e83df005215a460b8043018e134c06a809901be123c05c8a2f015201ec064897107960ae406bc09f020903561ef845106ae040c23140c9898a000400e8c170ad202a42b7848f013218b40a985d28133050c1118098818f0f7c2288151101e04144cd897880fb000400e8c170ad2010c0148049018e296c5178195033a0d7403e80b901be2ecc30985db1b0e1a1c05440c78002007460b85690092010c03d809d01be0da41db8a2f0ad6031c06480b907e62c42064c001003a305c2b484510052134c23182e30a82154c2f280a904a61084340829b0a21031e000801d182e15a4517856b0092010c03d809d01be0da41db84510052134c1f98b110172203c06381a902b6012c08540c78ad2000400e8c1700f6010c024809d01be0edc1b48a2f0ad60fcc58880b90052134c06384871bea02a42108d61088e0352063c001003a305c2b48049013a037c1db82e30bb602a425f8b38814f11441748c251aea06e204ec001003a11442a980290e7601f40ca8223035a16cc0c640438052000400e84d300860f7c34f820b034d010e000801d182e15a401484d30092010c06f83b7013a123c00680cd0fee223417180a718ce063c0d188b6813b0274000801d182e15a4024804301be07fc17c835d049e02e204ec5690002007460b804301be07fc024802900f6127c06682e3011312440c34043800219b400e403589a6127c0b68b010a550076064801d0932031a00ec0010052134c04485e30c3a02745808383058200d402181cb003a118c1ba82d30aaa0b0c6ed857f0762110c1d7409d8bc60272044c089019318cc063c5690c39022601480890c3a02761c1849e811300a4000811f011215dc275820909e2121441f84cf05f213740634089811213c4000855d0a5a121417c85450a6e236c08f883f0192153c2b183b3091e00a426984cf0ad613740c382e305ca165c20483f3077e063c04e829b03e6171c12a84bf0426086c444409d84a6149411281d9024a035c09540898002153c2b1802909a60b0c6ed844880ff37d471a4001811201fc00040898bc200a400080891602033404e80ef00f20d7a077c4d30822288c10240cd89a6318a04ec6330113000433a809d000202246ed82d8813b000433a80290002047c2a7809d04a20e6c1af409d823e07b40f385f706bd022608f835e80ff01e41b2406d86ee268c0d0401780d22b8a000c1130002047c30e806d0aaa316c01484d302ce005c234895f044a201c24440178226000408f806d0c3a059c03f8017199a1b6a03fc555040a1b92036c1130002047c0248a5f029601fc06f806d0aa62d0c24b8451145e0b8c20f854105660bdc62c407f8226000408f861d005201b452d8b43032a067417580ef03ed01b60898001023e297c0248a2f083e07fc0a5843b0c6a048410085da8093302c47b400180da00a400085550446065426981dd04a900060368223155201b40148b01093e153c2b1802900da2c0424f80fb08aa004c089807f1752055c1c2848300920004278407f805201b458080fb0446065422a80170026324c066849f0a9e0fb46db8cc300fe0aa2036c089039e00a404e806d06be0b9c082899b035501b6089809d039e0f840db80b914be01ec1ed862d0766022401484d3145e15ac03687e7033a25e41ba817080db131431684d300da198c23c819d05ea05c617e84b107e610540b8406d85c6123c22f800f12e201b20dbc08908a200a4089809d039e0f8403d8a5f145e06dc0d5837505fa0b8418e80a90bf2176a0dbc4510052203c174897881bf298c47440a981be240204ec35f022602242a980a916ce052c04e8451039e00a426981b70cc60ddc6fa83a5034106de517856b14be01ec316848f0bb612fc26d85d312e2115c60540a9813a02242f083ea813b073c014809d0151052e52f814b077a23da04ec02909a6022422881cf01de1cec04e8463091e0ecc089815714be01ec517820d017213141078971036e2cf2107c07b0bbe23dc177853311190276175838f013908360ab8113145e297c16b81b70bb610ec25f84db08c107fe38b89128113073c01484d303fe02242aa895f18b608940ad820d093e118c102835e841b0f8408240898052073c0ff808907d6134c0848db71bea1f9a03dc07b123902261af81cf0a9e081401481ff09a6316c40784690112266c244408994060222102c2e90bca0bc404441ff89a603bc0ab849f02da2f040fbc01d0ffe048c4e041cf839e044c2f0861c839f044c24181cf0a1220fc26784850b22106c2b941cf8226121441f84830c3a036427883d30c0a133a0e5c45312f106e60258100835711444078a030f6e376c25141a988a2154c1d28df51b6e200201ac4d3033a00d43f341a1960200740ce8402806b00d47264089803a26b43cd407f80fe0354576808882db134c0ce82f30fcd044e1048028813b280c04e801c81f7134c22a819508d103be293873b1ab102a6281835e800313ac21880d50002095c20b834b09b203ea036c62d0a2e01b42d882bb19a101b6126834e808715543cd403b8ad6044a016c47d146e267a014c06d0052156401d80a907be) (ReplayFast.packedGroup 6 0x1843d987b90f5e1eb4298836900b21dbc14c87b5056e08ec594405980b2007a030c01f0812158428c8060807f007c01f80598ac214642b384d3089100fe010800d007e1dfc1ee8567067e15842a587810ee60ecc3b885350ef20be41728c5908421dd201fc06b0ad6016401f406b801a1db202cc021001a14c43b5833f0eb900fe26482990042003408b817b0ed60f7419f875f17661d72010c559003d003600683dd003f15a4024400d8ad2006c00080490ace0cfc2b0854b076614d400f82610fca22fc46288bd001a028c17c83690745007e00088990fc2227c44b88a701460be4309861f0742226a00dc5690092016471883dd000215842a583050a32159c2238129087201ac00d850b003e27940d88021113e12440bb84f91145008613088c5092205dc27c88c8803f007c000802104c226a44da4021931e26642108990803f000412e826713fa282421089fe803710e4094856900920f742b0854b0ace111c18280591c6201ac28c8e310ebe1d9401f840b025210e4248806f0eda0be40108d03192e33940a780830036007c2718d1303ea3502010c429084e006c63b8149010e320c0f581e70825006e01080b30036313465a406f935e1a5a035c03f079e1d7c3b687650d260be40aa8d3f1a0a057421380b280b315a402480010ac2147c1188876808f000443b404580021992020c06b16e900c6293845b0731009600e82ad008232240188cfb01f2009405a82410ea9010600e82ad006209040238755016a00961568031003a343c0128c8900de090467187e1019e33b42e6804103a6345a012c2ad00620164022802502120e22012c01d055a089c0188d0f19f6009465d82d10b42046c1208270804b37745a38d0903820474012406f855a00c402cca010482224a019c0c9021d00c6156803100660d64019803103ce07b4458801d038601642b1854b03ea34cc06489f9021d016642d885d04b62182019c0cd006307b43df8049055a007401881851bea07d46448033033230dc02d8919003212bc1a482db1a4a0c2c695403383da1efc156801d0062079c68f81851a2e30c406981c7197600cc035806f06260ddc22e8d6a80631efc02487ab03da0ab400e81e70386034c0ed8059006208da069c48b10e503365b48822815314e405440c989ba136c48740c78a3e2f62061c40718c100e60cd8b8f078600e431240b18a860a8c5a9400985da1344206848f0266002405883388167020c0a440a98a8e14fc51c40a782620d0204ec41f050a1f5204cc0011131023647b825f1101004e0098c4a8117168c3d2881680ff130456f407d833601ee00087be80e70bfc4a1406d85460202032c4cb1bea36dc2344049800216b2023c0dd1c4e038a021c0010aad00ee000805a8037006c184831718ed00d61b483b7162100a623f8304803b307445c401b9a020c4463a400d9126034445f400985da315a000c00918660002004c009001a2d0c5728009000208740068b430b56011c119400d800200240068ddb156d00360048553000208740ac81d7091e15a400080090aa6007400680bd043a392c6d2809f008611440ac81af04a2123414d84d7003614bc1b883c504fe157c335891f0ff221d45ac8642803712e45cc8985005100360048001003a15a402182111c4e178401a801b00ca02340068a68803700242a98001043a007401a801b1c4e16ac0ac8047063500d600d80010012087400e8b07035a178471380350a4615ec0698bb7045a0b541c9403580020874004801d160e123c00d81ad0bc215a42d58367099a2d641168e27013e010c07e808b006a0dc4024859b0b9500d60798028803715a40008009043a007458381ad0bc2389c021821107660fbc61780c306f20e1c00d847516b202342478a6906e201b2004c035000200246d2821d0832153c617856900760eec13683b88077369410e8da10832003429a809f185e157c33486150b9209b43c240358002002410e84190a9e01e4000821d0832153c2b4804300f500a658583fd11d1002600080430076007404f8569001200a4297800d01ee0f1401a8b6b0abe19a430a8ca7067500d6289896b072900a600480010ad2010c01d803509722c2c0334009800215a402180290076163c00e819f032e00d410e80bd018635641bc84190a3201cc19685bb001216141d98ca30ad6127c5e084bd04ea13f2004c569017a16ec006826507e218043388181086215ac1588275019e152409684c900120ea44ab4073843a106428c8569008601cc651807b893e0844534891d051e16a2039c569017a164a036c55f0cd614bc24984bb0cf900ee00e8001005200d4036803b00e602ac401849f06ba000400e8043006a01b401d856906e2003404f8acd0abe19a43388615030209d45ac81750166239426183a912a901ce0068569013e08b41f78e310b7618043348615083a03f43d08ca70f4500ee0008035003a01b402185690972027c10e84190a3216e4637803a80db134410e840d18e1019e5cc88d911d223dc439836915cd00ee4c288e91196247449089130a62124401d404986e20dfa021c19b05f500d6000854f043a1062014c2fb000100766d080018002007433c8001003a305c2b48029008628bc03c807b0092150401a809d01be0edc03380b917661314172861902f605bc338833d13de01ca033c40b00d2)))) (q (q (ReplayFast.packedGroup 6 0x13c1fc80d100162df2068c0691cda07bc54a40c180aa013c02980c107f238f473540c18ad2030406889e5046e08cc28f845d0ac1030606880c1016a027c4f284bd05b2005435886b90d9a1aec35b82910ad60f340e840d382460fe2068c0a513c902ee4a886c0816f366c00a40af80aa013c02983fb085a09da043c0010d39020e2b4800101ba21da040c8cb0fee05a4485407f97b6077c57c4063876e2d5a020c40d037a024c17684d10176010201ac8c70fe605a448340218652081a00ac0150ad21d641438756802b007c3b680350eb600843af806309321d9418282f909a20054204804d0c91018e4a8875f002a134400680450eca058417c849109ba13ac6a14035802a0034022856b00421d7c03180350eb9018e00a800d008a13142a083e300fe018c3b2854b0932314203fc015080e2d7a010c015001a011403f83d717361d6c3b684c500421dac1ee848f09321d9426e853f09aa1d5c6c082a3082a05f43aa407f803e1d742988015001a0114040801507ba12643b2848f001a01fc0224081897e1d9a03fc43d0ed9005600a8763003e01fc24c87650102123c1d98767163e197c0c0843b0ec2106c3b6407f80fe2eec00f401580fe007c00a8044810301fc3ae801f0ec6020402284cb15fa12743af856506d20ed428d876d0846118c30a8580810302043af801f16d21d9403f875d0ec60ed4302876c8103138400f407f803e01fc3af83d9148a2bf41af407f8ec61db400f841f0102152c3b2807f0ecd020600f87630102011402385d481031db4040876300561d9a040c76d003e1d8c1de875f148a1d6c1d98afd008a13145b487650a7e018c20d876080ff1d8c3b682010d1e06041de843a808f0114023807f0ad212741d988eb119a14c406a85610a362d24329887505c6191c0bd8b351235011e03f8569093a132c1ce83e70936058408f804702d62454453876d05f2034466b4047817e011a03fc00100fd011e1f3804680ff15a41d9801d0101006e24e801a808b029c05780831212366c47a804511ce25443034045814e02bc6cd88f500fe21c4033888b008a1fd414b8083121214cc1f385d7123e14745e2813911ad01fe02287f500ce020c484808702ca1da405b88f51b3601fa05bc91f008a1fd407b82c311fe0a6c2da81111169021e07b8067111601143fa829701062424299800101c6228c48e825d0ed2366c47a80870bae247c28c813501f212a2043cd9b11ea020c4848087013e239c2cf83b50c2a18dc417891e808b019c4458001114603cc033888b010e027c0418909016e239c022891d01a60b0c6cd829b11ea163448f40878002228c07880fd010e247420780fa81fb019c03f87f501e2000445180d900ce222c10a829701e214cc47a825d0ed20f9c2eb8b690a3a244447f82c906da03e42f6891681f703c4033888b04ba2e1c3b440f180ce03c403f40f99832245a07bc06701a6222a079c25d0ed103c647380f311ea0da40418067111614cc484891f0ad615043ec868f0faa245c24a88b5022e085c25080f081e7366c05740678002228c2b488c901e622d4041890900ce1fd42b488c90002228c14e821901f2027c05e88e70a6203ec46b812f01ed03ee1e3822f05ca197207cc087123a08dc119851f0bae239c2988001114608642b488c9053a089c6a980f790e2064448b406781060d7c033876904de149416c40f384c21da2077c4d1043d032614880c881c7000452540d5800222c2069c001129503360008bf28193131c0e640b3897e0c32041c083015f1da4033c5691192098403340838106029e48e80878ad223240008d4681070fa462a407f808a2472033c00111450196000889d17922212025c10f00662aea01cc589109d00be00683628057136c04e4015893a2eea006c03b0056003424b849d06ba244c01c80790096215c424884d10a20054172807f0c9605e4017404b801a12741ae84970056244c01c804b123223a417284c109be113c255890100fe183c03280a70c9501961908b8d0b6e01fa025c00d093a0d7446c4039801a1274490402f89822f32015c00d093a02bc203844b07ca007a00ac85710a20c84424400d801a000400a83e506ba0fa41ef84cb0ad2016c585807900f600e40334015805e02bc00a844b080e00ac1ae804b175a3024085404b805e00ac603402f8ace00bc01dc569007500be265835d015e112c203802b081600bc23181070ad20bd4169800102160ab43018087004900be057844b06ba101c2658b8f0056114c228845b06020c6a015c0af06ba132c026802b1bea11945d685210a52146c0178629064900ae6fa804b00ca00ac2948235093a140404140af86ba0ccc2658bb70889028e229846880cf12e403340898ad2000400e4087810e0c641878d2c810f06246454083858e01ea037c53f015d01ae24e807a80c3158403d405983ca1b7a01fc0011149006e2b0851b0a3200345dd856709960e2a006c001001a008400d879707ba159c19f85610a961e643c883b30f1e146c29a879505f200fc62c84210f2500fe17182e519321e3200dc00d0036008401f874d0ac2146c02c8c9905c6152c3a483dd0e8a0cfc3a1808906ba1d2a02cc00d003600fc010874d0ac2152c3a483dd0e8a0be429a833f0e86159c1d9874f0e820b9462c84210e8d00fe006803f003e0f7419f85610a96) (q (ReplayFast.packedGroup 6 0x132c000805b169e006c06688e90036000402d8913015201e425c84cb1782032c1808981055a180c043804718560282023cc3517da11cc614401b8ad2006a017c0830029006e000802f093a132c00d8b05093607ac27d83e7060a014c5a781e9001a0074073847105c60232017c49d0ace00bc026800d008e1f241f6838f01ea0052023c49d001a0f645dd402f808e017c24e8633160a158428f83810ace09bc2b48e15003a0ab401780ab0246170c0354047858e1274023405f801e0c7c00784d308ca066c1c18047801a13b4000806500c2159c023854d00be22fc12d807680d701d43f5405f801a13b402f8884801f12741c1807d001e0254035409b870601ea035c38300d502061f580ad07e1003e007809b093a0e0c006807b007e232c01084ff03c202040fd81b3057a22da04dc09b093a0e0c03d80210699026e24e83830c6201ea04cc1e300aa15e40c9409581de160a029cdf500a50236121808788de0d0a03bc00d09da2264023889c80eb003427680470fdd017e023888080ab0bac05140539b6e11aa01ec00d06c1000e001803c80a32b144b381b5149900be401802f06c1013e2eb80bd0b150066000889a8023023404c40079376205c02e893480070004359800304c6001a005c4bf1761000e00180078ad21ada001c00700061ac2003c0950ad2013c029800702d2058c35f86930016171402f80c9001a03da005c6c907d202541498051009e035c09e4007812a0a4c028804f0276014c00086b30b8238846a786b480071b24001856900a20154027800700221cc4357870f0e6e0a4c005872106a20dac317860b0306058c1d3813d0d321b8c04f80c70465002e364800700221cdc00186af0ad21c3c149873100a2015402780d90e520db40ea860b0c5e058c0c18699027a027c0054011800e004400c88e10e5615a438486c900a222bc14f85b501b21c8a00cc56906f60342008c0190c9605e400180d3001a0044397835516661c42008c00d010e1b2434a80190c9605fc04d86450cb219340d2815f000e15a4028805506a2075428380a507c62da403b807500221b02052c7030e3e0a4c25f867680331b24028805500a6006404d827704f21b040068b690e5e0f8c1a8871e8137014402a872d06a2092c124871d0e4e10545f440198c5e06942b4805100a6006438581c90df50066364805500a60062043c0070006015402986a9010e18ac0b986ab04ee003435640878d92000c353805100aa0d4412586a301b21a92003c0030ad2026c35086af0d4e001c043409b8ad2014402a809b05260a5c38787070db2100431581730e161b2402a805304f201a4360409b8ad20294057870f01361b8a057c0a500a2015434a80af06a617046c384010dba096c00086ea815f15a40288055009e1b643838533080218bc0bf8183022e0e9c381870b0006034c2b480550bf213043868b3b0e0102962b4805100aa013c05280af0e0e10043178183027a027c6d086e9038a1bc2057c0a500a201541a985c11b0e100435e40a58ad21c3c1a980f10b81026e12d80ae812b000c34d407780a2014c37e81c90e1901a6269806880eb01d400180d30ad21c046b0870880eb015402982770c9a069400180d300a207244578d610de501a60cd8c40803309e405d400b81861bbc1a6832f013617a2001c6c90ad2030400140078542014402a84010d222f92001c0010016001c0288055009e014c00182ad003201a436786ff0dce0a846758d15197205041fa86fd03fa079468e4069800e002c00c82ad0006014402a804f00a60a1c03486d70dda0a746228ceb197217cc0a0805f01920fd439e4069800e002c00c82ad0006014402a804f053e33ac65c8c2d0282014402981c9034a0a1c2b885d08033014402a86d10de21c3c38486e905160a042fa817f08021c1a005c00b000e00644fb81be80331ea41a3800780d20064027805500a632dc00381ef1971001e02a8019009e01a404a8cbf002e32942198cbd16f22dec003807700ea01440528587073a036439b870f0dfe1cc438c872101e20a74143836b01b6297465980e8812b01a400c8055009e014c0f88cb6803301a406e87a9024e006404a84b7066103760f881ef001610cc0348051009e32bc6588ca90b0e1c3c37f829d015f000437640a58b0e029439b84170e6102963828729053e1bda034c0af014a0fe4193805100aa01a437f87310e420d4431781a50d8a00843714069815e1a5405283f9064e01a406880f10c26037438887070df21c6c14385310cee130439640dd80a20154200841b0c5e05fc0d2868f01ba1bc438186c504fa0dac36c8bcb0dd103760288055080218bc0d2805303921bcc5dc86f481a3014402a80530e121cac45788e10a0a0722057c06901e602bc02880550e6e1cc438c80dd06aa036430488350e4102be079806900a2015402980af0e561ccc07182770842038432540af80aa02bc06840f38e6a014402a80530e1a1cf437e872f143e0722078c05100a6388407887070e62072437c40f19c42361c028805500a610040ea86ff0e1e14545bb40af80a2015402783fb015e1824342872c81c7014438987330e6a1cdc07f872a81c305fc391835101b2238206ec05100aa013c39e87310e520fec1be80e081a31c542fc8710814b04fc0a080d10afe076411b80a4818303042bb80d180aa) (ReplayFast.packedGroup 6 0x6400380bb025a0434088801f01ca0262003c00d001600ec00c81050216000403f8005001e004c29982890022001c06482a304fa2b0434480e300420452003c3bd000e028c01580648027221407083bd198d0046000800f023a003400c80050a66004406680c901a6131c1518a428023011c299836d001600ec082807f077a004401e80648023002c01d8073022d0036005803b000a22bc07d80bf00a60272004c00b0076017c0338009098a030c07f800701450026005803b01de03040788007877a01b2002c005001618341c1800f00f2022c0034005800a0e0c0164005801e00b400681270116001c0048005001e00dc19c800b005a049c06280410016002400780051bea0ce401d8db90606047c1c3801105f2024401f4011801e002c01d8010801300b4006800b007600240408a4e8013003c016807901160034003c00b007601f404180d7010e025406d85330271001600c800b005a001400684cb0012015433d800f0652047c19a8071000d0026005802d001a001400c800f1b720ca408f8093066a163c003c00100ca041c005803b0862041400385a50129001e045800b007600e4003805b06da20c2002c00f005a2d64002800b0cfe132c5e0800d0076006402c8065066a04142188d4500a2346a002c00d023e002c01d848f024e022c004867f00922eb432980190a4e00c40328105072e001403e80830a6601ba004c00b024e123c0048043002627545d6804985c604aa021c00b0012049c265848f17821ffc22a87bb025500fe021818a805b127c1b1800b0196007a007c00b1626007a005c569001e029c03b802d01ce01a40328531007e035c016811b00161a244d5806b009a15b408c81a5053e30ac287844d0222006201fc4db01ad00b6000810f001e00fc113802d0a66013402480f301ba031c2a18c2b09b60192024c03f04b601d201fc0a100ee01d403e82ad021e003c026803f096a012201fc287014a044c1088c11024a04340a28048801f01dc00780830522035c2b580690a6200fc150804d023206940508219058a0192026c05d00c20134113809a809b018403e804d00b9018604b80448043005c0308020812f12fc032406b800202aa02fc0cd098a03a202ec0830986019201ec4c300bd00ee01d85dd096600f41af405b80ba01aa01ec03b096600f201dc0d9003e0f6c08480d9003e00ec6db805a807703641c6842f00760e442be846308d215ec1b7849f0aa204a404b818a80770e445a1857d0076118a052c41100420292033c0af098a02b2010c0950992131403d80670042020a052c0a5081e102c00c8135026602a431680df0ade034452f40a9814a104405c40a58822025400c840b081e04cc09a80a9014a035c14f8136814b031c45e80f50a6202c405280dc815304d40998019081e104405f80af015214c409880a5021d04de098853100d104c6141850d026104d6205801901ae106c06d413381420a1c03b41319ad20192028c32100a104be21b844a825b0ef420240d18fb604da052cda5003d0176052805d01e101ce03980d082570254041807d0c7e039a04ec3bd0139041608280bb082e02f2007c01b001d04a62a88a48809711b40254127803601e2092c5710da5026e00d809a808f085c10a80aa807700ec02340538076014a091c03b0791014601d8050800f00ec003407f807601fa01cc03b007100fe01d803e80e700ec039411f8076244a016c03b0059047601d8466811700ec045411b8076156a08bc03b09c9044e01d8a68821f00ec301410b80762c2a083c03b1301041601d8b44820700ec13840ff80762bd207ec03b143903ee01d8a5481f300ec57540f78076273a07ac03b154103ce01d8aaa81e300ec50840ef80762ad2074c03b1579039e01d87f681c700ec42940e18076265a06ec03b140d036e01d890a81af00ec49040d3807625ea068c03b130d033601d8b18819300ec51540c780762ab2061c03b165d030601d8aca817f00ec53740bd80762be205dc03b163902be01d8a4c815b00ec53540ab807627d2054c03b14a5029601d8942814700ec51a40a1807622da04cc03b10b1025601d88d8811b00ec4ba4087807623da041c03b10e501f601d888c80ef00ec465407580762292035c03b104d01a601d88e880cb00ec48c40618706005c1b1405f8ad62f741fb82a680b70f6c19140418a06010202bc015003a03aa00cc05b00be240c02b801904c202fc00a88df0f5614c40cd806080bf017c441406190d222b42f388fc80bf096c00c40578032015c12d805b8ad2230202bc88300c2066c269809900c2017c02b805b009a2c3a02dc0570036019a02bc0610336088403080010ad2016c032805711bd019626288d080b7123c2488c6d11f5015e29889030ad6016c08a868900c2019403480571572282c2de8a7480af14c41728b910bfa07ec02b84fe80cb017c48040618ad20004030805f1206016c480886900ce226c46084c70a860a841308015009e237c2988c2b09b623f2030c05f0036240202fc56900022f4a02dc56911820a4c3f64047800215a44658047093d014e5378a6b09b6299a007c00f1692026a026c00f1691011e02382af00f5011e00688a5008e0ca448087f71242242c0e288b6808f2d24157801b0002016c46580470a62006c03c800100b612e448989211232229459f8872808f))) (q (q (ReplayFast.packedGroup 4 0x23bc4708657115e0a3429883690406018c10c86131c4203b40fc84a70069004e0028011002a013c2b48089001e005c66f8ba5174e004c010832b0202027c05a8019001a195c11e801a8043004400f8014802f004c0028011002a013c044800f044e005c1228247047e2fbc5f6801b003f0ecc1958108803700140078011002a013c2b480890656040404f80b5003223bc48688af11c20a341b482030c26048471080ed037607e425680348033006400d858d0e4a22fa00dc8bd02d21fa200cc8cd02d21fe200bc899113a229c08188970bd6008c2c64013801e02240098005002200540278089001e15d444c889d076a225a009c0170026227200bc0890ae9004e44c8595114d00460448010801f022400285690002003c2f1801307d22f642d3851f0a960cac156801b08be00640148233002e009464683151a51006600c801f190e0c54695401f860e0c2c64440199a4a32141878d22802f00cc025891480270004156801500230cac075400f801e15a41958001055a015a007c53d000900362b48001114e224c44c889d056a225a005c4990009002600d8004800f35cc002c00f00f6002c00284070076007c1f2812e800b003c005803b000a000400c800d000e03dc07c80ff017a03f40918533051202c400484c7002e0232003c00d0016) (ReplayFast.packedGroup 2 0x4e2b38004802315a4463400f8ad2000c06a400d805e000e0008005000602dc2b482ad0021000e6eb8011002a004c195800d0112003c0808c73016a335421a81e703ea033c67e8cf319fe0534673808506b6023c0018cf9004e0b2c67b400d803e00145ac800f009e15a4044832b0202027c05a8019001a)) (q (ReplayFast.packedGroup 1 0xd940008015001900060008009002e000c0078005000e139c0228013091e02cc44488430021001e0058006802f15a400e400589c2001200ac3e90009) (ReplayFast.packedGroup 0 0x12))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23011 : (runProg 6 (evenMask 217) (s23011,get4 s23011 0) p23011).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 30] [57] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h64 h75 h80 h84 h87 h93 h94 h100 h104 h109 h114 h117 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u92 := (R u28 Z1394 28)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s23011 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4924,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1203 u20 20) u23 23),Z5436,(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R Z2319 u46 46),Z6460,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3620⟩,⟨⟨(R u7 Z337 7),(R (R Z5079 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1470,Z5608,Z1470,Z1470⟩,⟨Z2649,Z6817,Z2649,Z2649⟩,Z3878⟩,⟨⟨(R (R (R Z593 u75 75) u80 80) u92 92),(R (R (R Z5170 u20 20) u84 84) u109 109),(R (R (R Z593 u75 75) u80 80) u92 92),(R (R (R Z593 u75 75) u80 80) u92 92)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z5821 u109 109),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u104 Z2923 104),(R Z7461 u80 80),(R u104 Z2923 104),(R u104 Z2923 104)⟩,Z4427⟩,⟨⟨(R u1 Z828 1),(R Z5308 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z2161 u46 46),Z6100,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3228,(R Z4783 u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4959,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1271 121),(R Z5481 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2413,Z6527,Z2413,Z2413⟩,Z3719⟩,⟨⟨Z452,(R (R (R Z5098 u20 20) u84 84) u117 117),Z452,Z452⟩,⟨Z1560,Z5636,Z1560,Z1560⟩,⟨Z2720,Z6892,Z2720,Z2720⟩,Z4071⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z5192 u20 20) u84 84) u127 127),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨Z1879,(R (R Z5865 u117 117) u127 127),Z1879,Z1879⟩,⟨(R u121 Z2958 121),Z7732,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4587 u127 127)⟩,⟨⟨(R Z911 u84 84),(R (R Z5339 u93 93) u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z2210,(R Z6188 u75 75),Z2210,Z2210⟩,Z3355,Z4828⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4984,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z1346 28),(R Z5514 u93 93),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6620,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3789⟩,⟨⟨Z485,(R (R (R Z5119 u20 20) u84 84) u109 109),Z485,Z485⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5746 u127 127),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u62 Z2780 62),Z7031,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R (R Z4171 u20 20) u84 84)⟩,⟨⟨Z687,Z5219,Z687,Z687⟩,⟨(R Z1949 u46 46),Z5942,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z3030 57),Z7831,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4740⟩,⟨⟨Z1076,Z5375,Z1076,Z1076⟩,⟨(R u36 Z2250 36),Z6268,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3451,(R Z4868 u109 109)⟩⟩,⟨⟨⟨Z269,(R (R Z5060 u20 20) u84 84),Z269,Z269⟩,⟨(R u28 Z1400 28),(R (R Z5577 u93 93) u117 117),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R u114 Z2605 114),(R Z6731 u75 75),(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3833⟩,⟨⟨Z548,(R (R Z5150 u20 20) u84 84),Z548,Z548⟩,⟨Z1706,(R Z5793 u109 109),Z1706,Z1706⟩,⟨Z2839,(R Z7223 u75 75),Z2839,Z2839⟩,Z4303⟩,⟨⟨Z762,Z5258,Z762,Z762⟩,⟨(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104),Z6028,(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104)⟩,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z4760 u20 20) u84 84) u109 109)⟩,⟨⟨(R Z1127 u94 94),(R (R Z5414 u117 117) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2278,Z6356,Z2278,Z2278⟩,Z3531,(R (R Z4906 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4934,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u87 Z1210 87),(R Z5442 u127 127),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R u126 Z2388 126),Z6480,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3671⟩,⟨⟨Z387,(R (R (R Z5084 u20 20) u84 84) u117 117),Z387,Z387⟩,⟨(R u62 Z1507 62),Z5615,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2663,Z6852,Z2663,Z2663⟩,Z3882⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u92 92),(R (R Z5175 u20 20) u84 84),(R (R (R Z597 u75 75) u80 80) u92 92),(R (R (R Z597 u75 75) u80 80) u92 92)⟩,⟨(R u36 Z1821 36),(R (R Z5831 u109 109) u127 127),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u57 Z2938 57),Z7535,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4443⟩,⟨⟨(R u65 Z845 65),Z5314,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2171,Z6120,Z2171,Z2171⟩,(R Z3232 u64 64),Z4792⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4965 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z1291 28),(R (R Z5487 u109 109) u127 127),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2420,Z6573,Z2420,Z2420⟩,Z3737⟩,⟨⟨Z467,(R (R (R Z5102 u20 20) u84 84) u93 93),Z467,Z467⟩,⟨(R Z1579 u23 23),(R (R Z5649 u117 117) u127 127),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2729,Z6923,Z2729,Z2729⟩,Z4095⟩,⟨⟨Z652,Z5198,Z652,Z652⟩,⟨Z1894,(R Z5869 u117 117),Z1894,Z1894⟩,⟨(R u121 Z2962 121),Z7775,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4619 u127 127)⟩,⟨⟨(R (R Z942 u20 20) u23 23),(R Z5344 u109 109),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨Z2223,(R Z6200 u75 75),Z2223,Z2223⟩,Z3382,Z4836⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),Z5010,(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨Z1352,(R (R Z5520 u93 93) u127 127),Z1352,Z1352⟩,⟨(R u104 Z2491 104),Z6640,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3806⟩,⟨⟨Z489,(R (R Z5124 u20 20) u84 84),Z489,Z489⟩,⟨Z1659,(R Z5751 u127 127),Z1659,Z1659⟩,⟨(R u62 Z2792 62),Z7061,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4183 u20 20) u84 84)⟩,⟨⟨(R Z703 u94 94),(R Z5225 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1957,Z5968,Z1957,Z1957⟩,(R u57 Z3034 57),Z4746⟩,⟨⟨Z1088,(R Z5382 u109 109),Z1088,Z1088⟩,⟨Z2254,Z6288,Z2254,Z2254⟩,Z3458,(R Z4875 u127 127)⟩⟩,⟨⟨⟨Z293,(R (R (R Z5065 u20 20) u84 84) u109 109),Z293,Z293⟩,⟨(R u28 Z1407 28),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R u114 Z2611 114) u122 122),(R Z6755 u75 75),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3859⟩,⟨⟨Z553,(R (R Z5155 u20 20) u84 84),Z553,Z553⟩,⟨(R u114 Z1744 114),Z5799,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u87 Z2858 87),(R Z7300 u80 80),(R u87 Z2858 87),(R u87 Z2858 87)⟩,Z4319⟩,⟨⟨Z774,(R Z5267 u127 127),Z774,Z774⟩,⟨(R u57 Z2086 57),(R Z6044 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3124,(R (R Z4765 u20 20) u84 84)⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),(R Z5421 u93 93),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2287,Z6404,Z2287,Z2287⟩,Z3570,(R (R Z4911 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4939,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1234 u72 72) u84 84),Z5462,(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨(R u126 Z2394 126),Z6497,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3677⟩,⟨⟨(R u1 Z404 1),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u62 Z1515 62),Z5620,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u36 Z2672 36),Z6859,(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z3886⟩,⟨⟨Z609,(R (R Z5184 u20 20) u84 84),Z609,Z609⟩,⟨(R u36 Z1828 36),(R (R Z5836 u109 109) u127 127),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u57 Z2943 57),Z7603,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4523 u109 109)⟩,⟨⟨(R Z885 u20 20),(R Z5319 u109 109),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2180,Z6144,Z2180,Z2180⟩,Z3319,Z4804⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4971 u93 93) u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5503 u117 117),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6588,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3754⟩,⟨⟨Z476,(R (R (R Z5110 u20 20) u84 84) u93 93),Z476,Z476⟩,⟨Z1608,Z5714,Z1608,Z1608⟩,⟨Z2738,Z6931,Z2738,Z2738⟩,(R (R Z4123 u20 20) u84 84)⟩,⟨⟨Z657,(R Z5204 u117 117),Z657,Z657⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z5878,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7783,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4647 u109 109) u127 127)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5349,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z2241 u75 75),(R Z6224 u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3388,Z4852⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5034 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1389 u92 92),(R Z5546 u93 93),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6660,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3823⟩,⟨⟨Z503,(R (R (R Z5140 u20 20) u84 84) u109 109),Z503,Z503⟩,⟨(R u1 Z1678 1),(R Z5763 u109 109),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u126 (R u114 Z2815 114) 126),(R Z7179 u75 75),(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,Z4203⟩,⟨⟨(R u7 Z713 7),(R (R Z5234 u93 93) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u7 Z1990 7),Z5984,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3058 121),(R (R Z4751 u20 20) u84 84)⟩,⟨⟨Z1103,(R Z5389 u127 127),Z1103,Z1103⟩,⟨(R u36 Z2259 36),(R Z6308 u80 80),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3495,Z4887⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5070 u20 20) u84 84),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u28 (R Z1418 u20 20) 28),Z5598,(R u28 (R Z1418 u20 20) 28),(R u28 (R Z1418 u20 20) 28)⟩,⟨Z2620,(R Z6762 u75 75),Z2620,Z2620⟩,Z3863⟩,⟨⟨Z557,(R (R Z5160 u20 20) u84 84),Z557,Z557⟩,⟨(R u114 Z1757 114),(R Z5810 u127 127),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R (R Z2899 u40 40) u64 64),(R Z7414 u80 80),(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩,(R Z4371 u93 93)⟩,⟨⟨Z782,(R Z5277 u109 109),Z782,Z782⟩,⟨(R u121 Z2117 121),Z6057,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 (R u57 Z3131 57) 62),Z4774⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),(R (R Z5427 u93 93) u117 117),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R Z2293 u100 100),Z6416,(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3591,(R (R Z4916 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4951 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1248 57),Z5471,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2403,Z6512,Z2403,Z2403⟩,Z3712⟩,⟨⟨(R u65 Z422 65),(R (R Z5093 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 Z1520 62),(R (R Z5628 u109 109) u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u114 Z2694 114),Z6867,(R u114 Z2694 114),(R u114 Z2694 114)⟩,(R Z4047 u127 127)⟩,⟨⟨Z621,(R (R (R Z5188 u20 20) u84 84) u117 117),Z621,Z621⟩,⟨(R u36 Z1838 36),Z5850,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u121 Z2954 121),Z7682,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4551 u127 127)⟩,⟨⟨Z907,(R Z5326 u127 127),Z907,Z907⟩,⟨(R Z2187 u122 122),(R Z6172 u75 75),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3335,(R Z4812 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4978 u93 93) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1341,(R Z5508 u127 127),Z1341,Z1341⟩,⟨Z2454,Z6600,Z2454,Z2454⟩,Z3760⟩,⟨⟨Z480,(R (R (R (R Z5114 u20 20) u84 84) u93 93) u127 127),Z480,Z480⟩,⟨(R u28 Z1617 28),(R Z5727 u109 109),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2744,Z7003,Z2744,Z2744⟩,(R (R Z4147 u20 20) u84 84)⟩,⟨⟨(R Z675 u46 46),(R Z5208 u93 93),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1924,Z5898,Z1924,Z1924⟩,⟨(R u57 Z3020 57),Z7801,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4715 u117 117)⟩,⟨⟨(R Z1046 u23 23),Z5370,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2245,Z6248,Z2245,Z2245⟩,Z3427,(R Z4858 u127 127)⟩⟩,⟨⟨⟨Z259,(R Z5056 u127 127),Z259,Z259⟩,⟨(R Z1393 u75 75),(R (R Z5561 u93 93) u109 109),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u121 Z2548 121),Z6696,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3827⟩,⟨⟨Z518,(R (R Z5146 u20 20) u84 84),Z518,Z518⟩,⟨(R u65 Z1695 65),(R (R Z5785 u117 117) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2826,(R (R Z7198 u75 75) u80 80),Z2826,Z2826⟩,Z4263⟩,⟨⟨(R u7 Z720 7),(R Z5243 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1996 7),Z6008,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3071,(R (R Z4755 u20 20) u84 84)⟩,⟨⟨Z1121,(R (R Z5396 u109 109) u127 127),Z1121,Z1121⟩,⟨Z2271,(R Z6336 u80 80),Z2271,Z2271⟩,Z3519,(R (R Z4900 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R (R Z5074 u20 20) u84 84) u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1459,(R Z5604 u117 117),Z1459,Z1459⟩,⟨Z2631,(R Z6789 u80 80),Z2631,Z2631⟩,Z3874⟩,⟨⟨(R u28 Z563 28),(R (R (R Z5164 u20 20) u84 84) u127 127),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u36 Z1773 36),(R Z5816 u127 127),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u104 Z2907 104),(R Z7454 u80 80),(R u104 Z2907 104),(R u104 Z2907 104)⟩,(R (R Z4391 u93 93) u109 109)⟩,⟨⟨(R u1 Z817 1),(R (R Z5291 u109 109) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z2131 u109 109),Z6077,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u126 Z3197 126),Z4779⟩,⟨⟨(R u87 Z1177 87),Z5432,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2310,Z6436,Z2310,Z2310⟩,Z3609,(R (R (R Z4920 u20 20) u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4927,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1205 u20 20) u23 23),Z5438,(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨(R Z2320 u46 46),Z6464,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3645⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5080 u20 20) u84 84) u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1471,Z5610,Z1471,Z1471⟩,⟨Z2660,Z6832,Z2660,Z2660⟩,Z3879⟩,⟨⟨(R (R Z594 u75 75) u80 80),(R (R (R (R Z5171 u20 20) u84 84) u109 109) u127 127),(R (R Z594 u75 75) u80 80),(R (R Z594 u75 75) u80 80)⟩,⟨(R (R Z1815 u67 67) u100 100),(R (R Z5822 u109 109) u127 127),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R Z2926 u128 128),(R Z7471 u80 80),(R Z2926 u128 128),(R Z2926 u128 128)⟩,Z4431⟩,⟨⟨(R u1 Z830 1),(R (R Z5309 u117 117) u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z2162 u46 46),(R Z6104 u75 75),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3229,Z4788⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4962 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1276 121),(R Z5483 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2415,Z6528,Z2415,Z2415⟩,Z3722⟩,⟨⟨Z453,(R (R Z5099 u20 20) u84 84),Z453,Z453⟩,⟨Z1566,(R Z5646 u127 127),Z1566,Z1566⟩,⟨Z2722,Z6894,Z2722,Z2722⟩,Z4083⟩,⟨⟨(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R Z5194 u93 93),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109)⟩,⟨Z1885,Z5866,Z1885,Z1885⟩,⟨(R u121 Z2959 121),Z7769,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4595⟩,⟨⟨Z932,Z5341,Z932,Z932⟩,⟨Z2213,(R Z6192 u75 75),Z2213,Z2213⟩,Z3357,Z4829⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4987 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z1347 28),(R (R Z5517 u93 93) u117 117),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2481,Z6624,Z2481,Z2481⟩,Z3801⟩,⟨⟨Z486,(R (R Z5120 u20 20) u84 84),Z486,Z486⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R Z5747 u117 117),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u62 Z2781 62),(R (R Z7038 u75 75) u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R (R Z4173 u20 20) u84 84) u117 117)⟩,⟨⟨Z696,Z5220,Z696,Z696⟩,⟨(R (R Z1950 u40 40) u46 46),Z5950,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u57 Z3031 57),Z7832,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4741⟩,⟨⟨Z1077,Z5377,Z1077,Z1077⟩,⟨(R u36 Z2251 36),Z6272,(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3452,Z4869⟩⟩,⟨⟨⟨Z270,(R (R Z5062 u20 20) u84 84),Z270,Z270⟩,⟨(R u28 Z1401 28),(R (R Z5580 u93 93) u127 127),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R u114 Z2607 114) u122 122),(R Z6733 u80 80),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3840⟩,⟨⟨(R u28 Z549 28),(R (R Z5152 u20 20) u84 84),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1712,(R Z5794 u109 109),Z1712,Z1712⟩,⟨Z2842,(R Z7261 u75 75),Z2842,Z2842⟩,(R Z4311 u127 127)⟩,⟨⟨Z770,(R Z5264 u117 117),Z770,Z770⟩,⟨(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104),Z6032,(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R Z4761 u20 20) u84 84)⟩,⟨⟨(R Z1128 u94 94),(R Z5416 u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2280,Z6368,Z2280,Z2280⟩,Z3545,(R (R (R Z4907 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4935,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u87 Z1212 87),(R Z5456 u109 109),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u126 Z2390 126),Z6484,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3672⟩,⟨⟨(R u1 Z389 1),(R (R Z5085 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 Z1509 62),(R Z5616 u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2664,Z6854,Z2664,Z2664⟩,Z3883⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R (R Z5176 u20 20) u84 84),(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R u36 Z1822 36),(R (R Z5833 u109 109) u117 117),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u57 Z2939 57),Z7561,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4455 u117 117)⟩,⟨⟨(R u65 Z847 65),Z5316,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2173,Z6124,Z2173,Z2173⟩,(R Z3233 u64 64),(R Z4798 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4966 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z1302 28),Z5492,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2423,Z6576,Z2423,Z2423⟩,Z3738⟩,⟨⟨Z469,(R (R (R Z5105 u20 20) u84 84) u93 93),Z469,Z469⟩,⟨(R u87 Z1584 87),Z5650,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2731,Z6925,Z2731,Z2731⟩,(R Z4107 u117 117)⟩,⟨⟨Z653,Z5199,Z653,Z653⟩,⟨Z1895,(R (R Z5870 u117 117) u127 127),Z1895,Z1895⟩,⟨(R u121 Z2963 121),Z7778,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4623 u109 109)⟩,⟨⟨(R Z943 u23 23),Z5345,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z2236,(R Z6208 u75 75),Z2236,Z2236⟩,Z3384,(R Z4837 u127 127)⟩⟩,⟨⟨⟨(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),Z5016,(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100)⟩,⟨Z1358,(R (R Z5538 u93 93) u117 117),Z1358,Z1358⟩,⟨(R (R Z2503 u80 80) u128 128),Z6644,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3808⟩,⟨⟨Z490,(R (R Z5125 u20 20) u84 84),Z490,Z490⟩,⟨(R u1 Z1666 1),(R Z5752 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 (R u114 Z2809 114) 126),(R Z7073 u80 80),(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩,(R (R (R Z4185 u20 20) u84 84) u127 127)⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5227 u93 93) u109 109),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u104 Z1961 104),(R Z5972 u80 80),(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u121 Z3046 121),Z4748⟩,⟨⟨Z1089,Z5383,Z1089,Z1089⟩,⟨(R u36 Z2256 36),Z6292,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3469,(R Z4876 u109 109)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5066 u20 20) u84 84),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u28 Z1410 28),(R Z5584 u93 93),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R u114 Z2612 114) u122 122),(R Z6757 u75 75),(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3860⟩,⟨⟨(R u28 Z554 28),(R (R (R Z5156 u20 20) u84 84) u127 127),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u114 Z1746 114),Z5800,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z7364,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,(R Z4339 u109 109)⟩,⟨⟨Z777,(R Z5273 u117 117),Z777,Z777⟩,⟨(R u57 Z2089 57),Z6048,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4766 u20 20) u84 84)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R (R Z5423 u93 93) u109 109),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R Z2289 u100 100),Z6408,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3581,(R (R Z4912 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4942,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1235,(R Z5463 u127 127),Z1235,Z1235⟩,⟨(R Z2396 u109 109),Z6500,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3707⟩,⟨⟨(R u1 Z405 1),(R (R Z5089 u20 20) u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u62 Z1516 62),(R Z5621 u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u36 Z2674 36),Z6861,(R u36 Z2674 36),(R u36 Z2674 36)⟩,(R (R Z3979 u20 20) u84 84)⟩,⟨⟨Z615,(R (R Z5185 u20 20) u84 84),Z615,Z615⟩,⟨(R u36 Z1832 36),(R (R Z5837 u109 109) u127 127),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u57 Z2945 57),Z7615,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4527⟩,⟨⟨Z895,Z5320,Z895,Z895⟩,⟨(R Z2183 u122 122),Z6148,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3322,(R Z4805 u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4975 u93 93) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5505 u117 117) u127 127),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),Z6592,(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,Z3756⟩,⟨⟨Z477,(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),Z477,Z477⟩,⟨(R u28 Z1611 28),Z5722,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2740,(R Z6937 u80 80),Z2740,Z2740⟩,(R (R Z4131 u20 20) u84 84)⟩,⟨⟨Z660,Z5205,Z660,Z660⟩,⟨(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R Z5886 u75 75),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7793,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4659 u117 117)⟩,⟨⟨Z1023,Z5350,Z1023,Z1023⟩,⟨Z2242,(R Z6232 u75 75),Z2242,Z2242⟩,Z3390,Z4854⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5040,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1390 u75 75) u92 92),(R Z5549 u93 93),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6664,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3824⟩,⟨⟨Z514,(R (R Z5143 u20 20) u84 84),Z514,Z514⟩,⟨(R u65 Z1689 65),Z5769,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 (R u114 Z2816 114) 126),(R (R Z7189 u75 75) u80 80),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,Z4211⟩,⟨⟨(R u7 Z714 7),Z5236,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u7 Z1992 7),Z5988,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3059 121),(R (R Z4752 u20 20) u84 84)⟩,⟨⟨Z1105,(R Z5392 u109 109),Z1105,Z1105⟩,⟨(R u36 Z2260 36),(R Z6316 u80 80),(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3501,(R Z4888 u127 127)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5071 u20 20) u84 84),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u28 (R Z1419 u20 20) 28),Z5599,(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨Z2623,(R Z6784 u80 80),Z2623,Z2623⟩,Z3866⟩,⟨⟨(R u28 Z558 28),(R (R (R Z5161 u20 20) u84 84) u117 117),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u114 Z1758 114),(R (R Z5813 u117 117) u127 127),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R Z2900 u64 64),(R Z7435 u80 80),(R Z2900 u64 64),(R Z2900 u64 64)⟩,(R Z4379 u93 93)⟩,⟨⟨Z783,Z5282,Z783,Z783⟩,⟨(R u121 Z2119 121),Z6060,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u62 Z3181 62),Z4775⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),(R Z5428 u93 93),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R Z2294 u100 100),Z6420,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3594,(R (R (R Z4917 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4952 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1254 57),(R Z5472 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2404,Z6520,Z2404,Z2404⟩,Z3713⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5094 u20 20) u84 84) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1553,(R Z5629 u109 109),Z1553,Z1553⟩,⟨Z2697,Z6868,Z2697,Z2697⟩,(R (R Z4051 u20 20) u84 84)⟩,⟨⟨Z623,(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),Z623,Z623⟩,⟨(R (R u36 Z1839 36) u40 40),(R Z5851 u127 127),(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩,⟨(R u121 Z2955 121),Z7685,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4559 u109 109)⟩,⟨⟨(R u114 Z908 114),(R Z5327 u93 93),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R Z2188 u122 122),(R (R Z6176 u75 75) u80 80),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3337,(R Z4816 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4980,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z1342 28),(R Z5510 u93 93),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6604,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3761⟩,⟨⟨Z481,(R (R Z5116 u20 20) u84 84),Z481,Z481⟩,⟨(R u28 Z1623 28),(R (R Z5731 u109 109) u127 127),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2745,Z7005,Z2745,Z2745⟩,(R (R Z4151 u20 20) u84 84)⟩,⟨⟨(R Z676 u46 46),Z5209,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1930,Z5906,Z1930,Z1930⟩,⟨(R u57 Z3021 57),Z7813,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4719 u117 117) u127 127)⟩,⟨⟨(R Z1047 u23 23),Z5371,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2246,Z6252,Z2246,Z2246⟩,Z3428,Z4859⟩⟩,⟨⟨⟨Z262,(R (R Z5057 u20 20) u84 84),Z262,Z262⟩,⟨(R u28 Z1395 28),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u114 Z2596 114),Z6700,(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3829⟩,⟨⟨Z519,(R (R (R Z5147 u20 20) u84 84) u127 127),Z519,Z519⟩,⟨(R u65 Z1698 65),(R Z5787 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2827,(R (R Z7199 u75 75) u80 80),Z2827,Z2827⟩,Z4271⟩,⟨⟨(R u7 Z722 7),Z5244,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1997 7),Z6016,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u28 Z3080 28),(R (R Z4757 u20 20) u84 84)⟩,⟨⟨(R Z1123 u94 94),Z5401,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2272,(R Z6340 u80 80),Z2272,Z2272⟩,Z3521,(R Z4903 u127 127)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z5075 u20 20) u84 84),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1461,Z5605,Z1461,Z1461⟩,⟨Z2632,(R Z6790 u80 80),Z2632,Z2632⟩,Z3875⟩,⟨⟨Z564,(R (R (R Z5167 u20 20) u84 84) u109 109),Z564,Z564⟩,⟨Z1791,(R Z5818 u109 109),Z1791,Z1791⟩,⟨(R u104 Z2910 104),(R Z7457 u80 80),(R u104 Z2910 104),(R u104 Z2910 104)⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R u1 Z823 1),Z5296,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2136,Z6079,Z2136,Z2136⟩,(R u126 Z3198 126),(R Z4780 u117 117)⟩,⟨⟨Z1182,Z5433,Z1182,Z1182⟩,⟨Z2313,Z6440,Z2313,Z2313⟩,Z3610,Z4921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4928,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1206 u23 23),(R Z5439 u117 117),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨Z2321,Z6468,Z2321,Z2321⟩,Z3653⟩,⟨⟨(R u7 Z340 7),(R (R Z5081 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1472,Z5612,Z1472,Z1472⟩,⟨Z2661,Z6848,Z2661,Z2661⟩,Z3880⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u92 92),(R (R Z5173 u20 20) u84 84),(R (R (R Z595 u75 75) u80 80) u92 92),(R (R (R Z595 u75 75) u80 80) u92 92)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R Z5828 u109 109) u117 117),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R u57 Z2935 57),(R Z7472 u80 80),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4435⟩,⟨⟨(R u65 Z840 65),Z5310,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2164,Z6108,Z2164,Z2164⟩,Z3230,Z4789⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4963,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1277 121),(R (R Z5484 u109 109) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2417,Z6532,Z2417,Z2417⟩,Z3733⟩,⟨⟨Z456,(R (R Z5100 u20 20) u84 84),Z456,Z456⟩,⟨(R Z1574 u23 23),(R Z5647 u117 117),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2723,(R Z6911 u75 75),Z2723,Z2723⟩,Z4087⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),Z5195,(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨Z1888,(R Z5867 u127 127),Z1888,Z1888⟩,⟨(R u121 Z2960 121),Z7772,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4603⟩,⟨⟨(R (R Z938 u20 20) u23 23),Z5342,(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z2217,(R Z6197 u75 75),Z2217,Z2217⟩,Z3372,(R Z4830 u109 109)⟩⟩,⟨⟨⟨Z141,Z4989,Z141,Z141⟩,⟨(R u28 Z1349 28),(R Z5518 u93 93),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u104 Z2482 104),Z6628,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3803⟩,⟨⟨Z487,(R (R Z5122 u20 20) u84 84),Z487,Z487⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5748 u117 117),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u62 Z2786 62),(R Z7044 u75 75),(R u62 Z2786 62),(R u62 Z2786 62)⟩,(R (R Z4179 u20 20) u84 84)⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5221 u127 127),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u104 Z1951 104),Z5960,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z3032 57),Z7840,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4742⟩,⟨⟨Z1078,Z5379,Z1078,Z1078⟩,⟨Z2252,Z6280,Z2252,Z2252⟩,Z3455,Z4871⟩⟩,⟨⟨⟨Z271,(R (R Z5063 u20 20) u84 84),Z271,Z271⟩,⟨(R u28 Z1404 28),(R (R Z5581 u93 93) u117 117),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R (R u114 Z2608 114) u122 122),Z6744,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3854⟩,⟨⟨Z551,(R (R (R Z5153 u20 20) u84 84) u117 117),Z551,Z551⟩,⟨(R u36 Z1723 36),(R (R Z5795 u109 109) u127 127),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2849 u23 23),(R Z7275 u75 75),(R Z2849 u23 23),(R Z2849 u23 23)⟩,(R Z4313 u93 93)⟩,⟨⟨Z771,Z5265,Z771,Z771⟩,⟨(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104),(R Z6036 u75 75),(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104)⟩,(R (R Z3121 u92 92) u122 122),(R (R Z4763 u20 20) u84 84)⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),(R Z5417 u127 127),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2281,Z6392,Z2281,Z2281⟩,Z3546,(R (R Z4908 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4937,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u87 Z1217 87),Z5457,(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨(R u126 Z2391 126),Z6488,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3674⟩,⟨⟨(R u1 Z392 1),(R (R Z5086 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u62 Z1510 62),(R Z5617 u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2665,Z6855,Z2665,Z2665⟩,Z3884⟩,⟨⟨Z599,(R (R (R Z5177 u20 20) u84 84) u127 127),Z599,Z599⟩,⟨(R u36 Z1826 36),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u57 Z2940 57),Z7598,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4459⟩,⟨⟨Z859,Z5317,Z859,Z859⟩,⟨Z2175,Z6128,Z2175,Z2175⟩,(R Z3234 u64 64),Z4802⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4968 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1313,(R Z5499 u117 117),Z1313,Z1313⟩,⟨Z2425,Z6577,Z2425,Z2425⟩,Z3739⟩,⟨⟨Z470,(R (R (R (R Z5107 u20 20) u84 84) u93 93) u109 109),Z470,Z470⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5652 u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2732,Z6926,Z2732,Z2732⟩,Z4111⟩,⟨⟨Z654,(R Z5200 u109 109),Z654,Z654⟩,⟨Z1897,(R (R Z5871 u117 117) u127 127),Z1897,Z1897⟩,⟨(R (R u121 Z2964 121) u122 122),Z7780,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R (R Z4635 u109 109) u117 117)⟩,⟨⟨Z958,Z5347,Z958,Z958⟩,⟨(R Z2238 u75 75),(R Z6212 u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3385,Z4849⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u84 84) u100 100),Z5019,(R (R (R (R Z192 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z192 u67 67) u72 72) u84 84) u100 100)⟩,⟨Z1359,(R Z5540 u93 93),Z1359,Z1359⟩,⟨Z2507,Z6648,Z2507,Z2507⟩,Z3809⟩,⟨⟨Z491,(R (R (R Z5126 u20 20) u84 84) u127 127),Z491,Z491⟩,⟨(R u1 Z1672 1),Z5754,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2812 126),(R Z7075 u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R (R Z4187 u20 20) u84 84) u127 127)⟩,⟨⟨(R u7 Z707 7),(R (R Z5231 u93 93) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u104 Z1963 104),Z5976,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u121 Z3047 121),Z4749⟩,⟨⟨Z1100,Z5385,Z1100,Z1100⟩,⟨(R u36 Z2257 36),(R Z6300 u80 80),(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3471,(R (R Z4882 u109 109) u127 127)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z5068 u20 20) u84 84),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u28 Z1413 28),(R (R Z5585 u93 93) u127 127),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2613,(R Z6760 u75 75),Z2613,Z2613⟩,Z3861⟩,⟨⟨Z555,(R (R (R Z5157 u20 20) u84 84) u109 109),Z555,Z555⟩,⟨(R u114 Z1755 114),(R Z5801 u127 127),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2878,Z7366,Z2878,Z2878⟩,(R Z4367 u127 127)⟩,⟨⟨Z779,Z5274,Z779,Z779⟩,⟨(R u57 Z2095 57),Z6052,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u62 (R u57 Z3129 57) 62),(R (R (R Z4767 u20 20) u84 84) u127 127)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),(R Z5424 u93 93),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R Z2290 u100 100),Z6413,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3585,(R (R (R Z4913 u20 20) u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4949,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 Z1239 57),(R Z5465 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2401,Z6504,Z2401,Z2401⟩,Z3708⟩,⟨⟨(R u65 Z418 65),(R (R Z5091 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 Z1518 62),Z5623,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u36 Z2683 36),Z6865,(R u36 Z2683 36),(R u36 Z2683 36)⟩,(R Z4035 u117 117)⟩,⟨⟨Z618,(R (R (R Z5186 u20 20) u84 84) u127 127),Z618,Z618⟩,⟨(R u36 Z1833 36),(R Z5846 u127 127),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u57 Z2947 57),Z7654,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4539 u117 117)⟩,⟨⟨(R u114 Z897 114),Z5324,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z2185 u122 122),Z6160,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3323,Z4808⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4976 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5506,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z6593,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3758⟩,⟨⟨Z478,(R (R (R Z5112 u20 20) u84 84) u93 93),Z478,Z478⟩,⟨(R u28 Z1612 28),Z5723,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2741,(R Z6939 u80 80),Z2741,Z2741⟩,(R (R (R Z4135 u20 20) u84 84) u93 93)⟩,⟨⟨Z663,Z5206,Z663,Z663⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z5890,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨Z3018,Z7796,Z3018,Z3018⟩,Z4663⟩,⟨⟨Z1032,(R Z5351 u127 127),Z1032,Z1032⟩,⟨Z2243,(R Z6236 u80 80),Z2243,Z2243⟩,Z3422,(R Z4855 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5047 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1391 u75 75) u92 92),(R Z5557 u93 93),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6668,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3825⟩,⟨⟨Z515,(R (R (R Z5144 u20 20) u84 84) u117 117),Z515,Z515⟩,⟨(R u65 Z1692 65),Z5772,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2818 126),(R (R Z7193 u75 75) u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4223 u109 109)⟩,⟨⟨(R u7 Z716 7),Z5237,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1993 7),Z5996,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3060 121),(R (R Z4753 u20 20) u84 84)⟩,⟨⟨Z1108,(R (R Z5393 u109 109) u117 117),Z1108,Z1108⟩,⟨(R u36 Z2262 36),(R Z6324 u80 80),(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3503,(R Z4897 u127 127)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R (R (R Z5072 u20 20) u84 84) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1450,(R Z5600 u109 109),Z1450,Z1450⟩,⟨Z2626,(R Z6785 u80 80),Z2626,Z2626⟩,Z3868⟩,⟨⟨(R u28 Z560 28),(R (R Z5162 u20 20) u84 84),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1760 u100 100),Z5814,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2902 u40 40) u64 64),(R Z7440 u80 80),(R (R Z2902 u40 40) u64 64),(R (R Z2902 u40 40) u64 64)⟩,(R Z4383 u93 93)⟩,⟨⟨Z811,Z5283,Z811,Z811⟩,⟨(R u121 Z2123 121),Z6068,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u62 Z3192 62),(R Z4776 u109 109)⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),(R Z5429 u93 93),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2306,Z6424,Z2306,Z2306⟩,Z3595,(R (R Z4918 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4953,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u121 Z1265 121),Z5479,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2405,Z6524,Z2405,Z2405⟩,Z3715⟩,⟨⟨(R Z436 u75 75),(R (R Z5095 u20 20) u84 84),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1554,(R Z5630 u109 109),Z1554,Z1554⟩,⟨(R u114 Z2703 114),Z6879,(R u114 Z2703 114),(R u114 Z2703 114)⟩,Z4063⟩,⟨⟨Z625,(R (R Z5190 u20 20) u84 84),Z625,Z625⟩,⟨Z1871,(R Z5852 u127 127),Z1871,Z1871⟩,⟨(R u121 Z2956 121),Z7699,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4575 u117 117)⟩,⟨⟨(R u114 Z909 114),(R Z5337 u93 93),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z2189,(R Z6180 u75 75),Z2189,Z2189⟩,Z3341,(R Z4819 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4981,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z1343 28),(R Z5511 u93 93),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6608,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3762⟩,⟨⟨Z482,(R (R Z5117 u20 20) u84 84),Z482,Z482⟩,⟨(R Z1630 u64 64),Z5736,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2772,Z7024,Z2772,Z2772⟩,(R (R (R Z4159 u20 20) u84 84) u109 109)⟩,⟨⟨(R Z677 u46 46),Z5211,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R Z1945 u40 40) u46 46),Z5918,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u57 Z3022 57),Z7828,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4727 u127 127)⟩,⟨⟨(R Z1049 u23 23),(R Z5372 u127 127),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u36 Z2247 36),Z6260,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3443,(R Z4864 u117 117)⟩⟩,⟨⟨⟨Z267,(R (R Z5058 u20 20) u84 84),Z267,Z267⟩,⟨(R u28 Z1397 28),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u114 Z2599 114),Z6704,(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3830⟩,⟨⟨Z546,(R (R Z5148 u20 20) u84 84),Z546,Z546⟩,⟨(R u65 Z1700 65),(R Z5791 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2830,(R (R Z7200 u75 75) u80 80),Z2830,Z2830⟩,(R Z4283 u109 109)⟩,⟨⟨(R u7 Z723 7),Z5245,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u104 Z2070 104),Z6020,(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u28 Z3091 28),(R (R Z4758 u20 20) u84 84)⟩,⟨⟨(R Z1124 u94 94),Z5410,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2274,(R Z6348 u80 80),Z2274,Z2274⟩,Z3522,(R (R Z4904 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5077 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1464,Z5606,Z1464,Z1464⟩,⟨Z2634,(R Z6791 u80 80),Z2634,Z2634⟩,Z3876⟩,⟨⟨(R u28 Z565 28),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1805,(R (R Z5819 u109 109) u117 117),Z1805,Z1805⟩,⟨(R u104 Z2914 104),(R Z7458 u80 80),(R u104 Z2914 104),(R u104 Z2914 104)⟩,(R Z4411 u93 93)⟩,⟨⟨(R u1 Z825 1),(R Z5306 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z2157 u46 46),Z6080,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u126 Z3207 126),Z4781⟩,⟨⟨Z1197,Z5434,Z1197,Z1197⟩,⟨(R Z2316 u46 46),Z6448,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3613,Z4922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4933 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1207 u20 20) u23 23),Z5441,(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨(R u126 Z2386 126),Z6472,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3663⟩,⟨⟨(R u7 Z342 7),(R (R Z5083 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u62 Z1504 62),Z5614,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2662,Z6849,Z2662,Z2662⟩,Z3881⟩,⟨⟨(R (R Z596 u75 75) u92 92),(R (R (R Z5174 u20 20) u84 84) u117 117),(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨(R u36 Z1820 36),(R Z5829 u109 109),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u57 Z2936 57),(R Z7483 u80 80),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4439 u109 109)⟩,⟨⟨(R u65 Z843 65),(R Z5312 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2166,(R Z6112 u80 80),Z2166,Z2166⟩,Z3231,Z4790⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4964,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1288,(R Z5485 u109 109),Z1288,Z1288⟩,⟨Z2418,Z6572,Z2418,Z2418⟩,Z3735⟩,⟨⟨Z459,(R (R (R Z5101 u20 20) u84 84) u127 127),Z459,Z459⟩,⟨(R Z1577 u23 23),(R Z5648 u117 117),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨Z2726,Z6920,Z2726,Z2726⟩,(R Z4091 u109 109)⟩,⟨⟨(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),Z5197,(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109)⟩,⟨Z1893,(R Z5868 u127 127),Z1893,Z1893⟩,⟨(R u121 Z2961 121),Z7774,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4607 u117 117)⟩,⟨⟨(R (R Z940 u20 20) u23 23),Z5343,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z2220,(R Z6199 u75 75),Z2220,Z2220⟩,Z3373,Z4835⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4990 u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u28 Z1351 28),(R Z5519 u93 93),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R u104 Z2485 104),Z6632,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3805⟩,⟨⟨Z488,(R (R (R Z5123 u20 20) u84 84) u117 117),Z488,Z488⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R Z5749 u117 117) u127 127),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u62 Z2787 62),Z7059,(R u62 Z2787 62),(R u62 Z2787 62)⟩,(R (R Z4181 u20 20) u84 84)⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5222 u93 93),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u104 Z1954 104),(R Z5964 u75 75),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u57 Z3033 57),(R Z4743 u109 109)⟩,⟨⟨Z1079,Z5380,Z1079,Z1079⟩,⟨(R u36 Z2253 36),Z6284,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3456,Z4874⟩⟩,⟨⟨⟨Z291,(R (R Z5064 u20 20) u84 84),Z291,Z291⟩,⟨(R u28 Z1406 28),(R (R Z5582 u93 93) u117 117),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R (R u114 Z2610 114) u122 122),(R (R Z6749 u75 75) u80 80),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3858⟩,⟨⟨(R u28 Z552 28),(R (R Z5154 u20 20) u84 84),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1743,Z5797,Z1743,Z1743⟩,⟨(R Z2850 u23 23),(R Z7298 u80 80),(R Z2850 u23 23),(R Z2850 u23 23)⟩,(R Z4315 u93 93)⟩,⟨⟨Z773,Z5266,Z773,Z773⟩,⟨Z2083,Z6040,Z2083,Z2083⟩,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z4764 u20 20) u84 84) u117 117)⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),(R Z5418 u93 93),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2284,Z6400,Z2284,Z2284⟩,Z3550,(R (R Z4910 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4938 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1223,Z5461,Z1223,Z1223⟩,⟨(R u126 Z2393 126),Z6492,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3675⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5087 u20 20) u84 84) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 Z1513 62),Z5618,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2666,Z6856,Z2666,Z2666⟩,Z3885⟩,⟨⟨Z606,(R (R (R Z5183 u20 20) u84 84) u117 117),Z606,Z606⟩,⟨(R u36 Z1827 36),(R Z5835 u109 109),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u57 Z2941 57),Z7601,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4467 u127 127)⟩,⟨⟨Z864,Z5318,Z864,Z864⟩,⟨Z2177,Z6136,Z2177,Z2177⟩,Z3318,Z4803⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4969 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1322,(R Z5502 u127 127),Z1322,Z1322⟩,⟨Z2427,Z6580,Z2427,Z2427⟩,Z3741⟩,⟨⟨Z472,(R (R (R Z5108 u20 20) u84 84) u93 93),Z472,Z472⟩,⟨Z1606,(R Z5713 u117 117),Z1606,Z1606⟩,⟨Z2735,Z6929,Z2735,Z2735⟩,(R Z4119 u127 127)⟩,⟨⟨Z655,Z5203,Z655,Z655⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),(R Z5872 u127 127),(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7781,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4639 u109 109)⟩,⟨⟨(R u87 Z961 87),(R Z5348 u117 117),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R Z2239 u75 75),(R Z6220 u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3386,Z4850⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5027,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1388 u75 75) u92 92),(R (R Z5541 u93 93) u127 127),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨(R u57 Z2518 57),Z6652,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3820⟩,⟨⟨Z492,(R (R Z5139 u20 20) u84 84),Z492,Z492⟩,⟨(R u1 Z1677 1),Z5759,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u126 Z2813 126),(R (R Z7173 u75 75) u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4199 u93 93)⟩,⟨⟨(R u7 Z710 7),(R Z5233 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1975,Z5980,Z1975,Z1975⟩,(R u121 Z3048 121),(R Z4750 u127 127)⟩,⟨⟨Z1102,Z5388,Z1102,Z1102⟩,⟨Z2258,(R Z6304 u80 80),Z2258,Z2258⟩,Z3472,(R Z4885 u117 117)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R (R Z5069 u20 20) u84 84) u117 117),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u28 (R Z1415 u20 20) 28),(R (R Z5586 u93 93) u127 127),(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨Z2619,(R Z6761 u75 75),Z2619,Z2619⟩,Z3862⟩,⟨⟨(R u28 Z556 28),(R (R Z5158 u20 20) u84 84),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1756,Z5809,Z1756,Z1756⟩,⟨Z2882,Z7392,Z2882,Z2882⟩,(R Z4369 u93 93)⟩,⟨⟨Z780,(R Z5276 u127 127),Z780,Z780⟩,⟨(R u121 Z2112 121),Z6056,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u62 (R u57 Z3130 57) 62),Z4773⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),(R Z5426 u93 93),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R Z2292 u100 100),Z6415,(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3589,(R (R Z4914 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4950,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1242 57),Z5466,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2402,Z6508,Z2402,Z2402⟩,Z3710⟩,⟨⟨(R u65 Z421 65),(R (R Z5092 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 Z1519 62),(R Z5625 u109 109),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u114 Z2693 114),Z6866,(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z4039⟩,⟨⟨Z620,(R (R (R Z5187 u20 20) u84 84) u117 117),Z620,Z620⟩,⟨(R u36 Z1834 36),(R (R Z5849 u117 117) u127 127),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u57 Z2948 57),Z7656,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4543⟩,⟨⟨(R u114 Z899 114),Z5325,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R Z2186 u122 122),Z6168,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3326,Z4811⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4977 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5507 u127 127),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),Z6596,(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127)⟩,Z3759⟩,⟨⟨Z479,(R (R (R Z5113 u20 20) u84 84) u93 93),Z479,Z479⟩,⟨Z1614,(R Z5724 u127 127),Z1614,Z1614⟩,⟨Z2743,Z6976,Z2743,Z2743⟩,(R (R Z4139 u20 20) u84 84)⟩,⟨⟨Z666,(R Z5207 u127 127),Z666,Z666⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R Z5894 u80 80),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R u57 Z3019 57),Z7799,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4671 u127 127)⟩,⟨⟨(R Z1044 u23 23),(R Z5369 u117 117),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u36 Z2244 36),Z6244,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3425,Z4857⟩⟩,⟨⟨⟨Z247,(R Z5052 u117 117),Z247,Z247⟩,⟨(R (R Z1392 u75 75) u92 92),(R (R Z5558 u93 93) u127 127),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R u121 Z2547 121),Z6672,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3826⟩,⟨⟨Z517,(R (R Z5145 u20 20) u84 84),Z517,Z517⟩,⟨(R u65 Z1694 65),(R Z5782 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2825,(R (R Z7195 u75 75) u80 80),Z2825,Z2825⟩,(R Z4251 u127 127)⟩,⟨⟨(R u7 Z719 7),Z5240,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1995 7),Z6004,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z3069 u127 127),(R (R (R Z4754 u20 20) u84 84) u93 93)⟩,⟨⟨Z1114,(R Z5394 u109 109),Z1114,Z1114⟩,⟨Z2269,(R Z6328 u80 80),Z2269,Z2269⟩,Z3505,(R Z4898 u117 117)⟩⟩,⟨⟨⟨(R u7 Z310 7),(R (R Z5073 u20 20) u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1455,Z5603,Z1455,Z1455⟩,⟨Z2629,(R Z6786 u80 80),Z2629,Z2629⟩,Z3873⟩,⟨⟨(R u28 Z562 28),(R (R Z5163 u20 20) u84 84),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1765,(R Z5815 u127 127),Z1765,Z1765⟩,⟨(R (R Z2904 u40 40) u64 64),(R Z7453 u80 80),(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩,(R Z4387 u93 93)⟩,⟨⟨(R u1 Z814 1),(R Z5287 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u121 Z2125 121),Z6076,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R u62 (R Z3194 u46 46) 62) u64 64),Z4777⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),(R (R Z5430 u93 93) u127 127),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2308,Z6428,Z2308,Z2308⟩,Z3596,(R (R Z4919 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4956,Z35,Z35⟩,⟨(R u121 Z1270 121),(R Z5480 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2407,Z6525,Z2407,Z2407⟩,Z3716⟩,⟨⟨Z440,(R (R Z5097 u20 20) u84 84),Z440,Z440⟩,⟨Z1557,(R (R Z5631 u109 109) u127 127),Z1557,Z1557⟩,⟨(R (R Z2717 u84 84) u100 100),Z6881,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z4069⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z5191 u20 20) u84 84) u127 127),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨Z1873,(R Z5864 u117 117),Z1873,Z1873⟩,⟨(R u121 Z2957 121),Z7701,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4579⟩,⟨⟨(R u114 Z910 114),(R Z5338 u93 93),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z2207,(R Z6184 u75 75),Z2207,Z2207⟩,Z3351,Z4827⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4983 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z1344 28),(R (R Z5513 u93 93) u109 109),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R (R Z2479 u40 40) u64 64),Z6616,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3763⟩,⟨⟨Z483,(R (R Z5118 u20 20) u84 84),Z483,Z483⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z5737 u127 127),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R u62 Z2774 62),Z7026,(R u62 Z2774 62),(R u62 Z2774 62)⟩,(R (R Z4163 u20 20) u84 84)⟩,⟨⟨Z683,Z5215,Z683,Z683⟩,⟨(R (R Z1948 u40 40) u46 46),Z5930,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u57 Z3029 57),Z7830,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4733 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5373,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2248,Z6264,Z2248,Z2248⟩,Z3445,Z4866⟩⟩,⟨⟨⟨Z268,(R (R (R Z5059 u20 20) u84 84) u93 93),Z268,Z268⟩,⟨(R u28 Z1398 28),(R (R Z5571 u93 93) u127 127),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u114 Z2602 114),Z6708,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3831⟩,⟨⟨Z547,(R (R (R Z5149 u20 20) u84 84) u109 109),Z547,Z547⟩,⟨(R u65 Z1701 65),(R (R Z5792 u109 109) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2836,(R Z7218 u75 75),Z2836,Z2836⟩,(R Z4299 u117 117)⟩,⟨⟨(R u7 Z725 7),(R Z5246 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),Z6024,(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,(R Z3092 u64 64),(R (R Z4759 u20 20) u84 84)⟩,⟨⟨(R Z1126 u94 94),(R Z5413 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2275,Z6352,Z2275,Z2275⟩,Z3528,(R (R Z4905 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5078 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1469,(R Z5607 u127 127),Z1469,Z1469⟩,⟨Z2645,Z6811,Z2645,Z2645⟩,Z3877⟩,⟨⟨(R u28 Z566 28),(R (R (R Z5169 u20 20) u84 84) u109 109),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R Z5820 u109 109),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R u104 Z2916 104),(R Z7460 u80 80),(R u104 Z2916 104),(R u104 Z2916 104)⟩,(R (R Z4419 u93 93) u127 127)⟩,⟨⟨(R u1 Z827 1),(R Z5307 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z2159 u46 46),Z6092,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),Z4782⟩,⟨⟨Z1198,(R Z5435 u109 109),Z1198,Z1198⟩,⟨(R Z2318 u46 46),Z6452,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3614,(R Z4923 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23011 ok23011)
